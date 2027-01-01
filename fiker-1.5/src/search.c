/* ثبوت ڈھونڈنے والا: قدم لکھتا ہے، جنہیں check.c پرکھتا ہے */
#include "kernel.h"

void se_init(Search *s, const LineFacts *lines, Term *goal, long long limit, Calc *calc, Library *const *libs, int n) {
    *s = (Search){0};
    s->left = limit ? limit : LLONG_MAX;
    s->calc = calc;
    s->libs = arena_alloc(&scratch, (size_t)(n + 1) * sizeof *s->libs);
    if (n) memcpy(s->libs, libs, (size_t)n * sizeof *s->libs);
    s->nlibs = n;
    s->goal = goal;
    s->lines = lines;
    tm_init(&s->plain, &scratch);
    tm_init(&s->answers, &scratch);
    tm_init(&s->written, &scratch);
    TermVec all = {0};
    PUSH(&scratch, all, goal);
    TermVec facts = lf_all(&scratch, lines);
    for (int i = 0; i < facts.n; i++) PUSH(&scratch, all, facts.at[i]);
    spare_init(&s->spare, &scratch, all.at, all.n);
    for (int i = 0; i < all.n; i++) {
        PartVec parts = {0};
        sh_inside(&scratch, all.at[i], &parts);
        for (int k = 0; k < parts.n; k++)
            if (is_term(parts.at[k].t) && sh_whole(parts.at[k].t)) tm_add(&s->written, parts.at[k].t);
    }
}

void se_spend(Search *s) {
    if (--s->left < 0) {
        lim_hit(LIM_SEARCH);
        trap_raise(TRAP_TIRED, "تلاش کی حد");
    }
}

int se_write(Search *s, Rule rule, Term *fact, const int *uses, int n, const Step *extra, int without) {
    se_spend(s);
    Step step = {0};
    if (extra) step = *extra;
    step.fact = fact;
    step.rule = rule;
    step.nuses = n;
    step.uses = NULL;
    if (n) {
        step.uses = arena_alloc(&scratch, (size_t)n * sizeof *step.uses);
        memcpy(step.uses, uses, (size_t)n * sizeof *step.uses);
    }
    if (!step.note) step.note = "";
    PUSH(&scratch, s->steps, step);
    Ints *needs = NULL;
    for (int i = 0; i < n; i++) needs = ints_union(&scratch, needs, s->needs.at[uses[i]]);
    if (!needs) needs = ints_new(&scratch, 0);
    if (without >= 0) needs = ints_without(&scratch, needs, without);
    PUSH(&scratch, s->needs, needs);
    return s->steps.n - 1;
}

int se_step(Search *s, Rule rule, Term *fact, int n, int a, int b, int c) {
    int uses[] = {a, b, c};
    return se_write(s, rule, fact, uses, n, NULL, -1);
}

typedef struct { Term *number; int why; } Answered;
static Answered no_answer;

typedef struct { Search *s; SummedVec *found; TMap seen; } Sums;

static Term *sums_swap(void *ctx, Term *part, int depth) {
    (void)depth;
    Sums *x = ctx;
    Search *s = x->s;
    if (!is_counted(part)) return NULL;
    Answered *a = tm_get(&s->answers, part);
    if (!a) {
        Term *number = ar_calc(s->calc, part);
        if (!number) a = &no_answer;
        else {
            a = arena_alloc(&scratch, sizeof *a);
            a->number = number;
            a->why = x_is(number, part) ? -1 : se_step(s, RL_SUM, x_same(part, number), 0, 0, 0, 0);
        }
        tm_put(&s->answers, part, a);
    }
    if (a == &no_answer) return NULL;
    if (!x_is(a->number, part) && !tm_has(&x->seen, part)) {
        tm_add(&x->seen, part);
        PUSH(&scratch, *x->found, ((Summed){part, a->number, a->why}));
    }
    return part;
}

void se_sums(Search *s, Term *fact, SummedVec *out) {
    if (!s->calc) return;
    Sums x = {s, out, {0}};
    tm_init(&x.seen, &scratch);
    sh_change(fact, sums_swap, &x, 0);
}

int se_suppose(Search *s, Term *fact, const Ints *because) {
    int at = se_write(s, RL_SUPPOSE, fact, NULL, 0, NULL, -1);
    Ints *needs = ints_one(&scratch, at);
    for (int i = 0; because && i < because->n; i++)
        needs = ints_union(&scratch, needs, s->needs.at[because->at[i]]);
    s->needs.at[at] = needs;
    return at;
}

static int prove(Search *s, Branch *b, Term *goal);

StepVec *se_run(Search *s) {
    for (int i = 0; i < s->lines->n; i++)
        for (int k = 0; k < s->lines->at[i].n; k++)
            if (x_is(s->lines->at[i].facts[k], s->goal)) {
                StepVec *one = arena_alloc(&scratch, sizeof *one);
                Step step = {.fact = s->lines->at[i].facts[k], .rule = RL_LINE, .line = s->lines->at[i].line, .note = ""};
                PUSH(&scratch, *one, step);
                return one;
            }
    Branch *b = br_new(s);
    br_meet(b, s->goal);
    if (!b->things.live) br_meet(b, spare_next(&s->spare));    /* کم از کم ایک چیز تو ہے */
    Trap t;
    if (TRY(t, TRAP_CLASH)) {
        br_read(b, s->lines);
        trap_pop(&t);
    }                   /* سطروں کا اپنا ٹکراؤ کسی بات کا ثبوت نہیں */
    int at = prove(s, b, s->goal);
    if (at < 0) return NULL;
    StepVec *out = arena_alloc(&scratch, sizeof *out);
    *out = se_trim(&s->steps, at);
    return out;
}

static void saturate(Search *s, Branch *b, Term *goal) {
    Term *core = x_negation(goal) ? goal->kids[0] : goal;
    bool ask = core->tag == X_HOLDS || core->tag == X_SAME || x_either(goal);
    Trap t;
    if (TRY(t, TRAP_CLASH)) {
        for (;;) {
            br_settle(b, goal);
            if (!ask || br_find(b, goal) >= 0 || !se_help(s, b, goal)) break;
        }
        trap_pop(&t);
    }
}

/* fact مان کر ایک الگ شاخ */
static int assuming(Search *s, Branch *b, Term *fact, Branch **inner) {
    int supposed = se_suppose(s, fact, NULL);
    *inner = br_copy(b);
    Trap t;
    if (TRY(t, TRAP_CLASH)) {
        br_learn(*inner, fact, supposed);
        trap_pop(&t);
    }
    return supposed;
}

static int cases(Search *s, Branch *b, Term *goal) {
    TermVec gates = tm_keys(&b->gates, &scratch);
    int *steps = arena_alloc(&scratch, (size_t)(gates.n + 1) * sizeof *steps);
    for (int i = 0; i < gates.n; i++) steps[i] = VAL_INT(tm_get(&b->gates, gates.at[i]));
    for (int i = 0; i < gates.n; i++) {
        Term *one = gates.at[i];
        if (!x_nand2(one) || !one->flag || tm_has(&b->used, one) || tm_has(&b->known, x_opposite(one->kids[0]))
            || tm_has(&b->known, x_opposite(one->kids[1])))
            continue;
        int ways[2], n = 0;
        for (; n < 2; n++) {
            Term *part = x_opposite(one->kids[n]);
            Branch *inner;
            int supposed = assuming(s, b, part, &inner);
            tm_add(&inner->used, one);
            int found = prove(s, inner, goal);
            if (found < 0) break;
            int uses[] = {supposed, found};
            ways[n] = se_write(s, RL_IF, sh_gate(part, x_opposite(goal), false), uses, 2, NULL, supposed);
        }
        if (n == 2) return se_step(s, RL_CASES, goal, 3, steps[i], ways[0], ways[1]);
    }
    return -1;
}

/* قاعدہ 3، خلف */
static int absurd(Search *s, Branch *b, Term *goal) {
    int denied = se_suppose(s, x_opposite(goal), NULL);
    Branch *inner = br_copy(b);
    s->strict = s->denying = true;
    int result = -1;
    Trap t;
    if (TRY(t, TRAP_CLASH)) {
        br_learn(inner, x_opposite(goal), denied);
        br_settle(inner, NULL);
        while (se_help(s, inner, NULL)) br_settle(inner, NULL);
        trap_pop(&t);
    } else {
        int one = t.clash[0], two = t.clash[1];
        if (ints_has(s->needs.at[one], denied) || ints_has(s->needs.at[two], denied)) {
            int uses[] = {denied, one, two};
            result = se_write(s, RL_ABSURD, goal, uses, 3, NULL, denied);
        }
    }
    s->strict = s->denying = false;
    return result;
}

static int prove(Search *s, Branch *b, Term *goal) {
    DEEP();
    se_spend(s);
    saturate(s, b, goal);
    int at = br_ready(b, goal);
    if (at >= 0) return at;
    if (goal->tag == X_FORALL) {
        Term *thing = spare_next(&s->spare);
        Branch *inner = br_copy(b);
        br_meet(inner, thing);
        at = prove(s, inner, sh_put(goal->kids[1], thing));
        if (at < 0) return -1;
        Step extra = {.term = thing};
        return se_write(s, RL_EVERY, goal, &at, 1, &extra, -1);
    }
    if (x_negation(goal) && x_nand2(goal->kids[0])) {
        int one = prove(s, b, goal->kids[0]->kids[0]);
        int two = one < 0 ? -1 : prove(s, b, goal->kids[0]->kids[1]);
        if (two >= 0) return se_step(s, RL_GATE, goal, 2, one, two, 0);
    } else if (x_nand2(goal)) {
        if (goal->flag)
            for (int i = 0; i < 2; i++) {
                at = br_ready(b, x_opposite(goal->kids[i]));
                if (at >= 0) return se_step(s, RL_OR, goal, 1, at, 0, 0);
            }
        Branch *inner;
        int supposed = assuming(s, b, goal->kids[0], &inner);
        at = prove(s, inner, x_opposite(goal->kids[1]));
        if (at >= 0) {
            int uses[] = {supposed, at};
            return se_write(s, RL_IF, goal, uses, 2, NULL, supposed);
        }
    }
    at = cases(s, b, goal);
    return at < 0 && !s->denying ? absurd(s, b, goal) : at;
}

bool se_help(Search *s, Branch *b, Term *goal) {
    bool new_ = false;
    for (int l = 0; l < s->nlibs; l++) {
        Library *lib = s->libs[l];
        if (!lib->help) continue;
        Book bk;
        bk = (Book){s, lib, s->calc, b, &s->plain};
        TMap known = tm_copy(&b->known, &scratch);
        Term *light = goal ? br_lightest(b, goal) : NULL;
        IntVec out = {0};
        lib->help(&bk, &known, light, &out);
        for (int i = 0; i < out.n; i++) {
            Term *fact = s->steps.at[out.at[i]].fact;
            if (tm_has(&b->helped, fact)) continue;
            tm_add(&b->helped, fact);
            br_learn(b, fact, out.at[i]);
            new_ = true;
        }
    }
    return new_;
}

static int cmp_int(const void *a, const void *b, void *ctx) {
    (void)ctx;
    return *(const int *)a - *(const int *)b;
}

bool se_contradiction(const LineFacts *lines, Calc *calc, Library *const *libs, int nlibs, Term *const *things,
                      int nthings, IntVec *out) {
    Search *s = arena_alloc(&scratch, sizeof *s);
    bool found = false;
    Trap t;
    if (TRY(t, TRAP_TIRED | TRAP_DEPTH)) {
        se_init(s, lines, x_same(zero_term(), zero_term()), g_limits.search_first, calc, libs, nlibs);
        s->strict = true;
        Branch *b = br_new(s);
        Trap clash;
        if (TRY(clash, TRAP_CLASH)) {
            br_read(b, lines);
            for (int i = 0; i < nthings; i++) br_meet(b, things[i]);
            if (!b->things.live) br_meet(b, spare_next(&s->spare));
            br_settle(b, NULL);
            while (se_help(s, b, NULL)) br_settle(b, NULL);
            trap_pop(&clash);
        } else {
            IntVec seen = {0};
            for (int k = 0; k < 2; k++) {
                StepVec used = se_trim(&s->steps, clash.clash[k]);
                for (int i = 0; i < used.n; i++)
                    if (used.at[i].rule == RL_LINE) PUSH(&scratch, seen, used.at[i].line);
            }
            stable_sort(seen.at, (size_t)seen.n, sizeof(int), cmp_int, NULL);
            for (int i = 0; i < seen.n; i++)
                if (!i || seen.at[i] != seen.at[i - 1]) PUSH(&held, *out, seen.at[i]);
            found = true;
        }
        trap_pop(&t);
    }
    return found;
}

/* صرف وہ قدم جو آخری قدم کے کام آئے */
StepVec se_trim(const StepVec *steps, int last) {
    bool *needed = arena_alloc(&scratch, (size_t)steps->n + 1);
    needed[last] = true;
    for (int at = last; at >= 0; at--)          /* قدم ہمیشہ پچھلوں پر کھڑا ہوتا ہے */
        if (needed[at])
            for (int i = 0; i < steps->at[at].nuses; i++) needed[steps->at[at].uses[i]] = true;
    int *number = arena_alloc(&scratch, (size_t)(steps->n + 1) * sizeof *number);
    StepVec out = {0};
    for (int at = 0; at <= last; at++) {
        if (!needed[at]) continue;
        number[at] = out.n;
        Step step = steps->at[at];
        if (step.nuses) {
            int *uses = arena_alloc(&scratch, (size_t)step.nuses * sizeof *uses);
            for (int i = 0; i < step.nuses; i++) uses[i] = number[steps->at[at].uses[i]];
            step.uses = uses;
        }
        PUSH(&scratch, out, step);
    }
    return out;
}

typedef struct { StepVec whole; Map places; const ProofList *proofs; } Expand;

static int expand_copy(Expand *e, const Step *steps, int n) {
    DEEP();
    int *moved = arena_alloc(&scratch, (size_t)(n + 1) * sizeof *moved);
    for (int at = 0; at < n; at++) {
        Step step = steps[at];
        const Proof *own = NULL;
        if (step.rule == RL_LINE)
            for (int i = 0; i < e->proofs->n; i++)
                if (e->proofs->at[i].line == step.line) own = e->proofs->at[i].proof;
        if (own) {
            moved[at] = expand_copy(e, own->steps, own->nsteps);
            continue;
        }
        Str key = {.a = &scratch};
        str_printf(&key, "%p %d %d %p %p", (void *)step.fact->same, (int)step.rule, step.line,
                   (void *)(step.term ? step.term->same : NULL), (const void *)step.given);
        if (step.nuses) {
            int *uses = arena_alloc(&scratch, (size_t)step.nuses * sizeof *uses);
            for (int i = 0; i < step.nuses; i++) {
                uses[i] = moved[step.uses[i]];
                str_printf(&key, " %d", uses[i]);
            }
            step.uses = uses;
        }
        const char *name = str_done(&key, &scratch);
        void *place = map_get(&e->places, name);
        if (!place) {
            place = INT_VAL(e->whole.n);
            map_put(&e->places, name, place);
            PUSH(&scratch, e->whole, step);
        }
        moved[at] = VAL_INT(place);
    }
    return moved[n - 1];
}

StepVec se_expand(const StepVec *steps, const ProofList *proofs) {
    Expand e = {.proofs = proofs, .places = {.a = &scratch}};
    int last = expand_copy(&e, steps->at, steps->n);
    map_free(&e.places);
    return se_trim(&e.whole, last);
}

/* ---------------- لائبریری کے ہاتھ میں ثبوت کی کاپی */
Term *bk_fact(Book *bk, int at) { return bk->search->steps.at[at].fact; }
Term *bk_lightest(Book *bk, Term *fact) { return br_lightest(bk->branch, fact); }

int bk_write(Book *bk, Rule rule, Term *fact, const int *uses, int n, const Step *extra, const char *note, int without) {
    Step step = {0};
    if (extra) step = *extra;
    if (note && *note && strcmp(note, RULE_TEXT[RL_SUM]))
        note = arena_printf(&scratch, "%s: %s", bk->library->name, note);
    if (note && *note && fact->tag == X_HOLDS && fact->name == &LESS_NAME && ck_is_number(fact->kids[0], bk->calc))
        fact = x_holds(fact->name, fact->n, fact->kids, true);      /* 0 < س کی جگہ س > 0 */
    bool noted = note && *note;
    if (!n && !noted && rule != RL_SUPPOSE) {       /* قانون، حساب اور «ہر چیز اپنے برابر ہے» ایک بار کافی */
        Term *key = x_tuple(arena_printf(&scratch, "%s|%d", bk->library->name, (int)rule), 1, &fact);
        void *found = tm_get(bk->plain, key);
        if (found) return VAL_INT(found);
        step.quiet = true;
        int at = se_write(bk->search, rule, fact, NULL, 0, &step, -1);
        tm_put(bk->plain, key, INT_VAL(at));
        return at;
    }
    step.note = noted ? note : "";
    step.quiet = !noted;
    return se_write(bk->search, rule, fact, uses, n, &step, without);
}

int bk_law(Book *bk, const char *name, Term *const *things, int n) {
    const Given *given = lib_law(bk->library, name);
    if (!given) trap_raise(TRAP_STUCK, "قانون نہیں ملا");
    Term *key = x_tuple(arena_printf(&scratch, "%s:%s", bk->library->name, name), n, things);
    void *found = tm_get(bk->plain, key);
    if (found) return VAL_INT(found);
    Term *fact = given->fact;
    Step law = {.given = given};
    int at = bk_write(bk, RL_LAW, fact, NULL, 0, &law, "", -1);
    for (int i = 0; i < n; i++) {
        fact = sh_put(fact->kids[1], things[i]);
        Step one = {.term = things[i]};
        at = bk_write(bk, RL_ONE, fact, &at, 1, &one, "", -1);
    }
    tm_put(bk->plain, key, INT_VAL(at));
    return at;
}

int bk_sum(Book *bk, Term *fact, const char *note) { return bk_write(bk, RL_SUM, fact, NULL, 0, NULL, note, -1); }
int bk_same(Book *bk, Term *term) { return bk_write(bk, RL_SELF, x_same(term, term), NULL, 0, NULL, "", -1); }

int bk_equal(Book *bk, int why, int before, Term *fact, const char *note) {
    int uses[] = {why, before};
    return bk_write(bk, RL_EQUAL, fact, uses, 2, NULL, note, -1);
}

int bk_result(Book *bk, int at, const int *known, int n, const char *note) {
    for (int i = 0; i < n; i++) {
        Term *fact = bk_fact(bk, at);
        Term *other = x_is(bk_fact(bk, known[i]), fact->kids[0]) ? fact->kids[1] : fact->kids[0];
        int uses[] = {at, known[i]};
        at = bk_write(bk, RL_RESULT, x_opposite(other), uses, 2, NULL, i == n - 1 ? note : "", -1);
    }
    return at;
}

int bk_suppose(Book *bk, Term *fact) {
    int at = se_suppose(bk->search, fact, NULL);
    bk->search->steps.at[at].quiet = true;
    return at;
}

int bk_when(Book *bk, int supposed, int at, const char *note, bool either) {
    Term *fact = sh_gate(bk_fact(bk, supposed), x_opposite(bk_fact(bk, at)), either);
    int uses[] = {supposed, at};
    return bk_write(bk, RL_IF, fact, uses, 2, NULL, note, supposed);
}

int bk_absurd(Book *bk, int supposed, int one, int two, const char *note) {
    int uses[] = {supposed, one, two};
    return bk_write(bk, RL_ABSURD, x_opposite(bk_fact(bk, supposed)), uses, 3, NULL, note, supposed);
}

int bk_both(Book *bk, int one, int two) {
    int uses[] = {one, two};
    return bk_write(bk, RL_GATE, x_opposite(sh_gate(bk_fact(bk, one), bk_fact(bk, two), false)), uses, 2, NULL, "", -1);
}
