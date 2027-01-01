/* بات اور ثبوت اردو میں (kernel.py کا «دکھانا») */
#include "judge.h"

void ds_witness_letters(Arena *a, Term *const *facts, int n, TMap *out) {
    PartVec parts = {0};
    for (int i = 0; i < n; i++) sh_inside(a, facts[i], &parts);
    TermVec found = {0};
    tm_init(out, a);
    for (int i = 0; i < parts.n; i++)
        if (parts.at[i].t->tag == X_WITNESS && tv_index(&found, parts.at[i].t) < 0) PUSH(a, found, parts.at[i].t);
    Spare spare;
    spare_init(&spare, a, facts, n);
    for (int i = 0; i < found.n; i++) tm_put(out, found.at[i], spare_next(&spare));
}

static Term *named_swap(void *ctx, Term *part, int depth) {
    (void)depth;
    return part->tag == X_WITNESS ? tm_get(ctx, part) : NULL;
}

typedef struct { Term **letters; int depth; } Bound;
static Term *bound_swap(void *ctx, Term *part, int depth) {
    (void)depth;
    Bound *b = ctx;
    return part->tag == X_BOUND ? b->letters[b->depth - 1 - part->num] : NULL;
}

static Term *written(Term *node, int depth, Term **letters) {
    DEEP();
    if (node->tag == X_FORALL) return x_two(X_FORALL, letters[depth], written(node->kids[1], depth + 1, letters));
    if (node->tag == X_NAND) {
        if (node->n == 1) {
            Term *inner = node->kids[0];
            if (inner->tag == X_NAND && inner->n == 2)
                return x_nand(x_nand(written(inner->kids[0], depth, letters), written(inner->kids[1], depth, letters),
                                     false), NULL, false);
            return x_nand(written(inner, depth, letters), NULL, false);
        }
        if (node->flag) {
            TermVec parts = {0};
            while (node->tag == X_NAND && node->flag) {
                PUSH(&scratch, parts, written(x_opposite(node->kids[0]), depth, letters));
                node = x_opposite(node->kids[1]);
            }
            PUSH(&scratch, parts, written(node, depth, letters));
            return term_new(X_EITHER, "", NULL, false, parts.n, parts.at);
        }
        return x_two(X_IFTHEN, written(node->kids[0], depth, letters),
                     written(x_opposite(node->kids[1]), depth, letters));
    }
    Bound bound = {letters, depth};
    return sh_change(node, bound_swap, &bound, 0);
}

/* گنتیوں کی جگہ حرف اور NAND کی جگہ «اگر … تو …»۔ named: مثالی چیزوں کے حرف */
const char *ds_text(Arena *a, Term *fact, const TMap *named) {
    TMap own;
    if (!named) {
        ds_witness_letters(&scratch, &fact, 1, &own);
        named = &own;
    }
    fact = sh_change(fact, named_swap, (void *)named, 0);
    PartVec parts = {0};
    sh_inside(&scratch, fact, &parts);
    int depth = 0;
    for (int i = 0; i < parts.n; i++)
        if (parts.at[i].depth > depth) depth = parts.at[i].depth;
    TermVec from = {0};
    PUSH(&scratch, from, fact);
    TM_EACH(*named, i) PUSH(&scratch, from, named->e[i].val);
    Spare spare;
    spare_init(&spare, &scratch, from.at, from.n);
    Term **letters = arena_alloc(&scratch, (size_t)(depth + 2) * sizeof *letters);
    for (int i = 0; i < depth + 1; i++) letters[i] = spare_next(&spare);
    return fact_text(a, written(fact, 0, letters));
}

/* لمبی فہرست کے پہلے چھ، اور باقی کی گنتی */
const char *ds_few(Arena *a, const Strs *items) {
    Str s = {.a = &scratch};
    str_add(&s, "");
    for (int i = 0; i < items->n && i < 6; i++) str_printf(&s, "%s%s", i ? "، " : "", items->at[i]);
    if (items->n > 6) str_printf(&s, "، اور %d اور", items->n - 6);
    return str_done(&s, a);
}

typedef struct { Name **at; int n, cap; } NameList;

static bool listed(const NameList *v, const Name *n) {
    for (int i = 0; i < v->n; i++)
        if (v->at[i] == n) return true;
    return false;
}

static int by_text(const void *a, const void *b, void *ctx) {
    (void)ctx;
    return strcmp(*(const char *const *)a, *(const char *const *)b);
}

/* دنیا کا حال: کون سی چیز کیا ہے اور کیا نہیں */
const char *ds_picture(Arena *a, const World *world, Term *goal, const TermVec *facts) {
    PartVec parts = {0};
    sh_inside(&scratch, goal, &parts);
    for (int i = 0; facts && i < facts->n; i++) sh_inside(&scratch, facts->at[i], &parts);
    NameList names = {0};
    for (int i = 0; i < parts.n; i++) {
        Term *part = parts.at[i].t;
        if (part->tag == X_HOLDS && part->name != &LESS_NAME && !part->name->builtin && !listed(&names, part->name))
            PUSH(&scratch, names, part->name);
    }
    if (names.n > 5) {                      /* بہت سے نام ہوں تو صرف نتیجے والے */
        TMap marks;
        tm_init(&marks, &scratch);
        fd_marks_in(&goal, 1, &marks);
        int k = 0;
        for (int i = 0; i < names.n; i++)
            if (tm_has(&marks, x_tag("name", names.at[i]))) names.at[k++] = names.at[i];
        names.n = k;
    }
    TermVec goal_things = {0}, asked = {0}, busy = {0};
    sh_things_in(&scratch, goal, &goal_things);
    for (int i = 0; i < goal_things.n; i++) {
        Term *thing = tm_get(&world->names, goal_things.at[i]);
        if (!thing) thing = goal_things.at[i];
        if (tv_index(&asked, thing) < 0) PUSH(&scratch, asked, thing);
    }
    for (int i = 0; i < asked.n; i++) PUSH(&scratch, busy, asked.at[i]);
    TM_EACH(world->facts, i) {
        Term *key = world->facts.e[i].key;
        if (!listed(&names, key->name)) continue;
        for (int k = 0; k < key->n; k++)
            if (tv_index(&busy, key->kids[k]) < 0) PUSH(&scratch, busy, key->kids[k]);
    }
    Strs rows = {0};
    Strs same = {0};
    TM_EACH(world->names, i) {
        Term *name = world->names.e[i].key, *thing = world->names.e[i].val;
        if (!x_is(name, thing))
            PUSH(&scratch, same, arena_printf(&scratch, "%s = %s", term_text(&scratch, name), term_text(&scratch, thing)));
    }
    PUSH(&scratch, rows, ds_few(&scratch, &same));
    TermVec shown = {0};
    for (int i = 0; i < world->things.n; i++)
        if (tv_index(&busy, world->things.at[i]) >= 0) PUSH(&scratch, shown, world->things.at[i]);
    if (!shown.n && world->things.n) PUSH(&scratch, shown, world->things.at[0]);
    for (int i = 0; i < shown.n; i++) {
        Str kinds = {.a = &scratch};
        for (int n = 0; n < names.n; n++) {
            if (names.at[n]->sides) continue;
            Term *thing = shown.at[i];
            bool is = tm_get(&world->facts, x_holds(names.at[n], 1, &thing, false)) != NULL;
            str_printf(&kinds, "%s%s %s", kinds.len ? "، " : "", names.at[n]->text, is ? "ہے" : "نہیں");
        }
        if (kinds.len)
            PUSH(&scratch, rows, arena_printf(&scratch, "%s %s", term_text(&scratch, shown.at[i]), str_done(&kinds, &scratch)));
    }
    for (int n = 0; n < names.n; n++) {
        Name *name = names.at[n];
        if (!name->sides) continue;
        Strs true_ = {0};
        TM_EACH(world->facts, i) {
            Term *key = world->facts.e[i].key;
            if (key->name == name)
                PUSH(&scratch, true_, fact_text(&scratch, x_holds(name, key->n, key->kids, false)));
        }
        PUSH(&scratch, rows, true_.n
             ? arena_printf(&scratch, "(%s) صرف یہاں ہے: %s", name->text, ds_few(&scratch, &true_))
             : arena_printf(&scratch, "(%s) کہیں نہیں", name->text));
    }
    bool equal = false;
    PartVec of_goal = {0};
    sh_inside(&scratch, goal, &of_goal);
    for (int i = 0; i < of_goal.n; i++) equal |= of_goal.at[i].t->tag == X_SAME;
    if (equal && asked.n > 1) {
        Strs texts = {0};
        for (int i = 0; i < asked.n; i++) PUSH(&scratch, texts, term_text(&scratch, asked.at[i]));
        stable_sort(texts.at, (size_t)texts.n, sizeof *texts.at, by_text, NULL);
        Str s = {.a = &scratch};
        for (int i = 0; i < texts.n; i++) str_printf(&s, "%s%s", i ? " اور " : "", texts.at[i]);
        PUSH(&scratch, rows, arena_printf(&scratch, "%s الگ چیزیں ہیں", str_done(&s, &scratch)));
    }
    Str out = {.a = &scratch};
    str_add(&out, "");
    for (int i = 0; i < rows.n; i++)
        if (*rows.at[i]) str_printf(&out, "%s%s", out.len ? "؛ " : "", rows.at[i]);
    return str_done(&out, a);
}

typedef struct {
    const Proof *proof;
    int *number;                /* قدم → دکھایا ہوا نمبر، 0 = چھپا */
    bool *hidden;
} Rows;

static void shown_under(const Rows *r, const Step *step, bool *mark) {
    DEEP();
    for (int i = 0; i < step->nuses; i++) {
        int use = step->uses[i];
        if (r->number[use]) mark[r->number[use]] = true;
        else shown_under(r, &r->proof->steps[use], mark);
    }
}

/* وہ دکھائے ہوئے قدم جن پر step کھڑا ہے */
static const char *shown_list(const Rows *r, const Step *step) {
    int n = r->proof->nsteps;
    bool *mark = arena_alloc(&scratch, (size_t)n + 2);
    shown_under(r, step, mark);
    int *found = arena_alloc(&scratch, (size_t)(n + 2) * sizeof *found), count = 0;
    for (int i = 1; i <= n; i++)
        if (mark[i]) found[count++] = i;
    return count ? numbers_text(&scratch, found, count) : NULL;
}

static const char *use_number(const Rows *r, const Step *step, int at) {
    int number = r->number[step->uses[at]];
    return number ? arena_printf(&scratch, "%d", number) : "None";
}

static const char *why(const Rows *r, const Step *step) {
    DEEP();
    const char *rule = RULE_TEXT[step->rule];
    if (step->note && *step->note) {
        const char *under = shown_list(r, step);
        return under ? arena_printf(&scratch, "%s، قدم %s", step->note, under) : step->note;
    }
    if (step->rule == RL_LINE) return arena_printf(&scratch, "سطر %d", step->line);
    if (step->rule == RL_ONE && r->hidden[step->uses[0]]) {
        const char *before = why(r, &r->proof->steps[step->uses[0]]);
        size_t n = strlen(before), m = strlen(rule);
        return n >= m && !strcmp(before + n - m, rule) ? before : arena_printf(&scratch, "%s، %s", before, rule);
    }
    if (step->rule == RL_ABSURD)
        return arena_printf(&scratch, "%s، قدم %s سے %s اور %s ٹکرائے", rule, use_number(r, step, 0),
                            use_number(r, step, 1), use_number(r, step, 2));
    if (step->rule == RL_IF)
        return arena_printf(&scratch, "%s، قدم %s مان کر %s نکلا", rule, use_number(r, step, 0), use_number(r, step, 1));
    const char *under = shown_list(r, step);
    return under ? arena_printf(&scratch, "%s، قدم %s", rule, under) : rule;
}

/* ثبوت کے قدم: (بات، دلیل) */
void ds_proof_rows(Arena *a, const Proof *proof, ProofRows *out) {
    int n = proof->nsteps;
    Term **facts = arena_alloc(&scratch, (size_t)(n + 1) * sizeof *facts);
    for (int i = 0; i < n; i++) facts[i] = proof->steps[i].fact;
    TMap named;
    ds_witness_letters(&scratch, facts, n, &named);
    bool *needed = arena_alloc(&scratch, (size_t)n + 1);
    for (int i = 0; i < n; i++)
        if (proof->steps[i].rule != RL_ONE)
            for (int k = 0; k < proof->steps[i].nuses; k++) needed[proof->steps[i].uses[k]] = true;
    if (n) needed[n - 1] = true;
    Rows r = {proof, arena_alloc(&scratch, (size_t)(n + 1) * sizeof(int)), arena_alloc(&scratch, (size_t)n + 1)};
    for (int i = 0; i < n; i++) {
        const Step *s = &proof->steps[i];
        r.hidden[i] = (!needed[i] && (s->rule == RL_LINE || s->rule == RL_ONE)) || s->quiet;
    }
    int shown = 0;
    for (int i = 0; i < n; i++) {
        if (r.hidden[i]) continue;
        r.number[i] = ++shown;
        ProofRow row = {ds_text(a, proof->steps[i].fact, &named), NULL};
        const char *reason = why(&r, &proof->steps[i]);
        row.why = arena_strn(a, reason, strlen(reason));
        PUSH(a, *out, row);
    }
}
