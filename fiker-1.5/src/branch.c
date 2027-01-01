/* تلاش کی ایک شاخ: اب تک نکلی ہوئی سب باتیں */
#include "kernel.h"

#define LONG_NUMBER 8               /* اس سے لمبا عدد جو حساب سے بنا ہو */

static TMap empty_map(void) {
    TMap m;
    tm_init(&m, &scratch);
    return m;
}

Branch *br_new(Search *s) {
    Branch *b = arena_alloc(&scratch, sizeof *b);
    b->search = s;
    b->known = empty_map(); b->gates = empty_map(); b->used = empty_map(); b->wait = empty_map();
    b->short_ = empty_map(); b->equal = empty_map(); b->things = empty_map(); b->tried = empty_map();
    b->helped = empty_map();
    return b;
}

Branch *br_copy(const Branch *b) {
    Branch *x = arena_alloc(&scratch, sizeof *x);
    x->search = b->search;
    x->known = tm_copy(&b->known, &scratch); x->gates = tm_copy(&b->gates, &scratch);
    x->wait = tm_copy(&b->wait, &scratch); x->short_ = tm_copy(&b->short_, &scratch);
    x->used = tm_copy(&b->used, &scratch); x->equal = tm_copy(&b->equal, &scratch);
    x->things = tm_copy(&b->things, &scratch); x->tried = tm_copy(&b->tried, &scratch);
    x->helped = tm_copy(&b->helped, &scratch);
    for (int i = b->head; i < b->new_.n; i++) PUSH(&scratch, x->new_, b->new_.at[i]);
    x->laws = b->laws;
    return x;
}

bool br_literal(Term *fact, bool *positive, Name **name) {
    Term *core = x_negation(fact) ? fact->kids[0] : fact;
    if (core->tag != X_HOLDS) return false;
    if (positive) *positive = core == fact;
    if (name) *name = core->name;
    return true;
}

static Term *short_key(bool positive, Name *name) { return x_tag(positive ? "+" : "-", name); }

bool br_compares(Term *fact) {
    Term *core = x_negation(fact) ? fact->kids[0] : fact;
    if (core->tag == X_HOLDS) return core->name == &LESS_NAME;
    return core != fact && core->tag == X_SAME;
}

/* ---------------- ہلکی اور بھاری چیز */
typedef struct { int cls, size; const char *text; } HeavyRow;
typedef struct { int unknown, n; HeavyRow *row; } Heavy;

static const char *class_name(const Term *t) {
    switch (t->tag) {
    case X_PI: return "Pi";
    case X_LISTED: return "Listed";
    case X_NEGATIVE: return "Negative";
    case X_ROOT: return "Root";
    case X_ARITHMETIC: return arena_printf(&scratch, "Arithmetic%s", t->s);
    case X_QUANTITY: return "Quantity";
    case X_WITNESS: return "Witness";
    case X_BOUND: return "Bound";
    case X_NAME: return "Name";
    case X_HOLDS: return "Holds";
    case X_SAME: return "Same";
    case X_FORALL: return "ForAll";
    case X_NAND: return "Nand";
    default: return "";
    }
}

static Heavy heavier(Term *term, Calc *calc) {
    PartVec parts = {0};
    sh_inside(&scratch, term, &parts);
    Heavy h = {0, 0, arena_alloc(&scratch, (size_t)(parts.n + 1) * sizeof *h.row)};
    int skip = 0;
    for (int i = 0; i < parts.n; i++) {
        Term *part = parts.at[i].t, *amount, *dims;
        if (skip) { skip--; continue; }
        if (part->tag != X_LISTED && (ck_is_number(part, calc) || ck_measure(part, calc, &amount, &dims))) {
            PartVec own = {0};
            sh_inside(&scratch, part, &own);
            h.row[h.n++] = (HeavyRow){0, own.n, term_text(&scratch, part)};
            skip = own.n - 1;
        } else {
            bool leaf = part->tag == X_CONSTANT || part->tag == X_VARIABLE || part->tag == X_INDIVIDUAL
                || part->tag == X_NUMBER;
            h.row[h.n++] = (HeavyRow){1 + (part->tag == X_VARIABLE), 1,
                                      leaf ? term_text(&scratch, part) : class_name(part)};
        }
    }
    for (int i = 0; i < h.n; i++)
        h.unknown += h.row[i].cls && strcmp(h.row[i].text, "Listed");
    return h;
}

static int heavy_cmp(const Heavy *a, const Heavy *b) {
    if (a->unknown != b->unknown) return a->unknown - b->unknown;
    if (a->n != b->n) return a->n - b->n;
    for (int i = 0; i < a->n; i++) {
        if (a->row[i].cls != b->row[i].cls) return a->row[i].cls - b->row[i].cls;
        if (a->row[i].size != b->row[i].size) return a->row[i].size - b->row[i].size;
        int c = strcmp(a->row[i].text, b->row[i].text);
        if (c) return c;
    }
    return 0;
}

/* ---------------- نئی بات */
void br_learn(Branch *b, Term *fact, int at) {
    DEEP();
    se_spend(b->search);
    PathVec path = {0};
    br_lighter(b, fact, &path);
    for (int i = 0; i < path.n; i++) {
        fact = path.at[i].fact;
        at = se_step(b->search, RL_EQUAL, fact, 2, path.at[i].why, at, 0);
    }
    if (tm_has(&b->known, fact) || (fact->tag == X_SAME && x_is(fact->kids[0], fact->kids[1]))) return;
    tm_put(&b->known, fact, INT_VAL(at));
    int against = br_apart(b, x_opposite(fact));
    if (against >= 0 && b->search->strict) trap_clash(at, against);
    PUSH(&scratch, b->new_, fact);
}

void br_read(Branch *b, const LineFacts *lines) {
    for (int round = 0; round < 2; round++)
        for (int i = 0; i < lines->n; i++)
            for (int k = 0; k < lines->at[i].n; k++) {
                Term *fact = lines->at[i].facts[k];
                if ((fact->tag == X_SAME) != (round == 0)) continue;
                Step extra = {.line = lines->at[i].line};
                br_learn(b, fact, se_write(b->search, RL_LINE, fact, NULL, 0, &extra, -1));
                if (!round) br_study(b);
            }
}

int br_apart(Branch *b, Term *fact) {
    Calc *calc = b->search->calc;
    void *known = tm_get(&b->known, fact);
    if (!known && fact->tag == X_HOLDS && fact->name->builtin)
        return se_step(b->search, RL_THING, fact, 0, 0, 0, 0);
    if (!known && calc) {
        Term *x, *y;
        if ((br_compares(fact) || (fact->tag == X_SAME && ck_measures(fact->kids[0], fact->kids[1], calc, &x, &y)))
            && ck_by_sum(calc, fact))
            return se_step(b->search, RL_SUM, fact, 0, 0, 0, 0);
    }
    return known ? VAL_INT(known) : -1;
}

void br_lighter(Branch *b, Term *fact, PathVec *path) {
    bool again = b->equal.live || b->search->calc;
    if (b->equal.live)          /* برابریاں بڑھیں تو یہی کام سب سے لمبا ہوتا ہے، اس لیے یہ بھی حد میں */
        se_spend(b->search);
    while (again) {
        again = false;
        int last = 0;           /* برابریاں اسی ترتیب سے لگتی ہیں جس سے ملی تھیں */
        while (b->equal.live) {
            Mark walk = arena_mark(&scratch);       /* حصوں کی فہرست صرف اسی تلاش تک؛ بیچ میں کچھ اور نہیں بنتا */
            PartVec parts = {0};
            sh_inside(&scratch, fact, &parts);
            Equal *best = NULL;
            for (int i = 0; i < parts.n; i++) {
                Equal *e = tm_get(&b->equal, parts.at[i].t);
                if (e && e->turn > last && (!best || e->turn < best->turn)) best = e;
            }
            arena_release(&scratch, walk);
            if (!best) break;
            fact = sh_replace(fact, best->heavy, best->light);
            again = true;
            last = best->turn;
            PUSH(&scratch, *path, ((Move){fact, best->why}));
        }
        SummedVec sums = {0};
        se_sums(b->search, fact, &sums);
        for (int i = 0; i < sums.n; i++) {
            fact = sh_replace(fact, sums.at[i].part, sums.at[i].number);
            again = true;
            PUSH(&scratch, *path, ((Move){fact, sums.at[i].why}));
        }
    }
}

Term *br_lightest(Branch *b, Term *fact) {
    PathVec path = {0};
    br_lighter(b, fact, &path);
    return path.n ? path.at[path.n - 1].fact : fact;
}

int br_find(Branch *b, Term *goal) {
    void *known = tm_get(&b->known, goal);
    if (known) return VAL_INT(known);
    Search *s = b->search;
    PathVec path = {0};
    PUSH(&scratch, path, ((Move){goal, -1}));
    br_lighter(b, goal, &path);
    Term *fact = path.at[path.n - 1].fact;
    int at = br_apart(b, fact);
    if (at < 0 && fact->tag == X_SAME && x_is(fact->kids[0], fact->kids[1])) {
        at = se_step(s, RL_SELF, fact, 0, 0, 0, 0);
        if (path.n > 1) {           /* آخری برابری خود یہی بات ہو تو وہی کافی ہے */
            Term *before = path.at[path.n - 2].fact;
            int why = path.at[path.n - 1].why;
            const Step *step = &s->steps.at[why];
            if (!x_is(step->fact, before) && step->rule == RL_SUM && step->fact->tag == X_SAME
                && x_is(before, x_same(step->fact->kids[1], step->fact->kids[0])))
                why = se_step(s, RL_SUM, before, 0, 0, 0, 0);
            if (x_is(s->steps.at[why].fact, before)) {
                at = why;
                path.n--;
            }
        }
    }
    if (at >= 0)
        for (int i = path.n - 2; i >= 0; i--)
            at = se_step(s, RL_EQUAL, path.at[i].fact, 2, path.at[i + 1].why, at, 0);
    return at;
}

int br_ready(Branch *b, Term *node) {
    DEEP();
    int at = br_find(b, node);
    if (at >= 0) return at;
    Search *s = b->search;
    if (x_negation(node) && x_nand2(node->kids[0])) {
        int one = br_ready(b, node->kids[0]->kids[0]);
        int two = one < 0 ? -1 : br_ready(b, node->kids[0]->kids[1]);
        if (two >= 0) return se_step(s, RL_GATE, node, 2, one, two, 0);
    } else if (x_negation(node) && node->kids[0]->tag == X_FORALL) {
        Term *body = node->kids[0]->kids[1];
        TermVec things = tm_keys(&b->things, &scratch);     /* ہر معلوم چیز، مثالی چیز بھی */
        for (int i = 0; i < things.n; i++) {
            se_spend(s);
            at = br_ready(b, x_opposite(sh_put(body, things.at[i])));
            if (at >= 0) {
                Step extra = {.term = things.at[i]};
                return se_write(s, RL_SOME, node, &at, 1, &extra, -1);
            }
        }
    } else if (x_nand2(node)) {             /* «یا»: ایک حصہ سچ ہو تو پوری بات سچ */
        for (int i = 0; i < 2; i++) {
            at = br_ready(b, x_opposite(node->kids[i]));
            if (at >= 0) return se_step(s, RL_OR, node, 1, at, 0, 0);
        }
    }
    return -1;
}

/* side، اس کے «اور» والے حصے، اور «یا» کا ہر حصہ */
static void awaited(Term *side, TermVec *out, TMap *seen) {
    DEEP();
    if (!tm_has(seen, side)) { tm_add(seen, side); PUSH(&scratch, *out, side); }
    Vec parts = {.a = &scratch};
    x_together(side, &parts);
    for (int i = 0; i < parts.n; i++) {
        Term *one = parts.at[i];
        if (!tm_has(seen, one)) { tm_add(seen, one); PUSH(&scratch, *out, one); }
        if (x_nand2(one)) {
            awaited(x_opposite(one->kids[0]), out, seen);
            awaited(x_opposite(one->kids[1]), out, seen);
        }
    }
    vec_free(&parts);
}

/* «ہر … اگر ا تو ب» میں ب چھوٹی بات ہو تو وہ بات جس سے ا جھوٹا نکلتا ہے */
static Term *denial_side(Term *fact) {
    while (fact->tag == X_FORALL) fact = fact->kids[1];
    if (x_nand2(fact) && !fact->flag && !x_is(fact->kids[0], fact->kids[1])) {
        Name *name;
        Term *right = fact->kids[1];
        return br_literal(right, NULL, &name) && !name->builtin ? right : NULL;
    }
    return NULL;
}

/* مثالی چیز کے اندر پھر مثالی چیز */
static bool nested(Term *fact) {
    PartVec parts = {0};
    sh_inside(&scratch, fact, &parts);
    for (int i = 0; i < parts.n; i++) {
        if (parts.at[i].t->tag != X_WITNESS) continue;
        PartVec own = {0};
        sh_inside(&scratch, parts.at[i].t->kids[0], &own);
        for (int k = 0; k < own.n; k++)
            if (own.at[k].t->tag == X_WITNESS) return true;
    }
    return false;
}

static Law *law_of(Term *fact, int step) {
    Law *law = arena_alloc(&scratch, sizeof *law);
    law->fact = fact;
    law->step = step;
    Term *body = fact;
    for (; body->tag == X_FORALL; body = body->kids[1]) law->size++;
    if (x_nand2(body) && !body->flag) {
        Vec parts = {.a = &scratch};
        x_together(body->kids[0], &parts);
        law->nparts = parts.n;
        law->parts = arena_alloc(&scratch, (size_t)(parts.n + 1) * sizeof *law->parts);
        memcpy(law->parts, parts.at, (size_t)parts.n * sizeof *law->parts);
        vec_free(&parts);
    }
    return law;
}

static void use(Branch *b, Term *waiting);
static void join(Branch *b, Term *fact, int at);

void br_study(Branch *b) {
    DEEP();
    Search *s = b->search;
    while (b->head < b->new_.n) {
        Term *fact = b->new_.at[b->head++];
        int at = VAL_INT(tm_get(&b->known, fact));
        List *waiting = tm_get(&b->wait, fact);
        for (int i = 0; waiting && i < waiting->n; i++) use(b, waiting->at[i]);
        Name *name;
        bool positive;
        if (fact->tag == X_FORALL) {
            Law *law = law_of(fact, at);
            Term *side = denial_side(fact);
            b->laws = list_push(&scratch, b->laws, law);
            if (side) {
                Law *mirror = arena_alloc(&scratch, sizeof *mirror);
                *mirror = *law;
                mirror->nparts = 1;
                mirror->parts = arena_alloc(&scratch, sizeof *mirror->parts);
                mirror->parts[0] = side;
                mirror->mirrored = true;
                b->laws = list_push(&scratch, b->laws, mirror);
            }
        } else if (x_negation(fact) && x_nand2(fact->kids[0])) {
            Term *left = fact->kids[0]->kids[0], *right = fact->kids[0]->kids[1];
            br_learn(b, left, se_step(s, RL_GATE, left, 1, at, 0, 0));
            br_learn(b, right, se_step(s, RL_GATE, right, 1, at, 0, 0));
        } else if (x_negation(fact) && fact->kids[0]->tag == X_SAME && x_is(fact->kids[0]->kids[0], fact->kids[0]->kids[1])) {
            trap_clash(at, se_step(s, RL_SELF, fact->kids[0], 0, 0, 0, 0));
        } else if (x_negation(fact) && fact->kids[0]->tag == X_FORALL) {
            tm_put(&b->gates, fact, INT_VAL(at));
            if (!nested(fact)) {
                Term *example = x_opposite(sh_put(fact->kids[0]->kids[1], x_one(X_WITNESS, fact)));
                br_learn(b, example, se_step(s, RL_WITNESS, example, 1, at, 0, 0));
            }
        } else if (x_nand2(fact)) {
            tm_put(&b->gates, fact, INT_VAL(at));
            for (int i = 0; i < 2; i++) {
                TermVec parts = {0};
                TMap seen = empty_map();
                awaited(fact->kids[i], &parts, &seen);
                for (int k = 0; k < parts.n; k++)
                    tm_put(&b->wait, parts.at[k], list_push(&scratch, tm_get(&b->wait, parts.at[k]), fact));
            }
            use(b, fact);
        } else if (fact->tag == X_SAME) {
            join(b, fact, at);
            continue;
        } else if (br_literal(fact, &positive, &name)) {
            Term *key = short_key(positive, name);
            tm_put(&b->short_, key, list_push(&scratch, tm_get(&b->short_, key), fact));
        }
        br_meet(b, fact);
    }
}

/* قاعدہ 2، دونوں سمت */
static void use(Branch *b, Term *waiting) {
    for (int i = 0; i < 2; i++) {
        Term *side = waiting->kids[i], *result = x_opposite(waiting->kids[1 - i]);
        if (tm_has(&b->known, result)) continue;
        int at = br_ready(b, side);
        if (at >= 0)
            br_learn(b, result, se_step(b->search, RL_RESULT, result, 2, VAL_INT(tm_get(&b->known, waiting)), at, 0));
    }
}

static bool is_thing(const Branch *b, Term *part) {
    return is_term(part) && sh_whole(part)
        && (tm_has(&b->search->written, part)
            || !(is_counted(part) || (part->tag == X_NUMBER && strlen(part->s) > LONG_NUMBER)));
}

/* برابری ملی: سب باتیں ہلکی چیز کے ساتھ نئے سرے سے */
static void join(Branch *b, Term *fact, int at) {
    DEEP();
    Search *s = b->search;
    Term *left = fact->kids[0], *right = fact->kids[1];
    Heavy a = heavier(left, s->calc), c = heavier(right, s->calc);
    bool swapped = heavy_cmp(&c, &a) < 0;
    Term *light = swapped ? right : left, *heavy = swapped ? left : right;
    TMap known = b->known, equal = b->equal, things = b->things, used = b->used, helped = b->helped;
    Branch *fresh = br_new(s);
    *b = *fresh;
    b->helped = helped;
    b->used = used;
    TM_EACH(equal, i) {
        Term *old = equal.e[i].key;
        if (x_is(sh_replace(old, heavy, light), old)) tm_put(&b->equal, old, equal.e[i].val);
    }
    Equal *e = arena_alloc(&scratch, sizeof *e);
    *e = (Equal){heavy, light, at, ++s->turns};
    tm_put(&b->equal, heavy, e);
    if (tm_has(&things, heavy) || is_thing(b, light)) tm_add(&b->things, light);
    TermVec old_things = tm_keys(&things, &scratch), lightened = {0};
    for (int i = 0; i < old_things.n; i++) PUSH(&scratch, lightened, br_lightest(b, old_things.at[i]));
    for (int i = 0; i < lightened.n; i++) tm_add(&b->things, lightened.at[i]);
    TM_EACH(known, i) {
        Term *old = known.e[i].key;
        int step = VAL_INT(known.e[i].val);
        bool kept = false;
        TM_EACH(b->equal, k) kept |= ((Equal *)b->equal.e[k].val)->why == step;
        if (kept) tm_put(&b->known, old, INT_VAL(step));
        else br_learn(b, old, step);
    }
}

void br_meet(Branch *b, Term *node) {
    PartVec parts = {0};
    sh_inside(&scratch, node, &parts);
    for (int i = 0; i < parts.n; i++)
        if (is_thing(b, parts.at[i].t)) tm_add(&b->things, br_lightest(b, parts.at[i].t));
}

/* ---------------- «ہر» والی باتیں کس چیز پر لگائی جائیں */
static Term **fit(Term *shape, Term *fact, Term **found, int size) {
    DEEP();
    if (shape->tag == X_BOUND) {
        int index = shape->num;
        if (index >= size) return x_is(shape, fact) ? found : NULL;
        if (found[index]) return x_is(found[index], fact) ? found : NULL;
        Term **more = arena_alloc(&scratch, (size_t)(size + 1) * sizeof *more);
        memcpy(more, found, (size_t)size * sizeof *more);
        more[index] = fact;
        return more;
    }
    if (shape->tag != fact->tag) return x_is(shape, fact) ? found : NULL;
    switch (shape->tag) {
    case X_NAND:
        if (shape->n == 1 && fact->n == 1) return fit(shape->kids[0], fact->kids[0], found, size);
        return x_is(shape, fact) ? found : NULL;
    case X_HOLDS:
        if (shape->name != fact->name) return x_is(shape, fact) ? found : NULL;
        break;
    case X_LISTED:
        if (shape->n != fact->n) return x_is(shape, fact) ? found : NULL;
        break;
    case X_ARITHMETIC:
        if (strcmp(shape->s, fact->s)) return x_is(shape, fact) ? found : NULL;
        break;
    case X_NEGATIVE: case X_ROOT:
        break;
    default:
        return x_is(shape, fact) ? found : NULL;
    }
    int n = shape->n < fact->n ? shape->n : fact->n;
    for (int i = 0; i < n && found; i++) found = fit(shape->kids[i], fact->kids[i], found, size);
    return found;
}

typedef VEC(Term **) Bindings;

static void fits(Branch *b, Term **parts, int n, Term **things, int size, Bindings *out) {
    DEEP();
    se_spend(b->search);
    if (!n) {
        PUSH(&scratch, *out, things);
        return;
    }
    Term *first = parts[0];
    Name *name;
    bool positive;
    if (br_literal(first, &positive, &name) && !name->builtin) {
        List *facts = tm_get(&b->short_, short_key(positive, name));
        for (int i = 0; facts && i < facts->n; i++) {
            Term **more = fit(first, facts->at[i], things, size);
            if (more) fits(b, parts + 1, n - 1, more, size, out);
        }
        if (!(br_compares(first) || sh_has_counted(first))) return;
    }
    fits(b, parts + 1, n - 1, things, size, out);
}

typedef struct { Term **things; int size; } Placed;
static Term *placed_swap(void *ctx, Term *node, int depth) {
    const Placed *p = ctx;
    if (node->tag != X_BOUND) return NULL;
    int at = node->num - depth;
    return at >= 0 && at < p->size && p->things[at] ? p->things[at] : NULL;
}

/* قاعدہ 1، باہر والے «ہر» سے، پھر قاعدہ 2 اگر شرط ہو */
static void apply(Branch *b, const Law *law, Term **things) {
    Term *fact = law->fact;
    int at = law->step;
    for (int index = law->size - 1; index >= 0; index--) {
        fact = sh_put(fact->kids[1], things[index]);
        Step extra = {.term = things[index]};
        at = se_write(b->search, RL_ONE, fact, &at, 1, &extra, -1);
    }
    if (law->nparts && x_nand2(fact)) {
        Term *side = fact->kids[law->mirrored ? 1 : 0], *other = fact->kids[law->mirrored ? 0 : 1];
        int met = br_ready(b, side);
        if (met >= 0) {
            Term *result = x_opposite(other);
            br_learn(b, result, se_step(b->search, RL_RESULT, result, 2, at, met, 0));
            return;
        }
    }
    br_learn(b, fact, at);
}

typedef struct { const Law *law; Term **things; } Found;

void br_settle(Branch *b, Term *goal) {
    br_study(b);
    Search *s = b->search;
    while (!goal || !tm_has(&b->known, goal)) {
        VEC(Found) found = {0};
        List *laws = b->laws;
        for (int l = 0; laws && l < laws->n; l++) {
            const Law *law = laws->at[l];
            if (law->mirrored) {
                Name *name;
                bool positive;
                bool heard = br_literal(law->parts[0], &positive, &name) && tm_has(&b->short_, short_key(positive, name));
                if (!heard && !br_compares(law->parts[0])) continue;   /* محمول والی کوئی بات معلوم ہی نہیں */
            }
            Bindings bound = {0};
            Term **none = arena_alloc(&scratch, (size_t)(law->size + 1) * sizeof *none);
            fits(b, law->parts, law->nparts, none, law->size, &bound);
            for (int f = 0; f < bound.n; f++) {
                Term **got = bound.at[f];
                bool usable = true;
                IntVec open = {0};
                for (int i = 0; i < law->size; i++) {
                    if (!got[i]) PUSH(&scratch, open, i);
                    else usable &= is_thing(b, got[i]);
                }
                if (!usable) continue;          /* حساب سے بنی چیز پر قانون پھر نہیں لگتا */
                TermVec things = tm_keys(&b->things, &scratch);
                if (open.n && !things.n) continue;
                int *pick = arena_alloc(&scratch, (size_t)(open.n + 1) * sizeof *pick);
                for (;;) {
                    se_spend(s);
                    Term **all = arena_alloc(&scratch, (size_t)(law->size + 1) * sizeof *all);
                    memcpy(all, got, (size_t)law->size * sizeof *all);
                    for (int i = 0; i < open.n; i++) all[open.at[i]] = things.at[pick[i]];
                    Term **kids = arena_alloc(&scratch, (size_t)(law->size + 1) * sizeof *kids);
                    kids[0] = law->fact;
                    for (int i = 0; i < law->size; i++) kids[i + 1] = all[i];
                    Term *key = x_tuple(law->mirrored ? "m" : "l", law->size + 1, kids);
                    if (!tm_has(&b->tried, key)) {
                        Placed p = {all, law->size};
                        bool met = true;
                        for (int i = 0; met && i < law->nparts; i++)
                            met = br_ready(b, sh_change(law->parts[i], placed_swap, &p, 0)) >= 0;
                        if (met) {
                            tm_add(&b->tried, key);
                            PUSH(&scratch, found, ((Found){law, all}));
                        }
                    }
                    int i = open.n - 1;
                    while (i >= 0 && ++pick[i] == things.n) pick[i--] = 0;
                    if (i < 0) break;
                }
            }
        }
        if (!found.n) {
            TermVec gates = tm_keys(&b->gates, &scratch);
            TermVec waiting = {0};
            for (int i = 0; i < gates.n; i++) {
                if (!x_nand2(gates.at[i])) continue;        /* «اگر بعض …» والی شرط */
                PartVec parts = {0};
                sh_inside(&scratch, gates.at[i], &parts);
                for (int k = 0; k < parts.n; k++)
                    if (parts.at[k].t->tag == X_FORALL) { PUSH(&scratch, waiting, gates.at[i]); break; }
            }
            for (int i = 0; i < waiting.n; i++) use(b, waiting.at[i]);
            if (b->head >= b->new_.n) return;
        }
        for (int i = 0; i < found.n; i++) apply(b, found.at[i].law, found.at[i].things);
        br_study(b);
    }
}
