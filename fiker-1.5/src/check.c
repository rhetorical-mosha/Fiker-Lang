/* جانچنے والا حصہ۔ پورے Kernel میں فیصلہ صرف یہیں ہوتا ہے۔ */
#include "kernel.h"

const char *const RULE_TEXT[] = {
    "سطر", "مان لیا", "قاعدہ 1", "قاعدہ 2", "قاعدہ 3", "قاعدہ 4", "قاعدہ 5", "قاعدہ 6",
    "قاعدہ 6، ہر چیز اپنے برابر ہے", "گیٹ", "بعض کی مثال", "ایک چیز ملی، اس لیے بعض", "ہر چیز شيء ہے",
    "یا، ایک حصہ سچ ہے", "یا کی دونوں صورتیں", "حساب", "قانون"};

const LineRow *lf_get(const LineFacts *lines, int line) {
    for (int i = 0; i < lines->n; i++)
        if (lines->at[i].line == line) return &lines->at[i];
    return NULL;
}

void lf_set(Arena *a, LineFacts *lines, int line, Term *const *facts, int n) {
    LineRow row = {line, n, NULL};
    if (n) {
        row.facts = arena_alloc(a, (size_t)n * sizeof *facts);
        memcpy(row.facts, facts, (size_t)n * sizeof *facts);
    }
    for (int i = 0; i < lines->n; i++)
        if (lines->at[i].line == line) { lines->at[i] = row; return; }
    PUSH(a, *lines, row);
}

TermVec lf_all(Arena *a, const LineFacts *lines) {
    TermVec out = {0};
    for (int i = 0; i < lines->n; i++)
        for (int k = 0; k < lines->at[i].n; k++) PUSH(a, out, lines->at[i].facts[k]);
    return out;
}

bool ck_is_number(Term *t, Calc *calc) {
    if (t->tag == X_NUMBER) return true;
    if (!calc || !is_counted(t)) return false;
    Term *answer = ar_calc(calc, t);
    return answer && x_is(answer, t);
}

/* صفروں کی فہرست کی جگہ 0 */
Term *ck_bare(Term *t) {
    if (t->tag != X_LISTED) return t;
    DEEP();
    Term **parts = arena_alloc(&scratch, (size_t)t->n * sizeof *parts);
    bool zeros = true;
    for (int i = 0; i < t->n; i++) {
        parts[i] = ck_bare(t->kids[i]);
        zeros &= x_is(parts[i], zero_term());
    }
    return zeros ? zero_term() : term_new(X_LISTED, "", NULL, false, t->n, parts);
}

bool ck_measure(Term *t, Calc *calc, Term **amount, Term **dims) {
    return calc && ar_measure(calc, t, amount, dims);
}

bool ck_measures(Term *one, Term *two, Calc *calc, Term **x, Term **y) {
    Term *first_amount, *first_dims, *second_amount, *second_dims;
    bool first = ck_measure(one, calc, &first_amount, &first_dims);
    bool second = ck_measure(two, calc, &second_amount, &second_dims);
    if (!first || !second || !first_dims || !second_dims || !x_is(first_dims, second_dims)) return false;
    *x = first_amount;
    *y = second_amount;
    return true;
}

bool ck_by_sum(Calc *calc, Term *fact) {
    bool denied = x_negation(fact);
    Term *core = denied ? fact->kids[0] : fact;
    Term *x, *y;
    /* پہلے ناپ */
    if (core->tag == X_SAME && ck_measures(core->kids[0], core->kids[1], calc, &x, &y))
        return denied ? !x_is(ck_bare(x), ck_bare(y)) : !x_is(core->kids[0], core->kids[1]) && x_is(x, y);
    if (core->tag == X_HOLDS && core->name == &LESS_NAME && ck_measures(core->kids[0], core->kids[1], calc, &x, &y))
        return ar_less(calc, x, y) == (denied ? TV_FALSE : TV_TRUE);
    if (core->tag == X_SAME) {
        Term *one = core->kids[0], *two = core->kids[1];
        if (!denied) {
            if (x_is(one, two)) return false;
            for (int way = 0; way < 2; way++) {
                Term *asked = way ? two : one, *answer = way ? one : two;
                Term *got = ar_calc(calc, asked);
                if (!got || !x_is(got, answer)) continue;
                Term *again = ar_calc(calc, answer);
                if (again && x_is(again, answer)) return true;
            }
            return false;
        }
        if (!ck_is_number(one, calc) || !ck_is_number(two, calc)) return false;
        Term *a = ar_calc(calc, one), *b = ar_calc(calc, two);
        return a && b && !x_is(ck_bare(a), ck_bare(b));
    }
    if (core->tag == X_HOLDS && core->name == &LESS_NAME)
        return ck_is_number(core->kids[0], calc) && ck_is_number(core->kids[1], calc)
            && ar_less(calc, core->kids[0], core->kids[1]) == (denied ? TV_FALSE : TV_TRUE);
    return false;
}

bool ck_exchanged(Term *one, Term *two, Term *left, Term *right) {
    DEEP();
    if (x_is(one, two) || (x_is(one, left) && x_is(two, right)) || (x_is(one, right) && x_is(two, left))) return true;
    if (one->tag != two->tag) return false;
    switch (one->tag) {
    case X_FORALL: return ck_exchanged(one->kids[1], two->kids[1], left, right);
    case X_NAND: case X_SAME: case X_LISTED: case X_WITNESS: case X_NEGATIVE: case X_ROOT:
        if (one->n != two->n) return false;
        break;
    case X_HOLDS:
        if (one->name != two->name || one->n != two->n) return false;
        break;
    case X_ARITHMETIC:
        if (strcmp(one->s, two->s)) return false;
        break;
    default:
        return false;
    }
    for (int i = 0; i < one->n; i++)
        if (!ck_exchanged(one->kids[i], two->kids[i], left, right)) return false;
    return true;
}

typedef struct {
    const LineFacts *lines;
    Calc *calc;
    Library *const *libs;
    int nlibs;
    const StepVec *steps;
    Ints **rests;               /* ہر قدم کن قدموں پر کھڑا ہے */
} Checker;

static bool opens(const Checker *c, int at) {
    return c->steps->at[at].rule == RL_LINE || c->steps->at[at].rule == RL_SUPPOSE;
}

static bool is_law(const Checker *c, const Given *given) {
    for (int i = 0; i < c->nlibs; i++)
        for (int k = 0; k < c->libs[i]->laws.n; k++)
            if (c->libs[i]->laws.entries[k].value == given) return true;
    return false;
}

static bool judge(Checker *c, const Step *s, int here, Ints **rest) {
    Term *fact = s->fact;
    int n = s->nuses;
    Term *facts[3] = {0};
    if (n > 3) return false;
    Ints *all = ints_new(&scratch, 0);
    for (int i = 0; i < n; i++) {
        facts[i] = c->steps->at[s->uses[i]].fact;
        all = ints_union(&scratch, all, c->rests[s->uses[i]]);
    }
    *rest = all;
    Term *f = facts[0];
    switch (s->rule) {
    case RL_LINE: {
        if (n) return false;
        *rest = ints_one(&scratch, here);
        const LineRow *row = lf_get(c->lines, s->line);
        for (int i = 0; row && i < row->n; i++)
            if (x_is(row->facts[i], fact)) return true;
        return false;
    }
    case RL_SUPPOSE:
        if (n) return false;
        *rest = ints_one(&scratch, here);
        return true;
    case RL_ONE:
        return n == 1 && f->tag == X_FORALL && s->term && is_term(s->term) && sh_whole(s->term)
            && x_is(fact, sh_put(f->kids[1], s->term));
    case RL_RESULT: {
        if (n != 2 || f->tag != X_NAND) return false;
        Term *left = f->kids[0], *right = f->n == 2 ? f->kids[1] : left, *known = facts[1];
        return (x_is(known, left) && x_is(fact, x_opposite(right)))
            || (x_is(known, right) && x_is(fact, x_opposite(left)));
    }
    case RL_ABSURD: {
        if (n != 3) return false;
        Ints *both = ints_union(&scratch, c->rests[s->uses[1]], c->rests[s->uses[2]]);
        *rest = ints_without(&scratch, both, s->uses[0]);
        return opens(c, s->uses[0]) && ints_has(both, s->uses[0]) && x_is(facts[1], x_opposite(facts[2]))
            && x_is(fact, x_opposite(f));
    }
    case RL_IF:
        if (n != 2) return false;
        *rest = ints_without(&scratch, c->rests[s->uses[1]], s->uses[0]);
        return opens(c, s->uses[0]) && x_is(fact, sh_gate(f, x_opposite(facts[1]), false));
    case RL_EVERY: {
        if (n != 1 || fact->tag != X_FORALL || !s->term || s->term->tag != X_VARIABLE) return false;
        if (!x_is(sh_put(fact->kids[1], s->term), f)) return false;
        for (int i = -1; i < all->n; i++) {
            TermVec open = {0};
            sh_variables(&scratch, i < 0 ? fact : c->steps->at[all->at[i]].fact, &open);
            if (tv_index(&open, s->term) >= 0) return false;
        }
        return true;
    }
    case RL_EQUAL: {
        if (n != 2 || f->tag != X_SAME) return false;
        Term *left = f->kids[0], *right = f->kids[1], *before = facts[1];
        return ck_exchanged(before, fact, left, right)
            || x_is(sh_replace(fact, left, right), sh_replace(before, left, right));
    }
    case RL_SELF:
        return n == 0 && fact->tag == X_SAME && x_is(fact->kids[0], fact->kids[1]);
    case RL_GATE:
        if (n == 1) {
            if (!x_negation(f) || f->kids[0]->tag != X_NAND) return false;
            Term *inner = f->kids[0];
            return x_is(fact, inner->kids[0]) || (inner->n == 2 && x_is(fact, inner->kids[1]));
        }
        return n == 2 && x_is(fact, x_opposite(sh_gate(f, facts[1], false)));
    case RL_WITNESS:
        return n == 1 && x_negation(f) && f->kids[0]->tag == X_FORALL
            && x_is(fact, x_opposite(sh_put(f->kids[0]->kids[1], x_one(X_WITNESS, f))));
    case RL_SOME:
        return n == 1 && x_negation(fact) && fact->kids[0]->tag == X_FORALL && s->term && is_term(s->term)
            && sh_whole(s->term) && x_is(f, x_opposite(sh_put(fact->kids[0]->kids[1], s->term)));
    case RL_THING:
        return n == 0 && fact->tag == X_HOLDS && fact->name->builtin;
    case RL_OR:
        return n == 1 && x_nand2(fact) && (x_is(f, x_opposite(fact->kids[0])) || x_is(f, x_opposite(fact->kids[1])));
    case RL_CASES: {
        if (n != 3 || !x_nand2(f)) return false;
        Term *denied = x_opposite(fact);
        return x_is(facts[1], sh_gate(x_opposite(f->kids[0]), denied, false))
            && x_is(facts[2], sh_gate(x_opposite(f->kids[1]), denied, false));
    }
    case RL_SUM:
        return n == 0 && c->calc && ck_by_sum(c->calc, fact);
    case RL_LAW:
        return n == 0 && s->given && is_law(c, s->given) && x_is(fact, s->given->fact);
    }
    return false;
}

static int cmp_int(const void *a, const void *b, void *ctx) {
    (void)ctx;
    return *(const int *)a - *(const int *)b;
}

Proof *ck_check(const LineFacts *lines, Term *goal, const StepVec *steps, Calc *calc, Library *const *libs, int nlibs) {
    Checker c = {lines, calc, libs, nlibs, steps, arena_alloc(&scratch, (size_t)(steps->n + 1) * sizeof(Ints *))};
    for (int here = 0; here < steps->n; here++) {
        const Step *s = &steps->at[here];
        bool good = is_fact(s->fact) && sh_whole(s->fact);
        for (int i = 0; good && i < s->nuses; i++) good = s->uses[i] >= 0 && s->uses[i] < here;
        Ints *rest = NULL;
        if (!good || !judge(&c, s, here, &rest)) trap_raise(TRAP_REFUSED, "قدم رد ہوا");
        c.rests[here] = rest;
    }
    int last = steps->n - 1;
    if (last < 0 || !x_is(steps->at[last].fact, goal)) trap_raise(TRAP_REFUSED, "آخر میں بات نہیں");
    const Ints *rest = c.rests[last];
    IntVec used = {0};
    for (int i = 0; i < rest->n; i++) {
        const Step *s = &steps->at[rest->at[i]];
        if (s->rule == RL_SUPPOSE) trap_raise(TRAP_REFUSED, "مانی ہوئی بات کھلی رہ گئی");
        PUSH(&scratch, used, s->line);
    }
    stable_sort(used.at, (size_t)used.n, sizeof(int), cmp_int, NULL);
    Proof *proof = arena_alloc(&held, sizeof *proof);
    proof->steps = arena_alloc(&held, (size_t)steps->n * sizeof *proof->steps);
    proof->nsteps = steps->n;
    for (int i = 0; i < steps->n; i++) {
        Step s = steps->at[i];
        if (s.nuses) {
            int *uses = arena_alloc(&held, (size_t)s.nuses * sizeof *uses);
            memcpy(uses, s.uses, (size_t)s.nuses * sizeof *uses);
            s.uses = uses;
        }
        s.note = s.note && *s.note ? intern(s.note) : "";
        proof->steps[i] = s;
    }
    proof->lines = arena_alloc(&held, (size_t)(used.n + 1) * sizeof(int));
    for (int i = 0; i < used.n; i++)
        if (!i || used.at[i] != used.at[i - 1]) proof->lines[proof->nlines++] = used.at[i];
    return proof;
}
