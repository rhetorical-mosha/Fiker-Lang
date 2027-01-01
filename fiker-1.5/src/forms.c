/* محصورات کی پہچان، شکل اور ضرب کا نام، اور یہ کہ کتنی چیزوں کی دنیا کافی ہے */
#include "kernel.h"


/* «ہر one two ہے» اور باقی تین */
Term *fm_plain(Form form, Name *one, Name *two) {
    int n = one->sides ? 2 : 1;
    Term *sides[2] = {x_bound(n - 1), x_bound(0)};
    if (n == 1) sides[0] = x_bound(0);
    Term *second = x_holds(two, n, sides, false);
    Term *fact = x_nand(x_holds(one, n, sides, false),
                        form == FORM_ALL || form == FORM_NOT_ALL ? x_opposite(second) : second, false);
    for (int i = 0; i < n; i++) fact = x_every(fact);
    return form == FORM_ALL || form == FORM_NONE ? fact : x_opposite(fact);
}

/* سادہ حکم ہو تو قسم، موضوع، محمول۔ نام بھی Term (X_NAME) کی شکل میں */

Simple fm_simple(Term *fact) {
    if (fact->tag == X_HOLDS && fact->n == 1) return (Simple){true, FORM_ALL, fact->kids[0], fact->name};
    if (x_negation(fact) && fact->kids[0]->tag == X_HOLDS && fact->kids[0]->n == 1)
        return (Simple){true, FORM_NONE, fact->kids[0]->kids[0], fact->kids[0]->name};
    PartVec parts = {0};
    sh_inside(&scratch, fact, &parts);
    Name *names[3];
    int n = 0;
    for (int i = 0; i < parts.n; i++) {
        if (parts.at[i].t->tag != X_HOLDS) continue;
        Name *name = parts.at[i].t->name;
        bool seen = false;
        for (int k = 0; k < n; k++) seen |= names[k] == name;
        if (seen) continue;
        if (n == 2) return (Simple){0};
        names[n++] = name;
    }
    if (n != 2 || names[0]->sides || names[1]->sides) return (Simple){0};
    for (Form form = FORM_ALL; form <= FORM_NOT_ALL; form++)
        if (x_is(fact, fm_plain(form, names[0], names[1])))
            return (Simple){true, form, x_name(names[0]), names[1]};
    return (Simple){0};
}

typedef struct { Term *fact; int line; } Premise;
typedef VEC(Premise) Premises;

static void used(const Proof *proof, int at, int line, Premises *out) {
    DEEP();
    bool any = false, gates = true;
    for (int user = 0; user < proof->nsteps; user++) {
        const Step *s = &proof->steps[user];
        for (int i = 0; i < s->nuses; i++)
            if (s->uses[i] == at) { any = true; gates &= s->rule == RL_GATE; break; }
    }
    if (any && gates) {
        for (int user = 0; user < proof->nsteps; user++) {
            const Step *s = &proof->steps[user];
            for (int i = 0; i < s->nuses; i++)
                if (s->uses[i] == at) { used(proof, user, line, out); break; }
        }
        return;
    }
    Term *fact = proof->steps[at].fact;
    for (int i = 0; i < out->n; i++)
        if (x_is(out->at[i].fact, fact) && out->at[i].line == line) return;
    PUSH(&scratch, *out, ((Premise){fact, line}));
}

Term *fm_exists(Name *kind) {
    Term *bound = x_bound(0);
    return x_opposite(x_every(x_opposite(x_holds(kind, 1, &bound, false))));
}

static bool among(Term *const *list, int n, const Term *t) {
    for (int i = 0; i < n; i++)
        if (x_is(list[i], t)) return true;
    return false;
}

/* بات صرف یہ بتاتی ہے کہ ان نوعوں میں سے کوئی موجود ہے */
static bool witness(Term *fact, Term *const *kinds, int nkinds, Term *const *things, int nthings) {
    if (fact->tag == X_HOLDS && fact->n == 1)
        return among(kinds, nkinds, x_name(fact->name)) && !among(things, nthings, fact->kids[0]);
    Simple s = fm_simple(fact);
    if (s.ok && s.form == FORM_SOME && s.predicate->builtin) return among(kinds, nkinds, s.subject);
    for (int i = 0; i < nkinds; i++)
        if (x_is(fact, fm_exists(kinds[i]->name))) return true;
    return false;
}

static const char *const ORDER[] = {"پہلی", "دوسری", "تیسری", "چوتھی", "پانچویں", "چھٹی"};
static const struct { int n; Form mood[6][2]; } MOODS[4] = {
    {4, {{FORM_ALL, FORM_ALL}, {FORM_ALL, FORM_NONE}, {FORM_SOME, FORM_ALL}, {FORM_SOME, FORM_NONE}}},
    {4, {{FORM_ALL, FORM_NONE}, {FORM_NONE, FORM_ALL}, {FORM_SOME, FORM_NONE}, {FORM_NOT_ALL, FORM_ALL}}},
    {6, {{FORM_ALL, FORM_ALL}, {FORM_ALL, FORM_NONE}, {FORM_SOME, FORM_ALL}, {FORM_SOME, FORM_NONE},
         {FORM_ALL, FORM_SOME}, {FORM_ALL, FORM_NOT_ALL}}},
    {5, {{FORM_ALL, FORM_ALL}, {FORM_ALL, FORM_SOME}, {FORM_NONE, FORM_ALL}, {FORM_ALL, FORM_NONE},
         {FORM_SOME, FORM_NONE}}},
};

/* set(one[1:]) == {side, middle} */
static bool joins(const Simple *s, const Term *side, const Term *middle) {
    Term *predicate = x_name(s->predicate);
    bool both_in = (x_is(s->subject, side) || x_is(s->subject, middle))
        && (x_is(predicate, side) || x_is(predicate, middle));
    bool covers = (x_is(s->subject, side) || x_is(predicate, side))
        && (x_is(s->subject, middle) || x_is(predicate, middle));
    return both_in && covers;
}

bool fm_figure_of(const Proof *proof, Figure *out) {
    Simple goal = fm_simple(proof->steps[proof->nsteps - 1].fact);
    Premises given = {0};
    for (int at = 0; at < proof->nsteps; at++)
        if (proof->steps[at].rule == RL_LINE) used(proof, at, proof->steps[at].line, &given);
    if (!goal.ok) return false;
    Term *small = goal.subject, *large = x_name(goal.predicate);
    Simple *said = arena_alloc(&scratch, (size_t)(given.n + 1) * sizeof *said);
    TermVec middles = {0};
    for (int i = 0; i < given.n; i++) {
        said[i] = fm_simple(given.at[i].fact);
        if (!said[i].ok) continue;
        Term *terms[2] = {said[i].subject, x_name(said[i].predicate)};
        for (int k = 0; k < 2; k++)
            if (!x_is(terms[k], small) && !x_is(terms[k], large) && tv_index(&middles, terms[k]) < 0)
                PUSH(&scratch, middles, terms[k]);
    }
    for (int m = 0; m < middles.n; m++) {
        Term *middle = middles.at[m];
        int first = -1, second = -1, nfirst = 0, nsecond = 0;
        for (int i = 0; i < given.n; i++) {
            if (!said[i].ok) continue;
            if (joins(&said[i], small, middle)) { first = i; nfirst++; }
            if (joins(&said[i], large, middle)) { second = i; nsecond++; }
        }
        Term *terms[3] = {small, middle, large}, *kinds[3], *things[3];
        int nkinds = 0, nthings = 0;
        for (int k = 0; k < 3; k++)
            if (terms[k]->tag == X_NAME) kinds[nkinds++] = terms[k];
            else things[nthings++] = terms[k];
        bool rest = true;
        for (int i = 0; rest && i < given.n; i++)
            if (!said[i].ok || (!joins(&said[i], small, middle) && !joins(&said[i], large, middle)))
                rest = witness(given.at[i].fact, kinds, nkinds, things, nthings);
        if (nfirst != 1 || nsecond != 1 || !rest) continue;
        bool begins = x_is(said[first].subject, middle), other = x_is(said[second].subject, middle);
        int figure = !begins && other ? 0 : !begins && !other ? 1 : begins && other ? 2 : 3;
        for (int i = 0; i < MOODS[figure].n; i++)
            if (MOODS[figure].mood[i][0] == said[first].form && MOODS[figure].mood[i][1] == said[second].form) {
                *out = (Figure){ORDER[figure], ORDER[i], given.at[first].line, given.at[second].line};
                return true;
            }
    }
    return false;
}

const char *numbers_text(Arena *a, const int *lines, int n) {
    Str s = {.a = &scratch};
    for (int i = 0; i < n; i++) str_printf(&s, "%s%d", !i ? "" : i == n - 1 ? " اور " : "، ", lines[i]);
    return str_done(&s, a);
}

/* ---------------- کتنی بڑی دنیا کافی ہے */
typedef struct { Term *node; bool straight, under; } Waiting;

static int somes_in(Term *const *facts, int n) {          /* -1: «ہر کے لیے کوئی» */
    VEC(Waiting) waiting = {0};
    for (int i = 0; i < n; i++) PUSH(&scratch, waiting, ((Waiting){facts[i], true, false}));
    int somes = 0;
    while (waiting.n) {
        Waiting w = waiting.at[--waiting.n];
        if (w.node->tag == X_FORALL) {
            if (w.straight) PUSH(&scratch, waiting, ((Waiting){w.node->kids[1], true, true}));
            else {
                if (w.under) return -1;
                somes++;
                PUSH(&scratch, waiting, ((Waiting){w.node->kids[1], false, false}));
            }
        } else if (w.node->tag == X_NAND) {
            for (int i = 0; i < w.node->n; i++)
                PUSH(&scratch, waiting, ((Waiting){w.node->kids[i], !w.straight, w.under}));
        }
    }
    return somes;
}

static int things_needed(Term *const *facts, int n) {
    int somes = somes_in(facts, n);
    if (somes < 0) return -1;
    TermVec things = {0};
    for (int i = 0; i < n; i++) sh_things_in(&scratch, facts[i], &things);
    TMap seen;
    tm_init(&seen, &scratch);
    for (int i = 0; i < things.n; i++) tm_add(&seen, things.at[i]);
    int need = somes + seen.live;
    return need > 1 ? need : 1;
}

static bool small(const TermVec *facts, int size, World **world) {       /* تلاش پوری ہوئی؟ */
    Trap t;
    if (TRY(t, TRAP_TIRED | TRAP_DEPTH)) {
        *world = wd_small_world(facts, g_limits.search_last ? g_limits.search_last : LLONG_MAX, NULL, &size, 1);
        trap_pop(&t);
        return true;
    }
    return false;
}

/* true: پوری تلاش کے بعد بھی کوئی دنیا نہیں */
bool fm_never_true(const TermVec *facts, World **out) {
    *out = NULL;
    int need = things_needed(facts->at, facts->n);
    if (need < 0) return true;              /* کوئی حد نہیں، چھوٹی دنیاؤں پر ہی بات ہوتی ہے */
    if (need <= 4) return true;
    TermVec base = {0}, some = {0};
    for (int i = 0; i < facts->n; i++) {
        if (!somes_in(&facts->at[i], 1)) PUSH(&scratch, base, facts->at[i]);
        else PUSH(&scratch, some, facts->at[i]);
    }
    int most = (int)g_limits.things;
    for (int i = -1; i < some.n; i++) {
        TermVec part = {0};
        for (int k = 0; k < base.n; k++) PUSH(&scratch, part, base.at[k]);
        if (i >= 0) PUSH(&scratch, part, some.at[i]);
        int size = things_needed(part.at, part.n);
        World *found;
        if ((!most || size <= most) && small(&part, size, &found) && !found) return true;
    }
    if (!most || need <= most) {
        World *found;
        if (small(facts, need, &found)) {
            *out = found;
            return !found;
        }
    }
    return false;
}

Term *fm_said_of_measure(Term *const *facts, int n) {
    for (int f = 0; f < n; f++) {
        PartVec parts = {0};
        sh_inside(&scratch, facts[f], &parts);
        for (int i = 0; i < parts.n; i++) {
            Term *part = parts.at[i].t;
            if (part->tag != X_HOLDS || part->name == &LESS_NAME) continue;
            for (int s = 0; s < part->n; s++) {
                PartVec pieces = {0};
                sh_inside(&scratch, part->kids[s], &pieces);
                for (int k = 0; k < pieces.n; k++)
                    if (pieces.at[k].t->tag == X_QUANTITY) return pieces.at[k].t;
            }
        }
    }
    return NULL;
}

bool fm_logic_only(Term *fact) {
    PartVec parts = {0};
    sh_inside(&scratch, fact, &parts);
    for (int i = 0; i < parts.n; i++) {
        Term *part = parts.at[i].t;
        if (fd_counts(part) || part->tag == X_SAME || part->tag == X_NUMBER || part->tag == X_QUANTITY) return false;
    }
    return true;
}
