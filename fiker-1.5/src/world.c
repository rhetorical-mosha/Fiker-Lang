/* دنیا: کون سی بات کہاں سچ ہے، اور چھوٹی مثال */
#include "kernel.h"

World *wd_new(Arena *a, Calc *calc, long long left) {
    World *w = arena_alloc(a, sizeof *w);
    tm_init(&w->names, a);
    tm_init(&w->facts, a);
    w->unsaid = TV_UNKNOWN;
    w->left = left;
    w->calc = calc;
    return w;
}

World *wd_copy(const World *w, Arena *a) {
    World *x = arena_alloc(a, sizeof *x);
    *x = *w;
    x->names = tm_copy(&w->names, a);
    x->facts = tm_copy(&w->facts, a);
    x->things = (TermVec){0};
    for (int i = 0; i < w->things.n; i++) PUSH(a, x->things, w->things.at[i]);
    return x;
}

typedef struct Held { Term *thing; const struct Held *outer; } Given_;

static Term *named_as(World *w, Term *t) {
    Term *found = tm_get(&w->names, t);
    return found ? found : t;
}

static Term *value(Term *term, World *w, const Given_ *given) {
    DEEP();
    if (!w->calc && tm_has(&w->names, term)) return tm_get(&w->names, term);
    switch (term->tag) {
    case X_BOUND:
        for (int i = term->num; i > 0 && given; i--) given = given->outer;
        return given ? given->thing : term;
    case X_ARITHMETIC: case X_NEGATIVE: case X_ROOT: case X_LISTED: {
        Term **kids = arena_alloc(&scratch, (size_t)term->n * sizeof *kids);
        bool changed = false;
        for (int i = 0; i < term->n; i++) {
            kids[i] = value(term->kids[i], w, given);
            changed |= kids[i] != term->kids[i];
        }
        if (changed) term = term_new(term->tag, term->s, term->name, term->flag, term->n, kids);
        break;
    }
    default: break;
    }
    if (is_counted(term)) {
        if (!w->calc) return term;
        Term *answer = ar_calc(w->calc, term);
        return answer ? answer : named_as(w, term);
    }
    return named_as(w, term);
}

Term *wd_value_of(Term *term, World *w) { return value(term, w, NULL); }

static Tri truth(Term *node, World *w, const Given_ *given) {
    DEEP();
    switch (node->tag) {
    case X_HOLDS: {
        if (node->name->builtin) return TV_TRUE;            /* شيء ہر چیز ہے */
        if (--w->left < 0) trap_raise(TRAP_TIRED, "حد پوری");
        Term **sides = arena_alloc(&scratch, (size_t)(node->n + 1) * sizeof *sides);
        for (int i = 0; i < node->n; i++) sides[i] = value(node->kids[i], w, given);
        Term *key = x_holds(node->name, node->n, sides, false);
        if (node->name == &LESS_NAME && w->calc) {
            Tri answer = ar_less(w->calc, sides[0], sides[1]);
            if (answer != TV_UNKNOWN) return answer;
        }
        void *found = tm_get(&w->facts, key);
        Tri answer = found ? (Tri)VAL_INT(found) : w->unsaid;
        if (answer == TV_UNKNOWN && !w->missing) w->missing = key;
        return answer;
    }
    case X_NAND: {
        Tri one = truth(node->kids[0], w, given);
        if (one == TV_FALSE) return TV_TRUE;
        Tri two = node->n == 1 ? one : truth(node->kids[1], w, given);
        if (two == TV_FALSE) return TV_TRUE;
        return one == TV_UNKNOWN || two == TV_UNKNOWN ? TV_UNKNOWN : TV_FALSE;
    }
    case X_FORALL: {
        Tri answer = TV_TRUE;
        for (int i = 0; i < w->things.n; i++) {
            Given_ inner = {w->things.at[i], given};
            Tri one = truth(node->kids[1], w, &inner);
            if (one == TV_FALSE) return TV_FALSE;
            if (one == TV_UNKNOWN) answer = TV_UNKNOWN;
        }
        return answer;
    }
    case X_SAME:
        return x_is(value(node->kids[0], w, given), value(node->kids[1], w, given)) ? TV_TRUE : TV_FALSE;
    default:
        return TV_UNKNOWN;
    }
}

Tri wd_truth(Term *node, World *w) { return truth(node, w, NULL); }

bool wd_fill(const TermVec *facts, World *w) {
    DEEP();
    Term *waiting = NULL;
    w->missing = NULL;
    for (int i = 0; i < facts->n; i++) {
        Tri answer = wd_truth(facts->at[i], w);
        if (answer == TV_FALSE) return false;
        if (answer == TV_UNKNOWN && !waiting) waiting = w->missing;
        w->missing = waiting;
    }
    if (!waiting) return true;
    for (int answer = TV_FALSE; answer <= TV_TRUE; answer++) {
        tm_put(&w->facts, waiting, INT_VAL(answer));
        if (wd_fill(facts, w)) return true;
    }
    tm_del(&w->facts, waiting);
    return false;
}

/* گنتی کی جگہ نام */
static World *named(const World *w) {
    TermVec keys = tm_keys(&w->names, &scratch);
    Spare spare;
    spare_init(&spare, &scratch, keys.at, keys.n);
    World *out = wd_new(&held, NULL, 0);
    TMap things;
    tm_init(&things, &scratch);
    for (int i = 0; i < w->things.n; i++) {
        Term *place = w->things.at[i], *owner = NULL;
        for (int k = 0; k < keys.n && !owner; k++)
            if (x_is(tm_get(&w->names, keys.at[k]), place)) owner = keys.at[k];
        if (!owner) owner = spare_next(&spare);
        tm_put(&things, place, owner);
        PUSH(&held, out->things, owner);
    }
    for (int k = 0; k < keys.n; k++)
        tm_put(&out->names, keys.at[k], tm_get(&things, tm_get(&w->names, keys.at[k])));
    TM_EACH(w->facts, i) {
        if (VAL_INT(w->facts.e[i].val) != TV_TRUE) continue;
        Term *key = w->facts.e[i].key;
        Term **sides = arena_alloc(&scratch, (size_t)(key->n + 1) * sizeof *sides);
        for (int k = 0; k < key->n; k++) {
            Term *thing = tm_get(&things, key->kids[k]);
            sides[k] = thing ? thing : key->kids[k];
        }
        tm_put(&out->facts, x_holds(key->name, key->n, sides, false), INT_VAL(TV_TRUE));
    }
    out->unsaid = TV_FALSE;
    return out;
}

typedef struct {
    const TermVec *facts, *names;
    const bool *mark;
    int size, *places, *marks, nmarks;
    World *world;
    Term **order_key;
    Tri *order_val;
    int norder, *seated;
    bool have_seated;
    World *found;
} Seats;

static bool try_world(Seats *s) {
    World *w = s->world;
    tm_init(&w->names, &scratch);
    for (int i = 0; i < s->names->n; i++) tm_put(&w->names, s->names->at[i], x_number(X_PLACE, s->places[i]));
    tm_init(&w->facts, &scratch);
    for (int i = 0; i < s->norder; i++) {
        Term *sides[] = {tm_get(&w->names, s->order_key[2 * i]), tm_get(&w->names, s->order_key[2 * i + 1])};
        tm_put(&w->facts, x_holds(&LESS_NAME, 2, sides, false), INT_VAL(s->order_val[i]));
    }
    if (!wd_fill(s->facts, w)) return false;
    s->found = named(w);
    return true;
}

/* ناموں کو چیزیں دینے کے سب طریقے، الگ الگ چیزوں والے پہلے۔ دو عدد کبھی ایک چیز نہیں */
static bool seats(Seats *s, int taken) {
    DEEP();
    if (taken == s->names->n) return try_world(s);
    int used = 0, numbers = 0, left = 0;
    for (int i = 0; i < taken; i++)
        if (s->places[i] + 1 > used) used = s->places[i] + 1;
    for (int i = 0; i < taken; i++) {
        if (!s->mark[i]) continue;
        bool before = false;
        for (int k = 0; k < i; k++) before |= s->mark[k] && s->places[k] == s->places[i];
        numbers += !before;
    }
    for (int i = taken; i < s->names->n; i++) left += s->mark[i];
    if (left > s->size - numbers) return false;
    for (int place = (used + 1 < s->size ? used + 1 : s->size) - 1; place >= 0; place--) {
        bool busy = false;
        if (s->mark[taken])
            for (int i = 0; i < taken; i++) busy |= s->mark[i] && s->places[i] == place;
        if (busy) continue;
        s->places[taken] = place;
        if (seats(s, taken + 1)) return true;
    }
    return false;
}

static int cmp_int(const void *a, const void *b, void *ctx) {
    (void)ctx;
    return *(const int *)a - *(const int *)b;
}

World *wd_small_world(const TermVec *facts, long long limit, Calc *calc, const int *more, int nmore) {
    TermVec all = {0}, names = {0};
    for (int i = 0; i < facts->n; i++) sh_things_in(&scratch, facts->at[i], &all);
    TMap seen;
    tm_init(&seen, &scratch);
    for (int i = 0; i < all.n; i++)
        if (!tm_has(&seen, all.at[i])) {
            tm_add(&seen, all.at[i]);
            PUSH(&scratch, names, all.at[i]);
        }
    bool *mark = arena_alloc(&scratch, (size_t)names.n + 1);
    int nmarks = 0;
    for (int i = 0; i < names.n; i++) {
        mark[i] = ck_is_number(names.at[i], calc);
        nmarks += mark[i];
        if (!mark[i] && is_counted(names.at[i])) return NULL;   /* جس عدد کی قیمت نہیں وہ کسی اور کے برابر ہو سکتا ہے */
    }
    Seats s = {.facts = facts, .names = &names, .mark = mark};
    if (calc) {
        s.order_key = arena_alloc(&scratch, (size_t)(nmarks * nmarks + 1) * 2 * sizeof *s.order_key);
        s.order_val = arena_alloc(&scratch, (size_t)(nmarks * nmarks + 1) * sizeof *s.order_val);
        for (int i = 0; i < names.n; i++)
            for (int k = 0; mark[i] && k < names.n; k++) {
                if (!mark[k]) continue;
                s.order_key[2 * s.norder] = names.at[i];
                s.order_key[2 * s.norder + 1] = names.at[k];
                s.order_val[s.norder++] = ar_less(calc, names.at[i], names.at[k]);
            }
    }
    s.world = wd_new(&scratch, NULL, limit);
    s.places = arena_alloc(&scratch, (size_t)(names.n + 1) * sizeof(int));
    IntVec sizes = {0};
    if (nmore)
        for (int i = 0; i < nmore; i++) PUSH(&scratch, sizes, more[i]);
    else {
        int usual[] = {1, 2, 3, 4, names.n ? names.n : 1, names.n + 1};
        for (int i = 0; i < 6; i++) PUSH(&scratch, sizes, usual[i]);
    }
    stable_sort(sizes.at, (size_t)sizes.n, sizeof(int), cmp_int, NULL);
    for (int i = 0; i < sizes.n; i++) {
        if (i && sizes.at[i] == sizes.at[i - 1]) continue;
        s.size = sizes.at[i];
        s.world->things = (TermVec){0};
        for (int k = 0; k < s.size; k++) PUSH(&scratch, s.world->things, x_number(X_PLACE, k));
        if (seats(&s, 0)) return s.found;
    }
    return NULL;
}
