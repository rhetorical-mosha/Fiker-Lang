#include "poly.h"

Arena poly_arena;                  /* حرف اور رکن: ایک جیسے کا ایک ہی پتا */
static Map letters, monos;
static int nletters;

void pl_reset(void) {
    arena_reset(&poly_arena);
    map_free(&letters);
    map_free(&monos);
    nletters = 0;
}

static Letter *letter_get(char kind, const char *name, long num) {
    char key[64];
    Str long_key = {.a = &scratch};
    const char *probe = key;
    if (name && strlen(name) > 40) {
        str_printf(&long_key, "%c%s", kind, name);
        probe = long_key.s;
    } else if (name) snprintf(key, sizeof key, "%c%s", kind, name);
    else snprintf(key, sizeof key, "%c#%ld", kind, num);
    Letter *found = map_get(&letters, probe);
    if (!found) {
        found = arena_alloc(&poly_arena, sizeof *found);
        *found = (Letter){kind, name ? arena_strn(&poly_arena, name, strlen(name)) : NULL, num, nletters++};
        map_put(&letters, arena_strn(&poly_arena, probe, strlen(probe)), found);
    }
    str_free(&long_key);
    return found;
}

Letter *letter_named(char kind, const char *name) { return letter_get(kind, name, 0); }
Letter *letter_numbered(char kind, long num) { return letter_get(kind, NULL, num); }

int letter_cmp(const Letter *a, const Letter *b) {
    if (a == b) return 0;
    if (a->kind != b->kind) return a->kind - b->kind;
    if (a->name && b->name) return strcmp(a->name, b->name);
    return (a->num > b->num) - (a->num < b->num);
}

Mono *mono_make(const Factor *f, int n) {
    Str key = {.a = &scratch};
    str_add(&key, "m");
    int degree = 0;
    for (int i = 0; i < n; i++) {
        str_printf(&key, " %d^%d", f[i].letter->id, f[i].power);
        degree += f[i].power;
    }
    Mono *found = map_get(&monos, key.s);
    if (!found) {
        found = arena_alloc(&poly_arena, sizeof *found + (size_t)n * sizeof *f);
        found->n = n;
        found->degree = degree;
        if (n) memcpy(found->f, f, (size_t)n * sizeof *f);
        map_put(&monos, arena_strn(&poly_arena, key.s, key.len), found);
    }
    str_free(&key);
    return found;
}

int mono_cmp(const Mono *a, const Mono *b) {
    for (int i = 0; i < a->n && i < b->n; i++) {
        int c = letter_cmp(a->f[i].letter, b->f[i].letter);
        if (c) return c;
        if (a->f[i].power != b->f[i].power) return a->f[i].power - b->f[i].power;
    }
    return a->n - b->n;
}

Poly pl_zero(void) { return (Poly){0}; }

static void grow(Poly *p) {
    if (p->n < p->cap) return;
    int cap = p->cap ? p->cap * 2 : 4;
    Mono **mono = arena_alloc(&scratch, (size_t)cap * sizeof *mono);
    Rat *coef = arena_alloc(&scratch, (size_t)cap * sizeof *coef);
    if (p->n) {
        memcpy(mono, p->mono, (size_t)p->n * sizeof *mono);
        memcpy(coef, p->coef, (size_t)p->n * sizeof *coef);
    }
    p->mono = mono;
    p->coef = coef;
    p->cap = cap;
}

int pl_find(const Poly *p, const Mono *mono) {
    for (int i = 0; i < p->n; i++)
        if (p->mono[i] == mono) return i;
    return -1;
}

Rat pl_get(const Poly *p, const Mono *mono) {
    int i = pl_find(p, mono);
    return i < 0 ? q_of(0) : p->coef[i];
}

void pl_add_term(Poly *p, Mono *mono, Rat coef) {
    int i = pl_find(p, mono);
    if (i >= 0) { p->coef[i] = q_add(p->coef[i], coef); return; }
    grow(p);
    p->mono[p->n] = mono;
    p->coef[p->n++] = coef;
}

static void drop_zeros(Poly *p) {
    int n = 0;
    for (int i = 0; i < p->n; i++)
        if (!q_zero(p->coef[i])) { p->mono[n] = p->mono[i]; p->coef[n++] = p->coef[i]; }
    p->n = n;
}

Poly pl_term(Mono *mono, Rat coef) {
    Poly p = {0};
    if (!q_zero(coef)) pl_add_term(&p, mono, coef);
    return p;
}
Poly pl_const(Rat value) { return pl_term(mono_make(NULL, 0), value); }
Poly pl_letter(Letter *letter, int power) {
    Factor f = {letter, power};
    return pl_term(mono_make(&f, 1), q_of(1));
}

Poly pl_combined(Poly one, Poly two, int sign) {
    Poly out = {0};
    for (int i = 0; i < one.n; i++) pl_add_term(&out, one.mono[i], one.coef[i]);
    Rat by = q_of(sign);
    for (int i = 0; i < two.n; i++) pl_add_term(&out, two.mono[i], q_mul(by, two.coef[i]));
    drop_zeros(&out);
    return out;
}

Poly pl_scaled(Poly one, Rat by) {
    Poly out = {0};
    if (q_zero(by)) return out;
    for (int i = 0; i < one.n; i++) pl_add_term(&out, one.mono[i], q_mul(one.coef[i], by));
    return out;
}

static Mono *mono_times(const Mono *a, const Mono *b) {
    Factor *f = arena_alloc(&scratch, (size_t)(a->n + b->n + 1) * sizeof *f);
    int i = 0, j = 0, n = 0;
    while (i < a->n || j < b->n) {
        int c = i >= a->n ? 1 : j >= b->n ? -1 : letter_cmp(a->f[i].letter, b->f[j].letter);
        if (c < 0) f[n++] = a->f[i++];
        else if (c > 0) f[n++] = b->f[j++];
        else { f[n] = a->f[i++]; f[n++].power += b->f[j++].power; }
    }
    return mono_make(f, n);
}

Poly pl_multiplied(Poly one, Poly two) {
    DEEP();
    Poly out = {0};
    if (g_limits.poly_terms && (long long)one.n * two.n > g_limits.poly_terms * 100) {
        lim_hit(LIM_POLY_TERMS);
        trap_raise(TRAP_NOANSWER, "ارکان کی حد");
    }
    for (int i = 0; i < one.n; i++)
        for (int k = 0; k < two.n; k++)
            pl_add_term(&out, mono_times(one.mono[i], two.mono[k]), q_mul(one.coef[i], two.coef[k]));
    if (g_limits.poly_terms && out.n > g_limits.poly_terms) {
        lim_hit(LIM_POLY_TERMS);
        trap_raise(TRAP_NOANSWER, "ارکان کی حد");
    }
    if (g_limits.poly_degree)
        for (int i = 0; i < out.n; i++)
            if (out.mono[i]->degree > g_limits.poly_degree) {
                lim_hit(LIM_POLY_DEGREE);
                trap_raise(TRAP_NOANSWER, "درجے کی حد");
            }
    drop_zeros(&out);
    return out;
}

bool pl_eq(Poly one, Poly two) {
    if (one.n != two.n) return false;
    for (int i = 0; i < one.n; i++) {
        int k = pl_find(&two, one.mono[i]);
        if (k < 0 || !q_eq(one.coef[i], two.coef[k])) return false;
    }
    return true;
}

typedef struct { Mono *mono; Rat coef; } Item;
static int item_cmp(const void *a, const void *b, void *ctx) {
    (void)ctx;
    return mono_cmp(((const Item *)a)->mono, ((const Item *)b)->mono);
}

Poly pl_sorted(Poly p) {
    Item *items = arena_alloc(&scratch, (size_t)(p.n + 1) * sizeof *items);
    for (int i = 0; i < p.n; i++) items[i] = (Item){p.mono[i], p.coef[i]};
    stable_sort(items, (size_t)p.n, sizeof *items, item_cmp, NULL);
    Poly out = {0};
    for (int i = 0; i < p.n; i++) {
        grow(&out);
        out.mono[out.n] = items[i].mono;
        out.coef[out.n++] = items[i].coef;
    }
    return out;
}

void pl_key(Str *out, Poly p) {
    Poly s = pl_sorted(p);
    str_add(out, "{");
    for (int i = 0; i < s.n; i++) str_printf(out, "%p:%s,", (void *)s.mono[i], q_text(&scratch, s.coef[i]));
    str_add(out, "}");
}

bool pl_fixed(Poly p, Rat *value) {
    if (!p.n) { *value = q_of(0); return true; }
    if (p.n == 1 && !p.mono[0]->n) { *value = p.coef[0]; return true; }
    return false;
}

int mono_power(const Mono *m, const Letter *letter) {
    for (int i = 0; i < m->n; i++)
        if (m->f[i].letter == letter) return m->f[i].power;
    return 0;
}

bool pl_has_letter(const Poly *p, const Letter *letter) {
    for (int i = 0; i < p->n; i++)
        if (mono_power(p->mono[i], letter)) return true;
    return false;
}

bool lv_has(const LetterVec *v, const Letter *l) {
    for (int i = 0; i < v->n; i++)
        if (v->at[i] == l) return true;
    return false;
}

void pl_letters(const Poly *p, LetterVec *out) {
    for (int i = 0; i < p->n; i++)
        for (int k = 0; k < p->mono[i]->n; k++)
            if (!lv_has(out, p->mono[i]->f[k].letter)) PUSH(&scratch, *out, p->mono[i]->f[k].letter);
}

static bool all_digits(const char *s, long *value) {
    size_t n = strlen(s);
    if (!n || n > 9 || strspn(s, "0123456789") != n) return false;
    *value = atol(s);
    return true;
}

Poly pl_polynomial(Term *term) {
    DEEP();
    long times;
    switch (term->tag) {
    case X_NUMBER: {
        Rat v;
        if (!q_parse(term->s, &v)) break;
        return pl_const(v);
    }
    case X_CONSTANT: return pl_letter(letter_named('c', term->s), 1);
    case X_BOUND: return pl_letter(letter_numbered('v', term->num), 1);
    case X_NEGATIVE: return pl_combined(pl_zero(), pl_polynomial(term->kids[0]), -1);
    case X_ARITHMETIC:
        if (!strcmp(term->s, "^") && term->kids[1]->tag == X_NUMBER && all_digits(term->kids[1]->s, &times)
            && (!g_limits.poly_degree || times <= g_limits.poly_degree) && times <= 4096) {
            Poly found = pl_const(q_of(1)), one = pl_polynomial(term->kids[0]);
            for (long i = 0; i < times; i++) found = pl_multiplied(found, one);
            return found;
        }
        if (!strcmp(term->s, "+") || !strcmp(term->s, "−"))
            return pl_combined(pl_polynomial(term->kids[0]), pl_polynomial(term->kids[1]), *term->s == '+' ? 1 : -1);
        if (!strcmp(term->s, "×"))
            return pl_multiplied(pl_polynomial(term->kids[0]), pl_polynomial(term->kids[1]));
        if (!strcmp(term->s, "÷")) {
            Rat under;
            if (pl_fixed(pl_polynomial(term->kids[1]), &under) && !q_zero(under))
                return pl_multiplied(pl_polynomial(term->kids[0]), pl_const(q_div(q_of(1), under)));
        }
        break;
    default: break;
    }
    trap_raise(TRAP_NOANSWER, "کثیر رقمی نہیں");
}

Poly pl_put_value(Poly p, Letter *letter, Poly value) {
    Poly found = {0};
    for (int i = 0; i < p.n; i++) {
        Mono *m = p.mono[i];
        Factor *f = arena_alloc(&scratch, (size_t)(m->n + 1) * sizeof *f);
        int n = 0;
        for (int k = 0; k < m->n; k++)
            if (m->f[k].letter != letter) f[n++] = m->f[k];
        Poly part = pl_term(mono_make(f, n), p.coef[i]);
        for (int k = mono_power(m, letter); k > 0; k--) part = pl_multiplied(part, value);
        found = pl_combined(found, part, 1);
    }
    return found;
}

/* ---------------- موازنے ایک ساتھ سچ ہو سکتے ہیں یا نہیں */
static int sign_of(Rat v) { return q_sign(v); }

/* whole + many × √gap کا نشان، بغیر جذر نکالے */
int pl_side_of(Rat whole, Rat many, Rat gap) {
    int one = sign_of(whole), two = sign_of(many) * sign_of(gap);
    if (one * two >= 0) return one ? one : two;
    Rat left = q_sub(q_mul(whole, whole), q_mul(q_mul(many, many), gap));
    return one * sign_of(left);
}

static bool right_sign(Sign sign, int v) {
    switch (sign) {
    case S_LT: return v == -1;
    case S_LE: return v <= 0;
    case S_EQ: return v == 0;
    case S_NE: return v != 0;
    case S_GE: return v >= 0;
    case S_GT: return v == 1;
    }
    return false;
}

typedef struct { Sign sign; Rat a, b, c; } Quad;
typedef struct { Rat whole, many, gap; } Zero;

bool pl_one_letter_holds(const Sum *sums, int n, Letter *letter) {
    Factor two = {letter, 2}, one = {letter, 1};
    Mono *square = mono_make(&two, 1), *single = mono_make(&one, 1), *none = mono_make(NULL, 0);
    Quad *q = arena_alloc(&scratch, (size_t)(n + 1) * sizeof *q);
    bool all = true;
    for (int i = 0; i < n; i++) {
        q[i] = (Quad){sums[i].sign, pl_get(&sums[i].poly, square), pl_get(&sums[i].poly, single),
                      pl_get(&sums[i].poly, none)};
        int far = sign_of(q[i].a) ? sign_of(q[i].a) : sign_of(q[i].b) ? -sign_of(q[i].b) : sign_of(q[i].c);
        all &= right_sign(q[i].sign, far);
    }
    if (all) return true;
    VEC(Zero) zeros = {0};
    for (int i = 0; i < n; i++) {
        Rat a = q[i].a, b = q[i].b, c = q[i].c;
        Rat gap = q_sub(q_mul(b, b), q_mul(q_of(4), q_mul(a, c)));
        if (q_sign(a) && q_sign(gap) >= 0) {
            Rat under = q_mul(q_of(2), a);
            for (int many = 1; many >= -1; many -= 2)
                PUSH(&scratch, zeros, ((Zero){q_div(q_neg(b), under), q_div(q_of(many), under), gap}));
        } else if (q_sign(b) && !q_sign(a)) {
            PUSH(&scratch, zeros, ((Zero){q_div(q_neg(c), b), q_of(0), q_of(0)}));
        }
    }
    for (int z = 0; z < zeros.n; z++) {
        Rat whole = zeros.at[z].whole, many = zeros.at[z].many, gap = zeros.at[z].gap;
        bool here = true, after = true;
        for (int i = 0; i < n && (here || after); i++) {
            Rat a = q[i].a, b = q[i].b, c = q[i].c;
            Rat first = q_add(q_add(q_mul(a, q_add(q_mul(whole, whole), q_mul(q_mul(many, many), gap))),
                                    q_mul(b, whole)), c);
            Rat second = q_mul(q_add(q_mul(q_mul(q_of(2), a), whole), b), many);
            int value = pl_side_of(first, second, gap);
            here = here && right_sign(q[i].sign, value);
            int next = value;
            if (!next) next = pl_side_of(q_add(q_mul(q_mul(q_of(2), a), whole), b), q_mul(q_mul(q_of(2), a), many), gap);
            if (!next) next = sign_of(a);
            after = after && right_sign(q[i].sign, next);
        }
        if (here || after) return true;
    }
    return false;
}

typedef struct { Poly poly; bool strict; } Row;
typedef VEC(Row) Rows;
typedef VEC(Poly) Polys;

static _Noreturn void too_many(void) {
    lim_hit(LIM_ROWS);
    trap_raise(TRAP_TOOMANY, "موازنوں کی حد");
}

static Poly without(Poly poly, Mono *term, Poly worth) {
    int at = pl_find(&poly, term);
    if (at < 0) return poly;
    Poly rest = {0};
    for (int i = 0; i < poly.n; i++)
        if (poly.mono[i] != term) pl_add_term(&rest, poly.mono[i], poly.coef[i]);
    return pl_combined(rest, pl_scaled(worth, poly.coef[at]), 1);
}

typedef VEC(Mono *) Monos;
typedef struct { Monos monos; IntVec count; } Counter;
static void count_one(Counter *c, Mono *m) {
    for (int i = 0; i < c->monos.n; i++)
        if (c->monos.at[i] == m) { c->count.at[i]++; return; }
    PUSH(&scratch, c->monos, m);
    PUSH(&scratch, c->count, 1);
}
static int counted(const Counter *c, const Mono *m) {
    for (int i = 0; i < c->monos.n; i++)
        if (c->monos.at[i] == m) return c->count.at[i];
    return 0;
}

/* can_hold کا کام: ایک ایک رکن نکالا جاتا ہے۔ letter ہو تو وہ اور اس کا مربع آخر تک */
static bool left_with(const Sum *sums, int n, Letter *letter) {
    DEEP();
    Mono *kept1 = NULL, *kept2 = NULL;
    if (letter) {
        Factor one = {letter, 1}, two = {letter, 2};
        kept1 = mono_make(&one, 1);
        kept2 = mono_make(&two, 1);
    }
#define KEPT(m) (letter && ((m) == kept1 || (m) == kept2))
    Polys equal = {0}, apart = {0};
    Rows rows = {0};
    VEC(Sum) last = {0};
    Monos all = {0};
    for (int i = 0; i < n; i++) {
        if (sums[i].sign == S_EQ) PUSH(&scratch, equal, sums[i].poly);
        else if (sums[i].sign == S_NE) PUSH(&scratch, apart, sums[i].poly);
        else if (sums[i].sign == S_LT || sums[i].sign == S_LE)
            PUSH(&scratch, rows, ((Row){sums[i].poly, sums[i].sign == S_LT}));
        for (int k = 0; k < sums[i].poly.n; k++) {
            Mono *m = sums[i].poly.mono[k];
            if (!m->n) continue;
            bool seen = false;
            for (int j = 0; j < all.n && !seen; j++) seen = all.at[j] == m;
            if (!seen) PUSH(&scratch, all, m);
        }
    }
    for (int i = 0; i < all.n; i++) {
        bool even = true;
        for (int k = 0; k < all.at[i]->n; k++) even &= all.at[i]->f[k].power % 2 == 0;
        if (even) PUSH(&scratch, rows, ((Row){pl_term(all.at[i], q_of(-1)), false}));
    }
    Rat number;
    while (equal.n) {
        Poly poly = equal.at[--equal.n];
        Mono *term = NULL;
        for (int i = 0; i < poly.n && !term; i++)
            if (poly.mono[i]->n && !KEPT(poly.mono[i])) term = poly.mono[i];
        if (!term) {
            if (pl_fixed(poly, &number) && !q_zero(number)) return false;
            PUSH(&scratch, last, ((Sum){S_EQ, poly}));
            continue;
        }
        Rat by = pl_get(&poly, term);
        Poly worth = {0};
        for (int i = 0; i < poly.n; i++)
            if (poly.mono[i] != term) pl_add_term(&worth, poly.mono[i], q_div(q_neg(poly.coef[i]), by));
        Polys e = {0}, a = {0};
        for (int i = 0; i < equal.n; i++) PUSH(&scratch, e, without(equal.at[i], term, worth));
        for (int i = 0; i < apart.n; i++) PUSH(&scratch, a, without(apart.at[i], term, worth));
        equal = e;
        apart = a;
        for (int i = 0; i < rows.n; i++) rows.at[i].poly = without(rows.at[i].poly, term, worth);
    }
    for (int i = 0; i < apart.n; i++)
        if (!apart.at[i].n) return false;
    for (;;) {
        for (int i = 0; i < rows.n; i++)
            if (pl_fixed(rows.at[i].poly, &number) && (q_sign(number) > 0 || (rows.at[i].strict && !q_sign(number))))
                return false;
        int m = 0;
        for (int i = 0; i < rows.n; i++)
            if (!pl_fixed(rows.at[i].poly, &number)) rows.at[m++] = rows.at[i];
        rows.n = m;
        Counter above = {0}, below = {0};
        for (int i = 0; i < rows.n; i++) {
            Poly p = rows.at[i].poly;
            for (int k = 0; k < p.n; k++)
                if (p.mono[k]->n && !KEPT(p.mono[k])) count_one(q_sign(p.coef[k]) > 0 ? &above : &below, p.mono[k]);
        }
        if (!above.monos.n && !below.monos.n) break;
        Mono *term = NULL;
        long best = 0;
        for (int i = 0; i < above.monos.n; i++) {
            long cost = (long)counted(&above, above.monos.at[i]) * counted(&below, above.monos.at[i]);
            if (!term || cost < best) { term = above.monos.at[i]; best = cost; }
        }
        for (int i = 0; i < below.monos.n; i++) {
            if (counted(&above, below.monos.at[i])) continue;
            if (!term || 0 < best) { term = below.monos.at[i]; best = 0; }
        }
        Rows rest = {0};
        for (int i = 0; i < rows.n; i++)
            if (pl_find(&rows.at[i].poly, term) < 0) PUSH(&scratch, rest, rows.at[i]);
        for (int i = 0; i < rows.n; i++) {
            Rat one = pl_get(&rows.at[i].poly, term);
            if (q_sign(one) <= 0) continue;
            for (int k = 0; k < rows.n; k++) {
                Rat two = pl_get(&rows.at[k].poly, term);
                if (q_sign(two) >= 0) continue;
                Poly both = pl_combined(pl_scaled(rows.at[i].poly, q_div(q_of(1), one)),
                                        pl_scaled(rows.at[k].poly, q_div(q_of(1), two)), -1);
                PUSH(&scratch, rest, ((Row){both, rows.at[i].strict || rows.at[k].strict}));
                if (g_limits.rows && rest.n > g_limits.rows) too_many();
            }
        }
        if (g_limits.rows && rest.n > g_limits.rows) too_many();
        rows = rest;
    }
    if (!letter) return true;
    for (int i = 0; i < apart.n; i++) {
        bool only = true;
        for (int k = 0; k < apart.at[i].n; k++) only &= !apart.at[i].mono[k]->n || KEPT(apart.at[i].mono[k]);
        if (only) PUSH(&scratch, last, ((Sum){S_NE, apart.at[i]}));
    }
    for (int i = 0; i < rows.n; i++) PUSH(&scratch, last, ((Sum){rows.at[i].strict ? S_LT : S_LE, rows.at[i].poly}));
    if (g_limits.rows && last.n > g_limits.rows / 10) too_many();
    return pl_one_letter_holds(last.at, last.n, letter);
#undef KEPT
}

static int letter_order(const void *a, const void *b, void *ctx) {
    (void)ctx;
    return letter_cmp(*(Letter *const *)a, *(Letter *const *)b);
}

bool pl_can_hold(const Sum *sums, int n) {
    if (!left_with(sums, n, NULL)) return false;
    LetterVec squared = {0};
    for (int i = 0; i < n; i++)
        for (int k = 0; k < sums[i].poly.n; k++) {
            Mono *m = sums[i].poly.mono[k];
            if (m->n == 1 && m->f[0].power == 2 && !lv_has(&squared, m->f[0].letter))
                PUSH(&scratch, squared, m->f[0].letter);
        }
    stable_sort(squared.at, (size_t)squared.n, sizeof *squared.at, letter_order, NULL);
    for (int i = 0; i < squared.n; i++) {
        Factor one = {squared.at[i], 1};
        Mono *single = mono_make(&one, 1);
        bool there = false;
        for (int k = 0; k < n && !there; k++) there = pl_find(&sums[k].poly, single) >= 0;
        if (!there) continue;
        Trap t;
        if (TRY(t, TRAP_TOOMANY)) {
            bool holds = left_with(sums, n, squared.at[i]);
            trap_pop(&t);
            if (!holds) return false;
        }
    }
    return true;
}

static bool curved(Poly p) {
    for (int i = 0; i < p.n; i++)
        if (p.mono[i]->degree > 1) return true;
    return false;
}

bool pl_can_hold_multiplied(const Sum *given, int n) {
    bool any = false;
    for (int i = 0; i < n; i++) any |= curved(given[i].poly);
    if (!any) return true;
    SumVec sums = {0};
    for (int i = 0; i < n; i++) PUSH(&scratch, sums, given[i]);
    for (long long round = 0; round < (g_limits.multiply_rounds ? g_limits.multiply_rounds : 1000); round++) {
        Letter *letter = NULL;
        int chosen = -1;
        for (int i = 0; i < sums.n && !letter; i++) {
            if (sums.at[i].sign != S_EQ) continue;
            Poly p = sums.at[i].poly;
            for (int t = 0; t < p.n && !letter; t++) {
                Mono *m = p.mono[t];
                if (m->n != 1 || m->f[0].power != 1) continue;
                bool alone = true;
                for (int o = 0; o < p.n; o++)
                    if (o != t && mono_power(p.mono[o], m->f[0].letter)) alone = false;
                if (alone) { letter = m->f[0].letter; chosen = i; }
            }
        }
        if (!letter) break;
        Poly p = sums.at[chosen].poly;
        Factor one = {letter, 1};
        Mono *single = mono_make(&one, 1);
        Rat many = pl_get(&p, single);
        Poly worth = {0};
        for (int i = 0; i < p.n; i++)
            if (p.mono[i] != single) pl_add_term(&worth, p.mono[i], q_div(q_neg(p.coef[i]), many));
        SumVec next = {0};
        for (int i = 0; i < sums.n; i++)
            if (i != chosen) PUSH(&scratch, next, ((Sum){sums.at[i].sign, pl_put_value(sums.at[i].poly, letter, worth)}));
        sums = next;
    }
    SumVec plain = {0};
    for (int i = 0; i < sums.n; i++)
        if ((sums.at[i].sign == S_LT || sums.at[i].sign == S_LE) && sums.at[i].poly.n && !curved(sums.at[i].poly))
            PUSH(&scratch, plain, sums.at[i]);
    Monos known = {0};
    for (int i = 0; i < sums.n; i++)
        for (int k = 0; k < sums.at[i].poly.n; k++)
            if (sums.at[i].poly.mono[k]->degree > 1) PUSH(&scratch, known, sums.at[i].poly.mono[k]);
    SumVec all = {0};
    for (int i = 0; i < sums.n; i++) PUSH(&scratch, all, sums.at[i]);
    int most = g_limits.multiply_pairs && g_limits.multiply_pairs < plain.n ? (int)g_limits.multiply_pairs : plain.n;
    for (int place = 0; place < most; place++)
        for (int k = 0; k <= place; k++) {
            Sum first = plain.at[place], second = plain.at[k];
            Sum more = {first.sign == S_LT && second.sign == S_LT ? S_LT : S_LE,
                        pl_combined(pl_zero(), pl_multiplied(first.poly, second.poly), -1)};
            bool fine = true;
            for (int m = 0; m < more.poly.n && fine; m++) {
                if (more.poly.mono[m]->degree <= 1) continue;
                fine = false;
                for (int j = 0; j < known.n && !fine; j++) fine = known.at[j] == more.poly.mono[m];
            }
            if (fine) PUSH(&scratch, all, more);
        }
    if (!pl_can_hold(all.at, all.n)) return false;
    if (g_limits.multiply_pairs && plain.n > g_limits.multiply_pairs) too_many();
    return true;
}
