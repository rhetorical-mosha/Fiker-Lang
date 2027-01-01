#include "zeroone.h"

Arena seen_arena;

typedef struct { bool is_root; Poly poly; Rat whole, many, gap; bool odd; } Side;
typedef struct Piece Piece;
struct Piece {
    enum { P_TRUE, P_FALSE, P_AND, P_OR, P_KIND, P_SUM } tag;
    int n;
    Piece **kid;                /* and/or */
    const char *kind;           /* P_KIND */
    int nsides;
    Side *side;
    bool truth;
    Sign sign;                  /* P_SUM */
    Poly poly;
};

typedef struct { Letter *letter; bool number; Rat value; } Thing;
typedef struct { bool is_root; Poly poly; Side root; } Where;
typedef VEC(Piece *) Pieces;
typedef struct { Ints *lines; Piece *part; LetterVec every, counted; } Said;
typedef VEC(Said) SaidVec;
typedef struct { Ints *lines; Piece *part; } Ground;
typedef VEC(Ground) GroundVec;

typedef struct {
    ZeroOne *z;
    LetterVec lengths;
    struct { Letter *root; Rat gap; } *roots;
    int nroots, croots;
    VEC(Thing) named;
} Run;

static Piece yes_piece = {.tag = P_TRUE}, no_piece = {.tag = P_FALSE};
#define YES (&yes_piece)
#define NO (&no_piece)

static _Noreturn void tired(void) {
    lim_hit(LIM_ZO);
    trap_raise(TRAP_TIRED, "1/0 حساب کی حد");
}

static Piece *piece(int tag) {
    Piece *p = arena_alloc(&scratch, sizeof *p);
    p->tag = tag;
    return p;
}

static Piece *group(int tag, Piece *const *kid, int n) {
    Piece *p = piece(tag);
    p->n = n;
    p->kid = arena_alloc(&scratch, (size_t)(n + 1) * sizeof *kid);
    if (n) memcpy(p->kid, kid, (size_t)n * sizeof *kid);
    return p;
}

static Piece *kind_piece(const char *kind, const Side *side, int n, bool truth) {
    Piece *p = piece(P_KIND);
    p->kind = kind;
    p->nsides = n;
    p->side = arena_alloc(&scratch, (size_t)(n + 1) * sizeof *side);
    memcpy(p->side, side, (size_t)n * sizeof *side);
    p->truth = truth;
    return p;
}

static Piece *sum_piece(Sign sign, Poly poly) {
    Piece *p = piece(P_SUM);
    p->sign = sign;
    p->poly = poly;
    return p;
}

static Side side_of_poly(Poly p) { return (Side){.poly = pl_sorted(p)}; }

static Piece *is_number_piece(Letter *letter, bool truth) {
    Side s = side_of_poly(pl_letter(letter, 1));
    return kind_piece("#عدد", &s, 1, truth);
}

static Piece *outside(Run *r) {
    r->z->sure = false;
    return YES;
}

/* ---------------- سطر سے ٹکڑے */
typedef struct { Letter **at; int n; } Stack;

static Poly term_poly(Run *r, Term *term, Stack letters) {
    DEEP();
    switch (term->tag) {
    case X_INDIVIDUAL: return pl_letter(letter_named('i', term->s), 1);
    case X_BOUND:
        if (term->num >= letters.n) trap_raise(TRAP_OUTSIDE, "حرف نہیں");
        return pl_letter(letters.at[letters.n - 1 - term->num], 1);
    case X_NEGATIVE: return pl_combined(pl_zero(), term_poly(r, term->kids[0], letters), -1);
    case X_ARITHMETIC: {
        const char *s = term->s;
        if (!strcmp(s, "+") || !strcmp(s, "−"))
            return pl_combined(term_poly(r, term->kids[0], letters), term_poly(r, term->kids[1], letters),
                               *s == '+' ? 1 : -1);
        if (!strcmp(s, "×"))
            return pl_multiplied(term_poly(r, term->kids[0], letters), term_poly(r, term->kids[1], letters));
        if (!strcmp(s, "÷")) {
            Rat under;
            if (pl_fixed(term_poly(r, term->kids[1], letters), &under) && !q_zero(under))
                return pl_multiplied(term_poly(r, term->kids[0], letters), pl_const(q_div(q_of(1), under)));
        }
        if (!strcmp(s, "^") && term->kids[1]->tag == X_NUMBER) {
            const char *d = term->kids[1]->s;
            size_t n = strlen(d);
            if (n && n <= 4 && strspn(d, "0123456789") == n && (!g_limits.poly_degree || atol(d) <= g_limits.poly_degree)) {
                Poly found = pl_const(q_of(1)), base = term_poly(r, term->kids[0], letters);
                for (long i = atol(d); i > 0; i--) found = pl_multiplied(found, base);
                return found;
            }
        }
        trap_raise(TRAP_NOANSWER, "کثیر رقمی نہیں");
    }
    case X_QUANTITY: {                  /* 5 سنم = 5 × (ایک مثبت نامعلوم) */
        Rat many;
        bool exact = ar_exact(term->kids[0], &many);
        Name *unit = term->kids[1]->name;
        const Unit *found = r->z->units ? map_get(r->z->units, unit->text) : NULL;
        Surd factor = found ? found->factor : sd_rat(q_of(1));
        const char *base = found ? found->base->text : unit->text;
        if (!exact || factor.n != 1 || !sd_plain(factor)) trap_raise(TRAP_NOANSWER, "اکائی");
        Letter *length = letter_named('c', arena_printf(&scratch, "@%s", base));
        if (!lv_has(&r->lengths, length)) PUSH(&scratch, r->lengths, length);
        return pl_term(mono_make(&(Factor){length, 1}, 1), q_mul(many, sd_value(factor)));
    }
    default: break;
    }
    return pl_polynomial(term);
}

static bool side_poly(Run *r, Term *term, Stack letters, Poly *out) {
    Trap t;
    if (TRY(t, TRAP_NOANSWER | TRAP_OUTSIDE)) {
        *out = pl_sorted(term_poly(r, term, letters));
        trap_pop(&t);
        return true;
    }
    return false;
}

static void add_letter(LetterVec *v, Letter *l) {
    if (!lv_has(v, l)) PUSH(&scratch, *v, l);
}

static Piece *compare(Run *r, Term *fact, bool truth, Stack letters, LetterVec *counted) {
    bool same = fact->tag == X_SAME;
    Poly one, two;
    if (!side_poly(r, fact->kids[0], letters, &one) || !side_poly(r, fact->kids[1], letters, &two)) return outside(r);
    Poly both[2] = {one, two};
    bool bare[2];
    for (int i = 0; i < 2; i++) {
        Poly p = both[i];
        bare[i] = p.n == 1 && q_eq(p.coef[0], q_of(1)) && p.mono[0]->degree == 1;
        if (!bare[i]) {
            LetterVec found = {0};
            pl_letters(&p, &found);
            for (int k = 0; k < found.n; k++)
                if (found.at[k]->kind == 'v' || found.at[k]->kind == 'w') add_letter(counted, found.at[k]);
        }
    }
    Poly gap = pl_combined(one, two, -1);
    Piece *body = same ? sum_piece(truth ? S_EQ : S_NE, gap)
        : truth ? sum_piece(S_LT, gap) : sum_piece(S_LE, pl_combined(pl_zero(), gap, -1));
    if (same && bare[0] && bare[1]) return body;
    LetterVec all = {0};
    pl_letters(&one, &all);
    pl_letters(&two, &all);
    Pieces marks = {0};
    for (int i = 0; i < all.n; i++)
        if (all.at[i]->kind == 'i' || all.at[i]->kind == 'v' || all.at[i]->kind == 'w')
            PUSH(&scratch, marks, is_number_piece(all.at[i], truth));
    if (!marks.n) return body;
    PUSH(&scratch, marks, body);
    return group(truth ? P_AND : P_OR, marks.at, marks.n);
}

static Piece *mark_of(Letter *letter, Piece *body, const LetterVec *counted) {
    if (!lv_has(counted, letter)) return body;
    Piece *both[] = {is_number_piece(letter, true), body};
    return group(P_AND, both, 2);
}

/* سطر کا ٹکڑوں والا روپ */
static Piece *product_form(Run *r, Term *fact, bool truth, Stack letters, LetterVec *every, LetterVec *counted) {
    DEEP();
    if (fact->tag == X_NAND) {
        Piece *parts[2];
        for (int i = 0; i < fact->n; i++)
            parts[i] = product_form(r, fact->kids[i], !truth, letters, every, counted);
        return group(truth ? P_OR : P_AND, parts, fact->n);
    }
    if (fact->tag == X_FORALL) {
        Stack inner = {arena_alloc(&scratch, (size_t)(letters.n + 1) * sizeof(Letter *)), letters.n + 1};
        if (letters.n) memcpy(inner.at, letters.at, (size_t)letters.n * sizeof(Letter *));
        if (truth) {
            Letter *letter = letter_numbered('v', every->n);
            PUSH(&scratch, *every, letter);
            inner.at[letters.n] = letter;
            return product_form(r, fact->kids[1], true, inner, every, counted);
        }
        for (int i = 0; i < letters.n; i++)
            if (letters.at[i]->kind == 'v') return outside(r);       /* «ہر» کے اندر «بعض» */
        Letter *letter = letter_numbered('w', r->z->spare++);
        inner.at[letters.n] = letter;
        LetterVec mine = {0};
        Piece *body = product_form(r, fact->kids[1], truth, inner, every, &mine);
        for (int i = 0; i < mine.n; i++) add_letter(counted, mine.at[i]);
        return mark_of(letter, body, &mine);
    }
    if (fact->tag == X_SAME || (fact->tag == X_HOLDS && fact->name == &LESS_NAME))
        return compare(r, fact, truth, letters, counted);
    if (fact->tag != X_HOLDS) return outside(r);
    if (fact->name->builtin) return group(truth ? P_AND : P_OR, NULL, 0);
    Side *sides = arena_alloc(&scratch, (size_t)(fact->n + 1) * sizeof *sides);
    for (int i = 0; i < fact->n; i++) {
        Poly p;
        if (!side_poly(r, fact->kids[i], letters, &p)) return outside(r);
        sides[i] = (Side){.poly = p};
    }
    return kind_piece(fact->name->text, sides, fact->n, truth);
}

/* ---------------- حرف کی جگہ مقام */
static bool side_has(const Side *s, const Letter *letter) { return !s->is_root && pl_has_letter(&s->poly, letter); }

static Side at_place(const Side *side, Letter *letter, const Where *place) {
    if (!letter || !side_has(side, letter)) return *side;
    if (place->is_root) {
        if (side->poly.n == 1 && side->poly.mono[0]->n == 1 && side->poly.mono[0]->degree == 1
            && q_eq(side->poly.coef[0], q_of(1)))
            return place->root;
        Side odd = *side;
        odd.odd = true;
        return odd;
    }
    Side out = side_of_poly(pl_put_value(side->poly, letter, place->poly));
    out.odd = side->odd;
    return out;
}

static bool holds(Sign sign, int value) {
    return sign == S_LT ? value < 0 : sign == S_LE ? value <= 0 : sign == S_EQ ? value == 0 : value != 0;
}

static Piece *settled(Piece *part) {
    if (part->tag == P_SUM) {
        Rat value;
        if (!pl_fixed(part->poly, &value)) return part;
        return holds(part->sign, q_sign(value)) ? YES : NO;
    }
    if (part->tag == P_KIND && !strcmp(part->kind, "#عدد")) {
        const Side *s = &part->side[0];
        bool alone = !s->is_root && !s->odd && s->poly.n == 1 && q_eq(s->poly.coef[0], q_of(1))
            && s->poly.mono[0]->degree == 1;
        if (alone && s->poly.mono[0]->f[0].letter->kind != 'c') return part;
        return part->truth ? YES : NO;
    }
    return part;
}

static Letter *root_letter(Run *r, Rat gap) {
    Letter *letter = letter_named('c', arena_printf(&scratch, "√%s", q_text(&scratch, gap)));
    for (int i = 0; i < r->nroots; i++)
        if (r->roots[i].root == letter) return letter;
    if (r->nroots == r->croots) vec_grow(&scratch, (void **)&r->roots, &r->croots, sizeof *r->roots);
    r->roots[r->nroots].root = letter;
    r->roots[r->nroots++].gap = gap;
    return letter;
}

static Piece *put_sum(Run *r, Piece *part, Letter *letter, const Where *place) {
    Poly poly = part->poly;
    if (!letter || !pl_has_letter(&poly, letter)) return settled(part);
    if (!place->is_root) return settled(sum_piece(part->sign, pl_put_value(poly, letter, place->poly)));
    LetterVec found = {0};
    pl_letters(&poly, &found);
    const Side *p = &place->root;
    if (found.n != 1) {                 /* ساتھ کوئی اور نامعلوم ہو تو جذر خود ایک حرف */
        Letter *root = root_letter(r, p->gap);
        Poly value = pl_zero();
        if (!q_zero(p->whole)) pl_add_term(&value, mono_make(NULL, 0), p->whole);
        pl_add_term(&value, mono_make(&(Factor){root, 1}, 1), p->many);
        return settled(sum_piece(part->sign, pl_put_value(poly, letter, value)));
    }
    for (int i = 0; i < poly.n; i++)
        if (poly.mono[i]->degree > 2) return outside(r);
    Rat a = pl_get(&poly, mono_make(&(Factor){letter, 2}, 1));
    Rat b = pl_get(&poly, mono_make(&(Factor){letter, 1}, 1));
    Rat c = pl_get(&poly, mono_make(NULL, 0));
    Rat first = q_add(q_add(q_mul(a, q_add(q_mul(p->whole, p->whole), q_mul(q_mul(p->many, p->many), p->gap))),
                            q_mul(b, p->whole)), c);
    Rat second = q_mul(q_add(q_mul(q_mul(q_of(2), a), p->whole), b), p->many);
    return holds(part->sign, pl_side_of(first, second, p->gap)) ? YES : NO;
}

static bool part_eq(const Piece *a, const Piece *b) {
    DEEP();
    if (a == b) return true;
    if (a->tag != b->tag) return false;
    switch (a->tag) {
    case P_TRUE: case P_FALSE: return true;
    case P_AND: case P_OR:
        if (a->n != b->n) return false;
        for (int i = 0; i < a->n; i++)
            if (!part_eq(a->kid[i], b->kid[i])) return false;
        return true;
    case P_SUM: return a->sign == b->sign && pl_eq(a->poly, b->poly);
    case P_KIND:
        if (strcmp(a->kind, b->kind) || a->nsides != b->nsides || a->truth != b->truth) return false;
        for (int i = 0; i < a->nsides; i++) {
            const Side *x = &a->side[i], *y = &b->side[i];
            if (x->is_root != y->is_root || x->odd != y->odd) return false;
            if (x->is_root ? !(q_eq(x->whole, y->whole) && q_eq(x->many, y->many) && q_eq(x->gap, y->gap))
                           : !pl_eq(x->poly, y->poly))
                return false;
        }
        return true;
    }
    return false;
}

/* حرف کی جگہ چیز رکھ کر، پوری ہو چکی یا ٹوٹ چکی باتیں نکال کر */
static Piece *put(Run *r, Piece *part, Letter *letter, const Where *place) {
    DEEP();
    switch (part->tag) {
    case P_TRUE: case P_FALSE: return part;
    case P_AND: case P_OR: {
        Piece *stop = part->tag == P_OR ? YES : NO, *go = part->tag == P_OR ? NO : YES;
        Piece **rest = arena_alloc(&scratch, (size_t)(part->n + 1) * sizeof *rest);
        int n = 0;
        for (int i = 0; i < part->n; i++) {
            Piece *one = put(r, part->kid[i], letter, place);
            if (one == stop) return stop;
            if (one != go) rest[n++] = one;
        }
        return !n ? go : n == 1 ? rest[0] : group(part->tag, rest, n);
    }
    case P_KIND: {
        Side *sides = arena_alloc(&scratch, (size_t)(part->nsides + 1) * sizeof *sides);
        for (int i = 0; i < part->nsides; i++) sides[i] = at_place(&part->side[i], letter, place);
        return settled(kind_piece(part->kind, sides, part->nsides, part->truth));
    }
    case P_SUM: return put_sum(r, part, letter, place);
    }
    return part;
}

typedef Pieces Leaves;
static void leaves(Piece *part, Leaves *out) {
    DEEP();
    if (part->tag == P_TRUE || part->tag == P_FALSE) return;
    if (part->tag == P_AND || part->tag == P_OR)
        for (int i = 0; i < part->n; i++) leaves(part->kid[i], out);
    else PUSH(&scratch, *out, part);
}

/* ---------------- مقام */
typedef VEC(Rat) Rats;
static void add_rat(Rats *v, Rat x) {
    for (int i = 0; i < v->n; i++)
        if (q_eq(v->at[i], x)) return;
    PUSH(&scratch, *v, x);
}

typedef struct { Rats plain; VEC(Side) roots; VEC(Poly) hanging; bool curved; } Cuts;

static bool only_terms(const Poly *p, const Mono *a, const Mono *b, const Mono *c) {
    for (int i = 0; i < p->n; i++)
        if (p->mono[i] != a && p->mono[i] != b && p->mono[i] != c) return false;
    return true;
}

static Cuts cuts(Run *r, const SaidVec *laws) {
    Cuts out = {0};
    for (int l = 0; l < laws->n; l++) {
        Leaves found = {0};
        leaves(laws->at[l].part, &found);
        for (int f = 0; f < found.n; f++) {
            if (found.at[f]->tag != P_SUM) continue;
            Poly poly = found.at[f]->poly;
            for (int e = 0; e < laws->at[l].every.n; e++) {
                Letter *letter = laws->at[l].every.at[e];
                LetterVec others = {0};
                pl_letters(&poly, &others);
                if (!lv_has(&others, letter)) continue;
                int n = 0;
                bool bound = false;
                for (int i = 0; i < others.n; i++) {
                    if (others.at[i] == letter) continue;
                    bound |= others.at[i]->kind == 'v';
                    others.at[n++] = others.at[i];
                }
                others.n = n;
                if (bound) continue;
                Mono *one = mono_make(&(Factor){letter, 1}, 1), *two = mono_make(&(Factor){letter, 2}, 1);
                Mono *none = mono_make(NULL, 0);
                int with = 0;
                bool only_one = true;
                for (int i = 0; i < poly.n; i++)
                    if (mono_power(poly.mono[i], letter)) { with++; only_one &= poly.mono[i] == one; }
                if (with == 1 && only_one) {
                    Rat by = pl_get(&poly, one);
                    Poly cut = {0};
                    for (int i = 0; i < poly.n; i++)
                        if (poly.mono[i] != one) pl_add_term(&cut, poly.mono[i], q_div(q_neg(poly.coef[i]), by));
                    if (others.n) {
                        bool seen = false;
                        for (int i = 0; i < out.hanging.n && !seen; i++) seen = pl_eq(out.hanging.at[i], cut);
                        if (!seen) PUSH(&scratch, out.hanging, cut);
                    } else add_rat(&out.plain, pl_get(&cut, none));
                } else if (only_terms(&poly, none, one, two)) {
                    Rat a = pl_get(&poly, two), b = pl_get(&poly, one), c = pl_get(&poly, none);
                    Rat gap = q_sub(q_mul(b, b), q_mul(q_of(4), q_mul(a, c)));
                    if (q_sign(gap) < 0) continue;
                    Rat root = q_make(in_isqrt(in_mul(gap.num, gap.den)), gap.den);
                    Rat under = q_mul(q_of(2), a);
                    if (q_eq(q_mul(root, root), gap)) {
                        add_rat(&out.plain, q_div(q_add(q_neg(b), root), under));
                        add_rat(&out.plain, q_div(q_sub(q_neg(b), root), under));
                    } else {
                        for (int many = 1; many >= -1; many -= 2) {
                            Side s = {.is_root = true, .whole = q_div(q_neg(b), under),
                                      .many = q_div(q_of(many), under), .gap = gap};
                            bool seen = false;
                            for (int i = 0; i < out.roots.n && !seen; i++) {
                                Side *x = &out.roots.at[i];
                                seen = q_eq(x->whole, s.whole) && q_eq(x->many, s.many) && q_eq(x->gap, s.gap);
                            }
                            if (!seen) PUSH(&scratch, out.roots, s);
                        }
                    }
                } else if (others.n) out.curved = true;
                else outside(r);                /* س³ جیسی قوت */
            }
        }
    }
    return out;
}

static void add_thing(Run *r, Thing t) {
    for (int i = 0; i < r->named.n; i++) {
        Thing *x = &r->named.at[i];
        if (x->number == t.number && (t.number ? q_eq(x->value, t.value) : x->letter == t.letter)) return;
    }
    PUSH(&scratch, r->named, t);
}

static void things(Run *r, const Said *ones, int n) {
    r->named.n = 0;
    for (int o = 0; o < n; o++) {
        Leaves found = {0};
        leaves(ones[o].part, &found);
        for (int f = 0; f < found.n; f++) {
            Piece *leaf = found.at[f];
            int count = leaf->tag == P_SUM ? 1 : leaf->nsides;
            LetterVec all = {0};
            for (int i = 0; i < count; i++) {
                const Poly *p = leaf->tag == P_SUM ? &leaf->poly : &leaf->side[i].poly;
                pl_letters(p, &all);
            }
            for (int i = 0; i < all.n; i++)
                if (all.at[i]->kind != 'v') add_thing(r, (Thing){.letter = all.at[i]});
            if (leaf->tag == P_KIND)
                for (int i = 0; i < count; i++) {
                    Rat value;
                    if (!leaf->side[i].is_root && pl_fixed(leaf->side[i].poly, &value))
                        add_thing(r, (Thing){.number = true, .value = value});
                }
        }
    }
}

static Poly named_side(Thing t) { return t.number ? pl_const(t.value) : pl_letter(t.letter, 1); }

typedef VEC(Poly) PolyList;
static bool poly_in(const PolyList *list, Poly p) {
    for (int i = 0; i < list->n; i++)
        if (pl_eq(list->at[i], p)) return true;
    return false;
}
static void add_poly(PolyList *list, Poly p) {
    if (!poly_in(list, p)) PUSH(&scratch, *list, p);
}

static bool any_kind(const LetterVec *v, char kind) {
    for (int i = 0; i < v->n; i++)
        if (v->at[i]->kind == kind) return true;
    return false;
}

static int rat_order(const void *a, const void *b, void *ctx) {
    (void)ctx;
    return q_cmp(*(const Rat *)a, *(const Rat *)b);
}

typedef VEC(Where) Wheres;

static double as_double(Rat v) {
    const char *top = in_text(&scratch, v.num), *bottom = in_text(&scratch, v.den);
    return strtod(top, NULL) / strtod(bottom, NULL);
}

static void places(Run *r, const SaidVec *laws, const SaidVec *ground, Wheres *out) {
    SaidVec all = {0};
    for (int i = 0; i < laws->n; i++) PUSH(&scratch, all, laws->at[i]);
    for (int i = 0; i < ground->n; i++) PUSH(&scratch, all, ground->at[i]);
    things(r, all.at, all.n);
    bool counting = false;
    for (int i = 0; i < laws->n; i++) counting |= laws->at[i].counted.n > 0;
    PolyList names = {0};
    for (int i = 0; i < r->named.n; i++) PUSH(&scratch, names, named_side(r->named.at[i]));
    for (int i = 0; i < all.n; i++) {
        Leaves found = {0};
        leaves(all.at[i].part, &found);
        for (int f = 0; f < found.n; f++) {
            Piece *leaf = found.at[f];
            if (leaf->tag == P_SUM) { counting = true; continue; }
            for (int s = 0; s < leaf->nsides; s++) {        /* 'زيد' کی جگہ 9 سنم آ چکا ہو تو 9 سنم بھی */
                if (leaf->side[s].is_root) continue;
                Poly poly = leaf->side[s].poly;
                if (poly_in(&names, poly)) continue;
                if (poly.n == 1 && !poly.mono[0]->n) continue;
                LetterVec letters = {0};
                pl_letters(&poly, &letters);
                if (!any_kind(&letters, 'v')) PUSH(&scratch, names, poly);
            }
        }
    }
    bool lettered = false;
    for (int i = 0; i < r->named.n; i++)
        lettered |= r->named.at[i].number || r->named.at[i].letter->kind == 'c';
    if (!counting && !lettered) {
        for (int i = 0; i < names.n; i++) PUSH(&scratch, *out, ((Where){.poly = names.at[i]}));
        if (!out->n) PUSH(&scratch, *out, ((Where){.poly = pl_letter(letter_numbered('w', -1), 1)}));
        return;
    }
    Cuts c = cuts(r, laws);
    Rats near = {0};
    for (int i = 0; i < c.plain.n; i++) add_rat(&near, c.plain.at[i]);
    for (int i = 0; i < c.roots.n; i++) {       /* double صرف یہیں */
        Side *s = &c.roots.at[i];
        double value = as_double(s->whole) + as_double(s->many) * __builtin_sqrt(as_double(s->gap));
        double scaled = value * 1e9;
        long long rounded = 0;
        if (__builtin_isfinite(scaled) && (scaled >= 9e18 || scaled <= -9e18)) {     /* اتنا بڑا double خود پورا عدد ہے */
            char digits[400];
            int len = snprintf(digits, sizeof digits, "%.0f", __builtin_fabs(scaled));
            Int whole = in_parse(digits, (size_t)len);
            add_rat(&near, q_make(scaled < 0 ? in_neg(whole) : whole, in_of(1000000000)));
            continue;
        }
        if (scaled < 9e18 && scaled > -9e18) {
            rounded = (long long)scaled;
            double rest = scaled - (double)rounded;
            if (rest > 0.5 || (rest == 0.5 && (rounded & 1))) rounded++;
            else if (rest < -0.5 || (rest == -0.5 && (rounded & 1))) rounded--;
        }
        add_rat(&near, q_frac(rounded, 1000000000));
    }
    stable_sort(near.at, (size_t)near.n, sizeof(Rat), rat_order, NULL);
    Rats found = {0};
    if (near.n) {
        PUSH(&scratch, found, q_sub(near.at[0], q_of(1)));
        PUSH(&scratch, found, q_add(near.at[near.n - 1], q_of(1)));
    } else PUSH(&scratch, found, q_of(0));
    for (int i = 0; i < c.plain.n; i++) PUSH(&scratch, found, c.plain.at[i]);
    for (int i = 0; i + 1 < near.n; i++) PUSH(&scratch, found, q_div(q_add(near.at[i], near.at[i + 1]), q_of(2)));
    bool deep = false;
    for (int i = 0; i < laws->n; i++) deep |= laws->at[i].every.n > 1;
    if (c.curved || c.hanging.n || deep) {
        int extra[] = {0, 1, -1, 2};
        for (int i = 0; i < 4; i++) PUSH(&scratch, found, q_of(extra[i]));
    }
    if (c.curved && near.n) {
        PUSH(&scratch, found, q_sub(near.at[0], q_of(2)));
        PUSH(&scratch, found, q_add(near.at[near.n - 1], q_of(2)));
        for (int i = 0; i + 1 < near.n; i++)
            PUSH(&scratch, found, q_add(near.at[i], q_div(q_sub(near.at[i + 1], near.at[i]), q_of(3))));
    }
    PolyList polys = {0};
    for (int i = 0; i < names.n; i++) add_poly(&polys, names.at[i]);
    for (int i = 0; i < found.n; i++) add_poly(&polys, pl_const(found.at[i]));
    int hang = c.hanging.n < 6 ? c.hanging.n : 6;
    for (int i = 0; i < hang; i++)
        for (int far = 0; far < 3; far++) {
            Rat by = q_of(far == 2 ? -1 : far);
            add_poly(&polys, q_zero(by) ? c.hanging.at[i] : pl_combined(c.hanging.at[i], pl_const(by), 1));
        }
    PolyList ends = {0};
    for (int i = 0; i < hang; i++) PUSH(&scratch, ends, c.hanging.at[i]);
    Rats low = {0};
    for (int i = 0; i < c.plain.n; i++) PUSH(&scratch, low, c.plain.at[i]);
    stable_sort(low.at, (size_t)low.n, sizeof(Rat), rat_order, NULL);
    for (int i = 0; i < low.n && i < 4; i++) PUSH(&scratch, ends, pl_const(low.at[i]));
    for (int at = 0; at < ends.n; at++)
        for (int k = 0; k < at; k++) {
            bool hangs = false;
            for (int i = 0; i < c.hanging.n && !hangs; i++) hangs = pl_eq(c.hanging.at[i], ends.at[k]);
            if (hangs)
                add_poly(&polys, pl_multiplied(pl_combined(ends.at[at], ends.at[k], 1), pl_const(q_frac(1, 2))));
        }
    for (int i = 0; i < polys.n; i++) PUSH(&scratch, *out, ((Where){.poly = pl_sorted(polys.at[i])}));
    for (int i = 0; i < c.roots.n; i++) PUSH(&scratch, *out, ((Where){.is_root = true, .root = c.roots.at[i]}));
}

static Piece *on_place(Run *r, Piece *part, Letter *letter, const Where *place, bool counted) {
    part = put(r, part, letter, place);
    if (part == YES || !counted || place->is_root) return part;
    LetterVec found = {0};
    pl_letters(&place->poly, &found);
    Pieces marks = {0};
    for (int i = 0; i < found.n; i++)
        if (found.at[i]->kind == 'i' || found.at[i]->kind == 'w')
            PUSH(&scratch, marks, is_number_piece(found.at[i], false));
    if (!marks.n) return part;
    PUSH(&scratch, marks, part);
    return group(P_OR, marks.at, marks.n);
}

/* 'زيد' = 5 یا ا = ب + 1: ہر سطر میں نام کی جگہ اس کی قیمت */
static void known_values(Run *r, SaidVec *laws, SaidVec *ground) {
    for (int i = 0; i < r->lengths.n; i++) {
        Said s = {ints_new(&scratch, 0),
                  sum_piece(S_LT, pl_term(mono_make(&(Factor){r->lengths.at[i], 1}, 1), q_of(-1))), {0}, {0}};
        PUSH(&scratch, *ground, s);
    }
    for (long long round = 0; !g_limits.zo_rounds || round < g_limits.zo_rounds; round++) {
        SaidVec fresh = {0};
        for (int i = 0; i < ground->n; i++) {
            Pieces waiting = {0};
            PUSH(&scratch, waiting, ground->at[i].part);
            while (waiting.n) {
                Piece *one = waiting.at[--waiting.n];
                if (one->tag == P_AND)
                    for (int k = 0; k < one->n; k++) PUSH(&scratch, waiting, one->kid[k]);
                else if (one != YES) {
                    Said s = ground->at[i];
                    s.part = one;
                    PUSH(&scratch, fresh, s);
                }
            }
        }
        *ground = fresh;
        int at = -1;
        Letter *letter = NULL;
        Where place = {0};
        for (int i = 0; i < ground->n && !letter; i++) {
            Piece *one = ground->at[i].part;
            if (one->tag != P_SUM || one->sign != S_EQ) continue;
            Poly poly = one->poly;
            for (int t = 0; t < poly.n && !letter; t++) {
                Mono *m = poly.mono[t];
                if (m->degree != 1) continue;
                bool alone = true;
                for (int o = 0; o < poly.n; o++)
                    if (o != t && mono_power(poly.mono[o], m->f[0].letter)) alone = false;
                if (alone) { letter = m->f[0].letter; at = i; }
            }
        }
        if (!letter) return;
        Poly poly = ground->at[at].part->poly;
        Mono *single = mono_make(&(Factor){letter, 1}, 1);
        Rat by = pl_get(&poly, single);
        for (int i = 0; i < poly.n; i++)
            if (poly.mono[i] != single) pl_add_term(&place.poly, poly.mono[i], q_div(q_neg(poly.coef[i]), by));
        Ints *why = ground->at[at].lines;
        SaidVec *both[2] = {laws, ground};
        for (int w = 0; w < 2; w++) {
            SaidVec moved = {0};
            for (int i = 0; i < both[w]->n; i++) {
                if (w == 1 && i == at) continue;
                Said s = both[w]->at[i];
                Piece *new_ = put(r, s.part, letter, &place);
                if (new_ == YES) continue;
                if (!part_eq(new_, s.part)) s.lines = ints_union(&scratch, s.lines, why);
                s.part = new_;
                PUSH(&scratch, moved, s);
            }
            *both[w] = moved;
        }
    }
    tired();
}

static void spread(Run *r, const LineFacts *lines, GroundVec *found) {
    SaidVec laws = {0}, ground = {0};
    for (int l = 0; l < lines->n; l++)
        for (int f = 0; f < lines->at[l].n; f++) {
            Said s = {ints_one(&scratch, lines->at[l].line), NULL, {0}, {0}};
            Stack none = {NULL, 0};
            s.part = put(r, product_form(r, lines->at[l].facts[f], true, none, &s.every, &s.counted), NULL, NULL);
            if (s.part == YES) continue;
            if (s.every.n) PUSH(&scratch, laws, s);
            else PUSH(&scratch, ground, s);
        }
    known_values(r, &laws, &ground);
    Wheres where = {0};
    if (laws.n) places(r, &laws, &ground, &where);
    for (int i = 0; i < ground.n; i++) PUSH(&scratch, *found, ((Ground){ground.at[i].lines, ground.at[i].part}));
    for (int l = 0; l < laws.n; l++) {
        Pieces parts = {0};
        PUSH(&scratch, parts, laws.at[l].part);
        for (int e = 0; e < laws.at[l].every.n; e++) {
            Letter *letter = laws.at[l].every.at[e];
            Pieces next = {0};
            for (int i = 0; i < parts.n; i++)
                for (int w = 0; w < where.n; w++) {
                    Piece *new_ = on_place(r, parts.at[i], letter, &where.at[w], lv_has(&laws.at[l].counted, letter));
                    if (new_ != YES) PUSH(&scratch, next, new_);
                    if (g_limits.zo_parts && next.n > g_limits.zo_parts) tired();
                }
            parts = next;
        }
        for (int i = 0; i < parts.n; i++) PUSH(&scratch, *found, ((Ground){laws.at[l].lines, parts.at[i]}));
    }
}

/* ---------------- شرطیں */
typedef struct { bool is_kind, truth; Sign sign; int ident; const Poly *poly; int nkeys; int *keys; } Literal;
typedef struct { int n; Literal *at; } Clause;
typedef VEC(Clause) Clauses;

typedef struct {
    Map idents;             /* پہچان کی لکھائی → نمبر + 1 */
    int nidents;
    Map keys;               /* چیز → نمبر + 1 */
    int nkeys;
} Names;

static int number_of(Map *map, int *count, const char *text) {
    void *found = map_get(map, text);
    if (!found) {
        found = INT_VAL((*count)++);
        map_put(map, arena_strn(&scratch, text, strlen(text)), found);
    }
    return VAL_INT(found);
}

static void side_key(Str *out, const Side *s) {
    if (s->is_root) str_printf(out, "R%s,%s,%s", q_text(&scratch, s->whole), q_text(&scratch, s->many),
                               q_text(&scratch, s->gap));
    else {
        pl_key(out, s->poly);
        if (s->odd) str_add(out, "!");
    }
}

static int letter_key(Names *names, const Letter *l) {
    Str s = {.a = &scratch};
    str_printf(&s, "x%d", l->id);
    int n = number_of(&names->keys, &names->nkeys, s.s);
    str_free(&s);
    return n;
}

static void make_sum_literal(Names *names, Sign sign, Poly poly, Literal *out) {
    Mono *top = NULL;
    for (int i = 0; i < poly.n; i++)
        if (poly.mono[i]->n && (!top || mono_cmp(poly.mono[i], top) > 0)) top = poly.mono[i];
    if (!top) top = poly.mono[0];
    Rat many = pl_get(&poly, top);
    bool equality = sign == S_EQ || sign == S_NE;
    Rat size = equality ? many : q_abs(many);
    Poly *shape = arena_alloc(&scratch, sizeof *shape);
    *shape = pl_sorted(pl_scaled(poly, q_div(q_of(1), size)));
    Str key = {.a = &scratch};
    str_add(&key, equality ? "se" : "sl");
    pl_key(&key, *shape);
    *out = (Literal){.sign = sign, .poly = shape, .ident = number_of(&names->idents, &names->nidents, key.s)};
    str_free(&key);
    LetterVec letters = {0};
    pl_letters(shape, &letters);
    out->nkeys = letters.n;
    out->keys = arena_alloc(&scratch, (size_t)(letters.n + 1) * sizeof(int));
    for (int i = 0; i < letters.n; i++) out->keys[i] = letter_key(names, letters.at[i]);
}

static void make_kind_literal(Names *names, const char *kind, const Side *sides, int n, bool truth, Literal *out) {
    Str key = {.a = &scratch};
    str_printf(&key, "k%s", kind);
    for (int i = 0; i < n; i++) { str_add(&key, "|"); side_key(&key, &sides[i]); }
    *out = (Literal){.is_kind = true, .truth = truth, .ident = number_of(&names->idents, &names->nidents, key.s)};
    out->nkeys = 1;
    out->keys = arena_alloc(&scratch, sizeof(int));
    out->keys[0] = number_of(&names->keys, &names->nkeys, key.s);
    str_free(&key);
}

static bool same_literal(const Literal *a, const Literal *b) {
    return a->ident == b->ident && a->is_kind == b->is_kind && (a->is_kind ? a->truth == b->truth : a->sign == b->sign);
}

/* ٹکڑے سے شرطیں۔ ہر شرط چند باتیں ہیں جن میں سے کم از کم ایک پوری ہو */
static void flat(Names *names, Piece *part, Clauses *out) {
    DEEP();
    switch (part->tag) {
    case P_TRUE: return;
    case P_FALSE: PUSH(&scratch, *out, ((Clause){0, NULL})); return;
    case P_AND:
        for (int i = 0; i < part->n; i++) flat(names, part->kid[i], out);
        return;
    case P_OR: {
        Clauses *sides = arena_alloc(&scratch, (size_t)(part->n + 1) * sizeof *sides);
        long long total = 1;
        for (int i = 0; i < part->n; i++) {
            flat(names, part->kid[i], &sides[i]);
            total *= sides[i].n;
            if (total > (1LL << 40)) total = 1LL << 40;
        }
        if (g_limits.zo_product && total > g_limits.zo_product) tired();
        if (!total) return;
        int *pick = arena_alloc(&scratch, (size_t)(part->n + 1) * sizeof *pick);
        for (;;) {
            VEC(Literal) chosen = {0};
            for (int s = 0; s < part->n; s++) {
                Clause c = sides[s].at[pick[s]];
                for (int i = 0; i < c.n; i++) {
                    bool seen = false;
                    for (int k = 0; k < chosen.n && !seen; k++) seen = same_literal(&chosen.at[k], &c.at[i]);
                    if (!seen) PUSH(&scratch, chosen, c.at[i]);
                }
            }
            PUSH(&scratch, *out, ((Clause){chosen.n, chosen.at}));
            int s = part->n - 1;
            while (s >= 0 && ++pick[s] == sides[s].n) pick[s--] = 0;
            if (s < 0) return;
        }
    }
    case P_KIND: case P_SUM: {
        Literal *l = arena_alloc(&scratch, sizeof *l);
        if (part->tag == P_KIND) make_kind_literal(names, part->kind, part->side, part->nsides, part->truth, l);
        else make_sum_literal(names, part->sign, part->poly, l);
        PUSH(&scratch, *out, ((Clause){1, l}));
        return;
    }
    }
}

typedef struct { Ints *lines; Clause clause; } Lined;
typedef VEC(Lined) LinedVec;

/* ایک چیز کے دو نام ہوں تو دونوں کی نوع ایک ہی ہے */
static void same_things(Run *r, Names *names, LinedVec *clauses, const GroundVec *pieces) {
    LetterVec valued = {0};
    for (int c = 0; c < clauses->n; c++)
        for (int i = 0; i < clauses->at[c].clause.n; i++)
            if (!clauses->at[c].clause.at[i].is_kind) pl_letters(clauses->at[c].clause.at[i].poly, &valued);
    PolyList named = {0};
    for (int i = 0; i < r->named.n; i++) PUSH(&scratch, named, named_side(r->named.at[i]));
    typedef struct { const char *kind; PolyList sides; } Kind;
    VEC(Kind) kinds = {0};
    for (int g = 0; g < pieces->n; g++) {
        Leaves found = {0};
        leaves(pieces->at[g].part, &found);
        for (int f = 0; f < found.n; f++) {
            Piece *leaf = found.at[f];
            if (leaf->tag != P_KIND || leaf->nsides != 1 || leaf->side[0].is_root || !poly_in(&named, leaf->side[0].poly))
                continue;
            int k = 0;
            while (k < kinds.n && strcmp(kinds.at[k].kind, leaf->kind)) k++;
            if (k == kinds.n) PUSH(&scratch, kinds, ((Kind){leaf->kind, {0}}));
            add_poly(&kinds.at[k].sides, leaf->side[0].poly);
        }
    }
    int more = 0;
    for (int k = 0; k < kinds.n; k++) {
        PolyList *found = &kinds.at[k].sides;
        for (int at = 0; at < found->n; at++)
            for (int j = 0; j < at; j++) {
                Poly gap = pl_combined(found->at[at], found->at[j], -1);
                LetterVec letters = {0};
                pl_letters(&gap, &letters);
                bool inside = letters.n > 0;
                for (int i = 0; i < letters.n; i++) inside &= lv_has(&valued, letters.at[i]);
                if (inside) {
                    Literal apart;
                    make_sum_literal(names, S_NE, gap, &apart);
                    for (int truth = 1; truth >= 0; truth--) {
                        Literal *three = arena_alloc(&scratch, 3 * sizeof *three);
                        Side one = {.poly = found->at[at]}, two = {.poly = found->at[j]};
                        three[0] = apart;
                        make_kind_literal(names, kinds.at[k].kind, &one, 1, truth, &three[1]);
                        make_kind_literal(names, kinds.at[k].kind, &two, 1, !truth, &three[2]);
                        PUSH(&scratch, *clauses, ((Lined){ints_new(&scratch, 0), {3, three}}));
                        more++;
                    }
                }
                if (g_limits.zo_same && more > g_limits.zo_same) tired();
            }
    }
}

/* facts: k کے لیے 1 سچ، 2 جھوٹ؛ s کے لیے نشانوں کے bit */
static int known(const Literal *l, const unsigned char *facts) {
    unsigned found = facts[l->ident];
    if (!found) return -1;
    if (l->is_kind) return (found == 1) == l->truth;
    if (l->sign == S_EQ || l->sign == S_NE) return found == (1u << l->sign);
    bool yes = false, no = false;
    for (Sign one = S_LT; one <= S_GT; one++) {
        if (!(found & (1u << one))) continue;
        /* MEET: یہ معلوم ہو تو یہ بھی پورے ہیں */
        static const unsigned meet[6] = {
            [S_LT] = 1u << S_LT | 1u << S_LE, [S_LE] = 1u << S_LE, [S_GE] = 1u << S_GE,
            [S_GT] = 1u << S_GT | 1u << S_GE};
        static const Sign flip[6] = {[S_LT] = S_GE, [S_LE] = S_GT, [S_GE] = S_LT, [S_GT] = S_LE};
        yes |= (meet[one] >> l->sign) & 1;
        no |= (meet[one] >> flip[l->sign]) & 1;
    }
    return yes ? 1 : no ? 0 : -1;
}

static void learn(const Literal *l, unsigned char *facts, SumVec *sums) {
    if (l->is_kind) {
        facts[l->ident] = l->truth ? 1 : 2;
        return;
    }
    facts[l->ident] |= (unsigned char)(1u << l->sign);
    if (l->sign == S_GE || l->sign == S_GT)
        PUSH(&scratch, *sums, ((Sum){l->sign == S_GE ? S_LE : S_LT, pl_combined(pl_zero(), *l->poly, -1)}));
    else PUSH(&scratch, *sums, ((Sum){l->sign, *l->poly}));
}

static Literal denied(const Literal *l) {
    Literal out = *l;
    if (l->is_kind) out.truth = !l->truth;
    else {
        static const Sign flip[] = {[S_LT] = S_GE, [S_LE] = S_GT, [S_EQ] = S_NE, [S_NE] = S_EQ, [S_GE] = S_LT,
                                    [S_GT] = S_LE};
        out.sign = flip[l->sign];
    }
    return out;
}

typedef struct { Poly shape; Rat bound; bool strict; Sum sum; } Best;

static void tightest(const Sum *sums, int n, SumVec *out) {
    SumVec rest = {0};
    VEC(Best) best = {0};
    for (int i = 0; i < n; i++) {
        Poly poly = sums[i].poly;
        if (sums[i].sign != S_LT && sums[i].sign != S_LE) {
            int k = 0;
            while (k < rest.n && !(rest.at[k].sign == sums[i].sign && pl_eq(rest.at[k].poly, poly))) k++;
            if (k == rest.n) PUSH(&scratch, rest, sums[i]);
            else rest.at[k] = sums[i];
            continue;
        }
        Mono *top = NULL;
        for (int t = 0; t < poly.n; t++)
            if (poly.mono[t]->n && (!top || mono_cmp(poly.mono[t], top) > 0)) top = poly.mono[t];
        Rat size = top ? q_abs(pl_get(&poly, top)) : q_of(1);
        Poly shape = {0};
        for (int t = 0; t < poly.n; t++)
            if (poly.mono[t]->n) pl_add_term(&shape, poly.mono[t], q_div(poly.coef[t], size));
        Rat bound = q_div(pl_get(&poly, mono_make(NULL, 0)), size);
        bool strict = sums[i].sign == S_LT;
        int k = 0;
        while (k < best.n && !pl_eq(best.at[k].shape, shape)) k++;
        if (k == best.n) PUSH(&scratch, best, ((Best){shape, bound, strict, sums[i]}));
        else {
            int c = q_cmp(bound, best.at[k].bound);
            if (c > 0 || (!c && strict && !best.at[k].strict)) best.at[k] = (Best){shape, bound, strict, sums[i]};
        }
    }
    for (int i = 0; i < rest.n; i++) PUSH(&scratch, *out, rest.at[i]);
    for (int i = 0; i < best.n; i++) PUSH(&scratch, *out, best.at[i].sum);
}

/* موازنوں کے مجموعے کی چابی: ترتیب کے بغیر */
static int text_order(const void *a, const void *b, void *ctx) {
    (void)ctx;
    return strcmp(*(const char *const *)a, *(const char *const *)b);
}

static const char *sums_key(const char *head, const Sum *sums, int n) {
    const char **each = arena_alloc(&scratch, (size_t)(n + 1) * sizeof *each);
    for (int i = 0; i < n; i++) {
        Str s = {.a = &scratch};
        str_printf(&s, "%d", (int)sums[i].sign);
        pl_key(&s, sums[i].poly);
        each[i] = str_done(&s, &scratch);
    }
    stable_sort(each, (size_t)n, sizeof *each, text_order, NULL);
    Str out = {.a = &scratch};
    str_add(&out, head);
    for (int i = 0; i < n; i++)
        if (!i || strcmp(each[i], each[i - 1])) str_printf(&out, ";%s", each[i]);
    return str_done(&out, &scratch);
}

static int seen_get(ZeroOne *z, const char *key) {          /* -1: نہیں دیکھا */
    void *found = map_get(z->seen, key);
    return found ? VAL_INT(found) : -1;
}
static void seen_put(ZeroOne *z, const char *key, bool value) {
    map_put(z->seen, arena_strn(&seen_arena, key, strlen(key)), INT_VAL(value));
}

/* «ا ≤ ب، ب ≤ ا، ا ≠ ب»: برابر نہ ہونے والی بات دونوں طرف سے */
static bool apart_holds(ZeroOne *z, const Sum *sums, int n, const char *key) {
    const char *mine = arena_printf(&scratch, "≠%s", key);
    int found = seen_get(z, mine);
    if (found >= 0) return found;
    SumVec rest = {0};
    bool any = false;
    for (int i = 0; i < n; i++)
        if (sums[i].sign != S_NE) {
            PUSH(&scratch, rest, sums[i]);
            any |= sums[i].sign == S_LE;
        }
    bool all = true;
    for (int i = 0; any && all && i < n; i++) {
        if (sums[i].sign != S_NE) continue;
        bool one = false;
        for (int way = 0; way < 2 && !one; way++) {
            SumVec with = {0};
            for (int k = 0; k < rest.n; k++) PUSH(&scratch, with, rest.at[k]);
            Poly side = way ? pl_combined(pl_zero(), sums[i].poly, -1) : sums[i].poly;
            PUSH(&scratch, with, ((Sum){S_LT, side}));
            one = pl_can_hold(with.at, with.n);
        }
        all = one;
    }
    seen_put(z, mine, all);
    return all;
}

static bool multiplied_holds(ZeroOne *z, const Sum *sums, int n, const LetterVec *letters) {
    DEEP();
    const char *key = sums_key("×", sums, n);
    int found = seen_get(z, key);
    if (found >= 0) return found;
    volatile bool result = false;
    Trap t;
    if (TRY(t, TRAP_TOOMANY | TRAP_NOANSWER)) {
        result = pl_can_hold_multiplied(sums, n);
        trap_pop(&t);
    } else {
        bool all = true;
        if (letters->n >= 3)
            for (int a = 0; a < letters->n && all; a++)
                for (int b = a + 1; b < letters->n && all; b++) {
                    LetterVec two = {0};
                    PUSH(&scratch, two, letters->at[a]);
                    PUSH(&scratch, two, letters->at[b]);
                    SumVec some = {0};
                    for (int i = 0; i < n; i++) {
                        LetterVec own = {0};
                        pl_letters(&sums[i].poly, &own);
                        bool inside = true;
                        for (int k = 0; k < own.n; k++) inside &= lv_has(&two, own.at[k]);
                        if (inside) PUSH(&scratch, some, sums[i]);
                    }
                    all = multiplied_holds(z, some.at, some.n, &two);
                }
        result = all;
    }
    seen_put(z, key, result);
    return result;
}

typedef struct { SumVec sums; LetterVec letters; } Bunch;

/* موازنے ایک ساتھ سچ ہو سکتے ہیں؟ جن میں کوئی نامعلوم مشترک نہیں وہ الگ الگ */
static bool all_hold_in(ZeroOne *z, const Sum *given, int n, bool last) {
    SumVec tight = {0};
    tightest(given, n, &tight);
    VEC(Bunch) groups = {0};
    for (int i = 0; i < tight.n; i++) {
        Bunch mine = {{0}, {0}};
        PUSH(&scratch, mine.sums, tight.at[i]);
        pl_letters(&tight.at[i].poly, &mine.letters);
        VEC(Bunch) rest = {0};
        for (int g = 0; g < groups.n; g++) {
            Bunch *more = &groups.at[g];
            bool touches = false;
            for (int k = 0; k < more->letters.n && !touches; k++) touches = lv_has(&mine.letters, more->letters.at[k]);
            if (!touches) { PUSH(&scratch, rest, *more); continue; }
            for (int k = 0; k < more->sums.n; k++) PUSH(&scratch, mine.sums, more->sums.at[k]);
            for (int k = 0; k < more->letters.n; k++) add_letter(&mine.letters, more->letters.at[k]);
        }
        PUSH(&scratch, rest, mine);
        groups.at = rest.at;
        groups.n = rest.n;
        groups.cap = rest.cap;
    }
    for (int g = 0; g < groups.n; g++) {
        Sum *mine = groups.at[g].sums.at;
        int m = groups.at[g].sums.n;
        LetterVec *letters = &groups.at[g].letters;
        const char *key = sums_key("", mine, m);
        bool curved = false, small = true;
        for (int i = 0; i < m; i++)
            for (int t = 0; t < mine[i].poly.n; t++) {
                curved |= mine[i].poly.mono[t]->degree > 1;
                small &= mine[i].poly.mono[t]->degree <= 2;
            }
        bool simple = letters->n == 1 && small;
        int found = seen_get(z, key);
        if (found < 0) {
            found = simple ? pl_one_letter_holds(mine, m, letters->at[0]) : pl_can_hold(mine, m);
            seen_put(z, key, found);
        }
        if (!found) return false;
        if (last && !simple && !apart_holds(z, mine, m, key)) return false;
        if (curved && !simple) {
            z->sure = false;                /* پورا فیصلہ الجبرا کے مرحلے پر */
            if (last && z->multiply && letters->n > 1 && !multiplied_holds(z, mine, m, letters)) return false;
        }
    }
    return true;
}

static bool all_hold(ZeroOne *z, const SumVec *sums, bool last) {
    volatile bool result = false;
    Trap t;
    if (TRY(t, TRAP_TOOMANY)) {
        result = all_hold_in(z, sums->at, sums->n, last);
        trap_pop(&t);
    } else tired();
    return result;
}

/* کوئی تقسیم ایسی ہے جس میں سب شرطیں پوری ہوں؟ */
static bool fits(ZeroOne *z, const Clause *given, int ngiven, const unsigned char *had, int nidents,
                 const SumVec *sums_had) {
    DEEP();
    if (--z->left < 0) tired();
    unsigned char *facts = arena_alloc(&scratch, (size_t)nidents + 1);
    memcpy(facts, had, (size_t)nidents);
    SumVec sums = {0};
    for (int i = 0; i < sums_had->n; i++) PUSH(&scratch, sums, sums_had->at[i]);
    Clause *clauses = arena_alloc(&scratch, (size_t)(ngiven + 1) * sizeof *clauses);
    memcpy(clauses, given, (size_t)ngiven * sizeof *clauses);
    int n = ngiven;
    for (;;) {
        VEC(const Literal *) alone = {0};
        int m = 0;
        for (int c = 0; c < n; c++) {
            Literal *now = arena_alloc(&scratch, (size_t)(clauses[c].n + 1) * sizeof *now);
            int open = 0;
            bool done = false;
            for (int i = 0; i < clauses[c].n; i++) {
                int value = known(&clauses[c].at[i], facts);
                if (value == 1) done = true;
                else if (value < 0) now[open++] = clauses[c].at[i];
            }
            if (done) continue;
            if (!open) return false;
            if (open == 1) PUSH(&scratch, alone, &now[0]);
            else clauses[m++] = (Clause){open, now};
        }
        n = m;
        if (!alone.n) break;
        int before = sums.n;
        for (int i = 0; i < alone.n; i++) {
            int value = known(alone.at[i], facts);
            if (!value) return false;
            if (value < 0) learn(alone.at[i], facts, &sums);
        }
        if (sums.n > before && !all_hold(z, &sums, false)) return false;
    }
    if (!n) return all_hold(z, &sums, true);
    int shortest = 0;
    for (int c = 1; c < n; c++)
        if (clauses[c].n < clauses[shortest].n) shortest = c;
    Literal chosen = clauses[shortest].at[0];
    for (int i = 0; i < clauses[shortest].n; i++)
        if (clauses[shortest].at[i].is_kind) { chosen = clauses[shortest].at[i]; break; }
    for (int way = 0; way < 2; way++) {
        Literal *one = arena_alloc(&scratch, sizeof *one);
        *one = way ? denied(&chosen) : chosen;
        Clause *with = arena_alloc(&scratch, (size_t)(n + 1) * sizeof *with);
        memcpy(with, clauses, (size_t)n * sizeof *with);
        with[n] = (Clause){1, one};
        if (fits(z, with, n + 1, facts, nidents, &sums)) return true;
    }
    return false;
}

void zo_init(ZeroOne *z, const Map *units, Map *seen, bool multiply) {
    *z = (ZeroOne){.sure = true, .multiply = multiply, .units = units, .seen = seen};
}

static void pieces_of(Run *r, const LineFacts *lines, GroundVec *found) {
    spread(r, lines, found);
    for (int i = 0; i < r->nroots; i++) {          /* √7 × √7 = 7 اور √7 > 0 */
        Poly square = pl_letter(r->roots[i].root, 2);
        square = pl_combined(square, pl_const(r->roots[i].gap), -1);
        PUSH(&scratch, *found, ((Ground){ints_new(&scratch, 0), sum_piece(S_EQ, square)}));
        PUSH(&scratch, *found,
             ((Ground){ints_new(&scratch, 0), sum_piece(S_LT, pl_scaled(pl_letter(r->roots[i].root, 1), q_of(-1)))}));
    }
}

static int root_of(int *parent, int one) {
    while (parent[one] != one) one = parent[one] = parent[parent[one]];
    return one;
}

static bool is_zero_in(ZeroOne *z, const LineFacts *lines, IntVec *out) {
    Run run = {.z = z};
    Names *names = arena_alloc(&scratch, sizeof *names);       /* چھلانگ کے بعد بھی سلامت، اور میموری scratch کی */
    names->idents.a = names->keys.a = &scratch;
    LinedVec clauses = {0};
    Trap t;
    volatile bool built = false;
    if (TRY(t, TRAP_TIRED | TRAP_OUTSIDE | TRAP_DEPTH | TRAP_NOANSWER)) {
        GroundVec pieces = {0};
        pieces_of(&run, lines, &pieces);
        for (int g = 0; g < pieces.n; g++) {
            Clauses found = {0};
            flat(names, pieces.at[g].part, &found);
            for (int i = 0; i < found.n; i++) PUSH(&scratch, clauses, ((Lined){pieces.at[g].lines, found.at[i]}));
        }
        same_things(&run, names, &clauses, &pieces);
        trap_pop(&t);
        built = true;
    }
    if (!built) {
        z->sure = false;
        return false;
    }
    int n = clauses.n;
    int *parent = arena_alloc(&scratch, (size_t)(n + 1) * sizeof *parent);
    int *owner = arena_alloc(&scratch, (size_t)(names->nkeys + 1) * sizeof *owner);
    for (int i = 0; i < n; i++) parent[i] = i;
    for (int at = 0; at < n; at++)
        for (int i = 0; i < clauses.at[at].clause.n; i++) {
            const Literal *l = &clauses.at[at].clause.at[i];
            for (int k = 0; k < l->nkeys; k++) {
                int key = l->keys[k];
                if (!owner[key]) owner[key] = at + 1;
                int left = root_of(parent, at), right = root_of(parent, owner[key] - 1);
                parent[left] = right;
            }
        }
    Map done = {.a = &scratch};
    bool *grouped = arena_alloc(&scratch, (size_t)n + 1);
    bool zero = false;
    for (volatile int first = 0; first < n && !zero; first++) {
        if (grouped[first]) continue;
        int top = root_of(parent, first);
        VEC(Clause) group_clauses = {0};
        Ints *volatile group_lines = NULL;
        VEC(const char *) keys = {0};
        for (int at = first; at < n; at++) {
            if (grouped[at] || root_of(parent, at) != top) continue;
            grouped[at] = true;
            Clause c = clauses.at[at].clause;
            PUSH(&scratch, group_clauses, c);
            group_lines = ints_union(&scratch, group_lines, clauses.at[at].lines);
            Str key = {.a = &scratch};
            for (int i = 0; i < c.n; i++)
                str_printf(&key, "%d.%d,", c.at[i].ident, c.at[i].is_kind ? c.at[i].truth : 2 + (int)c.at[i].sign);
            PUSH(&scratch, keys, str_done(&key, &scratch));
        }
        stable_sort(keys.at, (size_t)keys.n, sizeof *keys.at, text_order, NULL);
        Str all = {.a = &scratch};
        str_add(&all, "g");
        for (int i = 0; i < keys.n; i++)
            if (!i || strcmp(keys.at[i], keys.at[i - 1])) str_printf(&all, ";%s", keys.at[i]);
        const char *key = str_done(&all, &scratch);
        void *found = map_get(&done, key);
        if (!found) {
            z->left = g_limits.zo_steps ? g_limits.zo_steps : LONG_MAX;
            volatile bool result = false;
            Trap w;
            if (TRY(w, TRAP_TIRED)) {
                unsigned char *facts = arena_alloc(&scratch, (size_t)names->nidents + 1);
                SumVec sums = {0};
                result = fits(z, group_clauses.at, group_clauses.n, facts, names->nidents, &sums);
                trap_pop(&w);
            } else {
                z->sure = false;
                result = true;
            }
            found = INT_VAL(result);
            map_put(&done, key, found);
        }
        if (!VAL_INT(found)) {
            for (int i = 0; group_lines && i < group_lines->n; i++) PUSH(&held, *out, group_lines->at[i]);
            zero = true;
        }
    }
    return zero;
}

bool zo_is_zero(ZeroOne *z, const LineFacts *lines, IntVec *out) {
    Mark mark = arena_mark(&scratch);
    bool zero = is_zero_in(z, lines, out);
    arena_release(&scratch, mark);
    return zero;
}
