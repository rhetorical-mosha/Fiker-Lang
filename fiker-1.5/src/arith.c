#include "arith.h"

const char *const SHORT_NO_NUMBER = "کوئی عدد نہیں";
#define SHORT 10        /* اعشاریہ کے بعد اتنے ہندسوں تک تقریبی نہیں لکھا جاتا */

static _Noreturn void no_answer(void) { trap_raise(TRAP_NOANSWER, "جواب نہیں"); }

/* ---------------- ایک عدد: Σ coef × π^pi × √under */
typedef VEC(SurdPart) Parts;

static int key_cmp(const SurdPart *a, const SurdPart *b) {
    int c = q_cmp(a->pi, b->pi);
    return c ? c : in_cmp(a->under, b->under);
}

static void put_part(Parts *p, SurdPart part) {
    int lo = 0, hi = p->n;
    while (lo < hi) {
        int mid = (lo + hi) / 2, c = key_cmp(&p->at[mid], &part);
        if (!c) { p->at[mid].coef = q_add(p->at[mid].coef, part.coef); return; }
        if (c < 0) lo = mid + 1;
        else hi = mid;
    }
    PUSH(&num_arena, *p, part);
    memmove(p->at + lo + 1, p->at + lo, (size_t)(p->n - 1 - lo) * sizeof *p->at);
    p->at[lo] = part;
}

/* حدیں: ہندسے، جذروں کی گنتی، π کی قوت */
static bool too_big(Int v) {
    return g_limits.digits && in_bits(v) > (size_t)(g_limits.digits * 3)
        && in_cmp(in_abs(v), in_pow(in_of(10), g_limits.digits)) >= 0;
}

static Surd clean(Parts p) {
    int n = 0;
    for (int i = 0; i < p.n; i++)
        if (!q_zero(p.at[i].coef)) p.at[n++] = p.at[i];
    if (g_limits.roots && n > g_limits.roots) { lim_hit(LIM_ROOTS); no_answer(); }
    for (int i = 0; i < n; i++) {
        if (too_big(p.at[i].coef.num) || too_big(p.at[i].coef.den) || too_big(p.at[i].under)) {
            lim_hit(LIM_DIGITS);
            no_answer();
        }
        if (g_limits.pi_power && q_cmp(q_abs(p.at[i].pi), q_of(g_limits.pi_power)) > 0) {
            lim_hit(LIM_PI);
            no_answer();
        }
    }
    return (Surd){p.at, n};
}

static Surd sd_one_part(Rat pi, Int under, Rat coef) {
    Parts p = {0};
    put_part(&p, (SurdPart){pi, under, coef});
    return clean(p);
}

Surd sd_rat(Rat q) { return sd_one_part(q_of(0), in_of(1), q); }
bool sd_plain(Surd s) { return !s.n || (s.n == 1 && q_zero(s.at[0].pi) && in_is(s.at[0].under, 1)); }
Rat sd_value(Surd s) { return s.n ? s.at[0].coef : q_of(0); }

bool sd_eq(Surd one, Surd two) {
    if (one.n != two.n) return false;
    for (int i = 0; i < one.n; i++)
        if (key_cmp(&one.at[i], &two.at[i]) || !q_eq(one.at[i].coef, two.at[i].coef)) return false;
    return true;
}

Surd sd_plus(Surd one, Surd two) {
    Parts p = {0};
    for (int i = 0; i < one.n; i++) put_part(&p, one.at[i]);
    for (int i = 0; i < two.n; i++) put_part(&p, two.at[i]);
    return clean(p);
}

Surd sd_times(Surd one, Surd two) {
    Parts p = {0};
    for (int i = 0; i < one.n; i++)
        for (int k = 0; k < two.n; k++) {
            const SurdPart *a = &one.at[i], *b = &two.at[k];
            Int both = in_gcd(a->under, b->under);                 /* √6 × √10 = 2 × √15 */
            Int under = in_div(in_mul(a->under, b->under), in_mul(both, both));
            put_part(&p, (SurdPart){q_add(a->pi, b->pi), under, q_mul(q_mul(a->coef, b->coef), q_int(both))});
        }
    return clean(p);
}

Surd sd_neg(Surd s) { return sd_times(s, sd_rat(q_of(-1))); }

Surd sd_power(Surd base, Int times) {
    if (base.n == 1) {
        const SurdPart *a = &base.at[0];
        bool unit = (in_is(a->coef.num, 1) || in_is(a->coef.num, -1)) && in_is(a->coef.den, 1) && in_is(a->under, 1);
        if (!unit) {
            size_t bits = in_bits(a->coef.num), other = in_bits(a->coef.den), under = in_bits(a->under);
            if (other > bits) bits = other;
            if (under > bits) bits = under;
            Int size = in_mul(in_of((long long)bits), times);
            if (g_limits.power_bits && in_cmp(size, in_of(g_limits.power_bits)) > 0) {
                lim_hit(LIM_POWER);
                no_answer();
            }
            if (base_limit && in_cmp(size, in_of((long long)(base_limit / 4))) > 0) trap_limit(LIM_MEMORY);
        }
    }
    Surd found = sd_rat(q_of(1));
    long steps = 0;
    while (in_sign(times)) {
        if (in_mod(times, in_of(2)).v) found = sd_times(found, base);
        times = in_div(times, in_of(2));
        if (in_sign(times)) base = sd_times(base, base);
        if (++steps > 100000) trap_limit(LIM_MEMORY);
    }
    return found;
}

/* ---------------- جذر */
static void square_out(Int number, Int *out, Int *under) {
    Int o = in_of(1), u = in_of(1);
    long long factor = 2;
    while ((!g_limits.factor_trial || factor <= g_limits.factor_trial)
           && in_cmp(in_mul(in_of(factor), in_of(factor)), number) <= 0) {
        Int f = in_of(factor), square = in_mul(f, f);
        while (!in_sign(in_mod(number, square))) {
            number = in_div(number, square);
            o = in_mul(o, f);
        }
        if (!in_sign(in_mod(number, f))) {
            number = in_div(number, f);
            u = in_mul(u, f);
        }
        factor++;
        if (!(factor & 0xFFFF)) DEEP();
    }
    Int whole = in_isqrt(number);
    if (!in_cmp(in_mul(whole, whole), number)) {
        *out = in_mul(o, whole);
        *under = u;
        return;
    }
    if (g_limits.factor_rest && in_cmp(number, in_of(g_limits.factor_rest)) >= 0) {
        lim_hit(LIM_FACTOR);
        no_answer();
    }
    *out = o;
    *under = in_mul(u, number);
}

Surd sd_root(Surd a) {
    if (!a.n) return a;
    if (a.n > 1) no_answer();
    SurdPart p = a.at[0];
    if (!in_is(p.under, 1) || q_sign(p.coef) < 0 || !q_whole(p.pi)) no_answer();
    Int out, under;
    square_out(in_mul(p.coef.num, p.coef.den), &out, &under);          /* √(2/3) = √6 ÷ 3 */
    return sd_one_part(q_div(p.pi, q_of(2)), under, q_make(out, p.coef.den));
}

static Int first_factor(Int number) {
    Int top = in_isqrt(number);
    for (long long f = 2; in_cmp(in_of(f), top) <= 0; f++)
        if (!in_sign(in_mod(number, in_of(f)))) return in_of(f);
    return number;
}

Surd sd_under_one(Surd a) {
    DEEP();
    if (!a.n) no_answer();
    for (int i = 1; i < a.n; i++)
        if (!q_eq(a.at[i].pi, a.at[0].pi)) no_answer();
    if (a.n == 1)
        return sd_one_part(q_neg(a.at[0].pi), a.at[0].under, q_div(q_of(1), q_mul(a.at[0].coef, q_int(a.at[0].under))));
    Int biggest = a.at[0].under;
    for (int i = 1; i < a.n; i++)
        if (in_cmp(a.at[i].under, biggest) > 0) biggest = a.at[i].under;
    Int prime = first_factor(biggest);
    Parts p = {0};
    for (int i = 0; i < a.n; i++) {
        SurdPart x = a.at[i];
        if (!in_sign(in_mod(x.under, prime))) x.coef = q_neg(x.coef);
        put_part(&p, x);
    }
    Surd other = {p.at, p.n};
    return sd_times(other, sd_under_one(sd_times(a, other)));
}

/* ---------------- درخت سے جواب */
Surd ar_one(Amount a) {
    if (a.list) no_answer();
    return a.one;
}

static Amount of_one(Surd s) { return (Amount){false, 0, NULL, s}; }

static Amount list_of(int n) {
    Amount a = {true, n, arena_alloc(&num_arena, (size_t)(n + 1) * sizeof(Amount)), {0}};
    return a;
}

static Amount added(Amount one, Amount two) {
    if (one.list && two.list && one.n == two.n) {
        Amount out = list_of(one.n);
        for (int i = 0; i < one.n; i++) out.item[i] = of_one(sd_plus(ar_one(one.item[i]), ar_one(two.item[i])));
        return out;
    }
    return of_one(sd_plus(ar_one(one), ar_one(two)));
}

static Amount scaled(Amount one, Amount many) {
    Surd by = ar_one(many);
    if (!one.list) return of_one(sd_times(one.one, by));
    Amount out = list_of(one.n);
    for (int i = 0; i < one.n; i++) out.item[i] = of_one(sd_times(ar_one(one.item[i]), by));
    return out;
}

static Int exponent(const char *digits) {
    size_t n = strlen(digits);
    if (!n || strspn(digits, "0123456789") != n) no_answer();
    return in_parse(digits, n);
}

static Rat *counted_before(Term *t);
static void count_keep(Term *t, Amount a);

Amount ar_count(Term *t) {
    DEEP();
    if (t->uncounted) no_answer();
    switch (t->tag) {
    case X_NUMBER: {
        if (g_limits.digits && strlen(t->s) > (size_t)(4 * g_limits.digits)) { lim_hit(LIM_DIGITS); no_answer(); }
        Rat q;
        if (!q_parse(t->s, &q)) no_answer();
        return of_one(sd_rat(q));
    }
    case X_PI: return of_one(sd_one_part(q_of(1), in_of(1), q_of(1)));
    case X_LISTED: {
        Amount out = list_of(t->n);
        for (int i = 0; i < t->n; i++) out.item[i] = ar_count(t->kids[i]);
        return out;
    }
    case X_NEGATIVE: return scaled(ar_count(t->kids[0]), of_one(sd_rat(q_of(-1))));
    case X_ROOT: return of_one(sd_root(ar_one(ar_count(t->kids[0]))));
    case X_ARITHMETIC: {
        /* لمبی زنجیر کا ہر اندرونی حصہ ایک ہی بار گنا جائے، ورنہ وقت اور جگہ مربع میں بڑھتے ہیں */
        Rat *known = counted_before(t);
        if (known) return of_one(sd_rat(*known));
        Amount out;
        if (!strcmp(t->s, "^") && t->kids[1]->tag == X_NUMBER) {
            Surd base = ar_one(ar_count(t->kids[0]));
            out = of_one(sd_power(base, exponent(t->kids[1]->s)));
        } else {
            Amount left = ar_count(t->kids[0]), right = ar_count(t->kids[1]);
            if (!strcmp(t->s, "+")) out = added(left, right);
            else if (!strcmp(t->s, "−")) out = added(left, scaled(right, of_one(sd_rat(q_of(-1)))));
            else if (!strcmp(t->s, "÷")) out = scaled(left, of_one(sd_under_one(ar_one(right))));
            else if (!strcmp(t->s, "×")) out = right.list ? scaled(right, left) : scaled(left, right);
            else no_answer();
        }
        count_keep(t, out);
        return out;
    }
    default: no_answer();
    }
}

/* ---------------- π اور دو عددوں کے بیچ */
static Int ten_to(long places) { return in_pow(in_of(10), places); }

static Int arctan(Int size, long long under) {
    Int found = in_of(0), piece = in_div(size, in_of(under)), square = in_mul(in_of(under), in_of(under));
    for (long long step = 0; in_sign(piece); step++) {
        Int term = in_div(piece, in_of(2 * step + 1));
        found = step & 1 ? in_sub(found, term) : in_add(found, term);
        piece = in_div(piece, square);
    }
    return found;
}

static Int pi_digits(long places) {
    Int size = ten_to(places + 10);
    return in_div(in_sub(in_mul(in_of(16), arctan(size, 5)), in_mul(in_of(4), arctan(size, 239))), ten_to(10));
}

static void size_between(Rat pies, Int under, long places, Rat *low, Rat *high) {
    Int ten = ten_to(places), square = in_mul(under, in_mul(ten, ten)), down = in_isqrt(square);
    *low = q_make(down, ten);
    *high = q_make(in_add(down, in_of(in_cmp(in_mul(down, down), square) != 0)), ten);
    if (!q_zero(pies)) {
        Int digits = pi_digits(places);
        Rat small = q_make(digits, ten), big = q_make(in_add(digits, in_of(1)), ten);
        if (in_is(pies.den, 2)) {               /* π^(3/2) = π × √π */
            Int half = in_isqrt(pi_digits(2 * places));
            *low = q_mul(*low, q_make(half, ten));
            *high = q_mul(*high, q_make(in_add(half, in_of(1)), ten));
        }
        Int times = q_floor(pies);
        if (times.b) trap_limit(LIM_MEMORY);
        *low = q_mul(*low, q_pow(times.v > 0 ? small : big, times.v));
        *high = q_mul(*high, q_pow(times.v > 0 ? big : small, times.v));
    }
}

void sd_between(Surd s, long places, Rat *low, Rat *high) {
    *low = *high = q_of(0);
    for (int i = 0; i < s.n; i++) {
        Rat a, b;
        size_between(s.at[i].pi, s.at[i].under, places, &a, &b);
        a = q_mul(s.at[i].coef, a);
        b = q_mul(s.at[i].coef, b);
        bool order = q_cmp(a, b) <= 0;
        *low = q_add(*low, order ? a : b);
        *high = q_add(*high, order ? b : a);
    }
}

bool sd_positive(Surd s) {
    if (sd_plain(s)) return q_sign(sd_value(s)) > 0;
    for (long places = 20; s.n; places *= 2) {
        if (places > 1000000) trap_limit(LIM_MEMORY);
        Rat low, high;
        sd_between(s, places, &low, &high);
        if (q_sign(low) > 0 || q_sign(high) < 0) return q_sign(low) > 0;
    }
    return false;
}

bool ar_exact(Term *term, Rat *out) {
    volatile bool good = false;
    Trap t;
    if (TRY(t, TRAP_NOANSWER)) {
        Surd s = ar_one(ar_count(term));
        if (sd_plain(s)) { *out = sd_value(s); good = true; }
        trap_pop(&t);
        return good;
    }
    return false;
}

static const char *point(Arena *a, Int digits, long places) {
    const char *text = in_text(&scratch, digits);
    if (!places) return arena_strn(a, text, strlen(text));
    size_t n = strlen(text);
    Str s = {.a = &scratch};
    for (size_t i = n; i < (size_t)places + 1; i++) str_add(&s, "0");
    str_add(&s, text);
    Str out = {.a = &scratch};
    str_addn(&out, s.s, s.len - (size_t)places);
    str_add(&out, ".");
    str_add(&out, s.s + s.len - places);
    str_free(&s);
    return str_done(&out, a);
}

const char *ar_written(Arena *a, Rat value) {
    const char *sign = q_sign(value) < 0 ? "−" : "";
    Int top = in_abs(value.num), bottom = value.den, rest = bottom;
    long places = 0;
    for (int prime = 2; prime <= 5; prime += 3) {
        long power = 0;
        while (!in_sign(in_mod(rest, in_of(prime)))) {
            rest = in_div(rest, in_of(prime));
            power++;
        }
        if (power > places) places = power;
    }
    if (in_cmp(rest, in_of(1)) > 0)
        return arena_printf(a, "%s%s/%s", sign, in_text(&scratch, top), in_text(&scratch, bottom));
    return arena_printf(a, "%s%s", sign, point(&scratch, in_div(in_mul(top, ten_to(places)), bottom), places));
}

static Term *number_leaf(Rat q) { return x_leaf(X_NUMBER, ar_written(&scratch, q)); }
static Term *int_leaf(Int v) { return x_leaf(X_NUMBER, in_text(&scratch, v)); }
static Term *pi_term(void) { return x_leaf(X_PI, ""); }

static Term *pi_power(Int times) {
    return in_is(times, 1) ? pi_term() : x_arithmetic("^", pi_term(), int_leaf(times));
}

Term *ar_surd_term(Surd s) {
    if (sd_plain(s)) return number_leaf(sd_value(s));
    Int bottom = in_of(1);
    for (int i = 0; i < s.n; i++)
        bottom = in_mul(in_div(bottom, in_gcd(bottom, s.at[i].coef.den)), s.at[i].coef.den);
    Term *term = NULL;
    for (int i = 0; i < s.n; i++) {
        SurdPart p = s.at[i];
        Int many = q_floor(q_mul(p.coef, q_int(bottom)));
        Int size = term ? in_abs(many) : many;
        Int times = q_floor(p.pi);
        bool half = in_is(p.pi.den, 2);
        Term *pieces[3];
        int n = 0;
        if (!in_is(p.under, 1)) pieces[n++] = x_one(X_ROOT, int_leaf(p.under));
        if (in_sign(times) > 0) pieces[n++] = pi_power(times);
        if (half) pieces[n++] = x_one(X_ROOT, pi_term());
        Term *piece;
        if (!n) piece = number_leaf(q_int(size));
        else {
            piece = pieces[0];
            if (in_is(size, -1)) piece = x_one(X_NEGATIVE, piece);
            else if (!in_is(size, 1)) piece = x_arithmetic("×", number_leaf(q_int(size)), piece);
            for (int k = 1; k < n; k++) piece = x_arithmetic("×", piece, pieces[k]);
        }
        if (in_sign(times) < 0) {               /* 1 ÷ (2 × π) */
            Term *under = pi_power(in_neg(times));
            if (s.n == 1 && !in_is(bottom, 1)) {
                under = x_arithmetic("×", int_leaf(bottom), under);
                bottom = in_of(1);
            }
            piece = x_arithmetic("÷", piece, under);
        }
        term = term ? x_arithmetic(in_sign(many) > 0 ? "+" : "−", term, piece) : piece;
    }
    return in_is(bottom, 1) ? term : x_arithmetic("÷", term, int_leaf(bottom));
}

Term *ar_number(Amount a) {
    DEEP();
    if (!a.list) return ar_surd_term(a.one);
    Term **parts = arena_alloc(&scratch, (size_t)(a.n + 1) * sizeof *parts);
    for (int i = 0; i < a.n; i++) parts[i] = ar_number(a.item[i]);
    return term_new(X_LISTED, "", NULL, false, a.n, parts);
}

const char *ar_near(Arena *a, Term *term) {
    DEEP();
    if (term->tag == X_LISTED) {
        const char **parts = arena_alloc(&scratch, (size_t)(term->n + 1) * sizeof *parts);
        bool any = false;
        for (int i = 0; i < term->n; i++) {
            parts[i] = ar_near(&scratch, term->kids[i]);
            any |= parts[i] != NULL;
        }
        if (!any) return NULL;
        Str s = {.a = &scratch};
        str_add(&s, "(");
        for (int i = 0; i < term->n; i++) {
            if (i) str_add(&s, "، ");
            str_add(&s, parts[i] ? parts[i] : term_text(&scratch, term->kids[i]));
        }
        str_add(&s, ")");
        return str_done(&s, a);
    }
    if (term->tag == X_NUMBER && !strchr(term->s, '/')) {
        const char *dot = strchr(term->s, '.');
        if (!dot || strlen(dot + 1) <= SHORT) return NULL;
    }
    Surd answer = ar_one(ar_count(term));
    if (!answer.n) return NULL;
    long more = 20, places = 4;
    Rat low, high;
    sd_between(answer, more, &low, &high);
    Rat size = q_abs(low);
    while (q_cmp(q_mul(size, q_int(ten_to(places))), q_of(1000)) < 0) {
        places++;
        if (places > 100000) return NULL;
    }
    for (;;) {                  /* جذر ہو تو دونوں سرے ایک ہی ہندسوں پر آئیں تبھی ہندسے پکے ہیں */
        sd_between(answer, places + more, &low, &high);
        Int ends[2];
        Rat both[2] = {low, high};
        for (int i = 0; i < 2; i++) {
            Rat v = q_add(q_mul(q_abs(both[i]), q_int(in_mul(ten_to(places), in_of(2)))), q_of(1));
            ends[i] = in_div(q_floor(v), in_of(2));
        }
        if (!in_cmp(ends[0], ends[1])) {
            const char *text = point(&scratch, ends[0], places);
            size_t n = strlen(text);
            if (strchr(text, '.')) {
                while (n && text[n - 1] == '0') n--;
                if (n && text[n - 1] == '.') n--;
            }
            return arena_printf(a, "%s%.*s", sd_positive(answer) ? "" : "−", (int)n, text);
        }
        more *= 2;
        if (more > 1000000) trap_limit(LIM_MEMORY);
    }
}

const char *ar_near_between(Arena *a, Term *low, Term *high) {
    Rat x, y;
    bool first = ar_exact(low, &x), second = ar_exact(high, &y);
    if (!first || !second || q_cmp(q_sub(y, x), q_frac(1, 1000000)) > 0) return NULL;
    Rat middle = q_mul(q_div(q_add(x, y), q_of(2)), q_of(10000));
    Int q, r;
    in_divmod(middle.num, middle.den, &q, &r);             /* آدھا ہو تو جفت کی طرف */
    int c = in_cmp(in_mul(r, in_of(2)), middle.den);
    if (c > 0 || (!c && in_sign(in_mod(q, in_of(2))))) q = in_add(q, in_of(1));
    const char *text = ar_written(&scratch, q_make(q, in_of(10000)));
    return arena_strn(a, text, strlen(text));
}

const char *ar_with_near(Arena *a, Term *term) {
    const char *about = ar_near(&scratch, term), *text = term_text(&scratch, term);
    return about ? arena_printf(a, "%s (تقریباً %s)", text, about) : arena_strn(a, text, strlen(text));
}

/* ---------------- calc: جواب ایک ہی مقرر شکل میں، ایک بار گنا ہوا */
static TMap memo, small_counts;      /* small_counts: چھوٹے ناطق جواب، کوئی نئی بات بنائے بغیر */
static Term **none_mark;
static Arena memo_arena;
extern size_t terms_epoch;

static TMap *memo_table(void) {
    static size_t seen = (size_t)-1;
    if (seen != terms_epoch) {
        arena_reset(&memo_arena);
        tm_init(&memo, &memo_arena);
        tm_init(&small_counts, &memo_arena);
        none_mark = arena_alloc(&memo_arena, sizeof *none_mark);
        seen = terms_epoch;
    }
    return &memo;
}

static Rat *counted_before(Term *t) { memo_table(); return tm_get(&small_counts, t); }

static void count_keep(Term *t, Amount a) {
    if (a.list || !sd_plain(a.one)) return;
    Rat value = sd_value(a.one);
    if (value.num.b || value.den.b) return;                 /* بڑا عدد num_arena میں ہے، رکھا نہیں جا سکتا */
    Rat *kept = arena_alloc(&memo_arena, sizeof *kept);
    *kept = value;
    memo_table();
    tm_put(&small_counts, t, kept);
}

Term *ar_plain_calc(Term *asked) {
    TMap *m = memo_table();
    void *found = tm_get(m, asked);
    if (found) return found == (void *)none_mark ? NULL : found;
    Term *volatile answer = NULL;
    volatile bool keep_it = true;
    Trap t;
    if (TRY(t, TRAP_NOANSWER | TRAP_LIMIT)) {
        answer = ar_number(ar_count(asked));
        trap_pop(&t);
    } else {
        trap_pass_memory(&t);
        if (t.kind == TRAP_DEPTH) trap_again(&t);
        if (t.kind == TRAP_LIMIT) keep_it = false;
    }
    if (keep_it) tm_put(m, asked, answer ? (void *)answer : (void *)none_mark);
    return answer;
}

Term *ar_calc(Calc *c, Term *term) { (void)c; return ar_plain_calc(term); }

Tri ar_less(Calc *c, Term *small, Term *big) {
    (void)c;
    volatile Tri answer = TV_UNKNOWN;
    Trap t;
    if (TRY(t, TRAP_NOANSWER)) {
        Surd x = ar_one(ar_count(small)), y = ar_one(ar_count(big));
        answer = sd_positive(sd_plus(y, sd_neg(x))) ? TV_TRUE : TV_FALSE;
        trap_pop(&t);
    }
    return answer;
}

/* بات Kernel کی شکل میں، اور منفی عدد ایک ہی عدد */
static Term *tidy_swap(void *ctx, Term *part, int depth) {
    (void)ctx; (void)depth;
    if (part->tag == X_NEGATIVE) {
        Term *inner = sh_change(part->kids[0], tidy_swap, NULL, 0);
        if (inner->tag == X_NUMBER) return ar_plain_calc(x_one(X_NEGATIVE, inner));
    }
    return part->tag == X_NUMBER ? ar_plain_calc(part) : NULL;
}

Term *ar_tidy(Term *node) { return sh_change(sh_nameless(node), tidy_swap, NULL, 0); }
