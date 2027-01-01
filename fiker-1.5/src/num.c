#include "num.h"

struct Big { int sign; size_t n; uint32_t d[]; };      /* d[0] سب سے چھوٹا ٹکڑا */
Arena num_arena;

typedef struct { int sign; size_t n; const uint32_t *d; uint32_t small[2]; } View;

static void view(Int a, View *v) {
    if (a.b) { v->sign = a.b->sign; v->n = a.b->n; v->d = a.b->d; return; }
    unsigned long long m = a.v < 0 ? 0ull - (unsigned long long)a.v : (unsigned long long)a.v;
    v->small[0] = (uint32_t)m;
    v->small[1] = (uint32_t)(m >> 32);
    v->sign = (a.v > 0) - (a.v < 0);
    v->n = v->small[1] ? 2 : v->small[0] ? 1 : 0;
    v->d = v->small;
}

/* ٹکڑوں سے عدد: int64 میں سما جائے تو چھوٹا */
static Int make(int sign, const uint32_t *d, size_t n) {
    while (n && !d[n - 1]) n--;
    if (!n) return in_of(0);
    if (n <= 2) {
        unsigned long long m = d[0] | (n == 2 ? (unsigned long long)d[1] << 32 : 0);
        if (m <= (unsigned long long)INT64_MAX) return in_of(sign < 0 ? -(long long)m : (long long)m);
        if (sign < 0 && m == (unsigned long long)INT64_MAX + 1) return in_of(INT64_MIN);
    }
    Big *b = arena_alloc(&num_arena, sizeof *b + n * sizeof *b->d);
    b->sign = sign;
    b->n = n;
    memcpy(b->d, d, n * sizeof *d);
    return (Int){0, b};
}

/* حساب کے دوران کی عارضی جگہیں۔ ہر جگہ دوبارہ کام آتی ہے، اس لیے بیچ میں حد کی چھلانگ لگے تو بھی کچھ نہیں کھوتا۔
   0 اور 1 ایک عمل کی اپنی، 2 اور 3 وہ جو mag_divmod کے باہر زندہ رہتی ہیں */
static uint32_t *limbs(int slot, size_t n) {
    static uint32_t *pool[4];
    static size_t room[4];
    if (!n) n = 1;
    if (n > room[slot]) {
        uint32_t *p = realloc(pool[slot], n * sizeof *p);
        if (!p) base_no_memory();
        pool[slot] = p;
        room[slot] = n;
    }
    memset(pool[slot], 0, n * sizeof *pool[slot]);
    return pool[slot];
}

int in_sign_big(Int a) { return a.b->sign; }

static int mag_cmp(const uint32_t *a, size_t an, const uint32_t *b, size_t bn) {
    if (an != bn) return an < bn ? -1 : 1;
    for (size_t i = an; i-- > 0;)
        if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1;
    return 0;
}

static Int signed_add(const View *a, const View *b, int bsign) {
    if (!a->sign) return make(bsign, b->d, b->n);
    if (!bsign) return make(a->sign, a->d, a->n);
    size_t n = (a->n > b->n ? a->n : b->n) + 1;
    uint32_t *r = limbs(0, n);
    int sign = a->sign;
    if (a->sign == bsign) {
        uint64_t carry = 0;
        for (size_t i = 0; i < n; i++) {
            carry += (uint64_t)(i < a->n ? a->d[i] : 0) + (i < b->n ? b->d[i] : 0);
            r[i] = (uint32_t)carry;
            carry >>= 32;
        }
    } else {
        const View *big = a, *small = b;
        if (mag_cmp(a->d, a->n, b->d, b->n) < 0) { big = b; small = a; sign = bsign; }
        int64_t borrow = 0;
        for (size_t i = 0; i < big->n; i++) {
            int64_t v = (int64_t)big->d[i] - (i < small->n ? small->d[i] : 0) - borrow;
            borrow = v < 0;
            r[i] = (uint32_t)(v + (borrow ? (int64_t)1 << 32 : 0));
        }
    }
    Int out = make(sign, r, n);
    return out;
}

Int in_add(Int a, Int b) {
    long long r;
    if (!a.b && !b.b && !__builtin_add_overflow(a.v, b.v, &r)) return in_of(r);
    View x, y;
    view(a, &x); view(b, &y);
    return signed_add(&x, &y, y.sign);
}

Int in_sub(Int a, Int b) {
    long long r;
    if (!a.b && !b.b && !__builtin_sub_overflow(a.v, b.v, &r)) return in_of(r);
    View x, y;
    view(a, &x); view(b, &y);
    return signed_add(&x, &y, -y.sign);
}

Int in_neg(Int a) { return in_sub(in_of(0), a); }
Int in_abs(Int a) { return in_sign(a) < 0 ? in_neg(a) : a; }

Int in_mul(Int a, Int b) {
    long long r;
    if (!a.b && !b.b && !__builtin_mul_overflow(a.v, b.v, &r)) return in_of(r);
    View x, y;
    view(a, &x); view(b, &y);
    if (!x.sign || !y.sign) return in_of(0);
    size_t n = x.n + y.n;
    if (base_limit && n * 4 > base_limit / 4 && base_memory_hook) base_memory_hook();
    uint32_t *out = limbs(0, n);
    for (size_t i = 0; i < x.n; i++) {
        uint64_t carry = 0, m = x.d[i];
        for (size_t j = 0; j < y.n; j++) {
            carry += m * y.d[j] + out[i + j];
            out[i + j] = (uint32_t)carry;
            carry >>= 32;
        }
        out[i + y.n] = (uint32_t)carry;
    }
    Int result = make(x.sign * y.sign, out, n);
    return result;
}

/* Knuth کا الگورتھم D: q = u / v، r = باقی (دونوں مقدار) */
static void mag_divmod(const uint32_t *u, size_t un, const uint32_t *v, size_t vn, uint32_t *q, uint32_t *r) {
    if (mag_cmp(u, un, v, vn) < 0) { memcpy(r, u, un * sizeof *u); return; }
    if (vn == 1) {
        uint64_t rest = 0;
        for (size_t i = un; i-- > 0;) {
            uint64_t cur = rest << 32 | u[i];
            q[i] = (uint32_t)(cur / v[0]);
            rest = cur % v[0];
        }
        r[0] = (uint32_t)rest;
        return;
    }
    int s = __builtin_clz(v[vn - 1]);
    uint32_t *b = limbs(0, vn), *a = limbs(1, un + 1);
    for (size_t i = vn; i-- > 0;)
        b[i] = (v[i] << s) | (s && i ? (uint32_t)((uint64_t)v[i - 1] >> (32 - s)) : 0);
    a[un] = s ? (uint32_t)((uint64_t)u[un - 1] >> (32 - s)) : 0;
    for (size_t i = un; i-- > 0;)
        a[i] = (u[i] << s) | (s && i ? (uint32_t)((uint64_t)u[i - 1] >> (32 - s)) : 0);
    for (size_t j = un - vn + 1; j-- > 0;) {
        uint64_t top = (uint64_t)a[j + vn] << 32 | a[j + vn - 1];
        uint64_t guess = top / b[vn - 1], rest = top % b[vn - 1];
        while (guess >> 32 || guess * b[vn - 2] > (rest << 32 | a[j + vn - 2])) {
            guess--;
            rest += b[vn - 1];
            if (rest >> 32) break;
        }
        int64_t borrow = 0;
        uint64_t carry = 0;
        for (size_t i = 0; i < vn; i++) {
            carry += guess * b[i];
            int64_t t = (int64_t)a[i + j] - (uint32_t)carry - borrow;
            carry >>= 32;
            borrow = t < 0;
            a[i + j] = (uint32_t)t;
        }
        int64_t t = (int64_t)a[j + vn] - (int64_t)carry - borrow;
        a[j + vn] = (uint32_t)t;
        if (t < 0) {
            guess--;
            uint64_t c = 0;
            for (size_t i = 0; i < vn; i++) {
                c += (uint64_t)a[i + j] + b[i];
                a[i + j] = (uint32_t)c;
                c >>= 32;
            }
            a[j + vn] += (uint32_t)c;
        }
        q[j] = (uint32_t)guess;
    }
    for (size_t i = 0; i < vn; i++)
        r[i] = (a[i] >> s) | (s ? (uint32_t)((uint64_t)a[i + 1] << (32 - s)) : 0);
}

void in_divmod(Int a, Int b, Int *q, Int *r) {
    if (!a.b && !b.b && !(a.v == INT64_MIN && b.v == -1)) {
        long long d = a.v / b.v, m = a.v % b.v;
        if (m && (m < 0) != (b.v < 0)) { d--; m += b.v; }
        if (q) *q = in_of(d);
        if (r) *r = in_of(m);
        return;
    }
    View x, y;
    view(a, &x); view(b, &y);
    size_t n = x.n + 1;
    uint32_t *qd = limbs(2, n), *rd = limbs(3, (x.n > y.n ? x.n : y.n) + 1);
    mag_divmod(x.d, x.n, y.d, y.n, qd, rd);
    Int quotient = make(x.sign * y.sign, qd, n), rest = make(x.sign, rd, y.n > x.n ? x.n : y.n);
    if (in_sign(rest) && x.sign != y.sign) {
        quotient = in_sub(quotient, in_of(1));
        rest = in_add(rest, b);
    }
    if (q) *q = quotient;
    if (r) *r = rest;
}

Int in_div(Int a, Int b) { Int q; in_divmod(a, b, &q, NULL); return q; }
Int in_mod(Int a, Int b) { Int r; in_divmod(a, b, NULL, &r); return r; }

Int in_gcd(Int a, Int b) {
    a = in_abs(a);
    b = in_abs(b);
    while (a.b || b.b) {
        if (!in_sign(b)) return a;
        Int r = in_mod(a, b);
        a = b;
        b = r;
    }
    long long x = a.v, y = b.v;
    while (y) { long long t = x % y; x = y; y = t; }
    return in_of(x);
}

int in_cmp(Int a, Int b) {
    if (!a.b && !b.b) return (a.v > b.v) - (a.v < b.v);
    View x, y;
    view(a, &x); view(b, &y);
    if (x.sign != y.sign) return x.sign < y.sign ? -1 : 1;
    return mag_cmp(x.d, x.n, y.d, y.n) * (x.sign < 0 ? -1 : 1);
}

size_t in_bits(Int a) {
    View x;
    view(a, &x);
    return x.n ? (x.n - 1) * 32 + (size_t)(32 - __builtin_clz(x.d[x.n - 1])) : 0;
}

Int in_isqrt(Int a) {
    if (in_sign(a) <= 0) return in_of(0);
    size_t bits = in_bits(a);
    Int x = in_pow(in_of(2), (long long)(bits / 2 + 1));
    for (;;) {                  /* Newton: اوپر سے نیچے */
        Int next = in_div(in_add(x, in_div(a, x)), in_of(2));
        if (in_cmp(next, x) >= 0) return x;
        x = next;
    }
}

Int in_pow(Int a, long long n) {
    Int found = in_of(1);
    while (n) {
        if (n & 1) found = in_mul(found, a);
        n >>= 1;
        if (n) a = in_mul(a, a);
    }
    return found;
}

Int in_parse(const char *digits, size_t n) {
    Int out = in_of(0);
    for (size_t i = 0; i < n;) {
        size_t step = n - i < 18 ? n - i : 18;
        long long part = 0, ten = 1;
        for (size_t k = 0; k < step; k++, i++) {
            part = part * 10 + (digits[i] - '0');
            ten *= 10;
        }
        out = in_add(in_mul(out, in_of(ten)), in_of(part));
    }
    return out;
}

const char *in_text(Arena *a, Int value) {
    if (!value.b) return arena_printf(a, "%lld", value.v);
    size_t n = value.b->n, groups = 0;
    uint32_t *rest = limbs(0, n), *group = limbs(1, n * 2 + 1);
    memcpy(rest, value.b->d, n * sizeof *rest);
    while (n) {
        uint64_t r = 0;
        for (size_t i = n; i-- > 0;) {
            uint64_t cur = r << 32 | rest[i];
            rest[i] = (uint32_t)(cur / 1000000000u);
            r = cur % 1000000000u;
        }
        group[groups++] = (uint32_t)r;
        while (n && !rest[n - 1]) n--;
    }
    char *out = arena_alloc(a, groups * 9 + 2), *p = out;
    if (value.b->sign < 0) *p++ = '-';
    p += sprintf(p, "%u", group[groups - 1]);
    for (size_t i = groups - 1; i-- > 0;) p += sprintf(p, "%09u", group[i]);
    return out;
}

/* ---------------- کسر */
Rat q_int(Int v) { return (Rat){v, in_of(1)}; }
Rat q_of(long long v) { return q_int(in_of(v)); }

Rat q_make(Int num, Int den) {
    if (in_sign(den) < 0) { num = in_neg(num); den = in_neg(den); }
    if (!in_is(den, 1)) {
        Int g = in_gcd(num, den);
        if (!in_is(g, 1) && in_sign(g)) { num = in_div(num, g); den = in_div(den, g); }
    }
    return (Rat){num, den};
}

Rat q_frac(long long num, long long den) { return q_make(in_of(num), in_of(den)); }

Rat q_add(Rat a, Rat b) {
    if (in_is(a.den, 1) && in_is(b.den, 1)) return q_int(in_add(a.num, b.num));
    return q_make(in_add(in_mul(a.num, b.den), in_mul(b.num, a.den)), in_mul(a.den, b.den));
}
Rat q_neg(Rat a) { return (Rat){in_neg(a.num), a.den}; }
Rat q_abs(Rat a) { return (Rat){in_abs(a.num), a.den}; }
Rat q_sub(Rat a, Rat b) { return q_add(a, q_neg(b)); }
Rat q_mul(Rat a, Rat b) {
    if (in_is(a.den, 1) && in_is(b.den, 1)) return q_int(in_mul(a.num, b.num));
    return q_make(in_mul(a.num, b.num), in_mul(a.den, b.den));
}
Rat q_div(Rat a, Rat b) { return q_make(in_mul(a.num, b.den), in_mul(a.den, b.num)); }

int q_cmp(Rat a, Rat b) {
    if (in_is(a.den, 1) && in_is(b.den, 1)) return in_cmp(a.num, b.num);
    return in_cmp(in_mul(a.num, b.den), in_mul(b.num, a.den));
}

Int q_floor(Rat a) { return in_div(a.num, a.den); }

Rat q_pow(Rat a, long long n) {
    if (n < 0) { a = q_make(a.den, a.num); n = -n; }
    return (Rat){in_pow(a.num, n), in_pow(a.den, n)};
}

bool q_parse(const char *text, Rat *out) {
    bool negative = false;
    if (!strncmp(text, "−", strlen("−"))) { negative = true; text += strlen("−"); }
    else if (*text == '-') { negative = true; text++; }
    size_t n = strspn(text, "0123456789");
    if (!n) return false;
    Int num = in_parse(text, n), den = in_of(1);
    text += n;
    if (*text == '.') {
        size_t m = strspn(++text, "0123456789");
        den = in_pow(in_of(10), (long long)m);
        num = in_add(in_mul(num, den), in_parse(text, m));
        text += m;
    } else if (*text == '/') {
        size_t m = strspn(++text, "0123456789");
        if (!m) return false;
        den = in_parse(text, m);
        text += m;
        if (!in_sign(den)) return false;
    }
    if (*text) return false;
    *out = q_make(negative ? in_neg(num) : num, den);
    return true;
}

const char *q_text(Arena *a, Rat v) {
    if (q_whole(v)) return in_text(a, v.num);
    return arena_printf(a, "%s/%s", in_text(a, v.num), in_text(a, v.den));
}
