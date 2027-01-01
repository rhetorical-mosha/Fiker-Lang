/* بالکل درست عدد: int64 میں سما جائے تو C کا اپنا حساب، ورنہ بڑا عدد۔ Python کے int اور Fraction کی جگہ۔ */
#ifndef FIKER_NUM_H
#define FIKER_NUM_H
#include "base.h"

typedef struct Big Big;
typedef struct { long long v; const Big *b; } Int;      /* b خالی ہو تو v ہی عدد ہے */
typedef struct { Int num, den; } Rat;                   /* den ہمیشہ مثبت، مختصر کی ہوئی */
extern Arena num_arena;

static inline Int in_of(long long v) { return (Int){v, NULL}; }
static inline int in_sign(Int a);
int in_sign_big(Int a);
static inline int in_sign(Int a) { return a.b ? in_sign_big(a) : (a.v > 0) - (a.v < 0); }
Int in_add(Int a, Int b);
Int in_sub(Int a, Int b);
Int in_mul(Int a, Int b);
Int in_neg(Int a);
Int in_abs(Int a);
void in_divmod(Int a, Int b, Int *q, Int *r);           /* Python جیسا: نیچے کی طرف گول */
Int in_div(Int a, Int b);
Int in_mod(Int a, Int b);
Int in_gcd(Int a, Int b);
Int in_isqrt(Int a);
Int in_pow(Int a, long long n);
int in_cmp(Int a, Int b);
size_t in_bits(Int a);
static inline bool in_is(Int a, long long v) { return !a.b && a.v == v; }
Int in_parse(const char *digits, size_t n);             /* صرف ہندسے */
const char *in_text(Arena *a, Int value);               /* منفی ہو تو «-» کے ساتھ */

Rat q_of(long long v);
Rat q_int(Int v);
Rat q_make(Int num, Int den);
Rat q_frac(long long num, long long den);
Rat q_add(Rat a, Rat b);
Rat q_sub(Rat a, Rat b);
Rat q_mul(Rat a, Rat b);
Rat q_div(Rat a, Rat b);                                /* b صفر نہ ہو */
Rat q_neg(Rat a);
Rat q_abs(Rat a);
int q_cmp(Rat a, Rat b);
static inline bool q_eq(Rat a, Rat b) { return q_cmp(a, b) == 0; }
static inline int q_sign(Rat a) { return in_sign(a.num); }
static inline bool q_zero(Rat a) { return !in_sign(a.num); }
static inline bool q_whole(Rat a) { return in_is(a.den, 1); }
Int q_floor(Rat a);
Rat q_pow(Rat a, long long n);                          /* n منفی بھی */
bool q_parse(const char *text, Rat *out);               /* «−3», «3.5», «10/3» */
const char *q_text(Arena *a, Rat value);                /* Python کا str(Fraction): «-1/2» */
#endif
