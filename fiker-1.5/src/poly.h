/* کثیر رقمی اور موازنے (kernel.py) */
#ifndef FIKER_POLY_H
#define FIKER_POLY_H
#include "arith.h"

/* حرف: c کانسٹنٹ، i فرد، v «ہر» والا، w «بعض» والا */
typedef struct Letter { char kind; const char *name; long num; int id; } Letter;
typedef struct { Letter *letter; int power; } Factor;
typedef struct Mono { int n, degree; Factor f[]; } Mono;           /* ایک جیسی ضرب کا ایک ہی پتا */
typedef struct { int n, cap; Mono **mono; Rat *coef; } Poly;       /* داخل ہونے کی ترتیب */

void pl_reset(void);                                                /* نیا پروگرام */
extern Arena poly_arena;
Letter *letter_named(char kind, const char *name);
Letter *letter_numbered(char kind, long num);
int letter_cmp(const Letter *a, const Letter *b);
Mono *mono_make(const Factor *f, int n);
int mono_cmp(const Mono *a, const Mono *b);

Poly pl_zero(void);
Poly pl_const(Rat value);
Poly pl_letter(Letter *letter, int power);
Poly pl_term(Mono *mono, Rat coef);
int pl_find(const Poly *p, const Mono *mono);                      /* نہ ہو تو -1 */
Rat pl_get(const Poly *p, const Mono *mono);
void pl_add_term(Poly *p, Mono *mono, Rat coef);                   /* صفر ہو تو بھی رہتا ہے */
Poly pl_combined(Poly one, Poly two, int sign);
Poly pl_scaled(Poly one, Rat by);
Poly pl_multiplied(Poly one, Poly two);                            /* TRAP_NOANSWER */
bool pl_eq(Poly one, Poly two);
Poly pl_sorted(Poly p);                                             /* مقرر ترتیب (frozen) */
void pl_key(Str *out, Poly p);                                      /* یاد رکھنے کی لکھائی */
bool pl_fixed(Poly p, Rat *value);                                  /* خالی عدد ہو تو */
int mono_power(const Mono *m, const Letter *letter);
bool pl_has_letter(const Poly *p, const Letter *letter);
typedef VEC(Letter *) LetterVec;
void pl_letters(const Poly *p, LetterVec *out);                    /* دہرائے بغیر */
bool lv_has(const LetterVec *v, const Letter *l);
Poly pl_polynomial(Term *term);                                     /* TRAP_NOANSWER */
Poly pl_put_value(Poly p, Letter *letter, Poly value);

typedef enum { S_LT, S_LE, S_EQ, S_NE, S_GE, S_GT } Sign;
typedef struct { Sign sign; Poly poly; } Sum;
typedef VEC(Sum) SumVec;

int pl_side_of(Rat whole, Rat many, Rat gap);
bool pl_can_hold(const Sum *sums, int n);                           /* TRAP_TOOMANY */
bool pl_one_letter_holds(const Sum *sums, int n, Letter *letter);
bool pl_can_hold_multiplied(const Sum *sums, int n);                /* TRAP_TOOMANY، TRAP_NOANSWER */
#endif
