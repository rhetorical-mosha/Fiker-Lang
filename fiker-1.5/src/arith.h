/* حساب: عدد، جذر اور π۔ kernel.py کا «عدد» والا حصہ */
#ifndef FIKER_ARITH_H
#define FIKER_ARITH_H
#include "kernel.h"
#include "num.h"

typedef struct { Rat pi; Int under; Rat coef; } SurdPart;      /* coef × π^pi × √under */
typedef struct { SurdPart *at; int n; } Surd;                  /* (pi, under) سے ترتیب؛ n=0 → صفر */
typedef struct Amount Amount;
struct Amount { bool list; int n; Amount *item; Surd one; };

extern const char *const SHORT_NO_NUMBER;                      /* «کوئی عدد نہیں» */

Surd sd_rat(Rat q);                 /* صفر ہو تو خالی */
bool sd_plain(Surd s);              /* نہ π، نہ جذر */
Rat sd_value(Surd s);               /* sd_plain ہو تو */
Surd sd_plus(Surd one, Surd two);
Surd sd_times(Surd one, Surd two);
Surd sd_neg(Surd s);
Surd sd_power(Surd base, Int times);
Surd sd_under_one(Surd s);
Surd sd_root(Surd s);                           /* TRAP_NOANSWER */
bool sd_eq(Surd one, Surd two);

Amount ar_count(Term *term);                    /* TRAP_NOANSWER */
Surd ar_one(Amount a);                          /* فہرست ہو تو TRAP_NOANSWER */
bool sd_positive(Surd s);
void sd_between(Surd s, long places, Rat *low, Rat *high);
bool ar_exact(Term *term, Rat *out);
const char *ar_written(Arena *a, Rat value);    /* 8، −3، 3.5، 10/3 */
Term *ar_number(Amount a);
Term *ar_surd_term(Surd s);
const char *ar_near(Arena *a, Term *term);      /* TRAP_NOANSWER؛ تقریبی کی ضرورت نہ ہو تو NULL */
const char *ar_near_between(Arena *a, Term *low, Term *high);
const char *ar_with_near(Arena *a, Term *term);
Term *ar_tidy(Term *node);
Term *ar_plain_calc(Term *asked);               /* kernel.calc: جواب نہ ہو تو NULL */

typedef struct { Term *amount, *dims; } Measured;
struct Calc {
    struct Judge *court;                        /* اکائیاں جاننے والا؛ خالی ہو تو صرف عدد */
    TMap found;                                 /* term → Measured */
};
#endif
