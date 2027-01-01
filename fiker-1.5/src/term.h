/* مرکز کی باتیں۔ ایک جیسی بات ایک ہی بار بنتی ہے، اس لیے برابری فوراً پتا چلتی ہے: one->same == two->same */
#ifndef FIKER_TERM_H
#define FIKER_TERM_H
#include "resolver.h"

typedef enum {
    /* چیزیں اور حساب */
    X_NAME, X_VARIABLE, X_CONSTANT, X_INDIVIDUAL, X_NUMBER, X_PI, X_LISTED, X_NEGATIVE, X_ROOT, X_ARITHMETIC,
    X_QUANTITY, X_WITNESS, X_BOUND, X_PLACE, X_TUPLE,
    /* باتیں */
    X_HOLDS, X_SAME, X_FORALL, X_NAND, X_NO, X_IFTHEN, X_BOTH, X_EITHER
} XTag;

typedef struct Term Term;
struct Term {
    XTag tag;
    bool flag;                  /* Holds: > سے لکھا گیا۔ Nand: أوْ سے بنا۔ برابری میں نہیں گنا جاتا */
    const char *s;              /* حرف، نام، ہندسے یا حساب کا نشان */
    Name *name;                 /* X_NAME اور X_HOLDS کا */
    Term *same;                 /* flag کے بغیر والی ایک ہی صورت */
    uint32_t id;                /* بننے کی ترتیب */
    uint32_t hash;
    int n, num;                 /* num: گنتی (X_BOUND) یا دنیا کی چیز (X_PLACE) */
    bool uncounted;             /* گنتی سب سے پہلے پتے پر ہی رک جاتی ہے */
    int loose;                  /* اندر کی سب سے باہر والی کھلی گنتی + 1؛ صفر: پوری بات */
    Term *kids[];
};

/* X_FORALL: kids[0] ویری ایبل، kids[1] بات۔ X_NAND: ایک یا دو */

Term *term_new(XTag tag, const char *s, Name *name, bool flag, int n, Term *const *kids);
void terms_reset(void);         /* نیا پروگرام شروع ہو تو */
extern Arena term_arena;

Term *x_leaf(XTag tag, const char *s);
Term *x_number(XTag tag, int num);
Term *x_name(Name *name);
Term *x_one(XTag tag, Term *kid);
Term *x_two(XTag tag, Term *one, Term *two);
Term *x_arithmetic(const char *sign, Term *left, Term *right);
Term *x_holds(Name *name, int n, Term *const *sides, bool turned);
Term *x_nand(Term *left, Term *right, bool either);     /* right خالی ہو تو «نہیں» */
extern Name LESS_NAME;                                  /* «<»، زبان کی اپنی نسبت */
Term *x_less(Term *small, Term *big, bool turned);
static inline bool x_is(const Term *a, const Term *b) { return a->same == b->same; }
static inline bool x_less_holds(const Term *t) { return t->tag == X_HOLDS && t->name == &LESS_NAME; }
static inline bool x_negation(const Term *t) { return t->tag == X_NAND && t->n == 1; }
Term *x_opposite(Term *node);
void x_together(Term *node, Vec *parts);                /* NAND کی نفی: دونوں باتیں الگ الگ */

/* دکھانا */
void say_term(Str *out, const Term *value);
const char *term_text(Arena *a, const Term *value);
void say_fact(Str *out, const Term *node, bool be_subjunctive);
const char *fact_text(Arena *a, const Term *node);
#endif
