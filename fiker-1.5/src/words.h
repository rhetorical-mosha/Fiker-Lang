/* حساب کے لفظ: بگڑنے والا حساب، قسم (عدد یا جگہ)، نوع، افراد اور اکائیاں (kernel.py) */
#ifndef FIKER_WORDS_H
#define FIKER_WORDS_H
#include "poly.h"

typedef enum { R_DIV, R_SQRT, R_NUM, R_KIND } RiskWhy;
typedef struct { int line; Term *whole, *thing; RiskWhy why; } Risk;
typedef VEC(Risk) RiskVec;
void wo_risks(Arena *a, int line, Term *node, RiskVec *out);
bool wo_broken(const Risk *risk, Term *answer);

typedef Term *(*LightFn)(void *ctx, Term *term);
const char *wo_mixed(Term *node, LightFn lightest, void *ctx);      /* TRAP کے بغیر؛ ٹھیک ہو تو NULL */
bool wo_has_size(Term *term, LightFn lightest, void *ctx);          /* size(...) is not None؛ TRAP_MIXED */
const char *wo_no_worth(Term *thing);

/* ناپ، گنتی، مفہوم */
typedef struct { Name *unit; long long power; } Dim;
typedef struct { Name **at; int n; } NameSet;
typedef enum { W_MEASURE, W_GROUP, W_KINDS } WorthType;
typedef struct {
    WorthType type;
    Surd amount;                /* W_MEASURE */
    Dim *dims; int ndims;
    Name **kinds; Surd *counts; int ncounts;    /* W_GROUP، داخل ہونے کی ترتیب */
    NameSet parts;              /* W_KINDS */
} Worth;

extern Name EVERYTHING;
static inline bool wo_is_unit_job(const Name *n) { return n->job == J_UNIT || n->job == J_MEASURE; }
bool wo_has_names(Term *node);
bool wo_only_words(Term *fact);
const char *wo_bare_name(Arena *a, const Name *name);
int wo_joined(const Dim *one, int n, const Dim *two, int m, int sign, Dim *out);
bool wo_same_dims(const Dim *one, int n, const Dim *two, int m);
const char *wo_unit_text(Arena *a, const Dim *dims, int n);
#endif
