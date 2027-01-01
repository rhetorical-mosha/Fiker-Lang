/* فکر لینگ کا Elaborator: ہر سطر کا مطلب «ہر، نہیں، اگر تو» میں، پھر NAND کی شکل میں۔ */
#ifndef FIKER_ELABORATOR_H
#define FIKER_ELABORATOR_H
#include "term.h"

typedef enum {
    R_DEFINITION, R_VALUE, R_CLAIM, R_ASSUME, R_THEREFORE, R_QUESTION, R_ASK, R_INTRODUCTION, R_UNIT, R_LIBRARY
} Role;
extern const char *const ROLE_NAMES[];
typedef enum { ASK_PLAIN, ASK_WHAT, ASK_WHICH, ASK_WHY } Asks;     /* سوال کا لفظ۔ هلْ سادہ ؟ جیسا ہے */

typedef struct {
    int line;
    Role role;
    Term **facts, **gates;      /* ایک ہی ترتیب سے */
    int nfacts;
    Term **fixed;               /* فرضٌ اور إذنْ کے ویری ایبل */
    int nfixed;
    Term *asked;                /* قیمت کے سوال کا حساب، یا ما کی چیز، یا أيّ کا «نوع ÷ جنس» */
    Asks asks;
    const char *modality;
    Name *told, *unit_base;
    const char *unit_count;
} Meaning;

typedef struct {
    Meaning *lines; int nlines;
    Name **names; int nnames;
    Error *errors; int nerrors;
} Elaborated;

Elaborated elaborate(Arena *a, const char *source, size_t len, const Map *words);
void elaborator_show(Str *out, const char *source, size_t len);
#endif
