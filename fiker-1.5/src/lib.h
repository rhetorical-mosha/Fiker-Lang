/* لائبریری (algebra.so) یہ چیز «fiker_library» کے نام سے دیتی ہے */
#ifndef FIKER_LIB_H
#define FIKER_LIB_H
#include "kernel.h"

typedef struct { const char *title, *text; } LawText;
typedef struct {
    const char *name;
    const LawText *laws;
    int nlaws;
    const char *(*make_law)(const char *title);             /* مانگنے پر بننے والا قانون، یا NULL */
    void (*help)(Book *book, const TMap *known, Term *goal, IntVec *out);
    const char *(*reason)(Term *const *facts, int n, bool every);
} LibDef;
#endif
