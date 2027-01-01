/* فکر لینگ کا Resolver: ہر لفظ کو اس کی تعریف سے جوڑتا ہے اور ناموں کی فہرست بناتا ہے۔ */
#ifndef FIKER_RESOLVER_H
#define FIKER_RESOLVER_H
#include "parser.h"

typedef enum { J_KIND, J_RELATION, J_CONSTANT, J_INDIVIDUAL, J_MEASURE, J_UNIT, J_LIBRARY, J_NONE } Job;
extern const char *const JOB_NAMES[];

typedef struct Name Name;
struct Name {
    const char *text;
    Job job;
    int sides;                  /* نسبت کے فریق یا لائبریری کی خالی جگہیں */
    int line, defined;          /* defined: تعریف والی سطر، 0 ہو تو تعریف نہیں */
    Node *definition;
    Name **made_of;
    int nmade, introduced;
    const char *dimension;
    bool builtin, used;
};

typedef struct {
    Node **lines; int nlines;
    Name **names; int nnames;
    Error *errors; int nerrors;
    Map links;                  /* «سطر:ٹکڑا» سے Name */
} Resolved;

Resolved resolve(Arena *a, const char *source, size_t len, const Map *words);
Name *resolved_name(const Resolved *r, const Node *node);
void resolver_free(Resolved *r);
void resolver_describe(Str *out, const Name *name);    /* فہرست کی ایک سطر، آخر میں نئی سطر */
void resolver_show(Str *out, const char *source, size_t len);
#endif
