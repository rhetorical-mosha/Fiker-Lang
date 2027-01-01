/* فکر لینگ کا Parser: ٹوکنوں سے ہر سطر کا درخت۔ */
#ifndef FIKER_PARSER_H
#define FIKER_PARSER_H
#include "lexer.h"

typedef enum {
    N_WORD, N_INDIVIDUAL, N_CONSTANT, N_VARIABLE, N_NUMBER, N_PI, N_LISTED, N_EVERY, N_SOMEOF, N_NONEOF,
    N_QUANTITY, N_NEGATIVE, N_ARITHMETIC, N_ROOT,
    N_IS, N_RELATION, N_EQUAL, N_COMPARE, N_IF, N_NOT, N_AND, N_OR, N_LIBRARYUSE,
    N_WORDDEF, N_RELATIONDEF, N_INTRODUCTION, N_UNITDEF, N_LIBRARYDEF, N_VALUEDEF,
    N_CLAIM, N_ASSUME, N_THEREFORE, N_QUESTION, N_VALUEQUESTION, N_WHAT, N_WHICH
} NType;

/* کہاں لکھا گیا تھا۔ برابری میں نہیں گنا جاتا */
typedef struct { const char *text; int line, column, piece; } Place;

typedef struct Node Node;
struct Node {
    NType type;
    bool denied;
    const char *s;              /* حروف، نام، ہندسے، نشان، جہت یا خالی جگہیں */
    const uint32_t *marks;      /* لفظ کے پہلے حرفوں کا اعراب */
    int nmarks, line, n;
    Node **kids;
    Node *every;                /* «كللُ عددٍ زوجٌ أوْ فردٌ» کا «كللُ عددٍ» */
    Place place;
};

typedef struct { Node **lines; int nlines; Error *errors; int nerrors; } Parsed;

/* words: لائبریریوں کے لفظ، قیمت (intptr_t) چیزوں کی گنتی */
Parsed parse(Arena *a, const char *source, size_t len, const Map *words);
bool node_same(const Node *one, const Node *two);
const char *parse_error_text(Arena *a, const Error *e);
void parser_show(Str *out, const char *source, size_t len);

#define CONSTANTS "ابجده"
#define VARIABLES "سصعشضغ"
bool letter_in(const char *letter, const char *letters);     /* ایک حرف ان میں ہے */
const char *spaced_letters(Arena *a, const char *letters);   /* «ا، ب، ج» */
#endif
