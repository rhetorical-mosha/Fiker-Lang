/* فکر لینگ کا Lexer: لکھی ہوئی عبارت کو ٹوکنوں میں بدلتا ہے۔ */
#ifndef FIKER_LEXER_H
#define FIKER_LEXER_H
#include "base.h"

#define ZABAR 0x064Eu
#define ZER 0x0650u
#define PESH 0x064Fu
#define SAKIN 0x0652u
#define TANWIN_ZABAR 0x064Bu
#define TANWIN_ZER 0x064Du
#define TANWIN_PESH 0x064Cu
#define HAMZA_LETTER 0x0621u
#define ALIF_LETTER 0x0627u

typedef enum { T_KEYWORD, T_WORD, T_LETTER, T_INDIVIDUAL, T_NUMBER, T_POWER, T_SYMBOL, T_END_LINE, T_END_FILE } TokKind;

typedef struct {
    TokKind kind;
    const char *text;           /* جیسا لکھا گیا تھا */
    const char *value;          /* ایک شکل میں لائے ہوئے حروف، عدد، یا خاص لفظ اور نشان کا نام */
    const uint32_t *marks;      /* ہر حرف کا اعراب، نہ لکھا ہو تو 0 */
    int nmarks, line, column;
} Token;

typedef struct { Token *tokens; int ntokens; Error *errors; int nerrors; } Lexed;

/* source: UTF-8۔ لکھائی arena میں بنتی ہے؛ ٹوکنوں کی فہرست tokens_done() یا اگلے tokenize() تک رہتی ہے */
Lexed tokenize(Arena *a, const char *source, size_t len);
void tokens_done(void);
uint32_t token_last_mark(const Token *t);
const char *mark_name(uint32_t mark);
void lexer_show(Str *out, const char *source, size_t len);
#endif
