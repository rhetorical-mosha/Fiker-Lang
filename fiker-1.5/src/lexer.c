/* فکر لینگ کا Lexer

   لکھی ہوئی عبارت کو ٹوکنوں میں بدلتا ہے۔ جملے کا مطلب اور ترتیب Parser دیکھے گا۔ */
#include "lexer.h"
#include "core.h"
#include <setjmp.h>

#define TASHDID 0x0651u
#define KASHIDA 0x0640u
#define MAX_PIECE_MARKS (g_limits.piece_marks ? g_limits.piece_marks : LLONG_MAX)

static bool is_invisible(uint32_t c) {
    return (c >= 0x200B && c <= 0x200F) || (c >= 0x202A && c <= 0x202E) || (c >= 0x2066 && c <= 0x2069)
        || c == 0x061C || c == 0xFEFF || c == 0x00AD;
}

static bool is_mark(uint32_t c) { return (c >= 0x064B && c <= 0x0650) || c == SAKIN; }
static bool is_tanwin(uint32_t c) { return c >= TANWIN_ZABAR && c <= TANWIN_ZER; }

const char *mark_name(uint32_t mark) {
    switch (mark) {
    case ZABAR: return "زبر";
    case ZER: return "زیر";
    case PESH: return "پیش";
    case SAKIN: return "ساکن";
    case TANWIN_ZABAR: return "تنوین زبر";
    case TANWIN_ZER: return "تنوین زیر";
    case TANWIN_PESH: return "تنوین پیش";
    default: return "";
    }
}

/* عربی کے 29 حرف */
static bool is_letter(uint32_t c) {
    return c == 0x621 || c == 0x627 || c == 0x628 || (c >= 0x62A && c <= 0x63A) || (c >= 0x641 && c <= 0x648)
        || c == 0x64A;
}

/* ایک ہی حرف کی مختلف لکھائی */
static uint32_t same_letter(uint32_t c) {
    switch (c) {
    case 0x6A9: case 0x6AA: return 0x643;                       /* ک ڪ */
    case 0x6CC: return 0x64A;                                   /* ی */
    case 0x6C1: case 0x6BE: case 0x6D5: return 0x647;           /* ہ ھ ە */
    case 0x671: return ALIF_LETTER;                             /* ٱ */
    case 0x623: case 0x624: case 0x626: return HAMZA_LETTER;    /* أ ؤ ئ */
    case 0x629: case 0x6C3: return 0x62A;                       /* ة ۃ */
    default: return c;
    }
}

/* ---------------- خاص الفاظ: اندر کا اعراب، آخری اعراب (ANY ہو تو بدل سکتا ہے) */
#define ANY 1u
typedef struct { const char *letters, *name, *meaning, *spelling; uint32_t inner[2]; int ninner; uint32_t last; } Keyword;

static const Keyword KEYWORDS[] = {
    {"كلل", "EVERY", "ہر", "كللُ", {PESH, SAKIN}, 2, ANY},
    {"بعض", "SOME", "بعض", "بعضُ", {ZABAR, SAKIN}, 2, ANY},
    {"شيء", "THING", "چیز", "شيءٌ", {ZABAR, SAKIN}, 2, ANY},
    {"لا", "NOT", "نہیں", "لا", {ZABAR}, 1, 0},
    {"ءن", "IF", "اگر", "إنْ", {ZER}, 1, SAKIN},
    {"ف", "THEN", "تو", "فَ", {0}, 0, ZABAR},
    {"ءذن", "THEREFORE", "لہٰذا", "إذنْ", {ZER, ZABAR}, 2, SAKIN},
    {"فرض", "ASSUME", "فرض کرو", "فرضٌ", {ZABAR, SAKIN}, 2, TANWIN_PESH},
    {"و", "AND", "اور", "وَ", {0}, 0, ZABAR},
    {"ءو", "OR", "یا", "أوْ", {ZABAR}, 1, SAKIN},
    {"ما", "WHAT", "کیا ہے", "ما", {ZABAR}, 1, 0},
    {"هل", "WHETHER", "کیا", "هلْ", {ZABAR}, 1, SAKIN},
    {"لم", "WHY", "کیوں", "لِمَ", {ZER}, 1, ZABAR},
};
#define NKEYWORDS (sizeof KEYWORDS / sizeof *KEYWORDS)

/* ---------------- نشان اور ہندسے */
static const struct { uint32_t c; const char *name; } SYMBOLS[] = {
    {'=', "EQUALS"}, {0x2260, "NOT_EQUALS"}, {':', "DEFINE"}, {'+', "PLUS"}, {0x2212, "MINUS"}, {0xD7, "TIMES"},
    {0xF7, "DIVIDE"}, {'(', "LEFT_PAREN"}, {')', "RIGHT_PAREN"}, {'<', "LESS"}, {'>', "MORE"}, {'^', "POWER"},
    {0x221A, "ROOT"}, {0x3C0, "PI"}, {0x60C, "COMMA"}, {0x61F, "QUESTION"},
};

static uint32_t same_symbol(uint32_t c) {
    switch (c) {
    case '-': case 0x2013: return 0x2212;
    case '*': return 0xD7;
    case '/': return 0xF7;
    case ',': return 0x60C;
    case '?': return 0x61F;
    default: return c;
    }
}

static const char *symbol_name(uint32_t c) {
    for (size_t i = 0; i < sizeof SYMBOLS / sizeof *SYMBOLS; i++)
        if (SYMBOLS[i].c == c) return SYMBOLS[i].name;
    return NULL;
}

static bool is_quote(uint32_t c) { return c == '\'' || c == 0x2018 || c == 0x2019; }

static int digit_of(uint32_t c) {
    if (c >= '0' && c <= '9') return (int)(c - '0');
    if (c >= 0x6F0 && c <= 0x6F9) return (int)(c - 0x6F0);
    if (c >= 0x660 && c <= 0x669) return (int)(c - 0x660);
    return -1;
}

static bool is_point(uint32_t c) { return c == '.' || c == 0x66B; }

static int raised_of(uint32_t c) {
    switch (c) {
    case 0x2070: return 0;
    case 0xB9: return 1;
    case 0xB2: return 2;
    case 0xB3: return 3;
    default: return c >= 0x2074 && c <= 0x2079 ? (int)(c - 0x2070) : -1;
    }
}

static const char *hint(uint32_t c) {
    switch (c) {
    case 0x2264: return "نشان نہیں آتا، أوْ سے لکھیں، جیسے س < 5 أوْ س = 5";
    case 0x2265: return "نشان نہیں آتا، أوْ سے لکھیں، جیسے س > 5 أوْ س = 5";
    case '"': return "فرد کے نام پر ' ' لگائیں، دوہرا نشان نہیں آتا";
    case 0x6D4: return "۔ کی ضرورت نہیں، جملہ سطر پر ختم ہوتا ہے";
    case 0xB0: return "نشان نہیں لکھا جاتا، زاویہ سادہ عدد ہے، جیسے 90";
    default: return "نشان زبان میں شامل نہیں";
    }
}

/* ---------------- ایک ٹکڑے کی غلطی: لکھ کر اگلے ٹکڑے پر */
typedef struct {
    Arena *a;
    jmp_buf bad;
    const char *message;
} Reader;

typedef struct { TokKind kind; const char *value; const uint32_t *marks; int nmarks; } Read;

_Noreturn static void bad(Reader *r, const char *message) {
    r->message = message;
    longjmp(r->bad, 1);
}

static const char *utf8_of(Arena *a, const uint32_t *p, size_t n) {
    size_t len = 0;                     /* جگہ ٹھیک اتنی، تاکہ ہر ٹکڑے پر فالتو جگہ نہ رہے */
    for (size_t i = 0; i < n; i++) len += p[i] < 0x80 ? 1 : p[i] < 0x800 ? 2 : p[i] < 0x10000 ? 3 : 4;
    Str s = {.a = a, .s = arena_alloc(a, len + 1), .cap = len + 1};
    for (size_t i = 0; i < n; i++) str_char(&s, p[i]);
    return s.s;
}

static bool is_word_char(uint32_t c) { return c == KASHIDA || is_invisible(c) || u_is_letter_or_mark(c); }

/* لفظ کو حروف اور ان کے اعراب میں بانٹتا ہے */
static int split_letters(Reader *r, const uint32_t *text, size_t n, uint32_t *letters, uint32_t *marks) {
    int count = 0;
    bool own_zer = false;               /* پچھلا حرف إ تھا، زیر لکھی بھی جا سکتی ہے */
    for (size_t i = 0; i < n; i++) {
        uint32_t c = text[i];
        if (is_invisible(c)) continue;
        if (c == TASHDID) bad(r, "میں تشدید ہے، حرف دو بار لکھیں، جیسے كلّ کی جگہ كلل");
        if (c == KASHIDA) bad(r, "میں کشیدہ ہے، کشیدہ نہیں آتا");
        if (is_mark(c)) {
            if (!count) bad(r, "اعراب سے پہلے کوئی حرف نہیں");
            if (letters[count - 1] == ALIF_LETTER) bad(r, "میں الف پر اعراب ہے، الف پر اعراب نہیں آتا");
            if (marks[count - 1] && !(own_zer && c == ZER)) bad(r, "میں ایک حرف پر دو اعراب ہیں");
            marks[count - 1] = c;
            own_zer = false;
            continue;
        }
        own_zer = c == 0x625;
        if (c == 0x625) {                                   /* إ: نیچے والا ہمزہ، زیر خود لگ جاتی ہے */
            letters[count] = HAMZA_LETTER; marks[count++] = ZER;
        } else if (c == 0x622) {                            /* آ: ہمزہ اور الف، دو حرف */
            letters[count] = HAMZA_LETTER; marks[count++] = 0;
            letters[count] = ALIF_LETTER; marks[count++] = 0;
        } else if (c == 0x649) {
            bad(r, "میں «ى» ہے جو الف ہے، ی والا حرف چاہیے تو ي لکھیں");
        } else {
            uint32_t letter = same_letter(c);
            if (!is_letter(letter)) {
                Str s = {.a = r->a};
                str_add(&s, "میں «");
                str_char(&s, c);
                str_add(&s, "» ہے جو عربی کے 29 حرفوں میں نہیں");
                bad(r, str_done(&s, r->a));
            }
            letters[count] = letter; marks[count++] = 0;
        }
    }
    return count;
}

/* خاص لفظ ہو تو اس کا جدول، ورنہ NULL */
static const Keyword *as_keyword(Reader *r, const char *word, const uint32_t *letters, const uint32_t *marks, int n) {
    const Keyword *k = NULL;
    for (size_t i = 0; i < NKEYWORDS; i++)
        if (!strcmp(KEYWORDS[i].letters, word)) k = &KEYWORDS[i];
    if (!k) return NULL;
    if (!strcmp(k->name, "NOT") && marks[0] && marks[0] != ZABAR) return NULL;
    bool hamza_ok = letters[0] != HAMZA_LETTER || !strcmp(k->name, "OR") || marks[0] == ZER;   /* أن اور أذن الگ لفظ ہیں */
    if (!hamza_ok) return NULL;
    for (int i = 0; i < n - 1 && i < k->ninner; i++)
        if (marks[i] && marks[i] != k->inner[i]) return NULL;
    if (k->last == ANY && !marks[n - 1]) bad(r, "کے آخری حرف پر اعراب نہیں، آخری اعراب لازم ہے");
    if (k->last != ANY && marks[n - 1] != k->last)
        bad(r, arena_printf(r->a, "خاص لفظ ہے، اسے %s لکھیں", k->spelling));
    return k;
}

/* حروف کی گنتی، الف اور اعراب کے قاعدے۔ لفظ کم از کم تین حرف کا ہوتا ہے، لمبا لفظ اگلے مرحلے دیکھیں گے */
static void check_word(Reader *r, const uint32_t *letters, const uint32_t *marks, int n) {
    const char *word = utf8_of(r->a, letters, (size_t)n);
    if (!strcmp(word, "لاشيء")) bad(r, "میں دو لفظ جڑے ہیں، لا الگ لکھیں، جیسے لا شيءَ");
    if (n && (letters[0] == 0x641 || letters[0] == 0x648)) {
        const char *rest = utf8_of(r->a, letters + 1, (size_t)n - 1);
        bool joined = !strcmp(rest, "لا");
        for (size_t i = 0; i < NKEYWORDS; i++)
            joined |= n > 3 && !strcmp(rest, KEYWORDS[i].letters);
        if (joined)
            bad(r, arena_printf(r->a, "میں دو لفظ جڑے ہیں، %sَ الگ لکھیں", utf8_of(r->a, letters, 1)));
    }
    if (n < 3) bad(r, arena_printf(r->a, "میں %d حرف ہیں، لفظ کم از کم تین حرف کا ہوتا ہے", n));
    if (letters[n - 1] == ALIF_LETTER) bad(r, "کے آخر میں الف ہے، الف آخر میں نہیں آتا");
    int alifs = 0;
    for (int i = 0; i < n; i++) alifs += letters[i] == ALIF_LETTER;
    if (alifs > 1) bad(r, "میں ایک سے زیادہ الف ہیں");
    if (marks[0] == SAKIN) bad(r, "کا پہلا حرف ساکن ہے، پہلا حرف ساکن نہیں ہوتا");
    for (int i = 0; i < n - 1; i++)
        if (is_tanwin(marks[i])) bad(r, "میں تنوین اندر ہے، تنوین صرف آخری حرف پر آتی ہے");
}

/* ---------------- ہر ٹکڑا کیا ہے */
static Read read_individual(Reader *r, const uint32_t *text, size_t n) {
    if (n < 2 || !is_quote(text[n - 1])) bad(r, "نام بند نہیں ہوا، آخر میں ' لگائیں");
    uint32_t *name = arena_alloc(r->a, n * sizeof *name);
    size_t m = 0;
    for (size_t i = 1; i + 1 < n; i++)
        if (!is_invisible(text[i])) name[m++] = text[i];
    size_t from = 0;
    while (from < m && u_is_space(name[from])) from++;
    while (m > from && u_is_space(name[m - 1])) m--;
    uint32_t *last = arena_alloc(r->a, sizeof *last);
    if (m > from && is_mark(name[m - 1])) *last = name[--m];    /* آخری اعراب نام کا حصہ نہیں */
    for (size_t i = from; i < m; i++) {
        uint32_t c = name[i];
        if (c == 0x6A9 || c == 0x6AA || c == 0x6CC || c == 0x6C1 || c == 0x6D5) name[i] = same_letter(c);
    }
    if (m == from) bad(r, "نام خالی ہے");
    return (Read){T_INDIVIDUAL, utf8_of(r->a, name + from, m - from), last, 1};
}

static Read read_number(Reader *r, const uint32_t *text, size_t n) {
    int points = 0;
    for (size_t i = 0; i < n; i++) points += is_point(text[i]);
    if (points > 1) bad(r, "عدد ٹھیک نہیں، ایک ہی نقطہ آ سکتا ہے");
    if (is_point(text[n - 1])) bad(r, "عدد ٹھیک نہیں، نقطے کے بعد ہندسہ چاہیے");
    char *value = arena_alloc(r->a, n + 1);
    for (size_t i = 0; i < n; i++) value[i] = digit_of(text[i]) < 0 ? '.' : (char)('0' + digit_of(text[i]));
    return (Read){T_NUMBER, value, NULL, 0};
}

static Read read_power(Reader *r, const uint32_t *text, size_t n) {
    char *value = arena_alloc(r->a, n + 1);
    for (size_t i = 0; i < n; i++) value[i] = (char)('0' + raised_of(text[i]));
    return (Read){T_POWER, value, NULL, 0};
}

static Read read_word(Reader *r, const uint32_t *text, size_t n) {
    uint32_t *letters = arena_alloc(r->a, (2 * n + 1) * sizeof *letters);
    uint32_t *marks = arena_alloc(r->a, (2 * n + 1) * sizeof *marks);
    int count = split_letters(r, text, n, letters, marks);
    const char *word = utf8_of(r->a, letters, (size_t)count);
    const Keyword *k = count ? as_keyword(r, word, letters, marks, count) : NULL;
    if (k) return (Read){T_KEYWORD, k->name, marks, count};
    if (!strcmp(word, "ليس") && (!marks[0] || marks[0] == ZABAR) && (!marks[1] || marks[1] == SAKIN))
        bad(r, "اب زبان میں نہیں، اس کی جگہ لا لکھیں، جیسے لا شيءَ بشرٍ حجرٌ یا 'زيد' لا حجرٌ");
    if (count == 1) return (Read){T_LETTER, word, marks, count};
    check_word(r, letters, marks, count);
    if (!marks[count - 1]) bad(r, "کے آخری حرف پر اعراب نہیں، آخری اعراب لازم ہے");
    return (Read){T_WORD, word, marks, count};
}

static Read read_symbol(Reader *r, const uint32_t *text, size_t n) {
    (void)n;
    const char *name = symbol_name(same_symbol(text[0]));
    if (name) return (Read){T_SYMBOL, name, NULL, 0};
    bad(r, hint(text[0]));
}

/* ---------------- Lexer */
typedef struct {
    Arena *a;
    Token *tokens;
    Error *errors;
    int ntokens, captokens, nerrors, caperrors;
} Lexer;

/* صرف پڑھنے کے وقت کی جگہ: حروف کی فہرست اور ٹوکنوں کی فہرست۔ درخت میں ٹوکنوں کی لکھائی رہتی ہے، ٹوکن خود نہیں */
static Arena passing;

void tokens_done(void) { arena_reset(&passing); }

static void add(Lexer *x, Token t) {
    if (x->ntokens == x->captokens) {
        x->captokens = x->captokens ? x->captokens * 2 : 128;
        x->tokens = grow_array(&passing, x->tokens, (size_t)x->ntokens * sizeof *x->tokens, (size_t)x->captokens * sizeof *x->tokens);
    }
    x->tokens[x->ntokens++] = t;
}

static void add_error(Lexer *x, Error e) {
    if (x->nerrors == x->caperrors) {
        x->caperrors = x->caperrors ? x->caperrors * 2 : 16;
        x->errors = grow_array(x->a, x->errors, (size_t)x->nerrors * sizeof *x->errors, (size_t)x->caperrors * sizeof *x->errors);
    }
    x->errors[x->nerrors++] = e;
}

/* ایک ٹکڑا پڑھتا ہے؛ اس کی غلطی لکھ کر واپس آتا ہے */
static void read_piece(Lexer *x, Read (*read)(Reader *, const uint32_t *, size_t), const uint32_t *at, size_t n,
                       int number, int column, int piece) {
    const char *text = utf8_of(x->a, at, n);
    Reader r = {.a = x->a};
    if (!setjmp(r.bad)) {
        Read got = read(&r, at, n);
        add(x, (Token){got.kind, text, got.value, got.marks, got.nmarks, number, column});
    } else {
        add_error(x, (Error){r.message, text, number, column, piece});
    }
}

static void read_line(Lexer *x, const uint32_t *line, size_t len, int number) {
    size_t i = 0;
    int piece = 0, before = x->ntokens;
    while (i < len) {
        uint32_t c = line[i];
        if (u_is_space(c) || is_invisible(c)) { i++; continue; }
        Read (*read)(Reader *, const uint32_t *, size_t);
        size_t end = i + 1;
        if (is_quote(c)) {
            read = read_individual;
            while (end < len && !is_quote(line[end])) end++;
            end = end < len ? end + 1 : len;
        } else if (digit_of(c) >= 0) {
            read = read_number;
            while (end < len && (digit_of(line[end]) >= 0 || is_point(line[end]))) end++;
        } else if (raised_of(c) >= 0) {
            read = read_power;
            while (end < len && raised_of(line[end]) >= 0) end++;
        } else if (is_word_char(c) && !symbol_name(c)) {    /* π یونانی حرف ہے مگر یہاں عدد کا نشان ہے */
            read = read_word;
            while (end < len && is_word_char(line[end]) && !symbol_name(line[end])) end++;
        } else {
            read = read_symbol;
        }
        read_piece(x, read, line + i, end - i, number, (int)i + 1, ++piece);
        i = end;
    }
    if (x->ntokens > before) add(x, (Token){T_END_LINE, "", "", NULL, 0, number, (int)len + 1});
}

static bool is_line_break(uint32_t c) {
    return (c >= 0x0A && c <= 0x0D) || (c >= 0x1C && c <= 0x1E) || c == 0x85 || c == 0x2028 || c == 0x2029;
}

Lexed tokenize(Arena *a, const char *source, size_t len) {
    tokens_done();
    uint32_t *raw = arena_alloc(&passing, (len + 1) * sizeof *raw);
    size_t n = 0;
    for (size_t i = 0; i < len;) {
        uint32_t c;
        int used = utf8_get(source + i, len - i, &c);
        if (!used) { c = 0xFFFD; used = 1; }
        raw[n++] = c;
        i += (size_t)used;
    }
    size_t m;
    uint32_t *text = u_nfc(&passing, raw, n, &m);
    Lexer x = {.a = a};
    int number = 0;
    for (size_t start = 0; start < m;) {
        size_t end = start;
        while (end < m && !is_line_break(text[end])) end++;
        read_line(&x, text + start, end - start, ++number);
        start = end + 1;
        if (end + 1 < m && text[end] == '\r' && text[end + 1] == '\n') start++;
    }
    add(&x, (Token){T_END_FILE, "", "", NULL, 0, number + 1, 1});
    Lexed out = {x.tokens, x.ntokens,
                 arena_alloc(a, (size_t)(x.nerrors + 1) * sizeof *x.errors), x.nerrors};
    if (x.nerrors) memcpy(out.errors, x.errors, (size_t)x.nerrors * sizeof *x.errors);
    return out;
}

uint32_t token_last_mark(const Token *t) { return t->nmarks ? t->marks[t->nmarks - 1] : 0; }

/* ---------------- دکھانا */
static const char *KIND_NAMES[] = {"خاص لفظ", "لفظ", "ایک حرف والا نام", "فرد", "عدد", "قوت", "نشان", "سطر ختم", "فائل ختم"};

static void describe(Str *out, const Token *t) {
    if (*t->text) str_printf(out, "%s\t", t->text);
    str_add(out, KIND_NAMES[t->kind]);
    if (!*t->text) { str_add(out, "\n"); return; }
    if (t->kind == T_KEYWORD)
        for (size_t i = 0; i < NKEYWORDS; i++)
            if (!strcmp(KEYWORDS[i].name, t->value)) str_printf(out, "، %s", KEYWORDS[i].meaning);
    if (t->kind == T_WORD) {
        str_add(out, "، ");
        for (const char *p = t->value; *p;) {
            uint32_t c;
            p += utf8_get(p, strlen(p), &c);
            str_char(out, c);
            if (*p) str_add(out, " ");
        }
    }
    if (token_last_mark(t)) str_printf(out, "، آخری اعراب %s", mark_name(token_last_mark(t)));
    str_add(out, "\n");
}

void lexer_show(Str *out, const char *source, size_t len) {
    Arena a = {0};
    Lexed found = tokenize(&a, source, len);
    for (int i = 0; i < found.ntokens; i++)
        if (found.tokens[i].kind != T_END_FILE) describe(out, &found.tokens[i]);
    for (int i = 0; i < found.nerrors; i++) str_printf(out, "غلطی: %s\n", error_text(&a, &found.errors[i]));
    arena_reset(&a);
}
