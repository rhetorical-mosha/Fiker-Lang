/* فکر لینگ کا Parser

   Lexer کے ٹوکنوں سے ہر سطر کا ڈھانچہ (درخت) بناتا ہے اور جملے کی ترتیب جانچتا ہے۔
   لفظ کی تعریف ڈھونڈنا Resolver کا کام ہے، اور بات کا سچ ہونا Kernel کا۔ */
#include "parser.h"
#include "core.h"
#include <setjmp.h>

/* اس سے زیادہ بریکٹ یا شرطیں اندر ہوں تو غلطی (حد parse_depth)۔ Parser اپنی stack پر چلتا ہے، اس لیے «کوئی حد نہیں» بھی ایک بڑی حد ہے */
#define PARSE_CEILING 20000

bool letter_in(const char *letter, const char *letters) {
    size_t n = strlen(letter);
    return n == 2 && strstr(letters, letter) && (strstr(letters, letter) - letters) % 2 == 0;
}

const char *spaced_letters(Arena *a, const char *letters) {
    Str s = {.a = a};
    for (const char *p = letters; *p; p += 2) {
        if (p != letters) str_add(&s, "، ");
        str_addn(&s, p, 2);
    }
    return str_done(&s, a);
}

bool node_same(const Node *one, const Node *two) {
    DEEP();
    if (one == two) return true;
    if (!one || !two || one->type != two->type || one->denied != two->denied || one->n != two->n
        || one->nmarks != two->nmarks || strcmp(one->s, two->s))
        return false;
    for (int i = 0; i < one->nmarks; i++)
        if (one->marks[i] != two->marks[i]) return false;
    for (int i = 0; i < one->n; i++)
        if (!node_same(one->kids[i], two->kids[i])) return false;
    return node_same(one->every, two->every);
}

typedef struct {
    Arena *a;
    const Token *tokens;
    int n, at, depth;
    Map *words;                 /* لائبریری کا لفظ -> کتنی چیزیں */
    Map *units;                 /* پچھلی سطروں میں بتائی گئی اکائیاں */
    const char *holes;          /* لائبریری کی تعریف کی خالی جگہیں */
    bool kinds;                 /* حساب میں نوع کے لفظ آ سکتے ہیں */
    jmp_buf *stop;
    Error error;
} Line;

/* ---------------- ٹوکن دیکھنا اور لینا */
static const Token *tok(const Line *p) { return &p->tokens[p->at]; }
static bool is(const Token *t, const char *value) { return !strcmp(t->value, value); }
static bool sees(const Line *p, const char *value) {
    return (tok(p)->kind == T_KEYWORD || tok(p)->kind == T_SYMBOL) && is(tok(p), value);
}
static bool accept(Line *p, const char *value) {
    if (!sees(p, value)) return false;
    p->at++;
    return true;
}
static const Token *ahead(const Line *p, int more) {
    int i = p->at + more;
    return &p->tokens[i < p->n - 1 ? i : p->n - 1];
}
static bool is_hole(const Line *p, const char *value) { return *p->holes && letter_in(value, p->holes); }
/* یہاں نوع جیسا لفظ ہے: عام لفظ، شيء، یا خالی جگہ کا حرف */
static bool at_word(const Line *p, int more) {
    const Token *t = ahead(p, more);
    return t->kind == T_WORD || (t->kind == T_KEYWORD && is(t, "THING")) || (t->kind == T_LETTER && is_hole(p, t->value));
}
static bool none_ahead(const Line *p) {
    if (!(sees(p, "NOT") && is(ahead(p, 1), "THING"))) return false;
    return token_last_mark(ahead(p, 1)) == ZABAR || at_word(p, 2);
}

static bool unseen(uint32_t c) {
    return (c >= 0x200B && c <= 0x200F) || (c >= 0x202A && c <= 0x202E) || (c >= 0x2066 && c <= 0x2069)
           || c == 0x061C || c == 0xFEFF || c == 0x00AD;
}

static const char *clean(Line *p, const char *text) {
    size_t len = strlen(text), plain = 0;
    while (plain < len) {
        uint32_t c;
        int n = utf8_get(text + plain, len - plain, &c);
        if (!n || unseen(c)) break;
        plain += (size_t)n;
    }
    if (plain == len) return text;      /* ہٹانے کو کچھ نہیں: نئی نقل نہ بنے */
    Str s = {.a = p->a};
    for (size_t i = 0; i < len;) {
        uint32_t c;
        int n = utf8_get(text + i, len - i, &c);
        if (!n) break;
        if (!unseen(c))
            str_addn(&s, text + i, (size_t)n);
        i += (size_t)n;
    }
    return str_done(&s, p->a);
}

static Place here(Line *p) {
    const Token *t = tok(p);
    return (Place){clean(p, t->text), t->line, t->column, p->at + 1};
}

_Noreturn static void fail_at(Line *p, const Place *place, const char *message) {
    Place at = place ? *place : here(p);
    p->error = (Error){message, at.text, at.line, at.column, at.piece};
    longjmp(*p->stop, 1);
}
_Noreturn static void fail(Line *p, const char *message) { fail_at(p, NULL, message); }
#define FAILF(p, ...) fail(p, arena_printf((p)->a, __VA_ARGS__))

/* ---------------- حصے بنانا */
static Node *node(Line *p, NType type, const char *s, int n, ...) {
    Node *x = arena_alloc(p->a, sizeof *x);
    x->type = type;
    x->s = s ? s : "";
    x->n = n;
    x->kids = arena_alloc(p->a, (size_t)(n + 1) * sizeof *x->kids);
    va_list args;
    va_start(args, n);
    for (int i = 0; i < n; i++) x->kids[i] = va_arg(args, Node *);
    va_end(args);
    return x;
}

static Node *listed_node(Line *p, NType type, const char *s, const Vec *kids) {
    Node *x = node(p, type, s, 0);
    x->n = kids->n;
    x->kids = arena_alloc(p->a, (size_t)(kids->n + 1) * sizeof *x->kids);
    if (kids->n) memcpy(x->kids, kids->at, (size_t)kids->n * sizeof *x->kids);
    return x;
}

static Node *placed(Line *p, NType type, const char *s, Place place) {
    Node *x = node(p, type, s, 0);
    x->place = place;
    return x;
}

#define TOO_NESTED "بہت زیادہ بریکٹ یا شرطیں ایک دوسرے کے اندر ہیں"

/* اصل میں اندر جانے پر: گنتی (parse_depth) اور stack (depth) دونوں کی جانچ */
static void deeper(Line *p) {
    const char *message = NULL;
    if ((char *)__builtin_frame_address(0) < g_stack_floor) {
        lim_hit(LIM_DEPTH);
        message = arena_printf(p->a, TOO_NESTED "۔ حد لگی: depth = %lld", g_limits.depth);
    } else if (++p->depth > (g_limits.parse_depth && g_limits.parse_depth < PARSE_CEILING ? g_limits.parse_depth : PARSE_CEILING)) {
        message = TOO_NESTED;
    }
    if (message) {
        p->error = (Error){message, "", tok(p)->line, 1, 1};
        longjmp(*p->stop, 1);
    }
}

static Node *statement(Line *p);
static Node *sum(Line *p);
static Node *base(Line *p);
static void unexpected(Line *p, const char *at_end, const char *otherwise);
#define UNFINISHED "بات پوری نہیں ہوئی"

/* ---------------- لفظ اور نام */
static const char *with_mark(Line *p, const char *text, uint32_t mark) {
    size_t len = strlen(text), cut = len;
    size_t i = len;
    while (i && (text[i - 1] & 0xC0) == 0x80) i--;
    if (i) i--;
    uint32_t c = 0;
    utf8_get(text + i, len - i, &c);
    if ((c >= 0x064B && c <= 0x0650) || c == SAKIN) cut = i;
    Str s = {.a = p->a};
    str_addn(&s, text, cut);
    if (mark) str_char(&s, mark);
    return str_done(&s, p->a);
}

static uint32_t tanwin_of(uint32_t c) { return c == PESH ? TANWIN_PESH : c == ZER ? TANWIN_ZER : TANWIN_ZABAR; }

static Node *word(Line *p, uint32_t cas) {
    const Token *t = tok(p);
    Place place = here(p);
    uint32_t mark = token_last_mark(t), right = tanwin_of(cas);
    bool hole = is_hole(p, t->value);
    if (mark != right && !(hole && !mark)) {
        const char *fixed = with_mark(p, place.text, right);
        if (mark == cas)
            FAILF(p, "پر تنوین نہیں، یعنی یہ اگلے لفظ سے جڑا ہے۔ ایسے مرکب مقصد 9 میں آئیں گے، یہاں %s لکھیں", fixed);
        FAILF(p, "کے آخر میں %s ہے، %s %s آتی ہے: %s", mark_name(mark),
              cas == PESH ? "یہاں" : "كللُ، بعضُ اور لا شيءَ کے بعد", mark_name(right), fixed);
    }
    p->at++;
    Node *w = placed(p, N_WORD, t->value, place);
    if (!hole && t->nmarks) { w->marks = t->marks; w->nmarks = t->nmarks - 1; }
    return w;
}

static void check_name_mark(Line *p) {
    uint32_t mark = token_last_mark(tok(p));
    if (mark && mark != PESH && mark != TANWIN_PESH)
        FAILF(p, "کے آخر میں %s ہے، نام پر پیش آتا ہے یا کچھ نہیں", mark_name(mark));
}

static Node *letter(Line *p) {
    const char *value = tok(p)->value;
    Place place = here(p);
    if (!strcmp(value, "ء")) fail(p, "ہمزہ ہے، الف چاہیے تو ا لکھیں");
    bool constant = letter_in(value, CONSTANTS);
    if (!constant && !letter_in(value, VARIABLES))
        FAILF(p, "ابھی خالی رکھا گیا حرف ہے۔ کانسٹنٹ %s ہیں اور ویری ایبل %s",
              spaced_letters(p->a, CONSTANTS), spaced_letters(p->a, VARIABLES));
    check_name_mark(p);
    p->at++;
    return placed(p, constant ? N_CONSTANT : N_VARIABLE, value, place);
}

/* ---------------- اکائی */
static bool is_unit(const Line *p, const char *letters) { return map_index(p->units, letters) >= 0; }

static bool measured_ahead(const Line *p) {
    for (int i = p->at; i < p->n - 1; i++) {
        const Token *t = &p->tokens[i], *next = &p->tokens[i + 1];
        if (is(t, "AND") || is(t, "OR") || is(t, "THEN") || is(t, "QUESTION")) return false;
        if (t->kind == T_NUMBER && next->kind == T_WORD && is_unit(p, next->value)) return true;
    }
    return false;
}

static bool is_sign_name(const char *v) {
    return !strcmp(v, "PLUS") || !strcmp(v, "MINUS") || !strcmp(v, "TIMES") || !strcmp(v, "DIVIDE");
}

/* لفظوں کا حساب: بشرٌ ÷ حييٌ، یا 2 بشرٌ + 3 فرسٌ */
static bool kinds_ahead(const Line *p) {
    int more = 0;
    while (is(ahead(p, more), "LEFT_PAREN")) more++;
    if (ahead(p, more)->kind == T_NUMBER && at_word(p, more + 1)) more++;
    else if (!at_word(p, more)) return false;
    const Token *following = ahead(p, more + 1);
    return following->kind == T_SYMBOL && is_sign_name(following->value);
}

/* ---------------- حساب: پہلے بریکٹ اور جذر، پھر قوت، پھر منفی، پھر × ÷، پھر + − */
static bool sees_power(const Line *p) { return tok(p)->kind == T_POWER || sees(p, "POWER"); }
static void countable(Line *p, const Node *value, const Place *place) {
    if (value->type == N_LISTED) fail_at(p, place, "سے فہرست شروع ہوتی ہے، یہاں صرف عدد اور نام آتے ہیں");
}

static Node *root(Line *p) {
    if (sees(p, "MINUS")) fail(p, "سے پہلے جذر ہے، جذر کے اندر منفی ہو تو بریکٹ لگائیں، جیسے √(9 − 5)");
    if (tok(p)->kind == T_END_LINE) fail(p, "بات ادھوری ہے، √ کے بعد عدد، حرف یا بریکٹ چاہیے، جیسے √25");
    Place start = here(p);
    deeper(p);
    Node *value = base(p);
    p->depth--;
    countable(p, value, &start);
    return node(p, N_ROOT, "", 1, value);
}

static Node *power(Line *p) {
    bool rooted = sees(p, "ROOT");
    Place start = here(p);
    Node *b = base(p);
    if (!sees_power(p)) return b;
    countable(p, b, &start);
    if (rooted) fail(p, "سے پہلے جذر ہے، بریکٹ لگا کر بتائیں کہ پہلے کیا ہوگا، جیسے √(4²) یا (√4)²");
    bool written = tok(p)->kind == T_POWER;
    if (!written) p->at++;
    const char *digits = tok(p)->value;
    while (*digits == '0') digits++;
    size_t len = strlen(digits);
    while (len && digits[len - 1] == '0') len--;
    bool whole = len > 0;
    for (size_t i = 0; i < len; i++) whole &= digits[i] >= '0' && digits[i] <= '9';
    if (tok(p)->kind != (written ? T_POWER : T_NUMBER) || !whole)
        fail(p, tok(p)->kind == T_END_LINE ? "قوت ادھوری ہے، ^ کے بعد عدد چاہیے، جیسے 5^2" :
                "یہاں قوت نہیں ہو سکتی، قوت صرف 1 یا اس سے بڑا لکھا ہوا پورا عدد ہوتی ہے، جیسے 5²");
    Node *exponent = placed(p, N_NUMBER, digits, here(p));
    p->at++;
    if (sees_power(p)) fail(p, "سے پہلے بھی قوت ہے، بریکٹ لگا کر بتائیں کہ پہلے کون سی لگے گی، جیسے (2²)³");
    return node(p, N_ARITHMETIC, "^", 2, b, exponent);
}

static Node *atom(Line *p) {
    if (accept(p, "MINUS")) {
        deeper(p);
        Node *inner = atom(p);
        p->depth--;
        return node(p, N_NEGATIVE, "", 1, inner);
    }
    return power(p);
}

static Node *chain(Line *p, Node *(*read)(Line *), const char *one, const char *two) {
    Node *left = read(p);
    while (tok(p)->kind == T_SYMBOL && (is(tok(p), one) || is(tok(p), two))) {
        const char *sign = is(tok(p), "PLUS") ? "+" : is(tok(p), "MINUS") ? "−" : is(tok(p), "TIMES") ? "×" : "÷";
        p->at++;
        Place right_start = here(p);
        Node *right = read(p);
        if (!strcmp(sign, "÷")) countable(p, right, &right_start);
        left = node(p, N_ARITHMETIC, sign, 2, left, right);
    }
    return left;
}

static Node *product(Line *p) { return chain(p, atom, "TIMES", "DIVIDE"); }
static Node *sum(Line *p) { return chain(p, product, "PLUS", "MINUS"); }

static Node *base(Line *p) {
    const Token *t = tok(p);
    Place place = here(p);
    if (t->kind == T_NUMBER) {
        p->at++;
        Node *number = placed(p, N_NUMBER, t->value, place);
        if (p->kinds && at_word(p, 0)) return node(p, N_QUANTITY, "", 2, number, word(p, PESH));
        return number;
    }
    if (t->kind == T_LETTER && is_hole(p, t->value)) {
        if (token_last_mark(t)) return word(p, PESH);
        p->at++;
        return placed(p, N_WORD, t->value, place);
    }
    if (p->kinds && at_word(p, 0)) return word(p, PESH);
    if (t->kind == T_LETTER) return letter(p);
    if (t->kind == T_INDIVIDUAL) {
        check_name_mark(p);
        p->at++;
        return placed(p, N_INDIVIDUAL, t->value, place);
    }
    if (accept(p, "PI")) return placed(p, N_PI, "", place);
    if (accept(p, "ROOT")) return root(p);
    if (accept(p, "LEFT_PAREN")) {
        if (at_word(p, 0) && !p->kinds) fail(p, "نسبت ہے، مگر اس سے پہلے پہلا فریق نہیں لکھا");
        deeper(p);
        Vec parts = {.a = p->a};
        vec_push(&parts, sum(p));
        while (accept(p, "COMMA")) {
            if (sees(p, "RIGHT_PAREN") || tok(p)->kind == T_END_LINE)
                fail(p, sees(p, "RIGHT_PAREN") ? "سے پہلے کوما ہے، اس کے بعد فہرست کی اگلی چیز نہیں لکھی" :
                        "فہرست ادھوری ہے، کوما کے بعد اگلی چیز نہیں لکھی");
            vec_push(&parts, sum(p));
        }
        p->depth--;
        Node *value = parts.at[0];
        if (parts.n > 1) {
            value = listed_node(p, N_LISTED, "", &parts);
            value->place = place;
        }
        vec_free(&parts);
        if (!accept(p, "RIGHT_PAREN"))
            fail(p, tok(p)->kind == T_END_LINE ? "بریکٹ بند نہیں ہوا" : "سے پہلے بریکٹ بند نہیں ہوا");
        return value;
    }
    if (at_word(p, 0)) fail(p, "لفظ ہے، حساب میں صرف عدد اور ایک حرف والے نام آتے ہیں");
    if (sees(p, "EVERY") || sees(p, "SOME")) fail(p, "حساب میں نہیں آتا");
    if (t->kind == T_POWER || (t->kind == T_SYMBOL && !is(t, "QUESTION")))
        fail(p, "سے پہلے بات ادھوری ہے، یہاں عدد، حرف یا نام آنا تھا");
    unexpected(p, "بات ادھوری ہے", NULL);
    abort();
}

/* ---------------- غلطیاں */
static void bare_word(Line *p) {
    const char *fixed = with_mark(p, here(p).text, TANWIN_ZER), *following = ahead(p, 1)->value;
    if (!strcmp(following, "EQUALS")) fail(p, "کے بعد = ہے، تعریف کے لیے : لکھیں۔ = صرف برابری کے لیے ہے");
    if (!strcmp(following, "DEFINE")) fail(p, "کی تعریف یہاں نہیں آ سکتی، تعریف الگ سطر میں لکھی جاتی ہے");
    uint32_t mark = token_last_mark(tok(p));
    if (!(mark >= TANWIN_ZABAR && mark <= TANWIN_ZER))
        fail(p, "پر تنوین نہیں، یعنی یہ اگلے لفظ سے جڑا ہے۔ ایسے مرکب مقصد 9 میں آئیں گے");
    FAILF(p, "سے پہلے كللُ نہیں ہے۔ پوری نوع کی بات ہے تو كللُ %s لکھیں، ایک کی ہے تو اس کا نام", fixed);
}

static void unexpected(Line *p, const char *at_end, const char *otherwise) {
    static const char *REASONS[][2] = {
        {"THEN", "سے پہلے إنْ والی شرط نہیں ہے"},
        {"IF", "شرط یہاں نہیں آ سکتی، إنْ بات کے شروع میں آتا ہے"},
        {"NOT", "یہاں نہیں آ سکتا، لا حکم سے پہلے آتا ہے"},
        {"SOME", "یہاں نہیں آ سکتا، بعضُ حکم کے شروع میں آتا ہے"},
        {"THING", "یہاں نہیں آ سکتا، شيء لفظ کی جگہ آتا ہے"},
        {"NOT_EQUALS", "یہاں نہیں آ سکتا، ایک حکم میں ایک ہی = یا ≠ آتا ہے"},
        {"ASSUME", "صرف سطر کے شروع میں آتا ہے"},
        {"THEREFORE", "صرف سطر کے شروع میں آتا ہے"},
        {"DEFINE", "یہاں نہیں آ سکتا، تعریف کی سطر میں : ایک ہی بار آتا ہے، نام کے فوراً بعد"},
        {"EQUALS", "یہاں نہیں آ سکتا، ایک حکم میں ایک ہی = آتا ہے"},
        {"AND", "یہاں نہیں آ سکتا، یہ دو حکموں کے بیچ میں آتا ہے، جیسے 'زيد' بشرٌ وَ 'عمر' بشرٌ"},
        {"OR", "یہاں نہیں آ سکتا، یہ دو حکموں کے بیچ میں آتا ہے، جیسے 'زيد' بشرٌ أوْ 'عمر' بشرٌ"},
        {"QUESTION", "صرف حکم یا حساب کے آخر میں آتا ہے"},
        {"RIGHT_PAREN", "سے پہلے بریکٹ کھلا نہیں ہے"},
        {"COMMA", "یہاں نہیں آ سکتا، یہ نسبت کے دوسرے فریق کے بعد یا بریکٹ کی فہرست میں آتا ہے، جیسے (3، 4)"},
        {"LESS", "یہاں نہیں آ سکتا، یہ دو عددوں یا حساب کے بیچ میں آتا ہے، جیسے 3 < 5"},
        {"MORE", "یہاں نہیں آ سکتا، یہ دو عددوں یا حساب کے بیچ میں آتا ہے، جیسے 5 > 3"},
        {"ROOT", "سے پہلے کوئی نشان نہیں۔ ضرب ہو تو × لکھیں، جیسے 2 × √3"},
        {"PI", "سے پہلے کوئی نشان نہیں۔ ضرب ہو تو × لکھیں، جیسے 2 × π"},
        {"WHAT", "صرف سوال کی سطر کے شروع میں آتا ہے، جیسے ما بشرٌ ؟"},
        {"WHETHER", "صرف سوال کی سطر کے شروع میں آتا ہے، جیسے هلْ 'زيد' بشرٌ ؟"},
        {"WHY", "صرف سوال کی سطر کے شروع میں آتا ہے، جیسے لِمَ 'زيد' بشرٌ ؟"},
    };
    const Token *t = tok(p);
    if (t->kind == T_END_LINE) fail(p, at_end);
    if (t->kind == T_POWER || (is(t, "POWER") && t->kind == T_SYMBOL))
        fail(p, "یہاں نہیں آ سکتی، قوت عدد، حرف یا بریکٹ کے ساتھ آتی ہے، جیسے 5²");
    if (t->kind == T_KEYWORD || t->kind == T_SYMBOL)
        for (size_t i = 0; i < sizeof REASONS / sizeof *REASONS; i++)
            if (is(t, REASONS[i][0])) fail(p, REASONS[i][1]);
    fail(p, otherwise ? otherwise : "یہاں نہیں آ سکتا، بات اس سے پہلے پوری ہو چکی ہے");
}

static void no_statement(Line *p, const Node *subject, bool denied) {
    if (tok(p)->kind == T_END_LINE) fail(p, "بات پوری نہیں ہوئی، حکم نہیں لکھا");
    if (denied && sees(p, "NOT")) fail(p, "دو بار آیا ہے، ایک ساتھ دو نفی نہیں آتیں");
    if (denied && sees(p, "EQUALS")) fail(p, "سے پہلے لا ہے، برابری کی نفی کے لیے ≠ لکھیں");
    if (denied && (sees(p, "LESS") || sees(p, "MORE")))
        fail(p, "سے پہلے لا ہے، چھوٹے بڑے کی نفی کے لیے لا سطر کے شروع میں لکھیں، جیسے لا 5 < 3");
    bool named = subject->type == N_INDIVIDUAL || subject->type == N_EVERY || subject->type == N_SOMEOF
        || subject->type == N_NONEOF || tok(p)->kind == T_INDIVIDUAL;
    if (tok(p)->kind == T_INDIVIDUAL || tok(p)->kind == T_LETTER || tok(p)->kind == T_NUMBER || sees(p, "EVERY")) {
        if (named) fail(p, "سے پہلے نسبت نہیں لکھی، پتہ نہیں چلتا کہ دونوں کا تعلق کیا ہے۔ نسبت بیچ میں لکھیں، جیسے (أبوٌ)");
        fail(p, "سے پہلے کوئی نشان یا نسبت نہیں۔ ضرب ہو تو × لکھیں، نسبت ہو تو بریکٹ میں");
    }
    unexpected(p, UNFINISHED, NULL);
}

/* ---------------- حکم */
static Node *quantified(Line *p, const char *opener, const char *example) {
    if (tok(p)->kind == T_END_LINE) FAILF(p, "%s کے بعد نوع کا لفظ نہیں لکھا، جیسے %s", opener, example);
    if (!at_word(p, 0)) FAILF(p, "%s کے بعد آیا ہے، وہاں نوع کا لفظ آتا ہے، جیسے %s", opener, example);
    return word(p, ZER);
}

static Node *every(Line *p) {
    uint32_t mark = token_last_mark(tok(p));
    if (mark != PESH) FAILF(p, "کے آخر میں %s ہے، اسے ہمیشہ كللُ لکھیں", mark_name(mark));
    p->at++;
    return node(p, N_EVERY, "", 1, quantified(p, "كللُ", "كللُ بشرٍ"));
}

static Node *some_of(Line *p) {
    uint32_t mark = token_last_mark(tok(p));
    if (mark != PESH) FAILF(p, "کے آخر میں %s ہے، اسے ہمیشہ بعضُ لکھیں", mark_name(mark));
    p->at++;
    return node(p, N_SOMEOF, "", 1, quantified(p, "بعضُ", "بعضُ حييٍ بشرٌ"));
}

static Node *none_of(Line *p) {
    p->at++;
    uint32_t mark = token_last_mark(tok(p));
    if (mark != ZABAR) FAILF(p, "کے آخر میں %s ہے، لا شيءَ لکھیں", mark_name(mark));
    p->at++;
    return node(p, N_NONEOF, "", 1, quantified(p, "لا شيءَ", "لا شيءَ بشرٍ حجرٌ"));
}

static Node *side(Line *p, bool after_equals) {
    if (sees(p, "EVERY")) {
        if (after_equals) fail(p, "برابری میں نہیں آتا");
        return every(p);
    }
    if (sees(p, "SOME") || none_ahead(p)) fail(p, "یہاں نہیں آ سکتا، بعضُ اور لا شيءَ صرف حکم کے شروع میں آتے ہیں");
    if (at_word(p, 0) && !p->kinds) {
        if (after_equals) fail(p, "لفظ ہے، برابری میں عدد، ایک حرف والے نام یا فرد آتے ہیں");
        bare_word(p);
    }
    return sum(p);
}

static bool sees_compare(const Line *p) {
    return tok(p)->kind == T_SYMBOL && (is(tok(p), "LESS") || is(tok(p), "MORE"));
}

static void not_mixed(Line *p) {
    if (sees(p, "EQUALS") || sees_compare(p)) {
        const char *before = p->tokens[p->at - 1].value, *now = tok(p)->value;
        const char *sign = !strcmp(before, "LESS") || !strcmp(now, "LESS") ? "<"
            : !strcmp(before, "MORE") || !strcmp(now, "MORE") ? ">" : NULL;
        if (sign && (!strcmp(before, "EQUALS") || !strcmp(now, "EQUALS")))
            FAILF(p, "یہاں نہیں آ سکتا، %s اور = ساتھ نہیں آتے۔ أوْ سے لکھیں، جیسے س %s 5 أوْ س = 5", sign, sign);
    }
}

static bool quantifying(const Node *x) { return x->type == N_EVERY || x->type == N_SOMEOF || x->type == N_NONEOF; }

static Node *compare(Line *p, Node *left, const Place *left_place) {
    const char *sign = is(tok(p), "LESS") ? "<" : ">";
    if (quantifying(left)) fail(p, "سے پہلے كللُ، بعضُ یا لا شيءَ والی بات ہے، چھوٹا بڑا صرف عددوں میں ہوتا ہے");
    p->at++;
    not_mixed(p);
    if (sees(p, "EVERY") || sees(p, "SOME") || none_ahead(p) || at_word(p, 0))
        fail(p, "یہاں نہیں آ سکتا، چھوٹا بڑا صرف عددوں میں ہوتا ہے");
    Place right_place = here(p);
    Node *right = sum(p);
    if (left->type == N_LISTED) fail_at(p, left_place, "سے فہرست شروع ہوتی ہے، چھوٹا بڑا صرف عددوں میں ہوتا ہے");
    if (right->type == N_LISTED) fail_at(p, &right_place, "سے فہرست شروع ہوتی ہے، چھوٹا بڑا صرف عددوں میں ہوتا ہے");
    if (sees_compare(p) || sees(p, "EQUALS") || sees(p, "NOT_EQUALS"))
        fail(p, "یہاں نہیں آ سکتا، ایک حکم میں چھوٹے بڑے کا ایک ہی نشان آتا ہے۔ "
                "دو باتیں ہوں تو وَ سے جوڑیں، جیسے 1 < س وَ س < 5");
    return node(p, N_COMPARE, sign, 2, left, right);
}

static Node *equality(Line *p, Node *subject) {
    const char *sign = here(p).text;
    if (quantifying(subject)) fail(p, "سے پہلے كللُ، بعضُ یا لا شيءَ والی بات ہے، برابری میں یہ نہیں آتے");
    bool unequal = sees(p, "NOT_EQUALS");
    p->at++;
    not_mixed(p);
    Node *equal = node(p, N_EQUAL, "", 2, subject, side(p, true));
    p->kinds = false;
    if (sees_compare(p))
        FAILF(p, "یہاں نہیں آ سکتا، ایک حکم میں %s کے ساتھ %s نہیں آتا۔ "
                 "دو باتیں ہوں تو وَ سے جوڑیں، جیسے س = 3 وَ س < 5", sign, here(p).text);
    return unequal ? node(p, N_NOT, "", 1, equal) : equal;
}

static Node *relation(Line *p, Node *first, bool denied) {
    p->at++;
    if (!at_word(p, 0))
        fail(p, tok(p)->kind != T_END_LINE ? "بریکٹ میں نسبت کا لفظ آتا ہے۔ ضرب ہو تو بریکٹ سے پہلے × لکھیں"
                                            : "بریکٹ میں نسبت نہیں لکھی");
    Node *name = word(p, PESH);
    if (!accept(p, "RIGHT_PAREN"))
        fail(p, tok(p)->kind != T_END_LINE ? "سے پہلے بریکٹ بند نہیں ہوا، بریکٹ میں ایک ہی لفظ آتا ہے"
                                            : "بریکٹ بند نہیں ہوا");
    if (tok(p)->kind == T_END_LINE) fail(p, "نسبت کا دوسرا فریق نہیں لکھا");
    Vec kids = {.a = p->a};
    vec_push(&kids, name);
    vec_push(&kids, first);
    vec_push(&kids, side(p, false));
    while (accept(p, "COMMA")) vec_push(&kids, side(p, false));
    Node *x = listed_node(p, N_RELATION, "", &kids);
    x->denied = denied;
    vec_free(&kids);
    return x;
}

static Node *name_word(Line *p) {
    const Token *t = tok(p);
    Place place = here(p);
    p->at++;
    Node *w = placed(p, N_WORD, t->value, place);
    if (t->nmarks) { w->marks = t->marks; w->nmarks = t->nmarks - 1; }
    return w;
}

static Node *library_use(Line *p) {
    int count = (int)(intptr_t)map_get(p->words, tok(p)->value);
    Node *name = name_word(p);
    Vec kids = {.a = p->a};
    vec_push(&kids, name);
    while (kids.n - 1 < count) {
        if (tok(p)->kind == T_END_LINE)
            FAILF(p, "%s کو %d چیزیں چاہییں، پوری نہیں لکھیں", clean(p, name->place.text), count);
        vec_push(&kids, at_word(p, 0) ? word(p, PESH) : base(p));
    }
    Node *x = listed_node(p, N_LIBRARYUSE, "", &kids);
    vec_free(&kids);
    return x;
}

static bool equation_ahead(const Line *p) {
    for (int i = p->at; i < p->n; i++) {
        const Token *t = &p->tokens[i];
        if (t->kind == T_KEYWORD && (is(t, "AND") || is(t, "OR") || is(t, "THEN"))) return false;
        if (t->kind == T_SYMBOL && (is(t, "EQUALS") || is(t, "NOT_EQUALS"))) return true;
    }
    return false;
}

static bool is_library_word(const Line *p, const char *value) { return map_index(p->words, value) >= 0; }

static Node *simple(Line *p) {
    Place subject_place = here(p);
    if (at_word(p, 0) && is_library_word(p, tok(p)->value) && !is(ahead(p, 1), "DEFINE")) return library_use(p);
    bool measured = measured_ahead(p);
    p->kinds = measured || kinds_ahead(p) || (*p->holes && equation_ahead(p));
    Node *subject = sees(p, "SOME") ? some_of(p) : none_ahead(p) ? none_of(p) : side(p, false);
    if (sees(p, "EQUALS") || sees(p, "NOT_EQUALS")) return equality(p, subject);
    if (sees_compare(p)) {
        p->kinds = measured;
        Node *result = compare(p, subject, &subject_place);
        p->kinds = false;
        return result;
    }
    p->kinds = false;
    Place denied_at = here(p);
    bool denied = accept(p, "NOT");
    if (denied && subject->type == N_NONEOF)
        fail_at(p, &denied_at, "یہاں نہیں آ سکتا، لا شيءَ میں نفی پہلے سے ہے۔ سب کے لیے كللُ لکھیں");
    Node *result = NULL;
    if (sees(p, "LEFT_PAREN")) {
        result = relation(p, subject, denied);
    } else if (at_word(p, 0)) {
        result = node(p, N_IS, "", 2, subject, word(p, PESH));
        result->denied = denied;
    } else {
        no_statement(p, subject, denied);
    }
    if (denied && subject->type == N_EVERY)
        fail_at(p, &denied_at, "سے پہلے كللُ والی بات ہے، «كللُ … لا» نہیں آتا۔ «کوئی نہیں» کے لیے لا شيءَ لکھیں، "
                               "«سب نہیں» کے لیے بعضُ … لا");
    return result;
}

static Node *one(Line *p) {
    if (!none_ahead(p) && accept(p, "NOT")) {
        if (sees(p, "NOT")) fail(p, "سے پہلے لا ہے، ایک ساتھ دو نفی نہیں آتیں");
        Place start = here(p);
        Node *inner = simple(p);
        if (inner->type == N_NOT) fail_at(p, &start, "سے شروع ہونے والی بات میں ≠ ہے، دو نفی نہیں، = لکھیں");
        return node(p, N_NOT, "", 1, inner);
    }
    return simple(p);
}

static bool short_form(const Line *p) {
    if (sees(p, "NOT")) return at_word(p, 1) && !none_ahead(p) && !is_library_word(p, ahead(p, 1)->value);
    return at_word(p, 0) && !is_library_word(p, tok(p)->value) && !is_sign_name(ahead(p, 1)->value)
        && !(*p->holes && equation_ahead(p));
}

/* مختصر لکھائی: 'زيد' بشرٌ أوْ حجرٌ */
static void same_subject(Line *p, Vec *parts, bool and, const char *word_text) {
    Node *before = parts->at[parts->n - 1];
    Node *last = before->type == N_OR ? before->kids[before->n - 1] : before;
    if (last->type != N_IS) {
        const char *reason = last->type == N_NOT ? "پچھلا حصہ لا سے شروع ہوا ہے یا اس میں ≠ ہے"
            : last->type == N_RELATION ? "پچھلا حصہ نسبت ہے"
            : last->type == N_EQUAL ? "پچھلا حصہ برابری ہے"
            : last->type == N_COMPARE ? "پچھلا حصہ چھوٹے بڑے کی بات ہے" : "پچھلا حصہ لائبریری کے لفظ والا ہے";
        FAILF(p, "سے پہلے یہ نہیں لکھا کہ بات کس کی ہے۔ %s، اس لیے %s کے بعد پورا حکم لکھیں", reason, word_text);
    }
    Node *subject = last->kids[0];
    if (subject->type == N_SOMEOF || subject->type == N_NONEOF)
        FAILF(p, "سے پہلے بعضُ یا لا شيءَ والی بات ہے، اس لیے %s کے بعد پورا حکم لکھیں", word_text);
    Place denied_at = here(p);
    bool denied = accept(p, "NOT");
    if (token_last_mark(tok(p)) == TANWIN_ZER) bare_word(p);
    if (and && subject->type == N_EVERY && (denied || last->denied))
        fail_at(p, &denied_at, "کے ساتھ كللُ والی بات میں لا نہیں آتا، لا شيءَ سے پورا حکم الگ لکھیں");
    Node *here_is = node(p, N_IS, "", 2, subject, word(p, PESH));
    here_is->denied = denied;
    if (and || subject->type != N_EVERY) {
        vec_push(parts, here_is);
    } else {
        Vec kids = {.a = p->a};
        Node *every_of = subject;
        if (before->type == N_OR) {
            for (int i = 0; i < before->n; i++) vec_push(&kids, before->kids[i]);
            every_of = before->every;
        } else {
            vec_push(&kids, before);
        }
        vec_push(&kids, here_is);
        Node *or = listed_node(p, N_OR, "", &kids);
        or->every = every_of;
        parts->at[parts->n - 1] = or;
        vec_free(&kids);
    }
}

static Node *joined(Line *p) {
    Vec parts = {.a = p->a};
    vec_push(&parts, one(p));
    Node *result;
    if (!(sees(p, "AND") || sees(p, "OR"))) {
        result = parts.at[0];
        vec_free(&parts);
        return result;
    }
    const char *sign = tok(p)->value, *word_text = here(p).text;
    bool and = !strcmp(sign, "AND");
    while (accept(p, sign)) {
        for (int i = p->at; i < p->at + 2 && i < p->n; i++) {
            if (p->tokens[i].kind == T_KEYWORD && is(&p->tokens[i], "IF")) {
                p->at = i;
                FAILF(p, "یہاں نہیں آ سکتا، %s کے بعد شرط نہیں آتی، وہ الگ سطر میں لکھیں۔ "
                         "شرط کے اندر %s آ سکتا ہے، جیسے إنْ … %s … فَ …", word_text, word_text, word_text);
            }
        }
        if (short_form(p)) same_subject(p, &parts, and, word_text);
        else vec_push(&parts, one(p));
    }
    if (sees(p, "AND") || sees(p, "OR"))
        FAILF(p, "سے پہلے اسی حکم میں %s آ چکا ہے۔ ایک حکم میں یا وَ آتا ہے یا أوْ، دو الگ سطریں لکھیں", word_text);
    result = parts.n == 1 ? parts.at[0] : listed_node(p, and ? N_AND : N_OR, "", &parts);
    vec_free(&parts);
    return result;
}

static Node *statement(Line *p) {
    deeper(p);
    Node *result;
    if (accept(p, "IF")) {
        Node *condition = statement(p);
        if (!accept(p, "THEN"))
            fail(p, tok(p)->kind == T_END_LINE ? "إنْ والی شرط کے بعد فَ نہیں آیا"
                                                : "سے پہلے فَ نہیں آیا، إنْ والی شرط کے بعد فَ لازم ہے");
        result = node(p, N_IF, "", 2, condition, statement(p));
    } else if (sees(p, "NOT") && is(&p->tokens[p->at + 1], "IF")) {
        p->at++;
        result = node(p, N_NOT, "", 1, statement(p));
    } else {
        result = joined(p);
    }
    p->depth--;
    return result;
}

/* ---------------- تعریف */
static const char *CATEGORIES[] = {"نوع", "فرد", "نسبت", "مقياس"};
static const char *DIMENSIONS[] = {"طول", "وزن", "وقت", "حرارت", "تيار"};
static const char *MODALITIES[] = {"ضروري", "داءم", "ممكن"};

static bool one_of(const char *s, const char *const *list, int n) {
    for (int i = 0; i < n; i++)
        if (!strcmp(s, list[i])) return true;
    return false;
}

static bool category_ahead(const Line *p, bool all) {
    const char *value = ahead(p, 2)->value;
    bool allowed = all ? one_of(value, CATEGORIES, 4) || one_of(value, DIMENSIONS, 5) : !strcmp(value, "فرد");
    return allowed && ahead(p, 3)->kind == T_END_LINE;
}

static Node *introduction(Line *p) {
    Node *name = tok(p)->kind == T_INDIVIDUAL ? base(p) : word(p, PESH);
    p->at++;
    return node(p, N_INTRODUCTION, "", 2, name, word(p, PESH));
}

static bool mentions_letter(const Line *p, int from, const char *letter_value) {
    for (int i = from; i < p->n; i++)
        if (p->tokens[i].kind == T_LETTER && is(&p->tokens[i], letter_value)) return true;
    return false;
}

static Node *library_definition(Line *p) {
    Node *name = name_word(p);
    Str holes = {.a = p->a};
    while (tok(p)->kind == T_LETTER) {
        const char *value = tok(p)->value;
        if (holes.len && letter_in(value, holes.s)) fail(p, "دو بار آیا ہے، ہر خالی جگہ کا حرف الگ ہوتا ہے");
        if (!strcmp(value, "ء")) fail(p, "ہمزہ ہے، الف چاہیے تو ا لکھیں");
        str_add(&holes, value);
        p->at++;
    }
    const char *all = str_done(&holes, p->a);
    if (!accept(p, "DEFINE")) fail(p, "سے پہلے : نہیں آیا، نئے لفظ کے بعد ایک حرف والی خالی جگہیں اور پھر : آتا ہے");
    if (tok(p)->kind == T_END_LINE) fail(p, "نئے لفظ کا مطلب نہیں لکھا");
    p->holes = all;
    int start = p->at, depth = p->depth;
    Node *meaning = NULL;
    jmp_buf attempt, *outer = p->stop;
    p->stop = &attempt;
    if (!setjmp(attempt)) {
        p->kinds = true;
        Node *value = sum(p);
        if (tok(p)->kind == T_END_LINE) meaning = value;
    }
    p->stop = outer;
    p->depth = depth;
    if (!meaning) {
        p->at = start;
        p->kinds = false;
        meaning = statement(p);
    }
    p->kinds = false;
    for (const char *h = all; *h; h += 2)
        if (!mentions_letter(p, start, internn(h, 2)))
            fail_at(p, &name->place, arena_printf(p->a, "کے مطلب میں خالی جگہ %.2s استعمال نہیں ہوئی", h));
    return node(p, N_LIBRARYDEF, all, 2, name, meaning);
}

static Node *part(Line *p) {
    if (!at_word(p, 0))
        unexpected(p, "تعریف ادھوری ہے، یہاں جنس یا فصل کا لفظ آتا ہے",
                   "لفظ کی تعریف میں نہیں آتا، یہاں جنس یا فصل کا لفظ چاہیے");
    return word(p, PESH);
}

static Node *word_definition(Line *p) {
    Node *w = word(p, PESH);
    if (!accept(p, "DEFINE")) fail(p, "سے پہلے : نہیں آیا، تعریف میں : سے پہلے ایک ہی لفظ آتا ہے");
    Vec kids = {.a = p->a};
    vec_push(&kids, w);
    vec_push(&kids, part(p));
    while (accept(p, "TIMES")) vec_push(&kids, part(p));
    if (sees(p, "AND") || sees(p, "OR")) fail(p, "لفظ کی تعریف میں نہیں آتا، جنس اور فصل × سے جڑتے ہیں، جیسے جسمٌ × نطقٌ");
    if (sees(p, "PLUS")) fail(p, "تعریف میں نہیں آتا، فکر میں جنس اور فصل × سے جڑتے ہیں، جیسے جسمٌ × نطقٌ");
    if (kids.n == 2)
        unexpected(p, "تعریف میں جنس کے ساتھ فصل بھی چاہیے، جیسے جسمٌ × نطقٌ", "سے پہلے × نہیں ہے، جنس اور فصل × سے جڑتے ہیں");
    Node *x = listed_node(p, N_WORDDEF, "", &kids);
    vec_free(&kids);
    return x;
}

/* حساب کے اندر کے سب چھوٹے حصے */
static void parts_of(Node *value, Vec *out) {
    DEEP();
    if (value->type == N_ARITHMETIC) { parts_of(value->kids[0], out); parts_of(value->kids[1], out); }
    else if (value->type == N_NEGATIVE || value->type == N_ROOT) parts_of(value->kids[0], out);
    else if (value->type == N_LISTED) { for (int i = 0; i < value->n; i++) parts_of(value->kids[i], out); }
    else if (quantifying(value)) vec_push(out, value->kids[0]);
    else if (value->type == N_QUANTITY) vec_push(out, value->kids[1]);
    else vec_push(out, value);
}

static Node *value_definition(Line *p) {
    Node *name = letter(p);
    if (name->type == N_VARIABLE)
        fail_at(p, &name->place, arena_printf(p->a, "ویری ایبل ہے، اس کی قیمت پہلے سے نہیں رکھی جاتی۔ قیمت کانسٹنٹ کی ہوتی ہے: %s",
                                              spaced_letters(p->a, CONSTANTS)));
    p->at++;
    Place start = here(p);
    p->kinds = measured_ahead(p);
    Node *value = sum(p);
    p->kinds = false;
    if (value->type == N_INDIVIDUAL) fail_at(p, &start, "فرد ہے، یہاں صرف عدد اور ایک حرف والے نام آتے ہیں");
    Vec parts = {.a = p->a};
    parts_of(value, &parts);
    for (int i = 0; i < parts.n; i++) {
        Node *x = parts.at[i];
        if (x->type == N_VARIABLE) {
            Place place = x->place;
            vec_free(&parts);
            fail_at(p, &place, "ویری ایبل ہے، کانسٹنٹ کی قیمت میں نامعلوم چیز نہیں آ سکتی");
        }
    }
    vec_free(&parts);
    return node(p, N_VALUEDEF, "", 2, name, value);
}

static Node *relation_definition(Line *p) {
    Place start = here(p);
    Node *new = statement(p);
    if (new->type != N_RELATION || new->denied)
        fail_at(p, &start, "سے شروع ہونے والی تعریف ٹھیک نہیں۔ : سے پہلے لفظ، کانسٹنٹ، یا نئی نسبت آتی ہے، جیسے س (صغرٌ) ص");
    for (int i = 1; i < new->n; i++) {
        Node *s = new->kids[i];
        if (s->type != N_VARIABLE) {
            Vec parts = {.a = p->a};
            parts_of(s, &parts);
            Place place = start;
            if (parts.n) place = ((Node *)parts.at[0])->place;
            vec_free(&parts);
            fail_at(p, &place, arena_printf(p->a, "نسبت کی تعریف میں نہیں آ سکتا۔ وہاں «کوئی بھی» مراد ہوتا ہے، اس لیے ویری ایبل لکھیں: %s",
                                            spaced_letters(p->a, VARIABLES)));
        }
        for (int j = 1; j < i; j++)
            if (node_same(new->kids[j], s))
                fail_at(p, &s->place, "دو بار آیا ہے، نسبت کی تعریف میں ہر فریق کا حرف الگ ہوتا ہے");
    }
    if (!accept(p, "DEFINE")) unexpected(p, UNFINISHED, NULL);
    Node *meaning = statement(p);
    Node *x = node(p, N_RELATIONDEF, "", 0);
    x->n = new->n + 1;
    x->kids = arena_alloc(p->a, (size_t)(x->n + 1) * sizeof *x->kids);
    memcpy(x->kids, new->kids, (size_t)new->n * sizeof *x->kids);
    x->kids[new->n] = meaning;
    return x;
}

static Node *definition(Line *p) {
    if (sees(p, "DEFINE")) fail(p, "سے پہلے وہ نام نہیں لکھا جس کی تعریف ہے");
    bool next_is_define = is(ahead(p, 1), "DEFINE");
    if (sees(p, "EVERY") || sees(p, "SOME") || sees(p, "NOT") || sees(p, "THING")
        || sees(p, "WHAT") || sees(p, "WHETHER") || sees(p, "WHY"))
        fail(p, "زبان کا اپنا لفظ ہے، اس کی تعریف نہیں لکھی جاتی");
    if (tok(p)->kind == T_WORD) {
        if (ahead(p, 1)->kind == T_LETTER) return library_definition(p);
        if (next_is_define && category_ahead(p, true)) return introduction(p);
        return word_definition(p);
    }
    if (tok(p)->kind == T_LETTER && next_is_define) return value_definition(p);
    if (tok(p)->kind == T_INDIVIDUAL && next_is_define) {
        if (category_ahead(p, false)) return introduction(p);
        fail(p, "فرد ہے، فرد کی تعریف نہیں ہوتی، صرف تعارف ہوتا ہے، جیسے 'سقراط' : فردٌ");
    }
    if (tok(p)->kind == T_NUMBER && next_is_define) fail(p, "عدد ہے، عدد کی تعریف نہیں ہوتی");
    return relation_definition(p);
}

/* ---------------- سطر کی قسم */
static const char *modality(Line *p) {
    const Token *t = tok(p);
    if (t->kind != T_WORD || !one_of(t->value, MODALITIES, 3)) return "";
    const Token *next = ahead(p, 1);
    if (next->kind == T_END_LINE || is(next, "DEFINE") || is(next, "EQUALS") || is_sign_name(next->value)) return "";
    return word(p, PESH)->s;
}

/* پوری سطر ایک حساب اور اس کے بعد ؟ ہے۔ آزما کر دیکھتا ہے، پھر واپس لوٹ آتا ہے */
static bool asks_value(Line *p) {
    volatile bool found = false;
    int start = p->at, depth = p->depth;
    jmp_buf attempt, *outer = p->stop;
    p->stop = &attempt;
    Mark before = arena_mark(p->a);
    if (!setjmp(attempt)) {
        p->kinds = kinds_ahead(p) || measured_ahead(p);
        sum(p);
        found = accept(p, "QUESTION") && tok(p)->kind == T_END_LINE;
    }
    arena_release(p->a, before);       /* آزمائشی درخت کسی کے کام کا نہیں */
    p->stop = outer;
    p->at = start;
    p->depth = depth;
    p->kinds = false;
    return found;
}

/* مترٌ = 100 × سنمٌ */
static bool unit_ahead(const Line *p) {
    const Token *r = p->tokens + p->at;
    return p->n - p->at == 6 && r[0].kind == T_WORD && is(&r[1], "EQUALS") && r[2].kind == T_NUMBER && is(&r[3], "TIMES")
        && r[4].kind == T_WORD;
}

static Node *unit_definition(Line *p) {
    Node *unit = word(p, PESH);
    p->at++;
    Node *count = placed(p, N_NUMBER, tok(p)->value, here(p));
    p->at += 2;
    Node *b = word(p, PESH);
    if (node_same(unit, b)) fail_at(p, &b->place, "دونوں طرف ہے، اکائی اپنے آپ سے نہیں بنتی");
    return node(p, N_UNITDEF, "", 3, unit, count, b);
}

/* ---------------- سوال کے لفظ: ما، هلْ، لِمَ، أييُ */
#define NO_MARK_AT_END "سوال کے آخر میں ؟ نہیں لکھا"

/* «أييُ»: لفظ أيي عام نام رہتا ہے، صرف سطر کے شروع میں سادہ پیش کے ساتھ سوال ہے (ایسی سطر پہلے ہمیشہ ایرر تھی) */
static bool which_ahead(const Line *p, bool defines) {
    const Token *t = tok(p);
    return !defines && t->kind == T_WORD && is(t, "ءيي") && token_last_mark(t) == PESH && !is_library_word(p, t->value)
        && (!t->marks[0] || t->marks[0] == ZABAR) && (!t->marks[1] || t->marks[1] == SAKIN);
}

static bool question_ahead(const Line *p, bool defines) {
    if (which_ahead(p, defines)) return true;
    return (sees(p, "WHAT") || sees(p, "WHETHER") || sees(p, "WHY")) && !is(ahead(p, 1), "DEFINE");
}

/* ما بشرٌ ؟، ما 'سقراط' ؟، ما 2 + 3 ؟ */
static Node *what_question(Line *p) {
    if (tok(p)->kind == T_END_LINE || sees(p, "QUESTION")) fail(p, "ما کے بعد نہیں لکھا کہ کس چیز کا پوچھنا ہے، جیسے ما بشرٌ ؟");
    if (sees(p, "EVERY") || sees(p, "SOME") || sees(p, "NOT") || sees(p, "IF"))
        fail(p, "ما کے بعد نہیں آتا، وہاں ایک نوع، فرد یا حساب آتا ہے۔ پورا حکم پوچھنا ہو تو هلْ لکھیں");
    p->kinds = kinds_ahead(p) || measured_ahead(p);
    Node *asked = at_word(p, 0) && !p->kinds ? word(p, PESH) : sum(p);
    p->kinds = false;
    if (tok(p)->kind != T_END_LINE && !sees(p, "QUESTION"))
        fail(p, "یہاں نہیں آ سکتا، ما کے بعد ایک نوع، فرد یا حساب اور پھر ؟ آتا ہے۔ پورا حکم پوچھنا ہو تو هلْ لکھیں");
    return node(p, asked->type == N_WORD || asked->type == N_INDIVIDUAL ? N_WHAT : N_VALUEQUESTION, "", 1, asked);
}

/* أييُ حييٍ بشرٌ ؟ : پہلے جنس، پھر نوع */
static Node *which_question(Line *p) {
    Node *genus = quantified(p, "أييُ", "أييُ حييٍ بشرٌ ؟");
    if (tok(p)->kind == T_INDIVIDUAL) fail(p, "فرد ہے، أييُ نوع کی فصل پوچھتا ہے۔ فرد کا پوچھنا ہو تو ما لکھیں، جیسے ما 'سقراط' ؟");
    if (tok(p)->kind == T_END_LINE || sees(p, "QUESTION")) fail(p, "أييُ کے بعد دوسری نوع نہیں لکھی، جیسے أييُ حييٍ بشرٌ ؟");
    if (!at_word(p, 0)) fail(p, "یہاں نہیں آ سکتا، أييُ کے بعد دو نوعیں آتی ہیں، جیسے أييُ حييٍ بشرٌ ؟");
    return node(p, N_WHICH, "", 2, genus, word(p, PESH));
}

static Node *question_line(Line *p, const char *jiha) {
    if (*jiha) fail(p, "سے پہلے سطر کے شروع میں جہت ہے، سوال پر جہت نہیں لکھی جاتی");
    const Token *t = tok(p);
    p->at++;
    Node *result;
    if (t->kind == T_WORD) {
        result = which_question(p);
    } else if (is(t, "WHAT")) {
        result = what_question(p);
    } else {
        const char *spelling = is(t, "WHY") ? "لِمَ" : "هلْ";
        if (tok(p)->kind == T_END_LINE || sees(p, "QUESTION")) FAILF(p, "%s کے بعد حکم نہیں لکھا، جیسے %s 'زيد' بشرٌ ؟", spelling, spelling);
        if (asks_value(p)) FAILF(p, "سے حساب شروع ہوتا ہے، %s کے بعد پورا حکم آتا ہے۔ قیمت پوچھنی ہو تو ما لکھیں، جیسے ما 2 + 3 ؟", spelling);
        result = node(p, N_QUESTION, t->value, 1, statement(p));
    }
    if (tok(p)->kind == T_END_LINE) fail(p, NO_MARK_AT_END);
    accept(p, "QUESTION");
    return result;
}

static Node *read_line(Line *p) {
    int line = tok(p)->line;
    const char *jiha = modality(p);
    Node *result;
    bool defines = false;
    for (int i = 0; i < p->n; i++)
        defines |= p->tokens[i].kind == T_SYMBOL && is(&p->tokens[i], "DEFINE");
    if (question_ahead(p, defines)) {
        result = question_line(p, jiha);
    } else if (accept(p, "ASSUME")) {
        Node *s = statement(p);
        if (!*jiha) jiha = modality(p);
        result = node(p, N_ASSUME, jiha, 1, s);
    } else if (accept(p, "THEREFORE")) {
        if (*jiha) fail(p, "سے پہلے جہت ہے، نتیجے کی جہت فکر خود نکالتی ہے");
        result = node(p, N_THEREFORE, "", 1, statement(p));
    } else if (defines) {
        if (*jiha) fail(p, "سے پہلے جہت ہے، تعریف اور تعارف پر جہت نہیں لکھی جاتی");
        result = definition(p);
    } else if (unit_ahead(p)) {
        result = unit_definition(p);
    } else if (asks_value(p)) {
        p->kinds = kinds_ahead(p) || measured_ahead(p);
        Node *value = sum(p);
        accept(p, "QUESTION");
        p->kinds = false;
        result = node(p, N_VALUEQUESTION, "", 1, value);
    } else {
        Node *s = statement(p);
        if (sees(p, "QUESTION") && *jiha) fail(p, "سے پہلے سطر کے شروع میں جہت ہے، سوال پر جہت نہیں لکھی جاتی");
        result = accept(p, "QUESTION") ? node(p, N_QUESTION, "", 1, s) : node(p, N_CLAIM, jiha, 1, s);
    }
    if (tok(p)->kind != T_END_LINE) unexpected(p, UNFINISHED, NULL);
    result->line = line;
    return result;
}

/* ---------------- پوری عبارت */
Parsed parse(Arena *a, const char *source, size_t len, const Map *library_words) {
    /* چھلانگ کے بعد بھی پڑھی جانے والی چیزیں arena میں، مقامی متغیروں میں نہیں */
    struct { Map words, units; Vec lines; Error *errors; int nerrors; } *s = arena_alloc(a, sizeof *s);
    s->words.a = s->units.a = s->lines.a = a;
    if (library_words)
        for (int i = 0; i < library_words->n; i++) map_put(&s->words, library_words->entries[i].key, library_words->entries[i].value);
    Lexed lexed = tokenize(a, source, len);
    int last_line = lexed.ntokens ? lexed.tokens[lexed.ntokens - 1].line : 0;
    bool *broken = arena_alloc(a, (size_t)(last_line + 1));
    s->errors = arena_alloc(a, (size_t)(lexed.nerrors + last_line + 1) * sizeof *s->errors);
    for (int i = 0; i < lexed.nerrors; i++) {
        broken[lexed.errors[i].line] = true;
        s->errors[s->nerrors++] = lexed.errors[i];
    }
    volatile int start = 0;
    for (volatile int i = 0; i < lexed.ntokens; i++) {
        if (lexed.tokens[i].kind != T_END_LINE) continue;
        if (!broken[lexed.tokens[i].line]) {
            /* سطر کے اندر DEPTH یا میموری کی حد لگے تو صرف وہی سطر چھوٹتی ہے */
            Trap t;
            lim_clear();
            Mark before = arena_mark(a);
            const void *kept[] = {s->words.entries, s->words.slots, s->units.entries, s->units.slots, s->lines.at};
            if (TRY(t, TRAP_DEPTH | TRAP_LIMIT)) {
                jmp_buf stop;
                Line p = {.a = a, .tokens = lexed.tokens + start, .n = i - start + 1, .words = &s->words, .units = &s->units,
                          .holes = "", .stop = &stop};
                if (!setjmp(stop)) {
                    Node *x = read_line(&p);
                    if (x->type == N_LIBRARYDEF) {
                        map_put(&s->words, x->kids[0]->s, (void *)(intptr_t)(strlen(x->s) / 2));
                    } else if (x->type == N_UNITDEF) {
                        map_put(&s->units, x->kids[0]->s, &s->units);
                        map_put(&s->units, x->kids[2]->s, &s->units);
                    } else if (x->type == N_INTRODUCTION && x->kids[0]->type == N_WORD && one_of(x->kids[1]->s, DIMENSIONS, 5)) {
                        map_put(&s->units, x->kids[0]->s, &s->units);
                    }
                    vec_push(&s->lines, x);
                } else {
                    s->errors[s->nerrors++] = p.error;
                }
                trap_pop(&t);
            } else {
                /* چھوٹی ہوئی سطر کا آدھا درخت چھوڑ دیں، تاکہ اگلی سطر کو جگہ ملے۔ فہرستیں اس بیچ بڑھی ہوں تو نہیں */
                const void *now[] = {s->words.entries, s->words.slots, s->units.entries, s->units.slots, s->lines.at};
                if (!memcmp(kept, now, sizeof kept)) arena_release(a, before);
                int number = lexed.tokens[i].line;
                const char *message = t.kind == TRAP_DEPTH ? TOO_NESTED : "یہ سطر پڑھی نہیں جا سکی";
                s->errors[s->nerrors++] = (Error){with_note(a, message), "", number, 1, 1};
            }
        }
        start = i + 1;
    }
    tokens_done();
    int n = s->lines.n, nerrors = s->nerrors;
    Parsed out = {arena_alloc(a, (size_t)(n + 1) * sizeof *out.lines), n,
                  arena_alloc(a, (size_t)(nerrors + 1) * sizeof *out.errors), nerrors};
    if (n) memcpy(out.lines, s->lines.at, (size_t)n * sizeof *out.lines);
    if (nerrors) {
        sort_errors(s->errors, nerrors);
        memcpy(out.errors, s->errors, (size_t)nerrors * sizeof *out.errors);
    }
    return out;
}

const char *parse_error_text(Arena *a, const Error *e) {
    if (!*e->text) return arena_printf(a, "سطر %d کے آخر میں: %s", e->line, e->message);
    return error_text(a, e);
}

/* ---------------- دکھانا */
static void outline(Arena *a, Str *out, const Node *x, int depth, const char *title);

static const char *head(Arena *a, const Node *x) {
    DEEP();
    Str s = {.a = a};
    switch (x->type) {
    case N_WORD: {
        const char *t = x->place.text ? x->place.text : "";
        size_t len = strlen(t), i = len;
        while (i && (t[i - 1] & 0xC0) == 0x80) i--;
        if (i) i--;
        uint32_t c = 0;
        utf8_get(t + i, len - i, &c);
        str_addn(&s, t, (c >= 0x064B && c <= 0x0650) || c == SAKIN ? i : len);
        break;
    }
    case N_INDIVIDUAL: str_printf(&s, "'%s'", x->s); break;
    case N_CONSTANT: str_printf(&s, "%s (کانسٹنٹ)", x->s); break;
    case N_VARIABLE: str_printf(&s, "%s (ویری ایبل)", x->s); break;
    case N_NUMBER: str_add(&s, x->s); break;
    case N_PI: str_add(&s, "π"); break;
    case N_LISTED: str_add(&s, "فہرست"); break;
    case N_EVERY: str_printf(&s, "ہر %s", head(a, x->kids[0])); break;
    case N_SOMEOF: str_printf(&s, "بعض %s", head(a, x->kids[0])); break;
    case N_NONEOF: str_printf(&s, "کوئی %s نہیں", head(a, x->kids[0])); break;
    case N_QUANTITY: str_printf(&s, "%s %s", x->kids[0]->s, head(a, x->kids[1])); break;
    case N_LIBRARYUSE: str_printf(&s, "لائبریری کا لفظ: %s", head(a, x->kids[0])); break;
    case N_INTRODUCTION: str_add(&s, "تعارف"); break;
    case N_UNITDEF: str_add(&s, "اکائی"); break;
    case N_LIBRARYDEF: str_add(&s, "لائبریری کا نیا لفظ"); break;
    case N_NEGATIVE: str_add(&s, "منفی"); break;
    case N_ROOT: str_add(&s, "جذر"); break;
    case N_ARITHMETIC: str_add(&s, strcmp(x->s, "^") ? x->s : "قوت"); break;
    case N_IS: str_add(&s, x->denied ? "نہیں ہے" : "ہے"); break;
    case N_RELATION: str_printf(&s, "%s%s", x->denied ? "نسبت نہیں ہے: " : "نسبت: ", head(a, x->kids[0])); break;
    case N_EQUAL: str_add(&s, "برابری"); break;
    case N_COMPARE: str_add(&s, strcmp(x->s, "<") ? "بڑا ہے (>)" : "چھوٹا ہے (<)"); break;
    case N_IF: str_add(&s, "شرط"); break;
    case N_NOT: str_add(&s, "پوری بات کی نفی"); break;
    case N_AND: str_add(&s, "سب سچ ہیں (وَ)"); break;
    case N_OR:
        if (x->every) str_printf(&s, "%s: کم از کم ایک سچ ہے (أوْ)", head(a, x->every));
        else str_add(&s, "کم از کم ایک سچ ہے (أوْ)");
        break;
    case N_WORDDEF: str_add(&s, "تعریف"); break;
    case N_RELATIONDEF: str_add(&s, "نسبت کی تعریف"); break;
    case N_VALUEDEF: str_add(&s, "قیمت"); break;
    case N_CLAIM: case N_ASSUME:
        str_add(&s, x->type == N_CLAIM ? "حکم" : "فرض");
        if (*x->s)
            str_printf(&s, "، جہت: %s", !strcmp(x->s, "ضروري") ? "ضروری" : !strcmp(x->s, "داءم") ? "ہمیشہ" : "ممکن");
        break;
    case N_THEREFORE: str_add(&s, "نتیجہ"); break;
    case N_QUESTION: str_add(&s, !strcmp(x->s, "WHY") ? "لِمَ کا سوال" : "سوال"); break;
    case N_VALUEQUESTION: str_add(&s, "قیمت کا سوال"); break;
    case N_WHAT: str_add(&s, "ما کا سوال"); break;
    case N_WHICH: str_add(&s, "أيّ کا سوال"); break;
    }
    return str_done(&s, a);
}

static void row(Str *out, int depth, const char *text) {
    for (int i = 0; i < depth; i++) str_add(out, "  ");
    str_add(out, text);
    str_add(out, "\n");
}

static void outline(Arena *a, Str *out, const Node *x, int depth, const char *title) {
    DEEP();
    row(out, depth, title ? arena_printf(a, "%s: %s", title, head(a, x)) : head(a, x));
    int d = depth + 1;
    switch (x->type) {
    case N_LISTED: case N_NEGATIVE: case N_ROOT: case N_ARITHMETIC: case N_EQUAL: case N_COMPARE: case N_NOT: case N_AND:
    case N_CLAIM: case N_ASSUME: case N_THEREFORE: case N_QUESTION: case N_VALUEQUESTION:
    case N_WHAT: case N_WHICH:
        for (int i = 0; i < x->n; i++) outline(a, out, x->kids[i], d, NULL);
        break;
    case N_LIBRARYUSE:
        for (int i = 1; i < x->n; i++) outline(a, out, x->kids[i], d, NULL);
        break;
    case N_INTRODUCTION: outline(a, out, x->kids[0], d, "نام"); outline(a, out, x->kids[1], d, "قسم"); break;
    case N_UNITDEF:
        outline(a, out, x->kids[0], d, "نام"); outline(a, out, x->kids[1], d, "گنتی"); outline(a, out, x->kids[2], d, "بنیاد");
        break;
    case N_LIBRARYDEF:
        outline(a, out, x->kids[0], d, "لفظ");
        row(out, d, arena_printf(a, "خالی جگہیں: %s", spaced_letters(a, x->s)));
        row(out, d, "مطلب");
        outline(a, out, x->kids[1], d + 1, NULL);
        break;
    case N_IS: outline(a, out, x->kids[0], d, "کس پر"); outline(a, out, x->kids[1], d, "کیا"); break;
    case N_RELATION: {
        static const char *NUMBERS[] = {"پہلا", "دوسرا", "تیسرا", "چوتھا"};
        for (int i = 1; i < x->n; i++)
            outline(a, out, x->kids[i], d, i <= 4 ? arena_printf(a, "%s فریق", NUMBERS[i - 1]) : arena_printf(a, "فریق %d", i));
        break;
    }
    case N_IF:
        row(out, d, "اگر"); outline(a, out, x->kids[0], d + 1, NULL);
        row(out, d, "تو"); outline(a, out, x->kids[1], d + 1, NULL);
        break;
    case N_OR:
        for (int i = 0; i < x->n; i++) {
            if (x->every) outline(a, out, x->kids[i]->kids[1], d, x->kids[i]->denied ? "کیا نہیں" : "کیا");
            else outline(a, out, x->kids[i], d, NULL);
        }
        break;
    case N_WORDDEF:
        outline(a, out, x->kids[0], d, "لفظ"); outline(a, out, x->kids[1], d, "جنس");
        for (int i = 2; i < x->n; i++) outline(a, out, x->kids[i], d, "فصل");
        break;
    case N_RELATIONDEF: {
        Node relation = *x;
        relation.type = N_RELATION;
        relation.n = x->n - 1;
        outline(a, out, &relation, d, NULL);
        row(out, d, "مطلب");
        outline(a, out, x->kids[x->n - 1], d + 1, NULL);
        break;
    }
    case N_VALUEDEF: outline(a, out, x->kids[0], d, "نام"); outline(a, out, x->kids[1], d, "قیمت"); break;
    default: break;
    }
}

void parser_show(Str *out, const char *source, size_t len) {
    Arena a = {0};
    Parsed found = parse(&a, source, len, NULL);
    for (int i = 0; i < found.nlines; i++) {
        str_printf(out, "سطر %d\n", found.lines[i]->line);
        outline(&a, out, found.lines[i], 0, NULL);
    }
    for (int i = 0; i < found.nerrors; i++) str_printf(out, "غلطی: %s\n", parse_error_text(&a, &found.errors[i]));
    arena_reset(&a);
}
