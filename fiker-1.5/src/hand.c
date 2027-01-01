/* ہاتھ کے دو کام: چار سوال (ما، هلْ، لِمَ، أييُ)، اور ایجنٹ کی شرط کو چلانا (پوچھنا، لائبریری کھولنا، لکھنا)۔
   ہاتھ خود کوئی فیصلہ نہیں کرتا: کون سا کام کرنا ہے، یہ قاعدوں سے ثابت ہوتا ہے، اور ثبوت Kernel دیتا ہے۔
   علم (لائبریری) اور قاعدے (ایجنٹ) ہمیشہ الگ الگ پروگرام بن کر چلتے ہیں۔ لکھا صرف ایک جگہ جاتا ہے: save()۔ */
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <sys/file.h>
#include <sys/stat.h>
#include <unistd.h>
#include "hand.h"
#include "judge.h"
#include "lexer.h"
#include "output.h"

#define TRIES 3                                             /* ایک ہی بات زیادہ سے زیادہ اتنی بار پوچھی جائے */
#define MOST_ACTS 30                                        /* سوالوں کے ایک دور میں زیادہ سے زیادہ اتنے کام */

static Arena own;                                           /* ہاتھ کی اپنی چیزیں، پروگرام بدلنے پر خالی نہیں ہوتیں */

/* ---------------- فولڈر کی فائلیں۔ راستے باہر سے ملتے ہیں، تاکہ ہر ایجنٹ کے لیے یہی کوڈ چلے */
/* شرط کے لفظ: پہلے تین کام (نسبت)، باقی سوال کی قسم اور حال (نوع)۔ لفظ hath.txt سے آتے ہیں */
typedef enum {
    DO_ASK, DO_OPEN, DO_WRITE, Q_MA, Q_HAL, Q_LIM, Q_AYY, IS_UNKNOWN, IS_BARE, IS_SILENT, IS_ACCEPTED, IS_SOUND, NWORDS
} Word;
#define NACTS 3
static const char *const WORD_KEYS[NWORDS] = {"پوچھنا", "کھولنا", "لکھنا", "ما", "هل", "لم", "أي",
                                              "نامعلوم", "بےوجہ", "انکار", "مانا", "ٹھیک"};

typedef struct { const char *path, *s; size_t len; } File;  /* s: پوری فائل، جیسی ہے */
typedef struct { const char *name; File file; bool tried, open; } Shelf;    /* ساتھ والی لائبریری */
typedef struct {
    File library, agent, common, words;
    const char *word[NWORDS];                               /* آخری تنوین کے ساتھ، جیسے سولٌ */
    VEC(Shelf) shelves;
} Hand;

/* کھلا سوال۔ سوالوں کے ایک دور میں ایک ہی رہتا ہے، ہر چکر میں دوبارہ دیکھا جاتا ہے */
typedef struct {
    Word kind;                  /* Q_MA، Q_HAL، Q_LIM، Q_AYY */
    const char *key;            /* ما اور أييُ: لفظ؛ هلْ اور لِمَ: بات */
    const char *genus;          /* أييُ */
    const char *name;           /* شرط والے پروگرام میں نام: 'سوال N' */
    int number, direct;         /* direct: لِمَ میں وہ سطر جس میں یہی بات سیدھی لکھی ہے */
    bool open, bare, silent, accepted;
    bool asked[2], wrote[2];    /* دونوں حالوں (نامعلوم، بےوجہ) میں ایک ایک بار */
    const char *lines;          /* ہاں کے بعد لکھنے کو تیار */
    const char *why;            /* لِمَ: سیدھی سطر چھوڑ کر ملی ہوئی وجہ */
} Gap;
typedef VEC(Gap) Gaps;
typedef struct { int gap; Word act; int shelf; } Act;       /* shelf: -1 اپنی */
typedef VEC(Act) Acts;

static bool read_file(File *file) {
    FILE *f = fopen(file->path, "rb");
    if (!f) {
        if (errno == ENOENT) fprintf(stderr, "%s نام کی فائل نہیں ملی۔ نام اور فولڈر دیکھ لیں\n", file->path);
        else fprintf(stderr, "%s نہیں کھلی: %s\n", file->path, strerror(errno));
        return false;
    }
    Str text = {.a = &own};
    str_add(&text, "");
    char chunk[65536];
    size_t got;
    while ((got = fread(chunk, 1, sizeof chunk, f)) > 0) str_addn(&text, chunk, got);
    int failed = ferror(f) ? errno : 0;
    fclose(f);
    if (failed) {
        fprintf(stderr, "%s نہیں کھلی: %s\n", file->path, strerror(failed));
        return false;
    }
    if (!out_valid_utf8(text.s, text.len) || memchr(text.s, 0, text.len)) {
        fprintf(stderr, "%s سادہ عبارت کی فائل نہیں۔ اسے UTF-8 والی .txt فائل بنا کر رکھیں\n", file->path);
        return false;
    }
    file->s = text.s;
    file->len = text.len;
    return true;
}

/* ---------------- فکر کو دیا جانے والا پروگرام */
static bool is_break(uint32_t c) {                          /* Lexer والی فہرست */
    return (c >= 0x0A && c <= 0x0D) || (c >= 0x1C && c <= 0x1E) || c == 0x85 || c == 0x2028 || c == 0x2029;
}

static int count_lines(const Str *text) {
    int lines = 0;
    uint32_t c = '\n';
    for (size_t i = 0; i < text->len;) {
        i += (size_t)utf8_get(text->s + i, text->len - i, &c);
        if (!is_break(c)) continue;
        if (c == '\r' && i < text->len && text->s[i] == '\n') i++;
        lines++;
    }
    return lines + !is_break(c);
}

static Str program(void) {
    Str text = {.a = &own};
    str_add(&text, "");
    return text;
}

static void add_file(Str *to, const File *file) {
    size_t skip = file->len >= 3 && !memcmp(file->s, "\xEF\xBB\xBF", 3) ? 3 : 0;
    str_addn(to, file->s + skip, file->len - skip);
    if (to->len && to->s[to->len - 1] != '\n') str_add(to, "\n");
}

/* ---------------- فکر کو چلا کر جو چاہیے وہ اٹھا لینا */
typedef struct {
    int line; Role role; Asks asks; Answer answer; bool limited, direct; const char *word, *why; const Ints *on;
} Seen;
typedef struct { const char *text; Job job; bool builtin, told, defined; } Known;    /* text: آخری اعراب کے بغیر */
typedef struct { int line; const char *text; } What;        /* «ما لفظ ؟» کا لفظ، آخری اعراب کے بغیر */
typedef struct { int line; const char *text, *plain; } Wrong;
typedef struct {
    const Str *source;
    int skip;                                               /* ہاتھ کی اپنی سطریں، ایرر کے سطر نمبر میں نہ گنی جائیں */
    VEC(Seen) rows;
    VEC(Known) names;
    VEC(What) whats;
    VEC(Wrong) errors;
    const char *stopped;                                    /* حد لگی، کچھ نہیں بنا */
} Thought;

static bool is_mark(uint32_t c) { return (c >= 0x064B && c <= 0x0650) || c == 0x0652; }

/* لفظ آخری اعراب کے بغیر */
static const char *bare(const char *word) {
    size_t len = strlen(word), i = len;
    while (i && (word[i - 1] & 0xC0) == 0x80) i--;
    if (i) i--;
    uint32_t c = 0;
    utf8_get(word + i, len - i, &c);
    return arena_strn(&own, word, is_mark(c) ? i : len);
}

static Seen see(const Judge *j, const Verdict *v) {
    Seen seen = {.line = v->line, .role = v->role, .answer = v->answer, .limited = v->limit != NULL};
    for (int i = 0; i < j->lines.n; i++) {
        const Meaning *m = j->lines.at[i];
        if (m->line != v->line) continue;
        seen.asks = m->asks;
        /* تعریف مانگنے کے لائق صرف وہ نوع ہے جو زبان کی اپنی نہ ہو اور جس کی تعریف نہ ہو */
        if (m->role == R_ASK && m->asks == ASK_WHAT && m->asked->tag == X_NAME && m->asked->name->job == J_KIND
            && !m->asked->name->builtin && !m->asked->name->defined)
            seen.word = arena_printf(&own, "%s", m->asked->name->text);
    }
    for (int i = 0; i < v->notes.n; i++)
        if (!strncmp(v->notes.at[i], "کیونکہ", strlen("کیونکہ"))) seen.why = arena_printf(&own, "%s", v->notes.at[i]);
    /* لِمَ: ثبوت ایک ہی سطر ہے اور اس سطر میں وہی بات لکھی ہے، تو یہ وجہ نہیں */
    if (v->proof && v->proof->nlines == 1 && v->answer == A_YES) {
        const Meaning *asked = NULL, *on = NULL;
        for (int i = 0; i < j->lines.n; i++) {
            if (j->lines.at[i]->line == v->line) asked = j->lines.at[i];
            if (j->lines.at[i]->line == v->proof->lines[0] && j->lines.at[i]->role == R_CLAIM) on = j->lines.at[i];
        }
        seen.direct = asked && on && asked->asks == ASK_WHY && asked->nfacts == 1 && on->nfacts == 1
                      && x_is(asked->facts[0], on->facts[0]);
    }
    if (v->proof) {
        Ints *on = ints_new(&own, v->proof->nlines);
        for (int i = 0; i < on->n; i++) on->at[i] = v->proof->lines[i];
        seen.on = on;
    }
    return seen;
}

static void think_work(void *ctx) {
    Thought *t = ctx;
    out_fresh();
    Trap trap;
    lim_clear();
    if (!TRY(trap, TRAP_DEPTH | TRAP_LIMIT)) {
        base_limit = 0;
        const char *note = lim_note();
        t->stopped = arena_printf(&own, "%s", note ? note : "حد لگی");
        return;
    }
    Parsed parsed = parse(&scratch, t->source->s, t->source->len, NULL);
    for (int i = 0; i < parsed.nlines; i++) {
        const Node *line = parsed.lines[i];
        if (line->type == N_WHAT && line->kids[0]->type == N_WORD)
            PUSH(&own, t->whats, ((What){line->line, bare(line->kids[0]->place.text)}));
        if (line->type == N_WHICH)                          /* پہلے جنس، پھر نوع */
            for (int k = 0; k < 2; k++)
                if (line->kids[k]->type == N_WORD) PUSH(&own, t->whats, ((What){line->line, bare(line->kids[k]->place.text)}));
    }
    static Elaborated el;
    el = elaborate(&held, t->source->s, t->source->len, NULL);
    Judge *j = arena_alloc(&held, sizeof *j);
    ju_init(j, &el);
    trap_pop(&trap);
    ju_run(j);
    base_limit = 0;                                         /* نتیجہ اٹھانے کی جگہ حد میں نہیں گنی جاتی */
    for (int i = 0; i < j->verdicts.n; i++) PUSH(&own, t->rows, see(j, &j->verdicts.at[i]));
    for (int i = 0; i < el.nnames; i++) {
        const Name *n = el.names[i];
        PUSH(&own, t->names, ((Known){arena_printf(&own, "%s", n->text), n->job, n->builtin, n->builtin || n->introduced || n->defined,
                                   n->defined}));
    }
    for (int i = 0; i < el.nerrors; i++) {
        Error moved = el.errors[i];
        if (moved.line > t->skip) moved.line -= t->skip;
        const Error *e = &moved;
        const char *plain = e->text && *e->text ? arena_printf(&own, "«%s» %s", e->text, e->message)
                                                : arena_printf(&own, "%s", e->message);
        PUSH(&own, t->errors, ((Wrong){e->line, error_text(&own, e), plain}));
    }
    for (int i = 0; i < j->errors.n; i++) {
        const Error *e = &j->errors.at[i];
        PUSH(&own, t->errors, ((Wrong){e->line, arena_printf(&own, "سطر %d: %s", e->line, e->message), arena_printf(&own, "%s", e->message)}));
    }
}

static Thought think_after(const Str *source, int skip) {
    Thought t = {.source = source, .skip = skip};
    run_deep(think_work, &t);
    return t;
}

static Thought think(const Str *source) { return think_after(source, 0); }

static const Seen *row_at(const Thought *t, int line) {
    for (int i = 0; i < t->rows.n; i++)
        if (t->rows.at[i].line == line) return &t->rows.at[i];
    return NULL;
}

static bool fine(const Thought *t) { return !t->stopped && !t->errors.n; }

static void show_errors(const Thought *t, const char *before) {
    if (t->stopped) printf("%s%s\n", before, t->stopped);
    for (int i = 0; i < t->errors.n; i++) printf("%s%s\n", before, t->errors.at[i].text);
}

static const Known *known(const Thought *t, const char *word) {
    for (int i = 0; i < t->names.n; i++)
        if (!strcmp(t->names.at[i].text, word)) return &t->names.at[i];
    return NULL;
}

/* پروگرام میں یہ لفظ ہے مگر کہیں بتایا نہیں گیا */
static bool untold(const Thought *t, const char *word) {
    const Known *n = known(t, word);
    return n && !n->told;
}

/* ---------------- شروع کی جانچ: ایک بھی ایرر ہو تو کوئی کام نہیں */
/* لائبریری میں صرف علم، ایجنٹ میں صرف قاعدے: سوال اور فرضٌ نہیں، کیونکہ فرضٌ کے نیچے لکھی سطر پکی نہیں رہتی */
static bool only_facts(const Thought *t, const char *title) {
    if (!fine(t)) {
        printf("%s میں ایرر ہے، اس لیے کوئی کام نہیں ہوا:\n", title);
        show_errors(t, "  ");
        return false;
    }
    for (int i = 0; i < t->rows.n; i++) {
        Role role = t->rows.at[i].role;
        if (role != R_ASSUME && role != R_THEREFORE && role != R_QUESTION && role != R_ASK) continue;
        printf("%s کی سطر %d %s ہے۔ یہاں صرف پکی باتیں لکھی جاتی ہیں، اس لیے کوئی کام نہیں ہوا\n", title,
               t->rows.at[i].line, ROLE_NAMES[role == R_ASK ? R_QUESTION : role]);
        return false;
    }
    return true;
}

static bool library_ready(const Hand *h) {
    Str text = program();
    add_file(&text, &h->library);
    Thought t = think(&text);
    return only_facts(&t, h->library.path);
}

/* کون سا لفظ کس کام کا ہے: hath.txt، ہر سطر «کام = لفظ» */
static bool read_words(Hand *h) {
    int number = 0;
    char *text = arena_strn(&own, h->words.s, h->words.len), *line = text;
    if (!strncmp(line, "\xEF\xBB\xBF", 3)) line += 3;
    for (char *next; line; line = next) {
        next = strchr(line, '\n');
        if (next) *next++ = 0;
        number++;
        char *at = out_stripped(line, strlen(line));
        if (!*at || *at == '#') continue;
        char *equals = strchr(at, '=');
        int key = NWORDS;
        if (equals) {
            char *name = out_stripped(at, (size_t)(equals - at));
            for (key = 0; key < NWORDS && strcmp(WORD_KEYS[key], name); key++) {}
        }
        const char *word = equals ? out_stripped(equals + 1, strlen(equals + 1)) : "";
        if (key == NWORDS || h->word[key] || !*word) {
            printf("%s، سطر %d ٹھیک نہیں۔ «کام = لفظ» لکھیں، ہر کام ایک بار۔ کام یہ ہیں:", h->words.path, number);
            for (int k = 0; k < NWORDS; k++) printf("%s %s", k ? "،" : "", WORD_KEYS[k]);
            putchar('\n');
            return false;
        }
        h->word[key] = arena_printf(&own, "%sٌ", bare(word));
    }
    for (int key = 0; key < NWORDS; key++)
        if (!h->word[key]) {
            printf("%s میں «%s» کا لفظ نہیں لکھا\n", h->words.path, WORD_KEYS[key]);
            return false;
        }
    return true;
}

/* ہاتھ کے اپنے فرد: انسان، اپنی لائبریری، اور ساتھ والی ہر لائبریری۔ فائلوں سے پہلے آتے ہیں */
static Str declared(const Hand *h, int *lines) {
    Str text = program();
    str_add(&text, "'انسان' : فردٌ\n'اپنی' : فردٌ\n");
    for (int i = 0; i < h->shelves.n; i++) str_printf(&text, "'%s' : فردٌ\n", h->shelves.at[i].name);
    if (lines) *lines = 2 + h->shelves.n;
    return text;
}

static Str rules(const Hand *h, int *skip) {
    Str text = declared(h, skip);
    add_file(&text, &h->common);
    add_file(&text, &h->agent);
    return text;
}

static bool agent_ready(const Hand *h) {
    int skip;
    Str common = declared(h, &skip);
    add_file(&common, &h->common);
    Thought one = think_after(&common, skip);
    if (!only_facts(&one, h->common.path)) return false;
    Str text = rules(h, &skip);
    Thought t = think_after(&text, skip);
    if (!only_facts(&t, arena_printf(&own, "%s اور %s (ملا کر، سطر نمبر بھی ملا کر)", h->common.path, h->agent.path))) return false;
    for (int key = 0; key < NWORDS; key++) {
        Job job = key < NACTS ? J_RELATION : J_KIND;
        const Known *n = known(&t, bare(h->word[key]));
        if (n && n->told && !n->builtin && n->job == job) continue;
        printf("%s میں «%s = %s» ہے، مگر قاعدوں میں %s : %s نہیں لکھا\n", h->words.path, WORD_KEYS[key], h->word[key],
               h->word[key], job == J_KIND ? "نوعٌ" : "نسبةٌ");
        return false;
    }
    return true;
}

/* نوع، نسبت یا فرد کا تعارف؛ باقی قسموں کا ہاتھ خود نہیں لکھتا: NULL */
static const char *intro(const Known *n) {
    if (n->job == J_KIND) return arena_printf(&own, "%sٌ : نوعٌ", n->text);
    if (n->job == J_RELATION) return arena_printf(&own, "%sٌ : نسبةٌ", n->text);
    if (n->job == J_INDIVIDUAL) return arena_printf(&own, n->text[0] == '\'' ? "%s : فردٌ" : "'%s' : فردٌ", n->text);
    return NULL;
}

/* ---------------- ساتھ والی لائبریریاں */
static int by_name(const void *a, const void *b) { return strcmp(((const Shelf *)a)->name, ((const Shelf *)b)->name); }

/* اوپر والے فولڈر کا ہر فولڈر جس میں library.txt ہو، اپنے کے سوا */
static void find_targets(Hand *h, const char *above) {
    DIR *dir = opendir(*above ? above : ".");
    if (!dir) return;
    struct stat mine, other;
    bool have = !stat(h->library.path, &mine);
    for (struct dirent *at; (at = readdir(dir));) {
        const char *name = at->d_name;
        if (*name == '.' || strchr(name, '\'') || !out_valid_utf8(name, strlen(name))
            || !strcmp(name, "انسان") || !strcmp(name, "اپنی")) continue;
        const char *path = arena_printf(&own, "%s%s/library.txt", above, name);
        if (stat(path, &other) || !S_ISREG(other.st_mode)) continue;
        if (have && other.st_dev == mine.st_dev && other.st_ino == mine.st_ino) continue;
        PUSH(&own, h->shelves, ((Shelf){.name = arena_printf(&own, "%s", name), .file = {.path = path}}));
    }
    closedir(dir);
    if (h->shelves.n > 1) qsort(h->shelves.at, (size_t)h->shelves.n, sizeof *h->shelves.at, by_name);
}

/* کھلی ہوئی لائبریریاں، پھر اپنی، ایک پروگرام۔ ایک جیسی تعارف یا تعریف والی سطر ایک ہی بار رہتی ہے، اور جو لفظ
   پہلے آ چکا ہو اس کا «… : نوعٌ» دوبارہ نہیں گنا جاتا: ایسی سطر خالی بن جاتی ہے، تاکہ سطر نمبر نہ ہلیں */
static void add_once(Str *to, Strs *had, Strs *names, const File *file) {
    Str one = program();
    add_file(&one, file);
    for (char *line = one.s, *next; *line; line = next) {
        next = strchr(line, '\n');
        *next++ = 0;
        char *copy = arena_printf(&own, "%s", line);
        const char *plain = out_stripped(copy, strlen(copy)), *colon = strchr(plain, ':');
        bool again = false;
        if (colon) {
            char *left = arena_strn(&own, plain, (size_t)(colon - plain)), *right = arena_printf(&own, "%s", colon + 1);
            const char *name = out_stripped(left, strlen(left));
            const char *what = out_stripped(right, strlen(right));
            bool plainly = !strcmp(what, "نوعٌ") || !strcmp(what, "نسبةٌ") || !strcmp(what, "فردٌ");
            for (int i = 0; i < had->n && !again; i++) again = !strcmp(had->at[i], plain);
            for (int i = 0; i < names->n && !again && plainly; i++) again = !strcmp(names->at[i], name);
            if (!again) {
                PUSH(&own, *had, plain);
                PUSH(&own, *names, name);
            }
        }
        str_printf(to, "%s\n", again ? "" : line);
    }
}

/* mine: اپنی لائبریری، جیسی ہے یا نئی سطروں سمیت۔ extra: ابھی کھولی جا رہی لائبریری */
static Str combined(const Hand *h, const File *extra, const File *mine) {
    Str text = program();
    Strs had = {0}, names = {0};
    bool any = extra != NULL;
    for (int i = 0; i < h->shelves.n; i++) any |= h->shelves.at[i].open;
    if (!any) {                                             /* اکیلی اپنی: بالکل جیسی ہے */
        add_file(&text, mine);
        return text;
    }
    for (int i = 0; i < h->shelves.n; i++)
        if (h->shelves.at[i].open) add_once(&text, &had, &names, &h->shelves.at[i].file);
    if (extra) add_once(&text, &had, &names, extra);
    add_once(&text, &had, &names, mine);
    return text;
}

static Str knowledge(const Hand *h, const File *extra) { return combined(h, extra, &h->library); }

static void do_open(Hand *h, int i) {
    Shelf *shelf = &h->shelves.at[i];
    shelf->tried = true;
    if (!read_file(&shelf->file)) return;
    Str alone = program();
    add_file(&alone, &shelf->file);
    Thought one = think(&alone);
    if (!only_facts(&one, shelf->file.path)) return;
    Str all = knowledge(h, &shelf->file);
    Thought t = think(&all);
    if (!fine(&t)) {
        printf("«%s» لائبریری نہیں کھلی: %s اور %s ایک ساتھ نہیں چلتیں:\n", shelf->name, shelf->file.path, h->library.path);
        show_errors(&t, "  ");
        return;
    }
    shelf->open = true;
    printf("«%s» لائبریری کھولی (صرف پڑھنے کو)۔\n", shelf->name);
}

/* ---------------- سننا */
/* اگلی سطر، دونوں طرف کی خالی جگہ کے بغیر۔ بند ہو جائے تو NULL */
static const char *listen(void) {
    fputs("> ", stdout);
    fflush(stdout);
    char *line = NULL;
    size_t room = 0;
    ssize_t n = getline(&line, &room, stdin);
    if (n < 0) {
        free(line);
        putchar('\n');
        return NULL;
    }
    const char *text = out_valid_utf8(line, (size_t)n) && !memchr(line, 0, (size_t)n)
                     ? arena_printf(&own, "%s", out_stripped(line, (size_t)n)) : "\x01";     /* خراب لکھائی: کوئی لفظ نہیں */
    free(line);
    return text;
}

/* ي/ی، ك/ک اور ه/ھ/ہ کا فرق اور فالتو خالی جگہ چھوڑ کر */
static bool said(const char *text, const char *wanted) {
    for (;;) {
        uint32_t c[2];
        for (int k = 0; k < 2; k++) {
            const char **s = k ? &wanted : &text;
            c[k] = 0;
            int used = **s ? utf8_get(*s, strlen(*s), &c[k]) : 0;
            *s += used;
            if (used && u_is_space(c[k])) {
                c[k] = ' ';
                uint32_t more;
                while (**s && (used = utf8_get(*s, strlen(*s), &more)) && u_is_space(more)) *s += used;
            }
            if (c[k] == 0x064A || c[k] == 0x0649) c[k] = 0x06CC;
            if (c[k] == 0x0643) c[k] = 0x06A9;
            if (c[k] == 0x0647 || c[k] == 0x06BE) c[k] = 0x06C1;
        }
        if (c[0] != c[1]) return false;
        if (!c[0]) return true;
    }
}

static bool dont_know(const char *text) {
    return !text || !*text || said(text, "معلوم نہیں") || said(text, "نہیں معلوم") || said(text, "پتا نہیں") || said(text, "نہیں");
}

/* کیا یہ ایک ہی لفظ دو طرح لکھا ہوا ہے؟ حروف Lexer کی نظر سے ملائے جاتے ہیں (ي/ی وغیرہ ایک)، اور اعراب
   تب ہی فرق ڈالتے ہیں جب ایک ہی حرف پر دونوں میں الگ الگ لکھے ہوں */
static bool same_word(const char *a, const char *b) {
    Token t[2] = {0};
    for (int i = 0; i < 2; i++) {                           /* Lexer کو آخری اعراب چاہیے */
        const char *full = arena_printf(&own, "%sٌ", i ? b : a);
        Lexed found = tokenize(&own, full, strlen(full));
        t[i] = found.tokens[0];                             /* اگلی tokenize پچھلی فہرست مٹا دیتی ہے، اس لیے نقل */
    }
    if (t[0].kind != T_WORD || t[1].kind != T_WORD || strcmp(t[0].value, t[1].value)) return false;
    for (int i = 0; i < t[0].nmarks - 1 && i < t[1].nmarks - 1; i++)
        if (t[0].marks[i] && t[1].marks[i] && t[0].marks[i] != t[1].marks[i]) return false;
    return true;
}

/* ایک لفظ لیتا ہے، آخری اعراب خود پیش کی تنوین کرتا ہے۔ معلوم نہ ہو تو NULL */
static const char *ask_word(const char *question, const char *const *taken, int ntaken) {
    for (int i = 0; i < TRIES; i++) {
        printf("%s\n", question);
        const char *text = listen();
        if (dont_know(text)) return NULL;
        const char *word = bare(text);
        const char *why = NULL;
        for (int k = 0; k < ntaken && !why; k++)
            if (same_word(word, taken[k])) why = arena_printf(&own, "«%s» پہلے آ چکا ہے، کوئی دوسرا لفظ چاہیے", word);
        if (!why) {                                         /* لفظ ٹھیک ہے یا نہیں، یہ فکر ہی بتاتی ہے */
            Str alone = program();
            str_printf(&alone, "%sٌ : نوعٌ\n", word);
            Thought t = think(&alone);
            if (t.stopped) why = t.stopped;
            else if (t.errors.n) why = t.errors.at[0].plain;
            else if (t.rows.n == 1 && t.rows.at[0].role == R_INTRODUCTION && t.names.n == 1) return word;
            else why = "صرف ایک لفظ لکھیں";
        }
        printf("یہ لفظ نہیں چلا: %s\n", why);
    }
    printf("%d بار پوچھ لیا، اسے ابھی «معلوم نہیں» رہنے دیتے ہیں۔\n", TRIES);
    return NULL;
}

/* 1: ہاں، 0: نہیں، -1: معلوم نہیں */
static int ask_choice(const char *question) {
    for (int i = 0; i < TRIES; i++) {
        printf("%s\n", question);
        const char *text = listen();
        if (text && (said(text, "ہاں") || said(text, "جی") || said(text, "جی ہاں"))) return 1;
        if (text && (said(text, "نہیں") || said(text, "جی نہیں"))) return 0;
        if (dont_know(text)) return -1;
        printf("«ہاں» یا «نہیں» لکھیں۔\n");
    }
    return -1;
}

/* ---------------- جانچنا */
static bool empty_kind(const Seen *row) { return row && row->answer == A_YES; }

static const char *line_list(const Ints *on) {
    Str s = {.a = &own};
    str_add(&s, "");
    for (int i = 0; on && i < on->n; i++) str_printf(&s, "%s%d", !i ? "" : i == on->n - 1 ? " اور " : "، ", on->at[i]);
    return s.s;
}

/* نئی سطریں پچھلی باتوں کے ساتھ چلتی ہیں یا نہیں۔ with: علم اور نئی سطریں۔ probe اور goal: لکھنے کے بعد سوال کا
   جواب want آنا چاہیے۔ فکر ایسی تعریف بھی مان لیتی ہے جس کی کوئی چیز ہو ہی نہ سکے، اس لیے ہر نوع پر
   «لا شيءَ … شيءٌ ؟» بھی پوچھا جاتا ہے: جو نوع نئی سطروں سے ناممکن ہو جائے وہ ٹکراؤ ہے */
static bool sound(const Hand *h, const Str *with, const Str *probe, const char *goal, Answer want) {
    Thought plain = think(with);
    if (!fine(&plain)) {
        printf("یہ پچھلی باتوں کے ساتھ نہیں چلتی:\n");
        show_errors(&plain, "  ");
        return false;
    }
    Strs kinds = {0};
    for (int i = 0; i < plain.names.n; i++) {
        const Known *n = &plain.names.at[i];
        if (n->job == J_KIND && !n->builtin) PUSH(&own, kinds, n->text);
    }
    Str asked = program();
    str_addn(&asked, probe->s, probe->len);
    int line = count_lines(&asked) + 1;
    str_printf(&asked, "%s\n", goal);
    Thought answer = think(&asked);
    const Seen *got = row_at(&answer, line);
    if (!fine(&answer) || !got || got->answer != want) {
        printf("جانچ پوری نہیں ہوئی، اس لیے محفوظ نہیں ہوگا۔\n");
        show_errors(&answer, "  ");
        return false;
    }
    Str after = program(), before = knowledge(h, NULL);
    str_addn(&after, with->s, with->len);
    int first = count_lines(&after) + 1;
    for (int i = 0; i < kinds.n; i++) str_printf(&after, "لا شيءَ %sٍ شيءٌ ؟\n", kinds.at[i]);
    Thought now = think(&after);
    if (!fine(&now)) {
        printf("جانچ پوری نہیں ہوئی، اس لیے محفوظ نہیں ہوگا۔\n");
        show_errors(&now, "  ");
        return false;
    }
    Thought old = think(&before), then = {0};
    Strs there = {0};                                       /* جو نوعیں پہلے سے تھیں */
    for (int i = 0; i < kinds.n; i++) {
        const Known *n = known(&old, kinds.at[i]);
        if (n && n->told) PUSH(&own, there, kinds.at[i]);
    }
    int start = count_lines(&before) + 1;
    for (int i = 0; i < kinds.n; i++) {
        const Seen *row = row_at(&now, first + i);
        if (!row || (row->answer != A_YES && row->answer != A_NO && (row->answer != A_UNKNOWN || row->limited))) {
            printf("جانچ پوری نہیں ہوئی، اس لیے محفوظ نہیں ہوگا: «%s» پر حد لگ گئی۔ حد --limit سے بڑھائی جا سکتی ہے\n", kinds.at[i]);
            return false;
        }
        if (!empty_kind(row)) continue;
        int was = -1;
        for (int k = 0; k < there.n; k++)
            if (!strcmp(there.at[k], kinds.at[i])) was = k;
        if (was >= 0) {                                     /* پہلے سے ناممکن تھی تو قصور نئی سطر کا نہیں */
            if (!then.source) {
                for (int k = 0; k < there.n; k++) str_printf(&before, "لا شيءَ %sٍ شيءٌ ؟\n", there.at[k]);
                then = think(&before);
            }
            if (empty_kind(row_at(&then, start + was))) continue;
        }
        printf("یہ پچھلی باتوں سے ٹکراتی ہے: اس کے بعد کوئی چیز «%s» ہو ہی نہیں سکتی (سطر %s)۔\n", kinds.at[i], line_list(row->on));
        return false;
    }
    return true;
}

/* ---------------- محفوظ کرنا: پہلے پوری نئی فائل، پھر ایک ہی قدم میں پرانی کی جگہ۔ بیچ میں رکے تو پرانی سلامت */
static bool write_all(int to, const char *s, size_t n) {
    while (n) {
        ssize_t done = write(to, s, n);
        if (done < 0 && errno == EINTR) continue;
        if (done <= 0) return false;
        s += done;
        n -= (size_t)done;
    }
    return true;
}

/* ایجنٹ صرف اپنی لائبریری میں لکھتا ہے۔ library.txt لنک ہو تو لکھنا کسی اور فائل میں جاتا، اس لیے نہیں لکھا جاتا */
static bool linked(const Hand *h) {
    struct stat at;
    if (lstat(h->library.path, &at) || !S_ISLNK(at.st_mode)) return false;
    printf("%s اصل فائل نہیں، کسی دوسری فائل کا لنک ہے۔ ایجنٹ صرف اپنی لائبریری میں لکھتا ہے، اس لیے کچھ محفوظ نہیں ہوگا۔ "
           "لنک ہٹا کر یہاں اصل فائل رکھیں۔\n", h->library.path);
    return true;
}

static bool save(const Hand *h, const char *lines) {
    if (linked(h)) return false;
    char *path = realpath(h->library.path, NULL);           /* اوپر کے فولڈر لنک ہوں تو اصل جگہ */
    if (!path) {
        printf("محفوظ نہیں ہوا، %s: %s\n", h->library.path, strerror(errno));
        return false;
    }
    const char *folder = arena_strn(&own, path, (size_t)(strrchr(path, '/') - path) + 1);
    const char *fresh = arena_printf(&own, "%s.new", path);
    int lock = open(folder, O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (lock >= 0) while (flock(lock, LOCK_EX) && errno == EINTR) {}        /* جہاں تالا نہیں چلتا وہاں نیچے والی ملانے کی جانچ رہتی ہے */
    bool good = false;
    int why = 0;
    File now = {.path = path};
    struct stat old;
    if (!read_file(&now) || stat(path, &old)) why = errno;
    else if (now.len != h->library.len || memcmp(now.s, h->library.s, now.len)) {
        printf("محفوظ نہیں ہوا: لائبریری اسی دوران کسی اور نے بدل دی۔ دوبارہ چلائیں\n");
        if (lock >= 0) close(lock);
        free(path);
        return false;
    } else {
        unlink(fresh);                                      /* پہلے سے پڑی .new کسی اور فائل سے جڑی ہو سکتی ہے: اس میں نہ لکھیں */
        int to = open(fresh, O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0600);
        if (to < 0) why = errno;
        else {
            bool newline = now.len && now.s[now.len - 1] != '\n';
            good = write_all(to, now.s, now.len) && (!newline || write_all(to, "\n", 1)) && write_all(to, lines, strlen(lines))
                && !fchmod(to, old.st_mode & 07777) && !fsync(to);
            if (!good) why = errno;
            if (close(to) && good) { good = false; why = errno; }
            if (good && rename(fresh, path)) { good = false; why = errno; }
            if (!good) unlink(fresh);
            else if (lock >= 0) fsync(lock);
        }
    }
    if (lock >= 0) close(lock);
    free(path);
    if (!good) printf("محفوظ نہیں ہوا، لائبریری ویسی ہی ہے: %s\n", strerror(why));
    return good;
}

/* ---------------- بات اور اس کے ٹکڑے */
typedef struct { TokKind kind; const char *value, *text; size_t at; } Piece;
typedef VEC(Piece) Pieces;

/* سطر کے ٹوکن، ہر ایک کی سطر میں جگہ کے ساتھ */
static Pieces pieces(const char *line) {
    Pieces out = {0};
    Lexed found = tokenize(&own, line, strlen(line));
    size_t from = 0;
    for (int i = 0; i < found.ntokens; i++) {
        const Token *t = &found.tokens[i];
        if (t->kind == T_END_LINE || t->kind == T_END_FILE) continue;
        const char *text = arena_printf(&own, "%s", t->text), *at = strstr(line + from, text);
        size_t where = at ? (size_t)(at - line) : from;
        PUSH(&own, out, ((Piece){t->kind, arena_printf(&own, "%s", t->value), text, where}));
        from = where + strlen(text);
    }
    return out;
}

static bool keyword(const Pieces *p, int i, const char *name) {
    return i < p->n && p->at[i].kind == T_KEYWORD && !strcmp(p->at[i].value, name);
}

static const char *line_of(const Str *text, int number) {
    const char *at = text->s;
    for (int i = 1; i < number && *at; i++) {
        const char *end = strchr(at, '\n');
        at = end ? end + 1 : at + strlen(at);
    }
    const char *end = strchr(at, '\n');
    char *line = arena_strn(&own, at, end ? (size_t)(end - at) : strlen(at));
    return out_stripped(line, strlen(line));
}

static Str without_line(const Str *text, int number) {      /* وہ سطر خالی، باقی نمبر وہی */
    Str out = program();
    const char *at = text->s;
    for (int i = 1; *at; i++) {
        const char *end = strchr(at, '\n');
        size_t n = end ? (size_t)(end - at) : strlen(at);
        if (i != number) str_addn(&out, at, n);
        str_add(&out, "\n");
        at += n + (end != NULL);
    }
    return out;
}

/* سوال کی سطر سے هلْ یا لِمَ اور ؟ ہٹا کر بات */
static const char *statement_of(const char *line) {
    Pieces p = pieces(line);
    size_t from = 0, to = strlen(line);
    if (keyword(&p, 0, "WHETHER") || keyword(&p, 0, "WHY")) from = p.n > 1 ? p.at[1].at : to;
    if (p.n && p.at[p.n - 1].kind == T_SYMBOL && !strcmp(p.at[p.n - 1].value, "QUESTION")) to = p.at[p.n - 1].at;
    char *s = arena_strn(&own, line + from, to > from ? to - from : 0);
    return out_stripped(s, strlen(s));
}

/* بات کا الٹ۔ «اگر»، «اور»، «یا» والی پوری بات کا الٹ زبان میں نہیں لکھا جا سکتا: NULL */
static const char *opposite_line(const char *said_) {
    Pieces p = pieces(said_);
    int no = -1;
    for (int i = 0; i < p.n; i++) {
        if (keyword(&p, i, "IF") || keyword(&p, i, "AND") || keyword(&p, i, "OR")) return NULL;
        if (keyword(&p, i, "NOT") && no < 0) no = i;
    }
    if (!p.n) return NULL;
    if (keyword(&p, 0, "NOT") && keyword(&p, 1, "EVERY")) return said_ + p.at[1].at;
    if (keyword(&p, 0, "NOT") && keyword(&p, 1, "THING") && p.n > 2) return arena_printf(&own, "بعضُ %s", said_ + p.at[2].at);
    if (keyword(&p, 0, "EVERY")) return arena_printf(&own, "لا %s", said_);
    if (keyword(&p, 0, "SOME") && no < 0 && p.n > 1) return arena_printf(&own, "لا شيءَ %s", said_ + p.at[1].at);
    if (no < 0) return arena_printf(&own, "لا %s", said_);
    const char *before = arena_strn(&own, said_, p.at[no].at), *after = said_ + p.at[no].at + strlen(p.at[no].text);
    while (*after == ' ') after++;
    if (keyword(&p, 0, "SOME")) return arena_printf(&own, "كللُ %s%s", before + p.at[1].at, after);
    return arena_printf(&own, "%s%s", before, after);
}

/* ---------------- کھلے سوال */
static Gap *gap_for(Gaps *gaps, Word kind, const char *key, int number) {
    for (int i = 0; i < gaps->n; i++)
        if (gaps->at[i].kind == kind && !strcmp(gaps->at[i].key, key)) return &gaps->at[i];
    PUSH(&own, *gaps, ((Gap){.kind = kind, .key = key, .number = number, .name = arena_printf(&own, "'سوال %d'", number)}));
    return &gaps->at[gaps->n - 1];
}

/* کون سے سوال کھلے ہیں اور ان کا حال۔ first: سوالوں کی پہلی سطر */
static void find_gaps(const Str *text, const Thought *t, int first, Gaps *gaps) {
    for (int i = 0; i < gaps->n; i++) gaps->at[i].open = false;
    int number = 0;
    for (int i = 0; i < t->rows.n; i++) {
        const Seen *row = &t->rows.at[i];
        if (row->line < first) continue;
        number++;
        bool unknown = row->answer == A_UNKNOWN && !row->limited;
        Gap *g = NULL;
        if (row->role == R_ASK && row->asks == ASK_WHAT && row->word && row->answer == A_UNKNOWN) {
            g = gap_for(gaps, Q_MA, row->word, number);
        } else if (row->role == R_ASK && row->asks == ASK_WHICH && unknown) {
            const char *words[2] = {0};                     /* جنس، نوع */
            for (int k = 0, n = 0; k < t->whats.n && n < 2; k++)
                if (t->whats.at[k].line == row->line) words[n++] = t->whats.at[k].text;
            const Known *genus = words[1] ? known(t, words[0]) : NULL, *kind = words[1] ? known(t, words[1]) : NULL;
            if (!genus || !kind || kind->builtin || kind->defined || kind->job != J_KIND) continue;
            g = gap_for(gaps, genus->builtin ? Q_MA : Q_AYY, words[1], number);
            g->genus = words[0];
        } else if (row->role == R_QUESTION && row->asks == ASK_PLAIN && unknown) {
            g = gap_for(gaps, Q_HAL, statement_of(line_of(text, row->line)), number);
        } else if (row->role == R_QUESTION && row->asks == ASK_WHY && (unknown || row->direct)) {
            const char *said_ = statement_of(line_of(text, row->line));
            g = gap_for(gaps, Q_LIM, said_, number);
            bool bare_now = false;
            if (row->direct) {                              /* سیدھی سطر چھوڑ کر بھی ثابت ہو تو وہی وجہ ہے */
                g->direct = row->on->at[0];
                Str rest = without_line(text, g->direct);
                Thought other = think(&rest);
                const Seen *again = row_at(&other, row->line);
                if (again && again->answer == A_YES) {
                    g->why = again->why;
                    continue;
                }
                bare_now = true;
            }
            if (bare_now != g->bare) g->accepted = g->silent = false;
            g->bare = bare_now;
        }
        if (g) g->open = true;
    }
}

/* ---------------- شرط: ثابت کام */
static void gap_facts(const Hand *h, Str *text, const Gap *g) {
    str_printf(text, "%s : فردٌ\n%s %s\n", g->name, g->name, h->word[g->kind]);
    str_printf(text, "%s %s\n", g->name, h->word[g->bare ? IS_BARE : IS_UNKNOWN]);
    if (g->silent) str_printf(text, "%s %s\n", g->name, h->word[IS_SILENT]);
    if (g->accepted) str_printf(text, "%s %s\n%s %s\n", g->name, h->word[IS_ACCEPTED], g->name, h->word[IS_SOUND]);
}

/* قاعدے اور ہر کھلے سوال کا حال ملا کر، ہر ممکن کام ایک ہی بار میں فکر سے پوچھا جاتا ہے۔ صرف «ہاں» والے کام */
static bool proven_actions(const Hand *h, const Gaps *gaps, Acts *acts) {
    int skip;
    Str text = rules(h, &skip);
    for (int i = 0; i < gaps->n; i++)
        if (gaps->at[i].open) gap_facts(h, &text, &gaps->at[i]);
    Acts asked = {0};
    int first = count_lines(&text) + 1;
    for (int i = 0; i < gaps->n; i++) {
        const char *name = gaps->at[i].name;
        if (!gaps->at[i].open) continue;
        str_printf(&text, "%s (%s) 'انسان' ؟\n", name, h->word[DO_ASK]);
        PUSH(&own, asked, ((Act){i, DO_ASK, -1}));
        str_printf(&text, "%s (%s) 'اپنی' ؟\n", name, h->word[DO_WRITE]);
        PUSH(&own, asked, ((Act){i, DO_WRITE, -1}));
        for (int k = 0; k < h->shelves.n; k++) {
            if (!h->shelves.at[k].tried) {
                str_printf(&text, "%s (%s) '%s' ؟\n", name, h->word[DO_OPEN], h->shelves.at[k].name);
                PUSH(&own, asked, ((Act){i, DO_OPEN, k}));
            }
            str_printf(&text, "%s (%s) '%s' ؟\n", name, h->word[DO_WRITE], h->shelves.at[k].name);
            PUSH(&own, asked, ((Act){i, DO_WRITE, k}));
        }
    }
    Thought t = think_after(&text, skip);
    if (!fine(&t)) {
        printf("ایجنٹ کے قاعدے یہاں نہیں چلے:\n");
        show_errors(&t, "  ");
        return false;
    }
    for (int i = 0; i < asked.n; i++) {
        const Seen *row = row_at(&t, first + i);
        if (row && row->answer == A_YES) PUSH(&own, *acts, asked.at[i]);
    }
    return true;
}

static const char *shown(const Gap *g) { return g->key; }

/* کام ثابت نہیں ہوا: جن شرطوں کا نتیجہ یہ کام ہے، ان کا ہر حصہ پوچھ کر بتانا */
static void unmet(const Hand *h, const Gap *g, Word act) {
    int skip;
    Str base = rules(h, &skip);
    Strs parts = {0}, asks = {0};
    IntVec which = {0};                                     /* ہر حصہ کس شرط کا */
    int rule = 0;
    for (const char *at = base.s; *at;) {
        const char *end = strchr(at, '\n');
        const char *line = arena_strn(&own, at, end ? (size_t)(end - at) : strlen(at));
        at = end ? end + 1 : at + strlen(at);
        Pieces p = pieces(line);
        int then = 0;
        if (!keyword(&p, 0, "IF")) continue;
        while (then < p.n && !keyword(&p, then, "THEN")) then++;
        bool ours = false;
        for (int i = then; i < p.n; i++)
            ours |= p.at[i].kind == T_WORD && same_word(bare(p.at[i].text), bare(h->word[act]));
        if (!ours) continue;
        for (int from = 1, i = 1; i <= then && then < p.n; i++) {
            if (i < then && !keyword(&p, i, "AND")) continue;
            Str part = program(), ask = program();
            bool other = false;
            size_t copied = p.at[from].at;
            for (int k = from; k < i; k++) {
                if (p.at[k].kind != T_LETTER) continue;
                if (strcmp(p.at[k].text, "س")) { other = true; continue; }
                str_addn(&ask, line + copied, p.at[k].at - copied);
                str_add(&ask, g->name);
                copied = p.at[k].at + strlen(p.at[k].text);
            }
            str_addn(&ask, line + copied, p.at[i].at - copied);
            str_addn(&part, line + p.at[from].at, p.at[i].at - p.at[from].at);
            PUSH(&own, parts, out_stripped(part.s, part.len));
            PUSH(&own, asks, other ? NULL : out_stripped(ask.s, ask.len));
            PUSH(&own, which, rule);
            from = i + 1;
        }
        rule++;
    }
    if (!parts.n) {
        printf("  کسی شرط میں «%s» کا کام نہیں لکھا۔\n", h->word[act]);
        return;
    }
    Str text = program();
    str_addn(&text, base.s, base.len);
    gap_facts(h, &text, g);
    int first = count_lines(&text) + 1, n = 0;
    for (int i = 0; i < asks.n; i++)
        if (asks.at[i]) str_printf(&text, "%s ؟\n", asks.at[i]);
    Thought t = think_after(&text, skip);
    for (int i = 0; i < parts.n; i++) {
        const char *answer = "جانچا نہیں گیا";
        if (asks.at[i]) {
            const Seen *row = row_at(&t, first + n++);
            if (row) answer = row->answer == A_YES ? "ہاں" : row->answer == A_NO ? "نہیں" : "معلوم نہیں";
        }
        if (!i || which.at[i] != which.at[i - 1]) printf("  شرط:");
        else printf("،");
        printf(" %s (%s)", parts.at[i], answer);
        if (i == parts.n - 1 || which.at[i + 1] != which.at[i]) putchar('\n');
    }
}

/* ---------------- لکھنے کی تیاری: دکھانا، جانچنا، انسان کی ہاں */
/* lines: لکھنے کی سطریں، نئے لفظوں کے تعارف کے بغیر۔ goal کا جواب want آنا چاہیے */
static void offer(Hand *h, Gap *g, const char *lines, const char *goal, Answer want) {
    Str trial = program();
    add_file(&trial, &h->library);
    int before = count_lines(&trial);
    str_add(&trial, lines);
    Thought t = think(&trial);
    Str all = program();                                    /* ہر فائل اپنے لفظ خود بتاتی ہے */
    for (int i = 0; i < t.names.n; i++)
        if (!t.names.at[i].told && intro(&t.names.at[i])) str_printf(&all, "%s\n", intro(&t.names.at[i]));
    str_add(&all, lines);
    printf("لائبریری میں یہ لکھا جائے گا:\n");
    int number = before;
    for (const char *at = all.s; *at;) {
        const char *end = strchr(at, '\n');
        printf("  سطر %d: %.*s\n", ++number, (int)(end - at), at);
        at = end + 1;
    }
    fflush(stdout);
    Str mine = program();                                   /* اپنی فائل، جیسی محفوظ ہونے کے بعد ہوگی */
    add_file(&mine, &h->library);
    str_add(&mine, all.s);
    File after = {.s = mine.s, .len = mine.len};
    Str with = combined(h, NULL, &after);
    Str probe = g->bare ? without_line(&with, g->direct) : with;
    if (!sound(h, &with, &probe, goal, want)) {
        printf("محفوظ نہیں ہوا۔ «%s» ابھی معلوم نہیں۔\n", shown(g));
        return;
    }
    Thought alone = think(&mine);
    if (!fine(&alone)) {                                    /* ورنہ اگلی بار لائبریری ہی نہ چلے */
        printf("یہ سطریں اپنی لائبریری میں اکیلی نہیں چلتیں، اس لیے محفوظ نہیں ہوگا:\n");
        show_errors(&alone, "  ");
        return;
    }
    printf("جانچ لیا، پچھلی باتوں سے نہیں ٹکراتا۔\n");
    if (ask_choice("محفوظ کروں؟ (ہاں / نہیں)") != 1) {
        printf("ٹھیک ہے، کچھ محفوظ نہیں ہوا۔\n");
        return;
    }
    g->lines = all.s;
    g->accepted = true;
}

/* ---------------- چار سوال */
static void not_told(Gap *g) {
    g->silent = true;
    printf("ٹھیک ہے، «%s» ابھی معلوم نہیں۔ کچھ محفوظ نہیں ہوا۔\n", shown(g));
}

static void ask_ma(Hand *h, Gap *g) {
    const char *word = g->key;
    printf("مجھے «%s» معلوم نہیں۔ معلوم ہو تو بتائیں، نہ ہو تو خالی چھوڑ دیں۔\n", word);
    const char *parts[3] = {word};
    parts[1] = ask_word(arena_printf(&own, "%s کی جنس کیا ہے؟", word), parts, 1);
    if (parts[1]) parts[2] = ask_word(arena_printf(&own, "%s کی فصل کیا ہے؟", word), parts, 2);
    if (!parts[1] || !parts[2]) { not_told(g); return; }
    offer(h, g, arena_printf(&own, "%sٌ : %sٌ × %sٌ\n", word, parts[1], parts[2]), arena_printf(&own, "ما %sٌ ؟", word), A_FOUND);
}

static void ask_ayy(Hand *h, Gap *g) {
    const char *parts[3] = {g->key, g->genus};
    printf("مجھے «%s» کی فصل معلوم نہیں۔ معلوم ہو تو بتائیں، نہ ہو تو خالی چھوڑ دیں۔\n", g->key);
    parts[2] = ask_word(arena_printf(&own, "کون سی چیز «%s» کو باقی «%s» سے الگ کرتی ہے؟", g->key, g->genus), parts, 2);
    if (!parts[2]) { not_told(g); return; }
    offer(h, g, arena_printf(&own, "%sٌ : %sٌ × %sٌ\n", g->key, g->genus, parts[2]),
          arena_printf(&own, "أييُ %sٍ %sٌ ؟", g->genus, g->key), A_FOUND);
}

static void ask_hal(Hand *h, Gap *g) {
    int told = ask_choice(arena_printf(&own, "کیا یہ درست ہے: %s ؟ (ہاں / نہیں؛ معلوم نہ ہو تو خالی چھوڑ دیں)", g->key));
    if (told < 0) { not_told(g); return; }
    const char *line = told ? g->key : opposite_line(g->key);
    if (!line) {
        printf("«نہیں» سن لیا، مگر اس بات کا الٹ زبان میں نہیں لکھا جا سکتا، اس لیے کچھ نہیں لکھا۔\n");
        return;
    }
    offer(h, g, arena_printf(&own, "%s\n", line), arena_printf(&own, "%s ؟", g->key), told ? A_YES : A_NO);
}

/* ثابت ہے مگر وجہ نہیں: بیچ کا لفظ پوچھا جاتا ہے، اور اس سے دو سطریں بنتی ہیں */
static void ask_lim(Hand *h, Gap *g) {
    if (!g->bare) { ask_hal(h, g); return; }
    Pieces p = pieces(g->key);
    const char *subject = NULL, *predicate = NULL, *each = NULL;    /* فرد، محمول، یا «ہر» کا موضوع */
    bool no = false;
    if (p.n >= 2 && p.at[0].kind == T_INDIVIDUAL && p.at[p.n - 1].kind == T_WORD && (p.n == 2 || (p.n == 3 && keyword(&p, 1, "NOT")))) {
        subject = p.at[0].text;
        predicate = bare(p.at[p.n - 1].text);
        no = p.n == 3;
    } else if (p.n == 3 && keyword(&p, 0, "EVERY") && p.at[1].kind == T_WORD && p.at[2].kind == T_WORD) {
        each = bare(p.at[1].text);
        predicate = bare(p.at[2].text);
    } else if (p.n == 4 && keyword(&p, 0, "NOT") && keyword(&p, 1, "THING") && p.at[2].kind == T_WORD && p.at[3].kind == T_WORD) {
        each = bare(p.at[2].text);
        predicate = bare(p.at[3].text);
        no = true;
    }
    if (!predicate) {
        printf("«%s» ثابت ہے مگر اس کی وجہ نہیں لکھی۔ اس شکل کی بات کی وجہ ہاتھ ابھی نہیں لے سکتا۔\n", g->key);
        return;
    }
    const char *taken[2] = {predicate, each};
    printf("«%s» ثابت ہے مگر وجہ معلوم نہیں۔ معلوم ہو تو بتائیں، نہ ہو تو خالی چھوڑ دیں۔\n", g->key);
    const char *middle = ask_word("کون سی چیز ہونے کی وجہ سے؟", taken, each ? 2 : 1);
    if (!middle) { not_told(g); return; }
    const char *two[2] = {
        each ? arena_printf(&own, "كللُ %sٍ %sٌ", each, middle) : arena_printf(&own, "%s %sٌ", subject, middle),
        no ? arena_printf(&own, "لا شيءَ %sٍ %sٌ", middle, predicate) : arena_printf(&own, "كللُ %sٍ %sٌ", middle, predicate),
    };
    Str ask = knowledge(h, NULL);                           /* جو پہلے سے ثابت ہے وہ دوبارہ نہ لکھیں */
    int first = count_lines(&ask) + 1;
    str_printf(&ask, "%s ؟\n%s ؟\n", two[0], two[1]);
    Thought t = think(&ask);
    Str lines = program();
    for (int i = 0; i < 2; i++) {
        const Seen *row = row_at(&t, first + i);
        if (!row || row->answer != A_YES) str_printf(&lines, "%s\n", two[i]);
    }
    offer(h, g, lines.s, arena_printf(&own, "%s ؟", g->key), A_YES);
}

static void ask_gap(Hand *h, Gap *g) {
    g->asked[g->bare] = true;
    if (linked(h)) return;                                  /* محفوظ ہی نہ ہو سکے تو پوچھنا بیکار */
    if (g->kind == Q_MA) ask_ma(h, g);
    else if (g->kind == Q_HAL) ask_hal(h, g);
    else if (g->kind == Q_LIM) ask_lim(h, g);
    else ask_ayy(h, g);
}

/* یہاں تک صرف جانچ اور انسان کی ہاں کے بعد پہنچتے ہیں، ایجنٹ کا قاعدہ کچھ بھی ہو */
static void write_gap(Hand *h, Gap *g, int shelf) {
    g->wrote[g->bare] = true;
    if (shelf >= 0) {
        printf("قاعدہ «%s» لائبریری میں لکھنے کو کہتا ہے۔ ایجنٹ صرف اپنی لائبریری میں لکھتا ہے، اس لیے نہیں لکھا۔\n",
               h->shelves.at[shelf].name);
        return;
    }
    if (save(h, g->lines)) printf("محفوظ ہو گیا: %s\n", h->library.path);
}

/* ---------------- سوالوں کا ایک دور */
/* کیا کوئی ساتھ والی لائبریری یہ لفظ، نسبت یا فرد بتاتی ہے؟ */
static bool shelved(const Hand *h, const char *word, Job job) {
    for (int i = 0; i < h->shelves.n; i++) {
        File file = h->shelves.at[i].file;
        struct stat at;
        if (h->shelves.at[i].tried || stat(file.path, &at) || !read_file(&file)) continue;
        Str text = program();
        add_file(&text, &file);
        Thought t = think(&text);
        const Known *n = known(&t, word);
        if (n && n->told && n->job == job) return true;
    }
    return false;
}

/* علم، پھر اسی بار والے تعارف: جو لفظ «ما» یا «أييُ» میں پہلی بار آیا، یا کوئی لفظ، نسبت یا فرد جو کسی ساتھ والی
   لائبریری کا ہے (ورنہ اس کے کھلنے سے پہلے ہی سوال ایرر بن جاتا)۔ پھر سوال۔ first: سوالوں کی پہلی سطر */
static Str ask_program(const Hand *h, const File *questions, int *first) {
    Str text = knowledge(h, NULL);
    Str trial = program();
    str_addn(&trial, text.s, text.len);
    int before = count_lines(&trial);
    add_file(&trial, questions);
    Thought t = think(&trial);
    Strs added = {0};
    for (int i = 0; i < t.whats.n; i++) {
        const char *word = t.whats.at[i].text;
        bool again = t.whats.at[i].line <= before || !untold(&t, word);
        for (int k = 0; k < added.n; k++) again |= !strcmp(added.at[k], word);
        if (again) continue;
        PUSH(&own, added, word);
        str_printf(&text, "%sٌ : نوعٌ\n", word);
    }
    for (int i = 0; i < t.names.n; i++) {
        const Known *n = &t.names.at[i];
        bool again = n->told || !intro(n);
        for (int k = 0; k < added.n && !again; k++) again = !strcmp(added.at[k], n->text);
        if (!again && shelved(h, n->text, n->job)) str_printf(&text, "%s\n", intro(n));
    }
    *first = count_lines(&text) + 1;
    add_file(&text, questions);
    return text;
}

/* چکر: سوال چلاؤ، کھلے سوالوں پر ثابت کام پوچھو، ایک کام کرو، پھر شروع سے، جب تک نیا کام نہ نکلے */
static bool round_of(Hand *h, const File *questions) {
    Gaps gaps = {0};
    const char *seen = NULL;                                /* وہ لائبریری جس پر ہاں لی گئی */
    size_t seen_len = 0;
    for (int done = 0;;) {
        if (!read_file(&h->library) || !library_ready(h)) return false;
        int first;
        Str text = ask_program(h, questions, &first);
        Thought t = think(&text);
        if (!fine(&t)) {
            out_answers(text.s, text.len, first);
            printf("\nسوالوں میں ایرر ہے، اس لیے ہاتھ نے کچھ نہیں کیا۔\n");
            return false;
        }
        for (int i = 0; i < t.rows.n; i++) {
            const Seen *row = &t.rows.at[i];
            if (row->line < first || row->role == R_QUESTION || row->role == R_ASK) continue;
            printf("سوالوں کی سطر %d سوال نہیں۔ یہاں صرف سوال لکھیں، علم لائبریری میں رہتا ہے۔ کوئی کام نہیں ہوا\n", row->line - first + 1);
            return false;
        }
        find_gaps(&text, &t, first, &gaps);
        bool any = false;
        for (int i = 0; i < gaps.n; i++) any |= gaps.at[i].open;
        Acts acts = {0};
        if (any && !proven_actions(h, &gaps, &acts)) any = false;
        const Act *next = NULL;                             /* پہلے کھولنا، پھر ہاں والی چیز لکھنا، پھر اگلا سوال پوچھنا */
        static const Word order[NACTS] = {DO_OPEN, DO_WRITE, DO_ASK};
        for (int k = 0; k < NACTS && !next; k++)
            for (int i = 0; i < acts.n && !next; i++) {
                const Act *a = &acts.at[i];
                const Gap *g = &gaps.at[a->gap];
                if (a->act != order[k]) continue;
                if (a->act == DO_ASK && (g->asked[g->bare] || g->accepted)) continue;
                if (a->act == DO_WRITE && (!g->accepted || g->wrote[g->bare])) continue;
                next = a;
            }
        if (next && done == MOST_ACTS) {
            printf("ایک دور میں %d کام ہو چکے، اب اور نہیں۔ باقی کے لیے دوبارہ چلائیں۔\n", MOST_ACTS);
            next = NULL;
        }
        if (!next) {                                        /* نیا کام نہیں: نہ ہوئی شرطیں، پھر جواب */
            for (int i = 0; any && i < gaps.n; i++) {
                const Gap *g = &gaps.at[i];
                if (!g->open || g->silent) continue;
                if (g->accepted && !g->wrote[g->bare]) {
                    printf("«%s»: ایجنٹ کے قاعدوں سے محفوظ کرنا ثابت نہیں ہوا، اس لیے محفوظ نہیں کیا۔\n", shown(g));
                    unmet(h, g, DO_WRITE);
                } else if (!g->accepted && !g->asked[g->bare]) {
                    printf("«%s» معلوم نہیں، مگر ایجنٹ کے قاعدوں سے پوچھنا ثابت نہیں ہوا، اس لیے نہیں پوچھا۔\n", shown(g));
                    unmet(h, g, DO_ASK);
                }
            }
            if (done) putchar('\n');
            out_answers(text.s, text.len, first);
            for (int i = 0; i < h->shelves.n; i++)
                if (h->shelves.at[i].open)
                    printf("(کھلی ہوئی «%s» لائبریری کی سطریں سطر نمبر میں پہلے گنی گئی ہیں)\n", h->shelves.at[i].name);
            for (int i = 0; i < gaps.n; i++)
                if (!gaps.at[i].open && gaps.at[i].why)
                    printf("\nسوال %d، سیدھی لکھی سطر کو چھوڑ کر: %s\n", gaps.at[i].number, gaps.at[i].why);
            return true;
        }
        done++;
        Gap *g = &gaps.at[next->gap];
        if (next->act == DO_OPEN) {
            do_open(h, next->shelf);
        } else if (next->act == DO_ASK) {
            seen = h->library.s;
            seen_len = h->library.len;
            ask_gap(h, g);
        } else {
            h->library.s = seen;                            /* save() اسی سے ملاتا ہے: بیچ میں بدلی ہو تو نہیں لکھتا */
            h->library.len = seen_len;
            write_gap(h, g, next->shelf);
        }
        fflush(stdout);
    }
}

int hand_run(const char *folder, const char *questions) {
    size_t n = strlen(folder);
    while (n > 1 && folder[n - 1] == '/') n--;
    Hand h = {0};
    h.library.path = arena_printf(&own, "%.*s/library.txt", (int)n, folder);
    h.agent.path = arena_printf(&own, "%.*s/agent.txt", (int)n, folder);
    size_t up = n;                                          /* مشترک فائلیں ایک فولڈر اوپر */
    while (up && folder[up - 1] != '/') up--;
    const char *last = arena_strn(&own, folder + up, n - up);
    const char *above = !strcmp(last, ".") || !strcmp(last, "..") ? arena_printf(&own, "%.*s/../", (int)n, folder)
                                                                 : arena_strn(&own, folder, up);
    h.common.path = arena_printf(&own, "%smushtarak.txt", above);
    h.words.path = arena_printf(&own, "%shath.txt", above);
    File asked = {.path = questions};
    if (!read_file(&h.library) || !read_file(&h.agent) || !read_file(&h.common) || !read_file(&h.words)) return 1;
    if (questions && !read_file(&asked)) return 1;
    find_targets(&h, above);
    if (!read_words(&h) || !agent_ready(&h)) return 1;
    if (questions) return round_of(&h, &asked) ? 0 : 1;
    if (!library_ready(&h)) return 1;
    puts("سوال لکھیں۔ خالی سطر پر سب کا جواب آئے گا۔ بند کرنے کے لیے شروع میں ہی خالی سطر چھوڑیں۔");
    for (;;) {
        Str lines = program();
        const char *line;
        while ((line = listen()) && *line) str_printf(&lines, "%s\n", line);
        if (!lines.len) return 0;
        asked = (File){.s = lines.s, .len = lines.len};
        round_of(&h, &asked);
    }
}
