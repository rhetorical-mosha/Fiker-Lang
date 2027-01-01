/* Output خود کوئی فیصلہ نہیں کرتا۔ فیصلہ Kernel کا ہے، یہاں صرف دکھایا جاتا ہے۔ */
#include <errno.h>
#include "output.h"
#include "judge.h"

#define ACCEPTED "قبول"
#define REFUSED_WORD "رد"
#define ERROR_WORD "ایرر"
#define NO_NUMBER "کوئی عدد نہیں"

/* ہر لفظ اور اس کا رنگ، اسی ترتیب میں جس میں خلاصہ گنتا ہے */
static const struct { const char *word, *colour; } COLOURS[] = {
    {ACCEPTED, "plain"}, {"ثابت", "good"}, {"ہاں", "good"}, {"نہیں", "told"}, {"قیمت", "told"},
    {"معلوم نہیں", "open"}, {"ابھی طے نہیں", "open"}, {REFUSED_WORD, "bad"}, {ERROR_WORD, "bad"}};
#define NWORDS (sizeof COLOURS / sizeof *COLOURS)

static const char *colour_of(const char *word) {
    for (size_t i = 0; i < NWORDS; i++)
        if (!strcmp(COLOURS[i].word, word)) return COLOURS[i].colour;
    return "plain";
}

typedef struct { int start, end; } Mark_;
typedef struct {
    int line;
    const char *source, *word, *role, *means, *figure, *general, *modality, *limit;
    const Value *value;
    Strs notes, errors;
    ProofRows steps;
    Mark_ *marks;
    int nmarks;
} Row;

typedef VEC(Row) Rows;
typedef struct { Rows rows; Strs names; const char *stopped; bool asked; } Report;
/* stopped: حد لگی، کچھ نہیں بنا۔ asked: صرف سوالوں والی سطریں (out_answers) */

static Arena out_arena;

static const char *joined(const Strs *items, const char *between) {
    Str s = {.a = &scratch};
    str_add(&s, "");
    for (int i = 0; i < items->n; i++) str_printf(&s, "%s%s", i ? between : "", items->at[i]);
    return str_done(&s, &out_arena);
}

/* ---------------- «بعض» کو سادہ جملہ بنانا */
static bool starts(const char *s, const char *prefix, const char **rest) {
    size_t n = strlen(prefix);
    if (strncmp(s, prefix, n)) return false;
    *rest = s + n;
    return true;
}

static const char *token(const char *s) {
    while (*s && *s != '[' && *s != ']') {
        uint32_t c;
        int used = utf8_get(s, strlen(s), &c);
        if (!used || u_is_space(c)) break;
        s += used;
    }
    return s;
}

static bool some_at(const char *s, Str *out, const char **after) {
    const char *p;
    if (!starts(s, "ایسا نہیں کہ ہر ", &p)) return false;
    uint32_t c;
    int used = utf8_get(p, strlen(p), &c);
    if (!used || !(u_is_letter_or_mark(c) || (c >= '0' && c <= '9') || c == '_') || (c >= 0x064B && c <= 0x065F))
        return false;
    char letter[5] = {0};
    memcpy(letter, p, (size_t)used);
    p += used;
    if (!starts(p, ": اگر ", &p) || !starts(p, letter, &p) || *p++ != ' ') return false;
    const char *one = p, *one_end = token(p);
    if (one_end == one || !starts(one_end, " ہے تو ", &p) || !starts(p, letter, &p) || *p++ != ' ') return false;
    const char *two = p, *two_end = token(p);
    if (two_end == two) return false;
    for (int denied = 1; denied >= 0; denied--) {
        p = two_end;
        if (denied && !starts(p, " نہیں", &p)) continue;
        if (!starts(p, " ہے", &p)) continue;
        const char *ignored;
        if (starts(p, " اور ", &ignored) || starts(p, " یا ", &ignored)) continue;
        str_printf(out, "بعض %.*s %.*s%s ہے", (int)(one_end - one), one, (int)(two_end - two), two, denied ? "" : " نہیں");
        *after = p;
        return true;
    }
    return false;
}

static const char *plainly(const char *said) {
    Str out = {.a = &scratch};
    str_add(&out, "");
    while (*said) {
        const char *after;
        if (some_at(said, &out, &after)) said = after;
        else str_addn(&out, said++, 1);
    }
    return str_done(&out, &out_arena);
}

static const char *facts_text(const Verdict *v) {
    Strs texts = {0};
    for (int i = 0; i < v->nfacts; i++) PUSH(&out_arena, texts, ds_text(&out_arena, v->facts[i], NULL));
    return plainly(joined(&texts, "؛ "));
}

/* ---------------- ایرر */
typedef struct { Error e; bool kernel; } Said;
typedef VEC(Said) Saids;

static int by_place(const void *a, const void *b, void *ctx) {
    (void)ctx;
    const Error *x = &((const Said *)a)->e, *y = &((const Said *)b)->e;
    return x->line != y->line ? x->line - y->line : x->piece - y->piece;
}

/* ایرر کی عبارت سطر نمبر کے بغیر */
static const char *said(const Said *s) {
    const Error *e = &s->e;
    if (s->kernel) return e->message;
    if (!*e->text) return arena_printf(&out_arena, "سطر کے آخر میں: %s", e->message);
    return arena_printf(&out_arena, "ٹکڑا %d: «%s» %s", e->piece, e->text, e->message);
}

/* ---------------- لائبریری کے لفظ والی سطریں */
static bool uses_library(const Node *node) {
    DEEP();
    if (!node) return false;
    if (node->type == N_LIBRARYUSE) return true;
    for (int i = 0; i < node->n; i++)
        if (uses_library(node->kids[i])) return true;
    return uses_library(node->every);
}

static const char *describe_name(const Name *name, const Judge *j) {
    if (name->job == J_CONSTANT && !name->defined) {
        for (int i = 0; i < j->verdicts.n; i++) {
            const Verdict *v = &j->verdicts.at[i];
            for (int f = 0; v->role == R_CLAIM && f < v->nfacts; f++) {
                Term *fact = v->facts[f];
                if (fact->tag != X_SAME) continue;
                Term *constant = x_leaf(X_CONSTANT, name->text);
                if (x_is(fact->kids[0], constant) || x_is(fact->kids[1], constant))
                    return arena_printf(&out_arena, "%s: %s، سطر %d میں %s", name->text, JOB_NAMES[name->job], v->line,
                                        ds_text(&out_arena, fact, NULL));
            }
        }
    }
    Str s = {.a = &scratch};
    resolver_describe(&s, name);
    if (s.len && s.s[s.len - 1] == '\n') s.s[--s.len] = 0;
    return str_done(&s, &out_arena);
}

/* ---------------- رپورٹ */
static const Verdict *verdict_at(const Judge *j, int line) {
    for (int i = j->verdicts.n - 1; i >= 0; i--)
        if (j->verdicts.at[i].line == line) return &j->verdicts.at[i];
    return NULL;
}

static const Value *value_at(const Judge *j, int line) {
    for (int i = j->values.n - 1; i >= 0; i--)
        if (j->values.at[i].line == line) return &j->values.at[i];
    return NULL;
}

static const char *worth(const Value *v) {
    return v->approx ? arena_printf(&out_arena, "%s، تقریباً %s", v->text, v->approx) : v->text;
}

static const char *encode(const uint32_t *text, size_t n) {
    Str s = {.a = &scratch};
    str_add(&s, "");
    for (size_t i = 0; i < n; i++) str_char(&s, text[i]);
    return str_done(&s, &out_arena);
}

static bool is_invisible(uint32_t c) {
    return (c >= 0x200B && c <= 0x200F) || (c >= 0x202A && c <= 0x202E) || (c >= 0x2066 && c <= 0x2069)
        || c == 0x061C || c == 0xFEFF || c == 0x00AD;
}

static Row make_row(int number, const uint32_t *line, size_t n, size_t margin, const Judge *j, const Saids *errors,
                    bool library) {
    Row row = {.line = number, .source = encode(line, n), .word = ERROR_WORD, .role = "", .means = "", .figure = "",
               .general = "", .modality = ""};
    Saids mine = {0};
    for (int i = 0; i < errors->n; i++)
        if (errors->at[i].e.line == number) PUSH(&out_arena, mine, errors->at[i]);
    row.marks = arena_alloc(&out_arena, (size_t)(mine.n + 1) * sizeof *row.marks);
    for (int i = 0; i < mine.n; i++) {              /* غلط ٹکڑے کی جگہ */
        const Error *e = &mine.at[i].e;
        if (!e->text || !*e->text) continue;
        long start = (long)e->column - 1 - (long)margin, count = utf8_len(e->text);
        if (start < 0 || (size_t)(start + count) > n) continue;
        if (strcmp(encode(line + start, (size_t)count), e->text)) continue;
        Mark_ mark = {(int)start, (int)(start + count)};
        int at = 0;
        while (at < row.nmarks && (row.marks[at].start < mark.start
                                   || (row.marks[at].start == mark.start && row.marks[at].end < mark.end)))
            at++;
        if (at < row.nmarks && row.marks[at].start == mark.start && row.marks[at].end == mark.end) continue;
        memmove(row.marks + at + 1, row.marks + at, (size_t)(row.nmarks - at) * sizeof mark);
        row.marks[at] = mark;
        row.nmarks++;
    }
    const Verdict *v = verdict_at(j, number);
    if (!v) {
        for (int i = 0; i < mine.n; i++) PUSH(&out_arena, row.errors, said(&mine.at[i]));
        return row;
    }
    const Value *value = value_at(j, number);
    const char *answer = v->answer ? ANSWER_TEXT[v->answer] : ACCEPTED;
    bool refused = v->answer == A_REFUSED;
    Role role = v->role == R_ASK ? R_QUESTION : v->role;
    for (int i = 0; i < v->notes.n; i++) {
        if (value && strstr(worth(value), v->notes.at[i])) continue;
        const char *note = plainly(v->notes.at[i]);
        if (v->answer == A_UNKNOWN) note = arena_printf(&out_arena, "وجہ: %s", note);
        PUSH(&out_arena, row.notes, note);
    }
    for (int i = 0; i < mine.n; i++) {
        /* رد پر Kernel یہی وجہ ایرر میں بھی لکھتا ہے، یہاں ایک بار کافی ہے */
        if (refused && v->notes.n && strstr(mine.at[i].e.message, v->notes.at[0])) continue;
        PUSH(&out_arena, row.errors, plainly(said(&mine.at[i])));
    }
    row.word = row.errors.n && !refused ? ERROR_WORD : answer;
    row.role = ROLE_NAMES[role];
    row.value = value;
    if (library) {
        if (v->nfacts)
            row.means = v->role == R_QUESTION ? arena_printf(&out_arena, "کھلا مطلب: کیا %s؟", facts_text(v))
                                              : arena_printf(&out_arena, "کھلا مطلب: %s", facts_text(v));
    } else if (v->answer && v->role != R_ASK) {         /* قیمت کے سوال میں جواب خود قیمت ہے */
        row.means = v->role == R_QUESTION ? arena_printf(&out_arena, "کیا %s؟", facts_text(v))
                                          : arena_printf(&out_arena, "یعنی %s", facts_text(v));
    }
    if (v->proof) {
        Figure figure;
        if (fm_figure_of(v->proof, &figure))
            row.figure = arena_printf(&out_arena, "%s شکل، %s ضرب (صغریٰ سطر %d، کبریٰ سطر %d)", figure.figure,
                                      figure.mood, figure.first, figure.second);
        ds_proof_rows(&out_arena, v->proof, &row.steps);
        for (int i = 0; i < row.steps.n; i++) row.steps.at[i].fact = plainly(row.steps.at[i].fact);
    }
    if (v->general) row.general = plainly(ds_text(&out_arena, v->general, NULL));
    bool given = v->answer == A_PROVED || v->answer == A_YES || v->answer == A_NO || v->answer == A_FOUND;
    if (strcmp(row.word, ERROR_WORD) && given && *v->modality) row.modality = ju_modality_word(v->modality);
    row.limit = v->limit;
    return row;
}

static bool is_line_break(uint32_t c) {
    return (c >= 0x0A && c <= 0x0D) || (c >= 0x1C && c <= 0x1E) || c == 0x85 || c == 0x2028 || c == 0x2029;
}

/* نیا پروگرام: پچھلے کی ساری چیزیں چھوڑ دیں */
void out_fresh(void) {
    terms_reset();
    pl_reset();
    arena_reset(&held);
    arena_reset(&scratch);
    arena_reset(&seen_arena);
    arena_reset(&num_arena);
    arena_reset(&out_arena);
}

/* فیصلے کے بعد رپورٹ لکھنے کی جگہ: حد سے اوپر، تاکہ حد لگنے پر بھی نتیجہ لکھا جا سکے */
#define REPORT_ROOM ((size_t)64 << 20)

static const char *stopped_note(void) {
    size_t limit = base_limit;
    base_limit = 0;
    const char *note = lim_note();
    base_limit = limit;
    return note ? note : "حد لگی";
}

/* ایک سطر پورا کام ہے: حد لگے تو صرف اسی کی جگہ نوٹ */
static void add_row(Report *out, int number, const uint32_t *line, size_t n, size_t margin, const Judge *j,
                    const Saids *errors, bool library) {
    Mark numbers = arena_mark(&num_arena), temporary = arena_mark(&scratch);
    Trap t;
    lim_clear();
    if (TRY(t, TRAP_DEPTH | TRAP_LIMIT)) {
        Row row = make_row(number, line, n, margin, j, errors, library);
        PUSH(&out_arena, out->rows, row);
        trap_pop(&t);
    } else {
        Row row = {.line = number, .word = ERROR_WORD, .role = "", .means = "", .figure = "", .general = "",
                   .modality = ""};
        row.source = encode(line, n);
        PUSH(&out_arena, row.errors, with_note(&out_arena, "یہ سطر دکھائی نہیں جا سکی"));
        PUSH(&out_arena, out->rows, row);
    }
    arena_release(&num_arena, numbers);
    arena_release(&scratch, temporary);
}

/* پوری عبارت لیتا ہے، ہر لکھی ہوئی سطر ایک بار، اپنے نمبر اور ترتیب سے */
static Report report(const char *source, size_t len) {
    out_fresh();
    static Elaborated elaborated;
    static Judge *j;
    static IntVec library_lines;
    library_lines = (IntVec){0};
    Trap setup;
    lim_clear();
    if (TRY(setup, TRAP_DEPTH | TRAP_LIMIT)) {
        /* پہلے صرف یہ جان لیں کہ کس سطر میں لائبریری کا لفظ ہے، اور وہ درخت چھوڑ دیں: ایک وقت میں ایک ہی درخت */
        Mark reading = arena_mark(&scratch);
        Parsed parsed = parse(&scratch, source, len, NULL);
        for (int i = 0; i < parsed.nlines; i++)
            if (uses_library(parsed.lines[i])) PUSH(&out_arena, library_lines, parsed.lines[i]->line);
        arena_release(&scratch, reading);
        elaborated = elaborate(&held, source, len, NULL);
        j = arena_alloc(&held, sizeof *j);
        ju_init(j, &elaborated);
        trap_pop(&setup);
    } else {
        return (Report){.stopped = stopped_note()};
    }
    ju_run(j);
    if (base_limit) base_limit = (base_total > base_limit ? base_total : base_limit) + REPORT_ROOM;

    static Report out;              /* چھلانگ کے بعد بھی سلامت رہے */
    out = (Report){0};
    Trap whole;
    lim_clear();
    if (!TRY(whole, TRAP_DEPTH | TRAP_LIMIT)) return (Report){.stopped = stopped_note()};
    Saids errors = {0};
    for (int i = 0; i < elaborated.nerrors; i++) {
        Said s = {elaborated.errors[i], false};
        PUSH(&out_arena, errors, s);
    }
    for (int i = 0; i < j->errors.n; i++) {
        Said s = {j->errors.at[i], true};
        PUSH(&out_arena, errors, s);
    }
    stable_sort(errors.at, (size_t)errors.n, sizeof *errors.at, by_place, NULL);

    uint32_t *raw = arena_alloc(&out_arena, (len + 1) * sizeof *raw);
    size_t n = 0;
    for (size_t i = 0; i < len;) {
        uint32_t c;
        int used = utf8_get(source + i, len - i, &c);
        if (!used) { c = 0xFFFD; used = 1; }
        raw[n++] = c;
        i += (size_t)used;
    }
    size_t m;
    uint32_t *text = u_nfc(&out_arena, raw, n, &m);
    int number = 0;
    for (size_t start = 0; start < m;) {
        size_t end = start;
        while (end < m && !is_line_break(text[end])) end++;
        number++;
        bool written = false;
        for (size_t i = start; i < end && !written; i++)
            written = !is_invisible(text[i]) && text[i] != ' ' && text[i] != '\t';
        if (written) {
            size_t first = start, last = end;
            while (first < last && u_is_space(text[first])) first++;
            while (last > first && u_is_space(text[last - 1])) last--;
            bool library = false;
            for (int i = 0; i < library_lines.n && !library; i++) library = library_lines.at[i] == number;
            add_row(&out, number, text + first, last - first, first - start, j, &errors, library);
        }
        size_t next = end + 1;
        if (end + 1 < m && text[end] == '\r' && text[end + 1] == '\n') next++;
        start = next;
    }
    for (volatile int i = 0; i < elaborated.nnames; i++) {
        Trap one;
        lim_clear();
        if (TRY(one, TRAP_DEPTH | TRAP_LIMIT)) {
            PUSH(&out_arena, out.names, describe_name(elaborated.names[i], j));
            trap_pop(&one);
        } else {
            PUSH(&out_arena, out.names, arena_printf(&out_arena, "%s: %s", elaborated.names[i]->text, stopped_note()));
        }
    }
    trap_pop(&whole);
    return out;
}

/* ---------------- خلاصہ */
static int count_of_word(const Report *r, const char *word) {
    int found = 0;
    for (int i = 0; i < r->rows.n; i++) found += !strcmp(r->rows.at[i].word, word);
    return found;
}

static const char *headline(const Report *r, bool links) {
    if (r->stopped) return r->stopped;
    if (!r->rows.n) return "کوئی سطر نہیں لکھی گئی۔";
    Strs wrong = {0};
    IntVec lines = {0};
    for (int i = 0; i < r->rows.n; i++) {
        const Row *row = &r->rows.at[i];
        if (strcmp(colour_of(row->word), "bad")) continue;
        PUSH(&out_arena, lines, row->line);
        PUSH(&out_arena, wrong, links ? arena_printf(&out_arena, "<a href=\"#line-%d\">%d</a>", row->line, row->line)
                                      : arena_printf(&out_arena, "%d", row->line));
    }
    if (!wrong.n) return "کوئی ایرر نہیں۔";
    if (wrong.n > 6) return arena_printf(&out_arena, "%d سطریں ٹھیک نہیں: %s۔", wrong.n, ds_few(&out_arena, &wrong));
    Str s = {.a = &scratch};
    for (int i = 0; i < wrong.n - 1; i++) str_printf(&s, "%s%s", i ? "، " : "", wrong.at[i]);
    if (wrong.n > 1) str_add(&s, " اور ");
    str_add(&s, wrong.at[wrong.n - 1]);
    return arena_printf(&out_arena, "%s %s ٹھیک نہیں۔", r->asked ? "سوال" : "سطر", str_done(&s, &out_arena));
}

/* ---------------- سادہ لکھائی */
static void plain_report(const Report *r, FILE *f) {
    fputs(headline(r, false), f);
    if (r->rows.n) {
        fprintf(f, "\n%d %s: ", r->rows.n, r->rows.n == 1 ? "سطر" : "سطریں");
        bool first = true;
        for (size_t w = 0; w < NWORDS; w++) {
            int count = count_of_word(r, COLOURS[w].word);
            if (!count) continue;
            fprintf(f, "%s%d %s", first ? "" : "، ", count, COLOURS[w].word);
            first = false;
        }
    }
    for (int i = 0; i < r->rows.n; i++) {
        const Row *row = &r->rows.at[i];
        fprintf(f, "\n\n%s %d", r->asked ? "سوال" : "سطر", row->line);
        if (*row->role && !r->asked) fprintf(f, "، %s", row->role);
        fprintf(f, ": %s", row->word);
        if (*row->modality) fprintf(f, "، %s", row->modality);
        fprintf(f, "\n  %s", row->source);
        if (row->value) fprintf(f, "\n  %s", worth(row->value));
        if (*row->means) fprintf(f, "\n  %s", row->means);
        for (int k = 0; k < row->errors.n; k++)
            if (*row->errors.at[k]) fprintf(f, "\n  %s", row->errors.at[k]);
        for (int k = 0; k < row->notes.n; k++)
            if (*row->notes.at[k]) fprintf(f, "\n  %s", row->notes.at[k]);
        if (*row->figure) fprintf(f, "\n  %s", row->figure);
        for (int k = 0; k < row->steps.n; k++)
            fprintf(f, "\n  %d. %s (%s)", k + 1, row->steps.at[k].fact, row->steps.at[k].why);
        if (*row->general) fprintf(f, "\n  ثبوت ختم۔ اب ثابت ہے: %s", row->general);
        if (row->limit) fprintf(f, "\n  %s", row->limit);
    }
    if (r->names.n) {
        fputs("\n\nنام:", f);
        for (int i = 0; i < r->names.n; i++) fprintf(f, "\n  %s", r->names.at[i]);
    }
    fputc('\n', f);
}

/* ---------------- صفحہ */
static const char STYLE[] =
    "\n:root { color-scheme: light dark; --page: #fbfaf7; --ink: #1d1f24; --soft: #666b75; --rule: #dedbd2; --wash: #fbeae7;\n"
    "        --good: #17683a; --bad: #a92a1c; --open: #855300; --told: #1f55a5; }\n"
    "@media (prefers-color-scheme: dark) {\n"
    "  :root { --page: #15171b; --ink: #eceae4; --soft: #a0a5af; --rule: #32363e; --wash: #35201d;\n"
    "          --good: #71cc93; --bad: #ff9d8c; --open: #e9b45c; --told: #93bbff; } }\n"
    "* { box-sizing: border-box; }\n"
    "body { margin: 0 auto; max-width: 44rem; padding: 1.25rem 1rem 3rem; background: var(--page); color: var(--ink);\n"
    "       font: 1rem/1.9 \"Noto Naskh Arabic\", \"Noto Sans Arabic\", \"Geeza Pro\", Tahoma, Arial, sans-serif;\n"
    "       overflow-wrap: break-word; }\n"
    "h1 { margin: 0; font-size: 1rem; font-weight: 400; color: var(--soft); }\n"
    ".headline { margin: 0; font-size: 1.6rem; font-weight: 700; line-height: 1.6; }\n"
    ".total { margin: 0 0 1.25rem; } .total span { white-space: nowrap; }\n"
    ".good b, b.good { color: var(--good); } .bad b, b.bad { color: var(--bad); }\n"
    ".open b, b.open { color: var(--open); } .told b, b.told { color: var(--told); }\n"
    ".plain b, b.plain { color: var(--soft); font-weight: 400; }\n"
    "a { color: inherit; text-underline-offset: .3em; }\n"
    ".row, .names { padding: .6rem .5rem; border-top: 1px solid var(--rule); scroll-margin-top: .5rem; }\n"
    ".line { display: flex; gap: .5rem; align-items: baseline; }\n"
    ".row.bad { background: var(--wash); }\n"
    ".number, small, summary, .role { color: var(--soft); font-size: .875rem; } small { display: inline-block; }\n"
    ".number { flex: 0 0 1.75rem; } .word { flex: none; }\n"
    ".code { flex: 1; font-family: \"Noto Naskh Arabic\", \"Scheherazade New\", Amiri, \"Geeza Pro\", \"Traditional Arabic\", serif;\n"
    "        font-size: 1.35rem; line-height: 2; }\n"
    ".code u { text-decoration: underline wavy var(--bad) 2px; text-underline-offset: .35em; }\n"
    ".more { margin-inline-start: 2.25rem; } .more p { margin: 0 0 .35rem; }\n"
    ".value { font-size: 1.5rem; font-weight: 700; color: var(--told); }\n"
    "summary { cursor: pointer; padding: .35rem 0; }\n"
    "ol, ul { margin: 0; padding-inline-start: 1.5rem; } li { padding-bottom: .3rem; } li::marker { color: var(--soft); }\n"
    "@media print { .row { break-inside: avoid; } }\n";

static void escaped_n(Str *out, const char *text, size_t n) {
    for (size_t i = 0; i < n; i++) {
        switch (text[i]) {
        case '&': str_add(out, "&amp;"); break;
        case '<': str_add(out, "&lt;"); break;
        case '>': str_add(out, "&gt;"); break;
        case '"': str_add(out, "&quot;"); break;
        case '\'': str_add(out, "&#x27;"); break;
        default: str_addn(out, text + i, 1);
        }
    }
}

static void escaped(Str *out, const char *text) { escaped_n(out, text, strlen(text)); }

static size_t byte_at(const char *s, int chars) {
    size_t i = 0;
    while (s[i] && chars) {
        i++;
        while ((s[i] & 0xC0) == 0x80) i++;
        chars--;
    }
    return i;
}

/* سطر کی عبارت، غلط ٹکڑوں کے نیچے لکیر کے ساتھ */
static void marked(Str *out, const Row *row) {
    size_t at = 0;
    for (int i = 0; i < row->nmarks; i++) {
        size_t start = byte_at(row->source, row->marks[i].start), end = byte_at(row->source, row->marks[i].end);
        if (start > at) escaped_n(out, row->source + at, start - at);
        str_add(out, "<u>");
        escaped_n(out, row->source + start, end - start);
        str_add(out, "</u>");
        at = end;
    }
    escaped(out, row->source + at);
}

/* عدد بائیں سے دائیں۔ «3 یا −3» میں ہر عدد الگ */
static void numbers_html(Str *out, const char *text, bool words) {
    const char *gap = " یا ";
    for (;;) {
        const char *next = strstr(text, gap);
        size_t n = next ? (size_t)(next - text) : strlen(text);
        bool none = n == strlen(NO_NUMBER) && !strncmp(text, NO_NUMBER, n);
        str_add(out, "<bdi");
        if (!none && !words) str_add(out, " dir=\"ltr\"");
        str_add(out, ">");
        escaped_n(out, text, n);
        str_add(out, "</bdi>");
        if (!next) break;
        str_add(out, gap);
        text = next + strlen(gap);
    }
}

static void paragraph(Str *out, const char *line) {
    if (!*line) return;
    str_add(out, "<p>");
    escaped(out, line);
    str_add(out, "</p>");
}

static void page_row(Str *out, const Row *row) {
    Str more = {.a = &scratch};
    str_add(&more, "");
    if (row->value) {
        str_add(&more, "<p><span class=\"value\">");
        numbers_html(&more, row->value->text, row->value->words);
        str_add(&more, "</span>");
        if (row->value->approx) {
            str_add(&more, " <small>تقریباً ");
            numbers_html(&more, row->value->approx, false);
            str_add(&more, "</small>");
        }
        str_add(&more, "</p>");
    }
    paragraph(&more, row->means);
    for (int i = 0; i < row->errors.n; i++) paragraph(&more, row->errors.at[i]);
    for (int i = 0; i < row->notes.n; i++) paragraph(&more, row->notes.at[i]);
    paragraph(&more, row->figure);
    if (row->steps.n) {
        const char *title = !strcmp(row->word, REFUSED_WORD) ? "الٹ کی دلیل" : "دلیل";
        str_printf(&more, "<details open><summary>%s، %d قدم</summary><ol>", title, row->steps.n);
        for (int i = 0; i < row->steps.n; i++) {
            str_add(&more, "<li>");
            escaped(&more, row->steps.at[i].fact);
            str_add(&more, " <small>");
            escaped(&more, row->steps.at[i].why);
            str_add(&more, "</small></li>");
        }
        str_add(&more, "</ol></details>");
    }
    if (*row->general) {
        str_add(&more, "<p>ثبوت ختم۔ اب ثابت ہے: ");
        escaped(&more, row->general);
        str_add(&more, "</p>");
    }
    if (row->limit) paragraph(&more, row->limit);
    str_printf(out, "<section class=\"row %s\" id=\"line-%d\"><div class=\"line\"><span class=\"number\">%d</span>"
                    "<span class=\"code\">", colour_of(row->word), row->line, row->line);
    marked(out, row);
    str_printf(out, "</span><span class=\"word\"><span class=\"role\">%s</span> <b>%s</b>", row->role, row->word);
    if (*row->modality) str_printf(out, "، %s", row->modality);
    str_add(out, "</span></div>");
    if (more.len) {
        str_add(out, "<div class=\"more\">");
        str_add(out, more.s);
        str_add(out, "</div>");
    }
    str_add(out, "</section>");
    str_free(&more);
}

/* پوری رپورٹ ایک HTML صفحے میں، انٹرنیٹ کے بغیر کھلتا ہے */
static void page(Str *out, const Report *r, const char *title) {
    str_add(out, "<!DOCTYPE html>\n<html lang=\"ur\" dir=\"rtl\">\n<head>\n<meta charset=\"utf-8\">\n"
                 "<meta name=\"viewport\" content=\"width=device-width, initial-scale=1\">\n<title>");
    escaped(out, title);
    str_add(out, "</title>\n<style>");
    str_add(out, STYLE);
    str_add(out, "</style>\n</head>\n<body>\n<h1><bdi>");
    escaped(out, title);
    str_add(out, "</bdi></h1>\n<p class=\"headline\">");
    str_add(out, headline(r, true));
    str_add(out, "</p>\n<p class=\"total\">");
    bool first = true;
    for (size_t w = 0; w < NWORDS; w++) {
        int count = count_of_word(r, COLOURS[w].word);
        if (!count) continue;
        str_printf(out, "%s<span>%d <b class=\"%s\">%s</b></span>", first ? "" : "، ", count, COLOURS[w].colour,
                   COLOURS[w].word);
        first = false;
    }
    str_add(out, "</p>\n");
    for (int i = 0; i < r->rows.n; i++) {
        page_row(out, &r->rows.at[i]);
        str_add(out, "\n");
    }
    if (r->names.n) {
        str_printf(out, "<details class=\"names\"><summary>نام، %d</summary><ul>", r->names.n);
        for (int i = 0; i < r->names.n; i++) {
            str_add(out, "<li>");
            escaped(out, r->names.at[i]);
            str_add(out, "</li>");
        }
        str_add(out, "</ul></details>");
    }
    str_add(out, "\n</body>\n</html>\n");
}

/* ---------------- چلانا */
bool out_valid_utf8(const char *s, size_t len) {
    for (size_t i = 0; i < len;) {
        uint32_t c;
        int used = utf8_get(s + i, len - i, &c);
        if (!used) return false;
        i += (size_t)used;
    }
    return true;
}

typedef struct { const char *source; size_t len; const char *title; FILE *print; Str *page; } Job_;

/* فیصلہ بڑی، الگ stack پر */
static void work(void *ctx) {
    Job_ *job = ctx;
    size_t limit = base_limit;          /* رپورٹ اپنی جگہ بڑھاتی ہے، اگلے دور کے لیے واپس */
    Report r = report(job->source, job->len);
    plain_report(&r, job->print);
    if (job->page) page(job->page, &r, job->title);
    base_limit = limit;
}

/* لائبریری اور سوال ملا کر چلاتا ہے، دکھاتا صرف سوال: پہلا سوال first پر ہے */
typedef struct { const char *source; size_t len; int first; } Answers;

static void answers_work(void *ctx) {
    Answers *job = ctx;
    size_t limit = base_limit;
    Report r = report(job->source, job->len);
    int kept = 0;
    bool proof = false;
    for (int i = 0; i < r.rows.n; i++) {
        Row row = r.rows.at[i];
        if (row.line < job->first) continue;
        row.line -= job->first - 1;
        proof |= row.steps.n > 0;
        r.rows.at[kept++] = row;
    }
    r.rows.n = kept;
    r.names.n = 0;
    r.asked = true;
    plain_report(&r, stdout);
    if (proof) puts("\n(ثبوت میں «سطر» سے مراد لائبریری کی سطر ہے)");
    base_limit = limit;
}

void out_answers(const char *source, size_t len, int first) {
    Answers job = {source, len, first};
    run_deep(answers_work, &job);
}

/* pathlib کی طرح: فالتو «./» اور «/» نکال کر */
static const char *tidy_path(const char *path) {
    Str s = {0};
    str_add(&s, "");
    if (*path == '/') str_add(&s, "/");
    bool any = false;
    for (const char *p = path; *p;) {
        while (*p == '/') p++;
        const char *end = strchr(p, '/');
        size_t n = end ? (size_t)(end - p) : strlen(p);
        if (n && !(n == 1 && *p == '.')) {
            if (any) str_add(&s, "/");
            str_addn(&s, p, n);
            any = true;
        }
        p += n;
    }
    if (!any && !s.len) str_add(&s, ".");
    return str_done(&s, &keep);
}

int out_run(const char *given) {
    const char *path = tidy_path(given);
    const char *slash = strrchr(path, '/'), *name = slash ? slash + 1 : path;
    FILE *f = fopen(path, "rb");
    if (!f) {
        if (errno == ENOENT) fprintf(stderr, "%s نام کی فائل نہیں ملی۔ نام اور فولڈر دیکھ لیں\n", path);
        else fprintf(stderr, "%s نہیں کھلی: %s\n", path, strerror(errno));
        return 1;
    }
    Str text = {0};
    str_add(&text, "");
    char chunk[65536];
    size_t got;
    while ((got = fread(chunk, 1, sizeof chunk, f)) > 0) str_addn(&text, chunk, got);
    int failed = ferror(f) ? errno : 0;
    fclose(f);
    if (failed) {
        fprintf(stderr, "%s نہیں کھلی: %s\n", path, strerror(failed));
        free(text.s);
        return 1;
    }
    if (!out_valid_utf8(text.s, text.len)) {
        fprintf(stderr, "%s سادہ عبارت کی فائل نہیں۔ اسے UTF-8 والی .txt فائل بنا کر رکھیں\n", name);
        free(text.s);
        return 1;
    }
    size_t skip = text.len >= 3 && !memcmp(text.s, "\xEF\xBB\xBF", 3) ? 3 : 0;
    const char *dot = strrchr(name, '.');
    if (!dot || dot == name || !dot[1]) dot = name + strlen(name);
    const char *stem = arena_strn(&keep, name, (size_t)(dot - name));
    const char *target = arena_printf(&keep, "%.*s%s.output.html", (int)(name - path), path, stem);
    Str html = {0};
    Job_ job = {text.s + skip, text.len - skip, stem, stdout, &html};
    run_deep(work, &job);
    FILE *out = fopen(target, "wb");
    bool written = out && fwrite(html.s, 1, html.len, out) == html.len;
    int why = errno;
    if (out && fclose(out)) { written = false; why = errno; }
    if (written) printf("\nصفحہ: %s\n", target);
    else printf("\nصفحہ نہیں بنا، %s پر لکھا نہیں جا سکا: %s\n", target, strerror(why));
    free(html.s);
    free(text.s);
    return 0;
}

/* Python کا str.strip(): دونوں طرف کی ہر خالی جگہ */
char *out_stripped(char *s, size_t n) {
    while (n) {
        size_t at = n - 1;
        while (at && (s[at] & 0xC0) == 0x80) at--;
        uint32_t c;
        if (!utf8_get(s + at, n - at, &c) || !u_is_space(c)) break;
        n = at;
    }
    s[n] = 0;
    for (;;) {
        uint32_t c;
        int used = utf8_get(s, strlen(s), &c);
        if (!used || !u_is_space(c)) return s;
        s += used;
    }
}

int out_interactive(void) {
    puts("سطریں لکھیں۔ خالی سطر پر سب کا جواب آئے گا۔ بند کرنے کے لیے شروع میں ہی خالی سطر چھوڑیں۔");
    for (;;) {
        Str lines = {0};
        int count = 0;
        for (;;) {
            fputs("> ", stdout);
            fflush(stdout);
            char *line = NULL;
            size_t room = 0;
            ssize_t n = getline(&line, &room, stdin);
            if (n < 0) {
                free(line);
                clearerr(stdin);        /* input() کی طرح اگلی بار پھر پڑھنے کی کوشش */
                putchar('\n');
                break;
            }
            char *start = out_stripped(line, (size_t)n);
            if (!*start) { free(line); break; }
            if (count++) str_add(&lines, "\n");
            str_add(&lines, start);
            free(line);
        }
        if (!count) { free(lines.s); break; }
        Job_ job = {lines.s, lines.len, "", stdout, NULL};
        run_deep(work, &job);
        free(lines.s);
    }
    return 0;
}
