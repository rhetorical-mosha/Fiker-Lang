/* حساب کے لفظ (kernel.py کا حصہ) */
#include "words.h"

Name EVERYTHING = {.text = "شيء", .job = J_KIND, .dimension = "", .builtin = true};

static bool is_name_leaf(const Term *t) { return t->tag == X_CONSTANT || t->tag == X_VARIABLE || t->tag == X_INDIVIDUAL; }

static bool has_part(Term *node, bool (*test)(const Term *)) {
    Mark temporary = arena_mark(&scratch);
    PartVec parts = {0};
    sh_inside(&scratch, node, &parts);
    bool found = false;
    for (int i = 0; i < parts.n && !found; i++) found = test(parts.at[i].t);
    arena_release(&scratch, temporary);
    return found;
}

static bool names_test(const Term *t) { return t->tag == X_NAME || t->tag == X_QUANTITY; }
bool wo_has_names(Term *node) { return has_part(node, names_test); }

bool wo_only_words(Term *fact) {
    Term *node = x_negation(fact) ? fact->kids[0] : fact;
    return (node->tag == X_SAME || node->tag == X_HOLDS) && wo_has_names(node) && !has_part(node, is_name_leaf);
}

/* ---------------- بگڑنے والا حساب */
static void add_risk(Arena *a, RiskVec *out, int line, Term *whole, Term *thing, RiskWhy why) {
    Risk r = {line, whole, thing, why};
    PUSH(a, *out, r);
}

typedef struct Bound { Term *letter; const struct Bound *outer; } Bound;

static void risks(Arena *a, int line, Term *node, const Bound *bound, RiskVec *out) {
    DEEP();
    if ((node->tag == X_SAME || node->tag == X_HOLDS || node->tag == X_ARITHMETIC || node->tag == X_NEGATIVE
         || node->tag == X_ROOT || node->tag == X_LISTED) && wo_has_names(node))
        return;                                     /* نوع اور اکائی والا حساب جج الگ دیکھتا ہے */
    RiskVec found = {0};
    switch (node->tag) {
    case X_FORALL: {
        Bound more = {node->kids[0], bound};
        risks(a, line, node->kids[1], &more, out);
        return;
    }
    case X_NAND:
        for (int i = 0; i < node->n; i++) risks(a, line, node->kids[i], bound, out);
        return;
    case X_SAME:
        for (int i = 0; i < 2; i++) risks(a, line, node->kids[i], bound, &found);
        add_risk(a, &found, line, node, node, R_KIND);
        break;
    case X_LISTED:
        for (int i = 0; i < node->n; i++) risks(a, line, node->kids[i], bound, &found);
        break;
    case X_ARITHMETIC: case X_NEGATIVE: case X_ROOT: {
        PartVec parts = {0};
        sh_inside(&scratch, node, &parts);
        for (int i = 0; i < parts.n; i++) {
            Term *part = parts.at[i].t;
            if (part->tag == X_ARITHMETIC && !strcmp(part->s, "÷")) add_risk(a, &found, line, part, part->kids[1], R_DIV);
            else if (part->tag == X_ROOT) add_risk(a, &found, line, part, part->kids[0], R_SQRT);
            else if (is_name_leaf(part)) add_risk(a, &found, line, node, part, R_NUM);
        }
        add_risk(a, &found, line, node, node, R_KIND);
        break;
    }
    case X_HOLDS:
        for (int i = 0; i < node->n; i++) risks(a, line, node->kids[i], bound, &found);
        if (fd_counts(node)) {
            for (int i = 0; i < node->n; i++)
                if (is_name_leaf(node->kids[i])) add_risk(a, &found, line, node, node->kids[i], R_NUM);
            add_risk(a, &found, line, node, node, R_KIND);
        }
        break;
    default: return;
    }
    for (int i = 0; i < found.n; i++) {
        bool inside_every = false;
        if (bound) {
            PartVec parts = {0};
            sh_inside(&scratch, found.at[i].thing, &parts);
            for (int p = 0; p < parts.n && !inside_every; p++)
                for (const Bound *b = bound; b; b = b->outer)
                    if (x_is(parts.at[p].t, b->letter)) { inside_every = true; break; }
        }
        if (!inside_every) PUSH(a, *out, found.at[i]);
    }
}

void wo_risks(Arena *a, int line, Term *node, RiskVec *out) { risks(a, line, node, NULL, out); }

bool wo_broken(const Risk *risk, Term *answer) {
    if (risk->why == R_DIV) return x_is(answer, zero_term());
    if (risk->why == R_SQRT) return ar_less(NULL, answer, zero_term()) == TV_TRUE;
    return answer->tag == X_INDIVIDUAL;
}

/* ---------------- قسم: عدد (0)، جگہ (عددوں کی گنتی)، فہرست، یا معلوم نہیں */
#define SZ_NONE (-1)
#define SZ_LIST (-2)

static _Noreturn void mixed_up(const char *why) { trap_raise(TRAP_MIXED, why); }

static int of_sum(Term *term, int one) {
    if (one == SZ_LIST) mixed_up(arena_printf(&held, "%s کئی چیزوں کی فہرست ہے، اس کا حساب نہیں ہوتا", term_text(&scratch, term)));
    return one;
}

static const char *count_word(int n) {
    static const char *const WORDS[] = {"دو", "تین", "چار", "پانچ", "چھ"};
    return n >= 2 && n <= 6 ? WORDS[n - 2] : arena_printf(&held, "%d", n);
}

static const char *unlike(Term *left, int one, Term *right, int two) {
    const char *l = term_text(&scratch, left), *r = term_text(&scratch, right);
    if (one && two)
        return arena_printf(&held, "%s%s میں %s عدد ہیں اور %s%s میں %s", l, is_name_leaf(left) ? " کی جگہ" : "",
                            count_word(one), r, is_name_leaf(right) ? " کی جگہ" : "", count_word(two));
    return arena_printf(&held, "%s %s ہے اور %s %s", l, one ? "جگہ" : "عدد", r, two ? "جگہ" : "عدد");
}

static int size_of(Term *term, LightFn lightest, void *ctx) {
    DEEP();
    switch (term->tag) {
    case X_NUMBER: case X_PI: return 0;
    case X_LISTED: {
        bool listy = false;
        for (int i = 0; i < term->n; i++) {
            int one = size_of(term->kids[i], lightest, ctx);
            if (term->kids[i]->tag == X_INDIVIDUAL || (one != SZ_NONE && one != 0)) listy = true;
        }
        return listy ? SZ_LIST : term->n;
    }
    case X_CONSTANT: case X_VARIABLE: case X_INDIVIDUAL: {
        Term *answer = lightest ? lightest(ctx, term) : term;
        static Calc any;                    /* arith.c کو صرف یہ چاہیے کہ حساب کرنے والا ہو */
        return answer != term && ck_is_number(answer, &any) ? size_of(answer, lightest, ctx) : SZ_NONE;
    }
    case X_NEGATIVE: return of_sum(term->kids[0], size_of(term->kids[0], lightest, ctx));
    case X_ROOT:
        if (of_sum(term->kids[0], size_of(term->kids[0], lightest, ctx)) > 0)
            mixed_up(arena_printf(&held, "%s جگہ ہے، اور جذر صرف عدد کا ہوتا ہے", term_text(&scratch, term->kids[0])));
        return 0;
    case X_ARITHMETIC: {
        Term *left = term->kids[0], *right = term->kids[1];
        const char *sign = term->s;
        int one = of_sum(left, size_of(left, lightest, ctx));
        int two = of_sum(right, size_of(right, lightest, ctx));
        bool times = !strcmp(sign, "×"), sum = !strcmp(sign, "+") || !strcmp(sign, "−");
        if (!strcmp(sign, "^") && one > 0)
            mixed_up(arena_printf(&held, "%s جگہ ہے، اور قوت صرف عدد کی ہوتی ہے", term_text(&scratch, left)));
        if (!strcmp(sign, "÷") && two > 0)
            mixed_up(arena_printf(&held, "%s جگہ ہے، اور تقسیم صرف عدد سے ہوتی ہے", term_text(&scratch, right)));
        if (times && one > 0 && two > 0) mixed_up("دو جگہیں × سے ضرب نہیں ہوتیں، × میں ایک طرف عدد ہوتا ہے");
        if (sum && one != SZ_NONE && two != SZ_NONE && one != two)
            mixed_up(arena_printf(&held, "%s، یہ جمع یا تفریق نہیں ہوتے", unlike(left, one, right, two)));
        if (times) return one > 0 ? one : two;               /* Python: one or two */
        return one != SZ_NONE || !sum ? one : two;
    }
    default: return SZ_NONE;
    }
}

bool wo_has_size(Term *term, LightFn lightest, void *ctx) { return size_of(term, lightest, ctx) != SZ_NONE; }

const char *wo_mixed(Term *node, LightFn lightest, void *ctx) {
    Trap t;
    if (TRY(t, TRAP_MIXED)) {
        if (node->tag == X_SAME) {
            int one = size_of(node->kids[0], lightest, ctx), two = size_of(node->kids[1], lightest, ctx);
            if (one != SZ_NONE && two != SZ_NONE && one != two && one != SZ_LIST && two != SZ_LIST)
                mixed_up(arena_printf(&held, "%s، یہ برابر نہیں ہو سکتے", unlike(node->kids[0], one, node->kids[1], two)));
        } else if (node->tag == X_HOLDS) {
            for (int i = 0; i < node->n; i++)
                if (of_sum(node->kids[i], size_of(node->kids[i], lightest, ctx)) > 0)
                    mixed_up(arena_printf(&held, "%s جگہ ہے، اور چھوٹا بڑا صرف عدد ہوتے ہیں",
                                          term_text(&scratch, node->kids[i])));
        } else {
            of_sum(node, size_of(node, lightest, ctx));
        }
        trap_pop(&t);
        return NULL;
    }
    return t.message;
}

const char *wo_no_worth(Term *thing) {
    const char *s = term_text(&scratch, thing);
    return arena_printf(&held, "%s کا ناپ یا جگہ معلوم نہیں۔ پہلے لکھیں، جیسے %s = 20 یا %s = (3، 4)", s, s, s);
}

/* ---------------- ناپ کی اکائیاں */
const char *wo_bare_name(Arena *a, const Name *name) {
    const unsigned char *p = (const unsigned char *)name->text;
    Str s = {.a = &scratch};
    str_add(&s, "");
    while (*p) {
        int n = *p < 0x80 ? 1 : *p < 0xE0 ? 2 : *p < 0xF0 ? 3 : 4;
        uint32_t c = n == 1 ? *p : *p & (0x7F >> n);
        for (int i = 1; i < n; i++) c = c << 6 | (p[i] & 0x3F);
        bool mark = (c >= 0x0300 && c <= 0x036F) || (c >= 0x0610 && c <= 0x061A) || (c >= 0x064B && c <= 0x065F)
                    || c == 0x0670 || (c >= 0x06D6 && c <= 0x06DC) || (c >= 0x06DF && c <= 0x06E4)
                    || (c >= 0x06E7 && c <= 0x06E8) || (c >= 0x06EA && c <= 0x06ED) || (c >= 0x08D3 && c <= 0x08FF && c != 0x08E2);
        if (!mark) str_printf(&s, "%.*s", n, (const char *)p);
        p += n;
    }
    return str_done(&s, a);
}

static int by_text(const void *a, const void *b, void *ctx) {
    (void)ctx;
    return strcmp(((const Dim *)a)->unit->text, ((const Dim *)b)->unit->text);
}

int wo_joined(const Dim *one, int n, const Dim *two, int m, int sign, Dim *out) {
    int k = 0;
    for (int i = 0; i < n; i++) out[k++] = one[i];
    for (int i = 0; i < m; i++) {
        long long add;
        if (__builtin_mul_overflow(two[i].power, (long long)sign, &add)) trap_raise(TRAP_NOANSWER, "جواب نہیں");
        int at = 0;
        while (at < k && out[at].unit != two[i].unit) at++;
        if (at == k) out[k++] = (Dim){two[i].unit, add};
        else if (__builtin_add_overflow(out[at].power, add, &out[at].power)) trap_raise(TRAP_NOANSWER, "جواب نہیں");
    }
    int live = 0;
    for (int i = 0; i < k; i++)
        if (out[i].power) out[live++] = out[i];
    stable_sort(out, (size_t)live, sizeof *out, by_text, NULL);
    return live;
}

bool wo_same_dims(const Dim *one, int n, const Dim *two, int m) {
    if (n != m) return false;
    for (int i = 0; i < n; i++)
        if (one[i].unit != two[i].unit || one[i].power != two[i].power) return false;
    return true;
}

const char *wo_unit_text(Arena *a, const Dim *dims, int n) {
    if (!n) return "خالی عدد";
    Str s = {.a = &scratch};
    for (int i = 0; i < n; i++) {
        if (i) str_add(&s, " × ");
        str_add(&s, dims[i].unit->text);
        if (dims[i].power != 1) str_printf(&s, " کی قوت %lld", dims[i].power);
    }
    return str_done(&s, a);
}
