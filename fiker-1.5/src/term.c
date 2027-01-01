#include "core.h"

Arena term_arena;
Name LESS_NAME = {.text = "<", .job = J_RELATION, .sides = 2, .dimension = ""};

static Term **slots;
static size_t nslots, nterms;

static uint32_t mix(uint64_t h, uint64_t v) {
    h = (h ^ v) * 0x9E3779B97F4A7C15u;
    return (uint32_t)(h >> 32) ^ (uint32_t)h;
}

size_t terms_epoch;

void terms_reset(void) {
    terms_epoch++;
    arena_reset(&term_arena);
    free(slots);
    slots = NULL;
    nslots = nterms = 0;
}

static bool matches(const Term *t, uint32_t hash, XTag tag, const char *s, const Name *name, bool flag, int num, int n,
                    Term *const *kids) {
    if (t->num != num) return false;
    if (t->hash != hash || t->tag != tag || t->flag != flag || t->n != n || t->name != name || strcmp(t->s, s)) return false;
    for (int i = 0; i < n; i++)
        if (t->kids[i] != kids[i]) return false;
    return true;
}

static void grow(void) {
    size_t size = nslots ? nslots * 2 : 1024;
    Term **bigger = xrealloc(NULL, size * sizeof *bigger);
    memset(bigger, 0, size * sizeof *bigger);
    for (size_t i = 0; i < nslots; i++) {
        if (!slots[i]) continue;
        size_t j = slots[i]->hash & (size - 1);
        while (bigger[j]) j = (j + 1) & (size - 1);
        bigger[j] = slots[i];
    }
    free(slots);
    slots = bigger;
    nslots = size;
}

static Term *term_make(XTag tag, const char *s, Name *name, bool flag, int num, int n, Term *const *kids);

Term *term_new(XTag tag, const char *s, Name *name, bool flag, int n, Term *const *kids) {
    return term_make(tag, s, name, flag, 0, n, kids);
}

static Term *term_make(XTag tag, const char *s, Name *name, bool flag, int num, int n, Term *const *kids) {
    if (!s) s = "";
    uint32_t hash = mix(tag, (uintptr_t)name);
    for (const char *p = s; *p; p++) hash = mix(hash, (unsigned char)*p);
    hash = mix(hash, flag);
    hash = mix(hash, (uint64_t)num);
    for (int i = 0; i < n; i++) hash = mix(hash, (uintptr_t)kids[i]);
    if ((nterms + 1) * 2 > nslots) grow();
    size_t i = hash & (nslots - 1);
    for (; slots[i]; i = (i + 1) & (nslots - 1))
        if (matches(slots[i], hash, tag, s, name, flag, num, n, kids)) return slots[i];
    Term *t = arena_alloc(&term_arena, sizeof *t + (size_t)n * sizeof *t->kids);
    t->tag = tag;
    t->flag = flag;
    t->s = arena_strn(&term_arena, s, strlen(s));
    t->name = name;
    t->n = n;
    t->num = num;
    t->hash = hash;
    t->id = (uint32_t)nterms;
    if (n) memcpy(t->kids, kids, (size_t)n * sizeof *kids);
    switch (tag) {      /* وہی راستے جو sh_inside چلتا ہے، ہر بار دوبارہ نہ چلنا پڑے */
    case X_BOUND: t->loose = num + 1; break;
    case X_FORALL: t->loose = kids[1]->loose > 1 ? kids[1]->loose - 1 : 0; break;
    case X_NEGATIVE: case X_ROOT: case X_WITNESS: t->loose = kids[0]->loose; break;
    case X_NAND: case X_SAME: case X_ARITHMETIC: case X_LISTED: case X_HOLDS:
        for (int k = 0; k < n; k++) if (kids[k]->loose > t->loose) t->loose = kids[k]->loose;
        break;
    default: break;
    }
    switch (tag) {      /* ar_count سب سے پہلے بائیں پتے تک جاتا ہے؛ وہ عدد نہ ہو تو جواب نہیں */
    case X_NUMBER: case X_PI: break;
    case X_LISTED: case X_NEGATIVE: case X_ROOT: case X_ARITHMETIC: t->uncounted = n && kids[0]->uncounted; break;
    default: t->uncounted = true; break;
    }
    bool plain = !flag;
    for (int k = 0; k < n; k++) plain &= kids[k]->same == kids[k];
    if (plain) {
        t->same = t;
    } else {
        /* same پہلے بنتا ہے، پھر t جدول میں جاتا ہے، تاکہ بیچ کی چھلانگ پر آدھی بات نہ رہے۔
           یہ اندر کی پکار ایک ہی بار ہوتی ہے: canon والی بات ہمیشہ plain ہے */
        Term **canon = arena_alloc(&term_arena, (size_t)(n + 1) * sizeof *canon);
        for (int k = 0; k < n; k++) canon[k] = kids[k]->same;
        t->same = term_make(tag, s, name, false, num, n, canon);
        if ((nterms + 1) * 2 > nslots) grow();
        for (i = hash & (nslots - 1); slots[i]; i = (i + 1) & (nslots - 1)) ;
        t->id = (uint32_t)nterms;
    }
    slots[i] = t;
    nterms++;
    return t;
}

Term *x_leaf(XTag tag, const char *s) { return term_new(tag, s, NULL, false, 0, NULL); }
Term *x_number(XTag tag, int num) { return term_make(tag, "", NULL, false, num, 0, NULL); }
Term *x_name(Name *name) { return term_new(X_NAME, "", name, false, 0, NULL); }
Term *x_one(XTag tag, Term *kid) { return term_new(tag, "", NULL, false, 1, &kid); }
Term *x_two(XTag tag, Term *one, Term *two) {
    Term *kids[] = {one, two};
    return term_new(tag, "", NULL, false, 2, kids);
}
Term *x_arithmetic(const char *sign, Term *left, Term *right) {
    Term *kids[] = {left, right};
    return term_new(X_ARITHMETIC, sign, NULL, false, 2, kids);
}
Term *x_holds(Name *name, int n, Term *const *sides, bool turned) { return term_new(X_HOLDS, "", name, turned, n, sides); }
Term *x_nand(Term *left, Term *right, bool either) {
    Term *kids[] = {left, right};
    return term_new(X_NAND, "", NULL, either, right ? 2 : 1, kids);
}
Term *x_less(Term *small, Term *big, bool turned) {
    Term *sides[] = {small, big};
    return x_holds(&LESS_NAME, 2, sides, turned);
}

Term *x_opposite(Term *node) { return x_negation(node) ? node->kids[0] : x_nand(node, NULL, false); }

void x_together(Term *node, Vec *parts) {
    Vec waiting = {.a = &scratch};
    vec_push(&waiting, node);
    while (waiting.n) {
        Term *x = waiting.at[--waiting.n];
        if (x_negation(x) && x->kids[0]->tag == X_NAND && x->kids[0]->n == 2) {
            vec_push(&waiting, x->kids[0]->kids[1]);
            vec_push(&waiting, x->kids[0]->kids[0]);
        } else {
            vec_push(parts, x);
        }
    }
    vec_free(&waiting);
}

/* ---------------- حساب، عدد یا نام، جیسا زبان میں لکھا جاتا ہے */
static int level_of(const char *sign) { return !strcmp(sign, "^") ? 3 : !strcmp(sign, "×") || !strcmp(sign, "÷") ? 2 : 1; }

static void inside_term(Str *out, const Term *value, int level) {
    DEEP();
    Str text = {.a = &scratch};
    say_term(&text, value);
    const char *t = text.s ? text.s : "";
    bool loose = (value->tag == X_ARITHMETIC && level_of(value->s) <= level)
        || (value->tag == X_NUMBER && strchr(value->s, '/'))
        || ((value->tag == X_NEGATIVE || value->tag == X_NUMBER) && level == 3 && !strncmp(t, "−", strlen("−")));
    if (loose) str_printf(out, "(%s)", t);
    else str_add(out, t);
    str_free(&text);
}

void say_term(Str *out, const Term *value) {
    DEEP();
    static const char *RAISED[] = {"⁰", "¹", "²", "³", "⁴", "⁵", "⁶", "⁷", "⁸", "⁹"};
    switch (value->tag) {
    case X_NAME: str_add(out, value->name->text); return;
    case X_QUANTITY:
        str_add(out, value->kids[0]->s);
        str_add(out, " ");
        str_add(out, value->kids[1]->name->text);
        return;
    case X_NUMBER: case X_CONSTANT: case X_VARIABLE: str_add(out, value->s); return;
    case X_INDIVIDUAL: str_printf(out, "'%s'", value->s); return;
    case X_PI: str_add(out, "π"); return;
    case X_LISTED:
        str_add(out, "(");
        for (int i = 0; i < value->n; i++) {
            if (i) str_add(out, "، ");
            say_term(out, value->kids[i]);
        }
        str_add(out, ")");
        return;
    case X_NEGATIVE: {
        Str text = {.a = &scratch};
        inside_term(&text, value->kids[0], 2);
        const char *t = text.s ? text.s : "";
        if (!strncmp(t, "−", strlen("−"))) str_printf(out, "−(%s)", t);
        else str_printf(out, "−%s", t);
        str_free(&text);
        return;
    }
    case X_ROOT: str_add(out, "√"); inside_term(out, value->kids[0], 3); return;
    case X_ARITHMETIC: break;
    default: return;
    }
    const Term *base = value->kids[0];
    if (!strcmp(value->s, "^") && value->kids[1]->tag == X_NUMBER) {
        if (base->tag == X_ROOT) str_add(out, "(");
        inside_term(out, base, 3);
        if (base->tag == X_ROOT) str_add(out, ")");
        for (const char *p = value->kids[1]->s; *p; p++) {
            if (*p >= '0' && *p <= '9') str_add(out, RAISED[*p - '0']);
            else str_addn(out, p, 1);
        }
        return;
    }
    int level = level_of(value->s);
    Vec chain = {.a = &scratch};
    while (value->tag == X_ARITHMETIC && level_of(value->s) == level) {
        vec_push(&chain, (void *)value);
        value = value->kids[0];
    }
    inside_term(out, value, level);
    for (int i = chain.n - 1; i >= 0; i--) {
        const Term *x = chain.at[i];
        str_printf(out, " %s ", x->s);
        inside_term(out, x->kids[1], level);
    }
    vec_free(&chain);
}

const char *term_text(Arena *a, const Term *value) {
    Str s = {.a = a};
    say_term(&s, value);
    return str_done(&s, a);
}

/* ---------------- مطلب اردو میں */
static void atom_text(Str *out, const Term *node) {
    if (node->tag == X_SAME) {
        say_term(out, node->kids[0]);
        str_add(out, " = ");
        say_term(out, node->kids[1]);
    } else if (x_less_holds(node)) {
        say_term(out, node->kids[node->flag ? 1 : 0]);
        str_add(out, node->flag ? " > " : " < ");
        say_term(out, node->kids[node->flag ? 0 : 1]);
    } else {
        say_term(out, node->kids[0]);
        if (node->n > 1) {
            str_printf(out, " (%s) ", node->name->text);
            for (int i = 1; i < node->n; i++) {
                if (i > 1) str_add(out, "، ");
                say_term(out, node->kids[i]);
            }
        } else {
            str_printf(out, " %s", node->name->text);
        }
    }
}

static bool is_atom(const Term *t) { return t->tag == X_HOLDS || t->tag == X_SAME; }
static bool denial(const Term *t) { return (t->tag == X_NO || x_negation(t)) && is_atom(t->kids[0]); }

/* بڑے جملے کا ایک ٹکڑا۔ چھوٹی بات یا اس کی نفی سیدھی، باقی [ ] میں */
static void part_text(Str *out, const Term *node, bool be) {
    DEEP();
    bool plain = is_atom(node) || denial(node);
    if (!plain) str_add(out, "[");
    say_fact(out, node, be);
    if (!plain) str_add(out, "]");
}

static void joined_parts(Str *out, Term *const *parts, int n, const char *word, bool be) {
    DEEP();
    for (int i = 0; i < n; i++) {
        if (i) str_add(out, word);
        part_text(out, parts[i], be);
    }
}

void say_fact(Str *out, const Term *node, bool be) {
    DEEP();
    for (;;) {
        if (!be && (node->tag == X_SAME || x_less_holds(node))) { atom_text(out, node); return; }
        if (is_atom(node)) {
            atom_text(out, node);
            str_printf(out, " %s", be ? "ہو" : "ہے");
            return;
        }
        if (denial(node)) {
            atom_text(out, node->kids[0]);
            str_printf(out, " %s", be ? "نہ ہو" : "نہیں ہے");
            return;
        }
        switch (node->tag) {
        case X_FORALL:
            str_add(out, "ہر ");
            for (bool first = true; node->tag == X_FORALL && node->n == 2; node = node->kids[1], first = false)
                str_printf(out, "%s%s", first ? "" : "، ", node->kids[0]->s);
            str_add(out, ": ");
            continue;
        case X_IFTHEN:
            str_add(out, "اگر ");
            part_text(out, node->kids[0], false);
            str_add(out, " تو ");
            node = node->kids[1];
            be = false;
            continue;
        case X_BOTH: joined_parts(out, node->kids, node->n, " اور ", be); return;
        case X_EITHER: joined_parts(out, node->kids, node->n, " یا ", be); return;
        case X_NAND:
            if (node->n == 1 && node->kids[0]->tag == X_NAND && node->kids[0]->n == 2) {
                Vec parts = {.a = &scratch};
                x_together((Term *)node, &parts);
                joined_parts(out, (Term **)parts.at, parts.n, " اور ", be);
                vec_free(&parts);
                return;
            }
            if (node->n == 1) break;
            {
                Vec parts = {.a = &scratch};
                x_together(node->kids[0], &parts);
                x_together(node->kids[1], &parts);
                str_add(out, "ایسا نہیں کہ ");
                joined_parts(out, (Term **)parts.at, parts.n, " اور ", true);
                vec_free(&parts);
                return;
            }
        case X_NO: break;
        default: return;
        }
        str_add(out, "ایسا نہیں کہ ");
        node = node->kids[0];
        be = true;
    }
}

const char *fact_text(Arena *a, const Term *node) {
    Str s = {.a = a};
    say_fact(&s, node, false);
    return str_done(&s, a);
}
