/* باتوں کی شکل پر اوزار (kernel.py کی پہلی سطریں) */
#include "kernel.h"

Term *zero_term(void) { return x_leaf(X_NUMBER, "0"); }
Term *novar(void) { return x_leaf(X_VARIABLE, ""); }
Term *x_bound(int index) { return x_number(X_BOUND, index); }
Term *x_same(Term *one, Term *two) { return x_two(X_SAME, one, two); }
Term *x_every(Term *body) { return x_two(X_FORALL, novar(), body); }

static bool has_letter(const TermVec *used, const char *letter) {
    for (int i = 0; i < used->n; i++)
        if (!strcmp(used->at[i]->s, letter)) return true;
    return false;
}

void spare_init(Spare *s, Arena *a, Term *const *nodes, int n) {
    *s = (Spare){0};
    for (int i = 0; i < n; i++) {
        TermVec found = {0};
        sh_variables(a, nodes[i], &found);
        for (int k = 0; k < found.n; k++)
            if (!has_letter(&s->used, found.at[k]->s)) PUSH(a, s->used, found.at[k]);
    }
}

/* س ص ع ش ض غ پھر س2، س3… */
Term *spare_next(Spare *s) {
    int count = utf8_len(VARIABLES);
    for (;;) {
        int i = s->next++;
        const char *letter;
        if (i < count) {
            const char *p = VARIABLES;
            uint32_t c;
            for (int k = 0; k < i; k++) p += utf8_get(p, strlen(p), &c);
            int size = utf8_get(p, strlen(p), &c);
            letter = internn(p, (size_t)size);
        } else {
            uint32_t c;
            int size = utf8_get(VARIABLES, strlen(VARIABLES), &c);
            letter = arena_printf(&term_arena, "%.*s%d", size, VARIABLES, i - count + 2);
        }
        if (!has_letter(&s->used, letter)) return x_leaf(X_VARIABLE, letter);
    }
}

Term *sh_gate(Term *left, Term *right, bool either) {
    return !right || x_is(left, right) ? x_opposite(left) : x_nand(left, right, either);
}

Term *sh_change(Term *node, SwapFn swap, void *ctx, int depth) {
    DEEP();
    Term *new_ = swap(ctx, node, depth);
    if (new_) return new_;
    switch (node->tag) {
    case X_FORALL: {
        Term *body = sh_change(node->kids[1], swap, ctx, depth + 1);
        return body == node->kids[1] ? node : x_two(X_FORALL, node->kids[0], body);
    }
    case X_NAND: {
        Term *left = sh_change(node->kids[0], swap, ctx, depth);
        Term *right = node->n == 2 ? sh_change(node->kids[1], swap, ctx, depth) : NULL;
        return sh_gate(left, right, node->flag);
    }
    case X_HOLDS: case X_SAME: case X_ARITHMETIC: case X_NEGATIVE: case X_ROOT: case X_LISTED: case X_WITNESS: {
        Term *local[6], **kids = node->n <= 6 ? local : arena_alloc(&scratch, (size_t)node->n * sizeof *kids);
        bool changed = false;
        for (int i = 0; i < node->n; i++) {
            kids[i] = sh_change(node->kids[i], swap, ctx, depth);
            changed |= kids[i] != node->kids[i];
        }
        return changed ? term_new(node->tag, node->s, node->name, node->flag, node->n, kids) : node;
    }
    default:
        return node;
    }
}

void sh_inside(Arena *a, Term *node, PartVec *out) {
    PartVec waiting = {0};
    Part local[64];
    waiting.at = local;
    waiting.cap = 64;
    waiting.at[waiting.n++] = (Part){node, 0};
#define WAIT(x, d) do { \
        if (waiting.n == waiting.cap) { \
            Part *bigger = arena_alloc(&scratch, (size_t)waiting.cap * 2 * sizeof *bigger); \
            memcpy(bigger, waiting.at, (size_t)waiting.n * sizeof *bigger); \
            waiting.at = bigger; waiting.cap *= 2; } \
        waiting.at[waiting.n++] = (Part){(x), (d)}; } while (0)
    while (waiting.n) {
        Part part = waiting.at[--waiting.n];
        PUSH(a, *out, part);
        Term *t = part.t;
        int depth = part.depth;
        switch (t->tag) {
        case X_FORALL: WAIT(t->kids[1], depth + 1); break;
        case X_NEGATIVE: case X_ROOT: case X_WITNESS: WAIT(t->kids[0], depth); break;
        case X_NAND: case X_SAME: case X_ARITHMETIC: case X_LISTED:
            for (int i = t->n - 1; i >= 0; i--) WAIT(t->kids[i], depth);
            break;
        case X_HOLDS:                       /* جیسے لکھا گیا */
            if (t->flag) for (int i = 0; i < t->n; i++) WAIT(t->kids[i], depth);
            else for (int i = t->n - 1; i >= 0; i--) WAIT(t->kids[i], depth);
            break;
        default: break;
        }
    }
#undef WAIT
}

void sh_things_in(Arena *a, Term *fact, TermVec *out) {
    PartVec parts = {0};
    sh_inside(&scratch, fact, &parts);
    for (int i = 0; i < parts.n; i++) {
        Term *t = parts.at[i].t;
        if (t->tag != X_SAME && t->tag != X_HOLDS) continue;
        for (int k = 0; k < t->n; k++)
            if (is_term(t->kids[k])) PUSH(a, *out, t->kids[k]);
    }
}

/* ---------------- «ہر» کے حرفوں کی جگہ گنتی */
typedef struct Letters { const char *letter; const struct Letters *outer; } Letters;

static const char *plain_number(const char *digits) {
    const char *dot = strchr(digits, '.');
    size_t start = dot ? (size_t)(dot - digits) : strlen(digits), skip = 0;
    while (skip < start && digits[skip] == '0') skip++;
    Str s = {.a = &scratch};
    if (skip == start) str_add(&s, "0");
    else str_addn(&s, digits + skip, start - skip);
    if (dot) {
        size_t n = strlen(dot + 1);
        while (n && dot[n] == '0') n--;
        if (n) { str_add(&s, "."); str_addn(&s, dot + 1, n); }
    }
    return str_done(&s, &scratch);
}

static Term *nameless_in(Term *node, const Letters *letters);

static Term *nameless_swap(void *ctx, Term *part, int depth) {
    (void)depth;
    const Letters *letters = ctx;
    if (part->tag == X_FORALL) {
        Letters inner = {part->kids[0]->s, letters};
        return x_every(nameless_in(part->kids[1], &inner));
    }
    if (part->tag == X_VARIABLE) {
        int index = 0;
        for (const Letters *l = letters; l; l = l->outer, index++)
            if (!strcmp(l->letter, part->s)) return x_bound(index);
    }
    if (part->tag == X_NUMBER) return x_leaf(X_NUMBER, plain_number(part->s));
    return NULL;
}

static Term *nameless_in(Term *node, const Letters *letters) {
    return sh_change(node, nameless_swap, (void *)letters, 0);
}

Term *sh_nameless(Term *node) { return nameless_in(node, NULL); }

static Term *put_swap(void *ctx, Term *part, int depth) {
    return part->tag == X_BOUND && part->num == depth ? ctx : NULL;
}
Term *sh_put(Term *body, Term *term) { return sh_change(body, put_swap, term, 0); }

static Term *every_swap(void *ctx, Term *part, int depth) {
    return x_is(part, ctx) ? x_bound(depth) : NULL;
}
Term *sh_every(Term *variable, Term *fact) { return x_every(sh_change(fact, every_swap, variable, 0)); }

typedef struct { Term *old, *new_; } Replace;
static Term *replace_swap(void *ctx, Term *part, int depth) {
    (void)depth;
    const Replace *r = ctx;
    return x_is(part, r->old) ? r->new_ : NULL;
}
Term *sh_replace(Term *node, Term *old, Term *new_) {
    Replace r = {old, new_};
    return sh_change(node, replace_swap, &r, 0);
}

int tv_index(const TermVec *v, const Term *t) {
    for (int i = 0; i < v->n; i++)
        if (x_is(v->at[i], t)) return i;
    return -1;
}

void sh_variables(Arena *a, Term *node, TermVec *out) {
    PartVec parts = {0};
    sh_inside(&scratch, node, &parts);
    for (int i = 0; i < parts.n; i++)
        if (parts.at[i].t->tag == X_VARIABLE && *parts.at[i].t->s && tv_index(out, parts.at[i].t) < 0)
            PUSH(a, *out, parts.at[i].t);
}

bool sh_whole(Term *node) { return !node->loose; }

bool sh_has_counted(Term *node) {
    PartVec parts = {0};
    sh_inside(&scratch, node, &parts);
    for (int i = 0; i < parts.n; i++)
        if (is_counted(parts.at[i].t)) return true;
    return false;
}
