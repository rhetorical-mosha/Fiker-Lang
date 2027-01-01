/* فکر لینگ کا Elaborator

   چاروں محصورات اور لائبریری کے لفظ یہاں کھلتے ہیں۔ NAND والی شکل ہی 1 اور 0 والی شکل ہے:
       ہر ا ب ہے        ا × (1 − ب) = 0        ہر س: ایسا نہیں کہ ا ہو اور ب نہ ہو
       کوئی ا ب نہیں     ا × ب = 0              ہر س: ایسا نہیں کہ ا ہو اور ب ہو
   بات کا سچ ہونا یہ نہیں دیکھتا، وہ Kernel کا کام ہے۔ */
#include "elaborator.h"
#include "core.h"
#include <setjmp.h>

const char *const ROLE_NAMES[] = {"تعریف", "قیمت", "حکم", "فرض", "نتیجہ", "سوال", "قیمت کا سوال", "تعارف", "اکائی",
                                  "لائبریری کا لفظ"};

/* ویری ایبل اور ہر ایک کی گنتی، پہلی بار آنے کی ترتیب میں */
typedef struct { const char *letter; int count; } Count;
typedef struct { Count *at; int n; } Counter;

typedef struct {
    Arena *a;
    const Resolved *resolved;
    Node *line;
    Node **reserved; int nreserved;     /* لائبریری کے مطلبوں میں لکھے ویری ایبل */
    Counter total;                      /* جن پر «ہر» لگنا ہے */
    Vec taken;                          /* جو حرف سطر میں لکھے ہیں */
    int spare;                          /* كللُ کا اگلا حرف */
    jmp_buf wrong;
    const Node *at;
    const char *message;
} Line;

static int by_piece(const void *a, const void *b, void *ctx) {
    (void)ctx;
    int one = (*(Node *const *)a)->place.piece, two = (*(Node *const *)b)->place.piece;
    return (one > two) - (one < two);
}

/* سب ویری ایبل، لکھنے کی ترتیب میں۔ جو دو بار آیا وہ دو بار ملتا ہے */
static void variables_in(const Node *node, Vec *found) {
    Vec waiting = {.a = found->a};
    vec_push(&waiting, (void *)node);
    int from = found->n;
    while (waiting.n) {
        Node *x = waiting.at[--waiting.n];
        switch (x->type) {
        case N_VARIABLE: vec_push(found, x); break;
        case N_IS: vec_push(&waiting, x->kids[0]); break;
        case N_NOT: case N_NEGATIVE: case N_ROOT: case N_IF: case N_EQUAL: case N_COMPARE: case N_ARITHMETIC:
        case N_AND: case N_OR: case N_LISTED:
            for (int i = 0; i < x->n; i++) vec_push(&waiting, x->kids[i]);
            break;
        case N_RELATION: case N_LIBRARYUSE:
            for (int i = 1; i < x->n; i++) vec_push(&waiting, x->kids[i]);
            break;
        default: break;
        }
    }
    vec_free(&waiting);
    stable_sort(found->at + from, (size_t)(found->n - from), sizeof *found->at, by_piece, NULL);
}

static int count_of(const Counter *c, const char *letter) {
    for (int i = 0; i < c->n; i++)
        if (!strcmp(c->at[i].letter, letter)) return c->at[i].count;
    return 0;
}

static void count_add(Line *p, Counter *c, const char *letter, int count) {
    for (int i = 0; i < c->n; i++)
        if (!strcmp(c->at[i].letter, letter)) { c->at[i].count += count; return; }
    Count *bigger = arena_alloc(p->a, (size_t)(c->n + 1) * sizeof *bigger);
    if (c->n) memcpy(bigger, c->at, (size_t)c->n * sizeof *bigger);
    bigger[c->n] = (Count){letter, count};
    c->at = bigger;
    c->n++;
}

static Counter counted(Line *p, const Node *node) {
    Vec found = {.a = p->a};
    variables_in(node, &found);
    Counter c = {0};
    for (int i = 0; i < found.n; i++) count_add(p, &c, ((Node *)found.at[i])->s, 1);
    vec_free(&found);
    return c;
}

static Term *variable(const char *letter) { return x_leaf(X_VARIABLE, letter); }

static Term *every_of(Term **variables, int n, Term *body) {
    for (int i = n - 1; i >= 0; i--) body = x_two(X_FORALL, variables[i], body);
    return body;
}

_Noreturn static void wrong(Line *p, const Node *at, const char *message) {
    p->at = at;
    p->message = message;
    longjmp(p->wrong, 1);
}

static Name *name_of(Line *p, const Node *node) { return resolved_name(p->resolved, node); }

/* حساب میں آئے لفظ کی جگہ فہرست والا نام */
static Term *named(Line *p, const Node *value) {
    DEEP();
    switch (value->type) {
    case N_WORD: {
        Name *name = name_of(p, value);
        if (!name) wrong(p, value, "یہاں لفظ چاہیے");
        return x_name(name);
    }
    case N_QUANTITY: return x_two(X_QUANTITY, x_leaf(X_NUMBER, value->kids[0]->s), named(p, value->kids[1]));
    case N_ARITHMETIC: {
        Term *left = named(p, value->kids[0]);
        return x_arithmetic(value->s, left, named(p, value->kids[1]));
    }
    case N_NEGATIVE: return x_one(X_NEGATIVE, named(p, value->kids[0]));
    case N_ROOT: return x_one(X_ROOT, named(p, value->kids[0]));
    case N_LISTED: {
        Term **kids = arena_alloc(p->a, (size_t)value->n * sizeof *kids);
        for (int i = 0; i < value->n; i++) kids[i] = named(p, value->kids[i]);
        return term_new(X_LISTED, "", NULL, false, value->n, kids);
    }
    case N_NUMBER: return x_leaf(X_NUMBER, value->s);
    case N_VARIABLE: return variable(value->s);
    case N_CONSTANT: return x_leaf(X_CONSTANT, value->s);
    case N_INDIVIDUAL: return x_leaf(X_INDIVIDUAL, value->s);
    case N_PI: return x_leaf(X_PI, "");
    default: wrong(p, value, "یہاں حساب چاہیے");
    }
}

/* کللُ کے لیے نیا حرف: جو سطر میں لکھا ہے وہ نہیں ملتا */
static void reserve(Line *p) { p->spare = 0; }

static Term *new_variable(Line *p) {
    for (;;) {
        int i = p->spare++;
        const char *letter = i < 6 ? internn(VARIABLES + 2 * i, 2) : intern(arena_printf(p->a, "%.2s%d", VARIABLES, i - 4));
        bool used = false;
        for (int t = 0; t < p->taken.n; t++) used |= !strcmp(p->taken.at[t], letter);
        if (!used) return variable(letter);
    }
}

/* فہرست والا نام، جس کا کام job ہو */
static Name *named_as(Line *p, const Node *word, Job job) {
    Name *name = word->type == N_WORD ? name_of(p, word) : NULL;
    if (!name || name->job != job) wrong(p, word, arena_printf(p->a, "یہاں %s کا لفظ چاہیے", JOB_NAMES[job]));
    return name;
}

static Term *holds(Line *p, const Node *word, Term *thing) { return x_holds(named_as(p, word, J_KIND), 1, &thing, false); }

static Term *negate(Term *node) { return node->tag == X_NO ? node->kids[0] : x_one(X_NO, node); }

static Term *none_of(Term *thing, Term *subject, Term *body) {
    return x_two(X_FORALL, thing, x_two(X_IFTHEN, subject, negate(body)));
}

static Term *joined(Line *p, XTag tag, Term **parts, int n) {
    Term **kids = arena_alloc(p->a, (size_t)n * sizeof *kids);
    memcpy(kids, parts, (size_t)n * sizeof *kids);
    return term_new(tag, "", NULL, false, n, kids);
}

static bool quantifying(const Node *x) { return x->type == N_EVERY || x->type == N_SOMEOF || x->type == N_NONEOF; }

/* نوع یا نسبت کا حکم۔ لا پہلے فریق کے بعد لکھا جاتا ہے، اس لیے اسی ترتیب سے لگتا ہے */
static Term *simple(Line *p, const Node *word, Node *const *sides, int n, bool denied, Job job) {
    Term **things = arena_alloc(p->a, (size_t)n * sizeof *things);
    for (int i = 0; i < n; i++) things[i] = quantifying(sides[i]) ? new_variable(p) : named(p, sides[i]);
    Term *body = x_holds(named_as(p, word, job), n, things, false);
    for (int at = n - 1; at >= 0; at--) {
        if (at == 0 && denied) body = x_one(X_NO, body);
        const Node *side = sides[at];
        Term *thing = things[at];
        if (side->type == N_EVERY) {
            body = x_two(X_FORALL, thing, x_two(X_IFTHEN, holds(p, side->kids[0], thing), body));
        } else if (side->type == N_SOMEOF) {
            Term *subject = holds(p, side->kids[0], thing);
            body = x_one(X_NO, none_of(thing, subject, body));
        } else if (side->type == N_NONEOF) {
            body = none_of(thing, holds(p, side->kids[0], thing), body);
        }
    }
    return body;
}

/* كللُ عددٍ زوجٌ أوْ فردٌ: «ہر» ایک ہی بار */
static Term *one_every(Line *p, const Node *subject, Node *const *parts, int n) {
    Term *thing = new_variable(p);
    Term **found = arena_alloc(p->a, (size_t)n * sizeof *found);
    for (int i = 0; i < n; i++) found[i] = holds(p, parts[i]->kids[1], thing);
    for (int i = 0; i < n; i++)
        if (parts[i]->denied) found[i] = x_one(X_NO, found[i]);
    Term *head = holds(p, subject->kids[0], thing);
    return x_two(X_FORALL, thing, x_two(X_IFTHEN, head, joined(p, X_EITHER, found, n)));
}

/* نوعوں کی برابری 1 اور 0 والی بات ہے، باقی حساب */
static bool is_digit(const Node *x, const char *d) { return x->type == N_NUMBER && !strcmp(x->s, d); }

static bool of_kinds(Line *p, const Node *node) {
    DEEP();
    if (node->type == N_WORD) {
        Name *name = name_of(p, node);
        return name && name->job == J_KIND;
    }
    if (node->type == N_ARITHMETIC && !strcmp(node->s, "×")) {
        if (is_digit(node->kids[0], "1")) return of_kinds(p, node->kids[1]);
        return of_kinds(p, node->kids[0]) && (is_digit(node->kids[1], "1") || of_kinds(p, node->kids[1]));
    }
    if (node->type == N_ARITHMETIC && !strcmp(node->s, "−")) return is_digit(node->kids[0], "1") && of_kinds(p, node->kids[1]);
    return false;
}

static const Node *first_word(const Node *node) {
    while (node->type == N_ARITHMETIC)
        node = node->kids[0]->type == N_NUMBER ? node->kids[1] : node->kids[0];
    return node;
}

/* نوعوں کا حساب ایک چیز کے بارے میں بات بن کر: × «اور» ہے، 1 − «نہیں» */
static Term *quality(Line *p, const Node *node, Term *thing) {
    DEEP();
    if (node->type == N_ARITHMETIC && !strcmp(node->s, "×")) {
        if (is_digit(node->kids[0], "1")) return quality(p, node->kids[1], thing);
        if (is_digit(node->kids[1], "1")) return quality(p, node->kids[0], thing);
        Term *left = quality(p, node->kids[0], thing);
        return x_two(X_BOTH, left, quality(p, node->kids[1], thing));
    }
    if (node->type == N_ARITHMETIC && !strcmp(node->s, "−")) return negate(quality(p, node->kids[1], thing));
    return holds(p, node, thing);
}

static Term *equal(Line *p, const Node *left, const Node *right) {
    if (!of_kinds(p, left) && of_kinds(p, right)) {
        const Node *t = left;
        left = right;
        right = t;
    }
    if (!(of_kinds(p, left) && (of_kinds(p, right) || is_digit(right, "0") || is_digit(right, "1")))) {
        Term *l = named(p, left);
        return x_two(X_SAME, l, named(p, right));
    }
    (void)first_word(left);
    Term *thing = new_variable(p);
    Term *one = quality(p, left, thing);
    if (is_digit(right, "0")) {
        if (one->tag == X_BOTH) return none_of(thing, one->kids[0], one->kids[1]);
        return x_two(X_FORALL, thing, negate(one));
    }
    if (is_digit(right, "1")) return x_two(X_FORALL, thing, one);
    Term *two = quality(p, right, thing);
    Term *pairs[2][2] = {{one, two}, {two, one}};
    for (int i = 0; i < 2; i++) {
        Term *product = pairs[i][0], *single = pairs[i][1];
        if (product->tag != X_BOTH) continue;
        for (int k = 0; k < product->n; k++)
            if (x_is(product->kids[k], single)) {       /* ا × ب = ا، یعنی ہر ا ب ہے */
                Term *first = product->kids[0], *second = product->kids[1];
                return x_two(X_FORALL, thing, x_two(X_IFTHEN, single, x_is(first, single) ? second : first));
            }
    }
    return x_two(X_FORALL, thing, x_two(X_BOTH, x_two(X_IFTHEN, one, two), x_two(X_IFTHEN, two, one)));
}

static Term *statement(Line *p, const Node *node, Counter *seen);

/* لائبریری کے مطلب میں خالی جگہ کی جگہ دی ہوئی چیز */
static Node *filled(Line *p, Node *node, const char *holes, const Node *use) {
    DEEP();
    if (node->type == N_WORD && !node->nmarks) {
        for (int i = 0; holes[2 * i]; i++)
            if (!strncmp(holes + 2 * i, node->s, 2) && strlen(node->s) == 2) return use->kids[i + 1];
        return node;
    }
    Node *x = arena_alloc(p->a, sizeof *x);
    *x = *node;
    x->kids = arena_alloc(p->a, (size_t)(node->n + 1) * sizeof *x->kids);
    for (int i = 0; i < node->n; i++) x->kids[i] = filled(p, node->kids[i], holes, use);
    if (node->every) x->every = filled(p, node->every, holes, use);
    return x;
}

static Term *expand_word(Line *p, const Node *use) {
    DEEP();
    Name *word = name_of(p, use->kids[0]);
    Node *line = word ? word->definition : NULL;
    if (!line)
        wrong(p, use->kids[0], arena_printf(p->a, "%s کی تعریف میں غلطی ہے، اس لیے اس کا مطلب نہیں کھل سکتا",
                                            word ? word->text : ""));
    NType type = line->kids[1]->type;
    if (!(type == N_IS || type == N_RELATION || type == N_EQUAL || type == N_COMPARE || type == N_IF || type == N_NOT
          || type == N_AND || type == N_OR || type == N_LIBRARYUSE))
        wrong(p, use->kids[0], arena_printf(p->a, "%s حساب کا لفظ ہے، اکیلا حکم نہیں بنتا", word->text));
    Node *meaning = filled(p, line->kids[1], line->s, use);
    Vec given = {.a = p->a}, inner = {.a = p->a};
    variables_in(use, &given);
    variables_in(meaning, &inner);
    Counter outer = p->total;
    p->total = (Counter){0};
    for (int i = 0; i < inner.n; i++) {
        const char *letter = ((Node *)inner.at[i])->s;
        bool is_given = false;
        for (int g = 0; g < given.n; g++) is_given |= !strcmp(((Node *)given.at[g])->s, letter);
        if (!is_given) count_add(p, &p->total, letter, 1);
    }
    vec_free(&given);
    vec_free(&inner);
    Counter still = {0};
    Term *body = statement(p, meaning, &still);
    for (int i = still.n - 1; i >= 0; i--)
        if (count_of(&p->total, still.at[i].letter)) body = x_two(X_FORALL, variable(still.at[i].letter), body);
    p->total = outer;
    return body;
}

/* مطلب، اور seen میں اندر کے وہ ویری ایبل جن پر ابھی «ہر» نہیں لگا */
static Term *statement(Line *p, const Node *node, Counter *seen) {
    DEEP();
    Term *body = NULL;
    *seen = (Counter){0};
    switch (node->type) {
    case N_NOT: {
        Counter inner;
        body = statement(p, node->kids[0], &inner);
        Term **here = arena_alloc(p->a, (size_t)(inner.n + 1) * sizeof *here);
        int n = 0;
        for (int i = 0; i < inner.n; i++) {
            if (inner.at[i].count == count_of(&p->total, inner.at[i].letter)) here[n++] = variable(inner.at[i].letter);
            else count_add(p, seen, inner.at[i].letter, inner.at[i].count);
        }
        return x_one(X_NO, every_of(here, n, body));
    }
    case N_IF: {
        Counter more;
        Term *condition = statement(p, node->kids[0], seen);
        Term *result = statement(p, node->kids[1], &more);
        for (int i = 0; i < more.n; i++) count_add(p, seen, more.at[i].letter, more.at[i].count);
        return x_two(X_IFTHEN, condition, result);
    }
    case N_OR:
        if (node->every) {
            body = one_every(p, node->every, node->kids, node->n);
            break;
        }
        /* fallthrough */
    case N_AND: {
        Term **bodies = arena_alloc(p->a, (size_t)node->n * sizeof *bodies);
        for (int i = 0; i < node->n; i++) {
            Counter more;
            bodies[i] = statement(p, node->kids[i], &more);
            for (int k = 0; k < more.n; k++) count_add(p, seen, more.at[k].letter, more.at[k].count);
        }
        return joined(p, node->type == N_AND ? X_BOTH : X_EITHER, bodies, node->n);
    }
    case N_IS: body = simple(p, node->kids[1], node->kids, 1, node->denied, J_KIND); break;
    case N_RELATION: body = simple(p, node->kids[0], node->kids + 1, node->n - 1, node->denied, J_RELATION); break;
    case N_EQUAL: body = equal(p, node->kids[0], node->kids[1]); break;
    case N_COMPARE: {
        Term *left = named(p, node->kids[0]), *right = named(p, node->kids[1]);
        body = !strcmp(node->s, "<") ? x_less(left, right, false) : x_less(right, left, true);
        break;
    }
    case N_LIBRARYUSE: body = expand_word(p, node); break;
    default: wrong(p, node, "یہاں حکم چاہیے");
    }
    *seen = counted(p, node);
    return body;
}

/* پورا حکم، جس کے ہر ویری ایبل پر «ہر» لگ چکا ہے */
static Term *whole(Line *p, const Node *node, const Vec *outside) {
    Vec found = {.a = p->a};
    variables_in(node, &found);
    p->total = (Counter){0};
    for (int i = 0; i < found.n; i++) {
        const char *letter = ((Node *)found.at[i])->s;
        bool open = false;
        for (int o = 0; outside && o < outside->n; o++) open |= !strcmp(((Node *)outside->at[o])->s, letter);
        if (!open) count_add(p, &p->total, letter, 1);
    }
    vec_free(&found);
    Counter still;
    Term *body = statement(p, node, &still);
    for (int i = still.n - 1; i >= 0; i--)
        if (count_of(&p->total, still.at[i].letter)) body = x_two(X_FORALL, variable(still.at[i].letter), body);
    return body;
}

static Term *closed(Line *p, const Node *node, const Vec *outside) {
    Vec found = {.a = p->a};
    variables_in(node, &found);
    p->taken.n = 0;
    for (int i = 0; i < found.n; i++) vec_push(&p->taken, (void *)((Node *)found.at[i])->s);
    for (int i = 0; outside && i < outside->n; i++) vec_push(&p->taken, (void *)((Node *)outside->at[i])->s);
    for (int i = 0; i < p->nreserved; i++) vec_push(&p->taken, (void *)p->reserved[i]->s);
    vec_free(&found);
    reserve(p);
    if (node->type == N_AND) {
        Term **parts = arena_alloc(p->a, (size_t)node->n * sizeof *parts);
        for (int i = 0; i < node->n; i++) parts[i] = whole(p, node->kids[i], outside);
        return joined(p, X_BOTH, parts, node->n);
    }
    return whole(p, node, outside);
}

/* «نہیں، اگر تو، اور، یا» کی جگہ NAND */
static Term *to_gates(Term *node) {
    DEEP();
    switch (node->tag) {
    case X_FORALL: return x_two(X_FORALL, node->kids[0], to_gates(node->kids[1]));
    case X_NO: return x_opposite(to_gates(node->kids[0]));
    case X_IFTHEN: {
        Term *condition = to_gates(node->kids[0]);
        return x_nand(condition, x_opposite(to_gates(node->kids[1])), false);
    }
    case X_BOTH: case X_EITHER: {
        Term **parts = arena_alloc(&scratch, (size_t)node->n * sizeof *parts);
        for (int i = 0; i < node->n; i++) parts[i] = to_gates(node->kids[i]);
        Term *gate = parts[node->n - 1];
        for (int i = node->n - 2; i >= 0; i--)
            gate = node->tag == X_BOTH ? x_nand(x_nand(parts[i], gate, false), NULL, false)
                                       : x_nand(x_opposite(parts[i]), x_opposite(gate), true);
        return gate;
    }
    default: return node;
    }
}

static Meaning meaning_of(Line *p, int line, Role role, Term *const *facts, int n) {
    Meaning m = {.line = line, .role = role, .nfacts = n, .modality = ""};
    m.facts = arena_alloc(p->a, (size_t)(n + 1) * sizeof *m.facts);
    m.gates = arena_alloc(p->a, (size_t)(n + 1) * sizeof *m.gates);
    for (int i = 0; i < n; i++) {
        m.facts[i] = facts[i];
        m.gates[i] = to_gates(facts[i]);
    }
    return m;
}

/* فرضٌ اور إذنْ: ویری ایبل پورے ثبوت میں وہی ایک چیز ہے */
static Meaning same_thing(Line *p, Role role, const Node *st) {
    Vec found = {.a = p->a}, unique = {.a = p->a};
    variables_in(st, &found);
    for (int i = 0; i < found.n; i++) {
        bool seen = false;
        for (int u = 0; u < unique.n; u++) seen |= !strcmp(((Node *)unique.at[u])->s, ((Node *)found.at[i])->s);
        if (!seen) vec_push(&unique, found.at[i]);
    }
    Term *fact = closed(p, st, &unique);
    Meaning m = meaning_of(p, p->line->line, role, &fact, 1);
    m.nfixed = unique.n;
    m.fixed = arena_alloc(p->a, (size_t)(unique.n + 1) * sizeof *m.fixed);
    for (int i = 0; i < unique.n; i++) m.fixed[i] = variable(((Node *)unique.at[i])->s);
    vec_free(&found);
    vec_free(&unique);
    return m;
}

static Meaning word_definition(Line *p) {
    Node *line = p->line;
    p->taken.n = 0;                 /* Python کا reserve(()): لائبریری والے حرف یہاں نہیں رکتے */
    reserve(p);
    Term *thing = new_variable(p);
    int n = line->n;            /* لفظ، جنس، فصلیں */
    Term **parts = arena_alloc(p->a, (size_t)n * sizeof *parts);
    for (int i = 0; i < n; i++) parts[i] = holds(p, line->kids[i], thing);
    Term *back = parts[0];
    for (int i = n - 1; i >= 1; i--) back = x_two(X_IFTHEN, parts[i], back);
    Term **facts = arena_alloc(p->a, (size_t)n * sizeof *facts);
    for (int i = 1; i < n; i++) facts[i - 1] = x_two(X_FORALL, thing, x_two(X_IFTHEN, parts[0], parts[i]));
    facts[n - 1] = x_two(X_FORALL, thing, back);
    return meaning_of(p, line->line, R_DEFINITION, facts, n);
}

static Meaning relation_definition(Line *p) {
    Node *line = p->line;
    int n = line->n - 2;
    Term **sides = arena_alloc(p->a, (size_t)n * sizeof *sides);
    Vec outside = {.a = p->a};
    for (int i = 0; i < n; i++) {
        sides[i] = named(p, line->kids[i + 1]);
        vec_push(&outside, line->kids[i + 1]);
    }
    Name *name = name_of(p, line->kids[0]);
    if (!name) wrong(p, line->kids[0], "یہاں نسبت کا لفظ چاہیے");
    Term *relation = x_holds(name, n, sides, false);
    Term *meaning = closed(p, line->kids[line->n - 1], &outside);
    vec_free(&outside);
    Term *facts[] = {every_of(sides, n, x_two(X_IFTHEN, relation, meaning)),
                     every_of(sides, n, x_two(X_IFTHEN, meaning, relation))};
    return meaning_of(p, line->line, R_DEFINITION, facts, 2);
}

static Meaning run(Line *p) {
    Node *line = p->line;
    Meaning m = {.line = line->line, .modality = ""};
    Term *fact;
    switch (line->type) {
    case N_WORDDEF: return word_definition(p);
    case N_RELATIONDEF: return relation_definition(p);
    case N_VALUEDEF: {
        Term *constant = x_leaf(X_CONSTANT, line->kids[0]->s);
        fact = x_two(X_SAME, constant, named(p, line->kids[1]));
        return meaning_of(p, line->line, R_VALUE, &fact, 1);
    }
    case N_CLAIM: case N_QUESTION:
        fact = closed(p, line->kids[0], NULL);
        m = meaning_of(p, line->line, line->type == N_CLAIM ? R_CLAIM : R_QUESTION, &fact, 1);
        if (line->type == N_QUESTION && !strcmp(line->s, "WHY")) m.asks = ASK_WHY;
        break;
    case N_VALUEQUESTION:
        m.role = R_ASK;
        m.asked = named(p, line->kids[0]);
        return m;
    case N_WHAT:
        m.role = R_ASK;
        m.asks = ASK_WHAT;
        m.asked = named(p, line->kids[0]);
        return m;
    case N_WHICH: {
        m.role = R_ASK;
        m.asks = ASK_WHICH;
        Term *kind = named(p, line->kids[1]);
        m.asked = x_arithmetic("÷", kind, named(p, line->kids[0]));
        return m;
    }
    case N_ASSUME: m = same_thing(p, R_ASSUME, line->kids[0]); break;
    case N_THEREFORE: return same_thing(p, R_THEREFORE, line->kids[0]);
    case N_INTRODUCTION:
        m.role = R_INTRODUCTION;
        m.told = name_of(p, line->kids[0]);
        return m;
    case N_UNITDEF:
        m.role = R_UNIT;
        m.told = name_of(p, line->kids[0]);
        m.unit_count = line->kids[1]->s;
        m.unit_base = name_of(p, line->kids[2]);
        return m;
    case N_LIBRARYDEF:
        m.role = R_LIBRARY;
        m.told = name_of(p, line->kids[0]);
        return m;
    default: break;
    }
    if (line->type == N_CLAIM || line->type == N_ASSUME) m.modality = line->s;
    return m;
}

Elaborated elaborate(Arena *a, const char *source, size_t len, const Map *words) {
    Resolved resolved = resolve(a, source, len, words);
    Vec reserved = {.a = a};
    for (int i = 0; i < resolved.nnames; i++) {
        Name *name = resolved.names[i];
        if (name->job == J_LIBRARY && name->definition) variables_in(name->definition->kids[1], &reserved);
    }
    /* چھلانگ کے بعد بھی پڑھا جاتا ہے، اس لیے arena میں */
    Elaborated *out = arena_alloc(a, sizeof *out);
    out->names = resolved.names;
    out->nnames = resolved.nnames;
    out->lines = arena_alloc(a, (size_t)(resolved.nlines + 1) * sizeof *out->lines);
    out->errors = arena_alloc(a, (size_t)(resolved.nerrors + resolved.nlines + 1) * sizeof *out->errors);
    if (resolved.nerrors) memcpy(out->errors, resolved.errors, (size_t)resolved.nerrors * sizeof *out->errors);
    out->nerrors = resolved.nerrors;
    for (volatile int i = 0; i < resolved.nlines; i++) {
        Trap t;
        lim_clear();
        if (TRY(t, TRAP_DEPTH | TRAP_LIMIT)) {
            Line *p = arena_alloc(a, sizeof *p);
            p->a = a;
            p->taken.a = a;
            p->resolved = &resolved;
            p->line = resolved.lines[i];
            p->reserved = (Node **)reserved.at;
            p->nreserved = reserved.n;
            if (!setjmp(p->wrong)) {
                Meaning m = run(p);
                out->lines[out->nlines++] = m;
            } else {
                const Place *place = &p->at->place;
                out->errors[out->nerrors++] =
                    (Error){p->message, place->text ? place->text : "", place->line, place->column, place->piece};
            }
            trap_pop(&t);
        } else {
            const char *message = t.kind == TRAP_DEPTH ? "بہت زیادہ شرطیں ایک دوسرے کے اندر ہیں" : "یہ سطر پڑھی نہیں جا سکی";
            out->errors[out->nerrors++] = (Error){with_note(a, message), "", resolved.lines[i]->line, 1, 1};
        }
    }
    sort_errors(out->errors, out->nerrors);
    resolver_free(&resolved);
    return *out;
}

/* ---------------- دکھانا */
static void describe(Str *out, Arena *a, const Meaning *m) {
    str_printf(out, "سطر %d، %s", m->line, ROLE_NAMES[m->role]);
    if (m->nfixed) {
        str_add(out, " (");
        for (int i = 0; i < m->nfixed; i++) str_printf(out, "%s%s", i ? "، " : "", m->fixed[i]->s);
        str_add(out, ": پورے ثبوت میں وہی ایک چیز)");
    }
    str_add(out, "\n");
    for (int i = 0; i < m->nfacts; i++) {
        const char *fact = fact_text(a, m->facts[i]), *gate = fact_text(a, m->gates[i]);
        str_printf(out, "  مطلب: %s\n", fact);
        if (strcmp(fact, gate)) str_printf(out, "  گیٹ: %s\n", gate);
    }
    if (m->asked) str_printf(out, "  مطلب: %s کی قیمت کیا ہے\n", term_text(a, m->asked));
    if (m->role == R_INTRODUCTION) str_printf(out, "  مطلب: %s %s ہے\n", m->told->text, JOB_NAMES[m->told->job]);
    else if (m->role == R_UNIT) str_printf(out, "  مطلب: 1 %s = %s %s\n", m->told->text, m->unit_count, m->unit_base->text);
    else if (m->role == R_LIBRARY) str_printf(out, "  مطلب: %s نیا لفظ ہے\n", m->told->text);
    if (*m->modality) str_printf(out, "  جہت: %s\n", m->modality);
}

void elaborator_show(Str *out, const char *source, size_t len) {
    Arena a = {0};
    terms_reset();
    Elaborated found = elaborate(&a, source, len, NULL);
    for (int i = 0; i < found.nlines; i++) describe(out, &a, &found.lines[i]);
    for (int i = 0; i < found.nerrors; i++) str_printf(out, "غلطی: %s\n", parse_error_text(&a, &found.errors[i]));
    arena_reset(&a);
}
