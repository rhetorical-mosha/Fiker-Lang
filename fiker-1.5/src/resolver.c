/* فکر لینگ کا Resolver

   سب سطریں ملا کر دیکھتا ہے: ہر لفظ کو اس کی تعریف سے جوڑتا ہے۔ ہر لفظ اور فرد استعمال سے پہلے بتایا گیا ہو۔
   دور والی تعریف، دوسری تعریف، اور ایک لفظ کے دو کام پکڑتا ہے۔ بات کا سچ ہونا Kernel دیکھے گا۔ */
#include "resolver.h"

const char *const JOB_NAMES[] = {"نوع", "نسبت", "کانسٹنٹ", "فرد", "پیمانہ", "اکائی", "لائبریری کا لفظ"};
#define THING "THING"

typedef struct { Node *node; Job job; int sides; } Found;
typedef struct { Found *at; int n, cap; Arena *a; } Founds;

static void found_add(Founds *f, Node *node, Job job, int sides) {
    if (f->n == f->cap) {
        int cap = f->cap ? f->cap * 2 : 8;
        f->at = grow_array(f->a, f->at, (size_t)f->n * sizeof *f->at, (size_t)cap * sizeof *f->at);
        f->cap = cap;
    }
    f->at[f->n++] = (Found){node, job, sides};
}

static Job category_job(const char *category) {
    if (!strcmp(category, "نوع")) return J_KIND;
    if (!strcmp(category, "فرد")) return J_INDIVIDUAL;
    if (!strcmp(category, "نسبت")) return J_RELATION;
    if (!strcmp(category, "مقياس")) return J_MEASURE;
    return J_UNIT;                                          /* باقی قسمیں بنیادی پیمانے ہیں */
}

/* سطر کے سب نام، لکھنے کی ترتیب میں */
static void found_in(Node *line, Founds *f) {
    const char *holes = line->type == N_LIBRARYDEF ? line->s : "";
    Vec waiting = {.a = f->a};
    vec_push(&waiting, line);
    while (waiting.n) {
        Node *x = waiting.at[--waiting.n];
        switch (x->type) {
        case N_WORDDEF:
            for (int i = 0; i < x->n; i++) found_add(f, x->kids[i], J_KIND, 0);
            break;
        case N_RELATIONDEF:
            found_add(f, x->kids[0], J_RELATION, x->n - 2);
            vec_push(&waiting, x->kids[x->n - 1]);
            break;
        case N_INTRODUCTION: found_add(f, x->kids[0], category_job(x->kids[1]->s), 0); break;
        case N_UNITDEF:
            found_add(f, x->kids[0], J_UNIT, 0);
            found_add(f, x->kids[2], J_NONE, 0);
            break;
        case N_LIBRARYDEF:
            found_add(f, x->kids[0], J_LIBRARY, (int)strlen(holes) / 2);
            vec_push(&waiting, x->kids[1]);
            break;
        case N_LIBRARYUSE:
            found_add(f, x->kids[0], J_LIBRARY, x->n - 1);
            for (int i = 1; i < x->n; i++) vec_push(&waiting, x->kids[i]);
            break;
        case N_VALUEDEF: case N_NOT: case N_NEGATIVE: case N_ROOT: case N_IF: case N_EQUAL: case N_COMPARE:
        case N_ARITHMETIC: case N_AND: case N_OR: case N_LISTED:
        case N_CLAIM: case N_ASSUME: case N_THEREFORE: case N_QUESTION: case N_VALUEQUESTION:
        case N_WHAT:
            for (int i = 0; i < x->n; i++) vec_push(&waiting, x->kids[i]);
            break;
        case N_IS:
            found_add(f, x->kids[1], J_KIND, 0);
            vec_push(&waiting, x->kids[0]);
            break;
        case N_RELATION:
            found_add(f, x->kids[0], J_RELATION, x->n - 1);
            for (int i = 1; i < x->n; i++) vec_push(&waiting, x->kids[i]);
            break;
        case N_EVERY: case N_SOMEOF: case N_NONEOF: found_add(f, x->kids[0], J_KIND, 0); break;
        case N_WHICH:
            for (int i = 0; i < x->n; i++) found_add(f, x->kids[i], J_KIND, 0);
            break;
        case N_QUANTITY: found_add(f, x->kids[1], J_NONE, 0); break;
        case N_WORD: found_add(f, x, J_NONE, 0); break;
        case N_CONSTANT: found_add(f, x, J_CONSTANT, 0); break;
        case N_INDIVIDUAL: found_add(f, x, J_INDIVIDUAL, 0); break;
        default: break;
        }
    }
    vec_free(&waiting);
    int m = 0;
    for (int i = 0; i < f->n; i++)
        if (!(f->at[i].node->type == N_WORD && *holes && letter_in(f->at[i].node->s, holes))) f->at[m++] = f->at[i];
    f->n = m;
    for (int i = 1; i < f->n; i++) {                        /* ٹکڑے سے، برابر والے اپنی ترتیب میں */
        Found moving = f->at[i];
        int j = i;
        for (; j && f->at[j - 1].node->place.piece > moving.node->place.piece; j--) f->at[j] = f->at[j - 1];
        f->at[j] = moving;
    }
}

static Node *new_name(Node *line) {
    switch (line->type) {
    case N_WORDDEF: case N_RELATIONDEF: case N_LIBRARYDEF: case N_UNITDEF: case N_VALUEDEF: return line->kids[0];
    default: return NULL;
    }
}
static Node *told_name(Node *line) { return line->type == N_INTRODUCTION ? line->kids[0] : new_name(line); }

/* ---------------- اعراب سے لفظ پہچاننا */
static const char *word_key(Arena *a, const Node *x) {
    Str s = {.a = a};
    str_add(&s, x->type == N_WORD ? "W:" : x->type == N_CONSTANT ? "C:" : "I:");
    str_add(&s, x->s);
    if (x->type == N_WORD)
        for (int i = 0; i < x->nmarks; i++) str_printf(&s, ",%u", x->marks[i]);
    return str_done(&s, a);
}

static bool agree(const Node *x, const Node *y) {
    for (int i = 0; i < x->nmarks && i < y->nmarks; i++)
        if (x->marks[i] && y->marks[i] && x->marks[i] != y->marks[i]) return false;
    return true;
}

static bool fuller(const Node *x, const Node *y) {
    if (x->nmarks == y->nmarks) {
        bool same = true;
        for (int i = 0; i < x->nmarks; i++) same &= x->marks[i] == y->marks[i];
        if (same) return false;
    }
    for (int i = 0; i < x->nmarks && i < y->nmarks; i++)
        if (y->marks[i] && x->marks[i] != y->marks[i]) return false;
    return true;
}

typedef struct {
    Arena *a;
    Resolved out;
    Founds *found;                  /* ہر سطر کے */
    Map clear;                      /* لفظ کی چابی -> طے شدہ Node */
    Map unclear;                    /* لفظ کی چابی -> Vec */
    Map names;                      /* چابی -> Name */
    Vec *errors;                    /* ہر سطر کی غلطیاں */
    int *order, norder;             /* جس ترتیب سے سطروں میں غلطی ملی */
} Resolver;

static void meanings(Resolver *r) {
    Map seen = {.a = r->a}, groups = {.a = r->a};
    for (int l = 0; l < r->out.nlines; l++)
        for (int i = 0; i < r->found[l].n; i++) {
            Node *w = r->found[l].at[i].node;
            if (w->type != N_WORD) continue;
            const char *key = word_key(r->a, w);
            if (map_get(&seen, key)) continue;
            map_put(&seen, key, w);
            Vec *group = map_get(&groups, w->s);
            if (!group) {
                group = arena_alloc(r->a, sizeof *group);
                group->a = r->a;
                map_put(&groups, w->s, group);
            }
            vec_push(group, w);
        }
    for (int g = 0; g < groups.n; g++) {
        Vec *group = groups.entries[g].value;
        for (int i = 0; i < group->n; i++) {
            Node *w = group->at[i];
            Vec near = {.a = r->a};
            for (int j = 0; j < group->n; j++)
                if (agree(group->at[j], w)) vec_push(&near, group->at[j]);
            bool all = true;
            for (int x = 0; x < near.n; x++)
                for (int y = x + 1; y < near.n; y++) all &= agree(near.at[x], near.at[y]);
            const char *key = word_key(r->a, w);
            if (all) {
                uint32_t *marks = arena_alloc(r->a, (size_t)(w->nmarks + 1) * sizeof *marks);
                Node *fullest = NULL;
                int best = -1;
                for (int x = 0; x < near.n; x++) {
                    Node *n = near.at[x];
                    int count = 0;
                    for (int m = 0; m < n->nmarks && m < w->nmarks; m++) {
                        if (n->marks[m] > marks[m]) marks[m] = n->marks[m];
                        count += n->marks[m] != 0;
                    }
                    if (count > best) { best = count; fullest = n; }
                }
                Node *merged = arena_alloc(r->a, sizeof *merged);
                *merged = *w;
                merged->marks = marks;
                merged->place = fullest->place;
                map_put(&r->clear, key, merged);
            } else {
                Vec *list = arena_alloc(r->a, sizeof *list);
                list->a = r->a;
                for (int x = 0; x < near.n; x++) {
                    Node *n = near.at[x];
                    if (node_same(n, w)) continue;
                    bool covered = false;
                    for (int y = 0; y < near.n; y++) covered |= fuller(near.at[y], n);
                    if (!covered) vec_push(list, n);
                }
                map_put(&r->unclear, key, list);
            }
            vec_free(&near);
        }
    }
    for (int g = 0; g < groups.n; g++) vec_free(groups.entries[g].value);
    map_free(&groups);
    map_free(&seen);
}

/* فہرست والا نام جیسا لکھا گیا، آخری اعراب کے بغیر */
static const char *show_node(Arena *a, const Node *x) {
    if (x->type == N_CONSTANT) return x->s;
    if (x->type == N_INDIVIDUAL) return arena_printf(a, "'%s'", x->s);
    const char *t = x->place.text ? x->place.text : "";
    size_t len = strlen(t), i = len;
    while (i && (t[i - 1] & 0xC0) == 0x80) i--;
    if (i) i--;
    uint32_t c = 0;
    utf8_get(t + i, len - i, &c);
    return arena_strn(a, t, (c >= 0x064B && c <= 0x0650) || c == SAKIN ? i : len);
}

/* لفظ ہو تو پورے اعراب کے ساتھ، اور لفظ طے نہ ہو سکے تو NULL */
static Node *key_node(Resolver *r, Node *x) {
    return x->type == N_WORD ? map_get(&r->clear, word_key(r->a, x)) : x;
}

static Name *name_of(Resolver *r, Node *x) {
    Node *k = key_node(r, x);
    return k ? map_get(&r->names, word_key(r->a, k)) : NULL;
}

static void fail(Resolver *r, int l, const Node *node, const char *message) {
    const Place *p = &node->place;
    Vec *errors = &r->errors[l];
    for (int i = 0; i < errors->n; i++) {
        Error *e = errors->at[i];
        if (!strcmp(e->text, p->text) && !strcmp(e->message, message)) return;
    }
    if (!errors->n) r->order[r->norder++] = l;
    Error *e = arena_alloc(r->a, sizeof *e);
    *e = (Error){message, p->text, p->line, p->column, p->piece};
    vec_push(errors, e);
}
#define FAILF(r, l, node, ...) fail(r, l, node, arena_printf((r)->a, __VA_ARGS__))

static void add(Resolver *r, const Found *item, Node *telling) {
    Node *key = key_node(r, item->node);
    if (!key) return;
    const char *k = word_key(r->a, key);
    Name *name = map_get(&r->names, k);
    if (!name) {
        name = arena_alloc(r->a, sizeof *name);
        name->builtin = key->type == N_WORD && !strcmp(key->s, THING);
        name->job = item->job != J_NONE ? item->job : J_KIND;
        name->text = show_node(r->a, key);
        name->sides = item->sides;
        name->line = item->node->place.line;
        name->dimension = "";
        map_put(&r->names, k, name);
        if (telling) {
            name->introduced = telling->line;
            if (telling->type == N_INTRODUCTION && name->job == J_UNIT) name->dimension = telling->kids[1]->s;
        }
    }
    if (!telling || item->job != name->job) return;         /* کام الگ ہو تو check بتائے گا */
    if (new_name(telling) == item->node && !name->defined) {
        name->defined = telling->line;
        if (!name->sides) {                                 /* تعارف میں نسبت کے فریق نہیں لکھے جاتے */
            name->sides = item->sides;
            name->line = telling->line;
        }
    }
}

static void check_unit(Resolver *r, int l) {
    Node *line = r->out.lines[l];
    Name *unit = name_of(r, line->kids[0]), *base = name_of(r, line->kids[2]);
    if (!unit || !base || !base->introduced) return;
    if (base->job != J_UNIT && base->job != J_MEASURE)
        FAILF(r, l, line->kids[2], "%s ہے، اکائی کسی اکائی سے ہی بنتی ہے", JOB_NAMES[base->job]);
    else if (*unit->dimension && *base->dimension && strcmp(unit->dimension, base->dimension))
        FAILF(r, l, line->kids[2], "%s کی اکائی ہے، اور %s %s کی", base->dimension, unit->text, unit->dimension);
}

static void check(Resolver *r, int l) {
    Node *line = r->out.lines[l], *new = new_name(line), *told = told_name(line);
    for (int i = 0; i < r->found[l].n; i++) {
        Node *node = r->found[l].at[i].node;
        Job job = r->found[l].at[i].job;
        int sides = r->found[l].at[i].sides;
        Name *name = name_of(r, node);
        if (!name) {
            Vec *list = map_get(&r->unclear, word_key(r->a, node));
            Str s = {.a = r->a};
            for (int j = 0; list && j < list->n; j++) {
                Node *w = list->at[j];
                str_printf(&s, "%s%s (سطر %d)", j ? "، " : "", show_node(r->a, w), w->place.line);
            }
            FAILF(r, l, node, "سے کون سا لفظ مراد ہے؟ ان حروف کے کئی لفظ ہیں: %s۔ اندر کا اعراب بھی لکھیں", str_done(&s, r->a));
            continue;
        }
        const char *where = name->line == line->line ? "اسی سطر" : arena_printf(r->a, "سطر %d", name->line);
        bool counted = name->job == J_KIND || name->job == J_MEASURE || name->job == J_UNIT;
        if (name->builtin && node == told) {
            fail(r, l, node, "زبان کا اپنا لفظ ہے، اس کا تعارف یا تعریف نہیں لکھی جاتی");
        } else if (line->type == N_WHAT && node->type == N_WORD && !counted) {
            FAILF(r, l, node, "%s ہے۔ ما ابھی صرف نوع، اکائی، فرد اور حساب کا پوچھتا ہے", JOB_NAMES[name->job]);
        } else if (!(job == name->job || (job == J_NONE && counted))) {
            FAILF(r, l, node, "یہاں %s ہے، مگر %s میں %s۔ ایک لفظ کا ایک ہی کام ہوتا ہے، دوسری چیز کے لیے الگ لفظ لکھیں",
                  job != J_NONE ? JOB_NAMES[job] : "گنتی یا حساب", where, JOB_NAMES[name->job]);
        } else if (sides != name->sides && !(line->type == N_INTRODUCTION && node == told)) {
            if (name->sides == 0 && name->job == J_RELATION) {
                name->sides = sides;                        /* تعارف کے بعد پہلا استعمال فریق طے کرتا ہے */
                name->line = line->line;
            } else if (name->job == J_LIBRARY) {
                FAILF(r, l, node, "کو %d چیزیں چاہییں، یہاں %d ہیں", name->sides, sides);
            } else {
                FAILF(r, l, node, "یہاں %d فریقوں کے ساتھ ہے، مگر %s میں %d کے ساتھ۔ ایک نسبت کے فریق ہر جگہ اتنے ہی ہوتے ہیں",
                      sides, where, name->sides);
            }
        } else if (node == new && name->defined != line->line) {
            if (job == J_CONSTANT)
                FAILF(r, l, node, "کی قیمت سطر %d میں رکھی جا چکی ہے، کانسٹنٹ کی قیمت پھر نہیں بدلتی", name->defined);
            else
                FAILF(r, l, node, "کی تعریف سطر %d میں آ چکی ہے، ایک لفظ کی ایک ہی تعریف ہوتی ہے", name->defined);
        } else if (line->type == N_INTRODUCTION && node == told) {
            if (name->introduced != line->line)
                FAILF(r, l, node, "سطر %d میں بتایا جا چکا ہے، ہر چیز ایک بار بتائی جاتی ہے", name->introduced);
            else if (!strcmp(line->kids[1]->s, "فرد") && line->kids[0]->type == N_WORD)
                fail(r, l, node, "لفظ ہے، فرد کا نام ' ' میں لکھا جاتا ہے، جیسے 'زيد' : فردٌ");
        }
    }
    if (line->type == N_UNITDEF) check_unit(r, l);
}

/* جو لفظ یا فرد اس سطر میں استعمال ہوا ہے، وہ اس سطر تک بتایا جا چکا ہو */
static void check_introduced(Resolver *r, int l) {
    Node *line = r->out.lines[l];
    for (int i = 0; i < r->found[l].n; i++) {
        Node *node = r->found[l].at[i].node;
        Name *name = name_of(r, node);
        if (!name || name->builtin || name->job == J_CONSTANT || node == told_name(line)) continue;
        if (name->introduced > 0 && name->introduced <= line->line) continue;
        if (name->introduced)
            FAILF(r, l, node, "سطر %d میں بتایا گیا ہے، استعمال سے پہلے بتائیں", name->introduced);
        else if (line->type == N_UNITDEF && node == line->kids[2])
            FAILF(r, l, node, "کا تعارف نہیں۔ بنیادی اکائی پہلے بتائیں، جیسے %sٌ : طولٌ", name->text);
        else if (name->job == J_INDIVIDUAL)
            FAILF(r, l, node, "کا تعارف نہیں۔ اوپر لکھیں: %s : فردٌ", name->text);
        else if (name->job == J_RELATION)
            FAILF(r, l, node, "کا تعارف نہیں۔ اوپر لکھیں: %sٌ : نسبةٌ، یا اس کی تعریف", name->text);
        else
            FAILF(r, l, node, "کا تعارف نہیں۔ اوپر لکھیں: %sٌ : نوعٌ، یا اس کی تعریف", name->text);
    }
}

static bool among(Name *const *list, int n, const Name *x) {
    for (int i = 0; i < n; i++)
        if (list[i] == x) return true;
    return false;
}

/* parts سے تعریفوں کے پیچھے چلتے ہوئے name تک کا سب سے چھوٹا راستہ */
static bool find_loop(Resolver *r, Name *name, Name **parts, int nparts, Vec *path) {
    Map came = {.a = r->a};
    Vec waiting = {.a = r->a};
    bool found = false;
#define KEY(n) arena_printf(r->a, "%p", (void *)(n))
    for (int i = 0; i < nparts; i++) {
        map_put(&came, KEY(parts[i]), name);
        vec_push(&waiting, parts[i]);
    }
    for (int head = 0; head < waiting.n; head++) {
        Name *here = waiting.at[head];
        if (here == name) {
            Vec back = {.a = r->a};
            vec_push(&back, name);
            while (back.n == 1 || back.at[back.n - 1] != name) vec_push(&back, map_get(&came, KEY(back.at[back.n - 1])));
            for (int i = back.n - 1; i >= 0; i--) vec_push(path, back.at[i]);
            vec_free(&back);
            found = true;
            break;
        }
        for (int i = 0; i < here->nmade; i++)
            if (!map_get(&came, KEY(here->made_of[i]))) {
                map_put(&came, KEY(here->made_of[i]), here);
                vec_push(&waiting, here->made_of[i]);
            }
    }
#undef KEY
    vec_free(&waiting);
    map_free(&came);
    return found;
}

static const char *loop_message(Resolver *r, const Vec *path) {
    Name *first = path->at[0];
    const char *what = first->job == J_CONSTANT ? "قیمت" : "تعریف";
    if (path->n == 2) return arena_printf(r->a, "اپنی ہی %s میں آیا ہے۔ %s دوسری چیزوں سے ہوتی ہے", what, what);
    Str s = {.a = r->a};
    str_add(&s, "سے دور بنتا ہے: ");
    for (int i = 0; i + 1 < path->n; i++) {
        Name *x = path->at[i], *y = path->at[i + 1];
        str_printf(&s, "%s%s کی %s میں %s ہے (سطر %d)", i ? "، " : "", x->text, what, y->text, x->defined);
    }
    return str_done(&s, r->a);
}

static void define(Resolver *r, int l) {
    Node *line = r->out.lines[l], *new = new_name(line);
    Name *name = name_of(r, new);
    Vec parts = {.a = r->a};
    for (int i = 0; i < r->found[l].n; i++) {
        Node *node = r->found[l].at[i].node;
        if (node == new) continue;
        Name *part = name_of(r, node);
        if (part && !among((Name **)parts.at, parts.n, part)) vec_push(&parts, part);
    }
    if (name->used || among((Name **)parts.at, parts.n, name)) {
        Vec path = {.a = r->a};
        if (find_loop(r, name, (Name **)parts.at, parts.n, &path)) {
            for (int i = 0; i < r->found[l].n; i++) {
                Node *node = r->found[l].at[i].node;
                if (node != new && name_of(r, node) == path.at[1]) {
                    fail(r, l, node, loop_message(r, &path));
                    break;
                }
            }
            vec_free(&path);
            vec_free(&parts);
            return;
        }
        vec_free(&path);
    }
    name->definition = line;
    name->nmade = parts.n;
    name->made_of = arena_alloc(r->a, (size_t)(parts.n + 1) * sizeof *name->made_of);
    for (int i = 0; i < parts.n; i++) {
        name->made_of[i] = parts.at[i];
        name->made_of[i]->used = true;
    }
    vec_free(&parts);
    if (line->type == N_UNITDEF && !*name->dimension) name->dimension = name_of(r, line->kids[2])->dimension;
}

static const char *place_key(Arena *a, int line, int piece) { return arena_printf(a, "%d:%d", line, piece); }

Resolved resolve(Arena *a, const char *source, size_t len, const Map *words) {
    Parsed parsed = parse(a, source, len, words);
    Resolver r = {.a = a};
    r.out.lines = parsed.lines;
    r.out.nlines = parsed.nlines;
    size_t n = (size_t)parsed.nlines + 1;
    r.found = arena_alloc(a, n * sizeof *r.found);
    r.errors = arena_alloc(a, n * sizeof *r.errors);
    r.clear.a = r.unclear.a = r.names.a = a;
    for (size_t l = 0; l < n; l++) r.errors[l].a = a;
    r.order = arena_alloc(a, n * sizeof *r.order);
    for (int l = 0; l < parsed.nlines; l++) r.found[l].a = a;
    for (int l = 0; l < parsed.nlines; l++) found_in(parsed.lines[l], &r.found[l]);
    meanings(&r);
    for (int l = 0; l < parsed.nlines; l++) {
        Node *told = told_name(parsed.lines[l]);
        for (int i = 0; i < r.found[l].n; i++)
            if (r.found[l].at[i].node == told) add(&r, &r.found[l].at[i], parsed.lines[l]);
    }
    for (int l = 0; l < parsed.nlines; l++)
        for (int i = 0; i < r.found[l].n; i++) add(&r, &r.found[l].at[i], NULL);
    for (int l = 0; l < parsed.nlines; l++) check(&r, l);
    for (int l = 0; l < parsed.nlines; l++) check_introduced(&r, l);
    for (int l = 0; l < parsed.nlines; l++)
        if (new_name(parsed.lines[l]) && !r.errors[l].n) define(&r, l);
    /* ناموں کی فہرست، پہلی بار آنے کی ترتیب میں */
    Vec order = {.a = a};
    Map links = {.a = a};
    for (int l = 0; l < parsed.nlines; l++)
        for (int i = 0; i < r.found[l].n; i++) {
            Node *node = r.found[l].at[i].node;
            map_put(&links, place_key(a, parsed.lines[l]->line, node->place.piece), name_of(&r, node));
        }
    Map listed = {.a = a};
    for (int i = 0; i < links.n; i++) {
        Name *name = links.entries[i].value;
        if (!name) continue;
        const char *key = arena_printf(a, "%p", (void *)name);
        if (!map_get(&listed, key)) {
            map_put(&listed, key, name);
            vec_push(&order, name);
        }
    }
    r.out.links = links;
    r.out.nnames = order.n;
    r.out.names = arena_alloc(a, (size_t)(order.n + 1) * sizeof *r.out.names);
    if (order.n) memcpy(r.out.names, order.at, (size_t)order.n * sizeof *r.out.names);
    int nerrors = parsed.nerrors;
    for (int l = 0; l < parsed.nlines; l++) nerrors += r.errors[l].n;
    r.out.errors = arena_alloc(a, (size_t)(nerrors + 1) * sizeof *r.out.errors);
    if (parsed.nerrors) memcpy(r.out.errors, parsed.errors, (size_t)parsed.nerrors * sizeof(Error));
    int m = parsed.nerrors;
    for (int o = 0; o < r.norder; o++)
        for (int i = 0; i < r.errors[r.order[o]].n; i++) r.out.errors[m++] = *(Error *)r.errors[r.order[o]].at[i];
    r.out.nerrors = m;
    sort_errors(r.out.errors, m);
    Node **kept = arena_alloc(a, n * sizeof *kept);
    int k = 0;
    for (int l = 0; l < parsed.nlines; l++)
        if (!r.errors[l].n) kept[k++] = parsed.lines[l];
    r.out.lines = kept;
    r.out.nlines = k;
    return r.out;
}

Name *resolved_name(const Resolved *r, const Node *node) {
    char key[40];
    snprintf(key, sizeof key, "%d:%d", node->place.line, node->place.piece);
    return map_get(&r->links, key);
}

void resolver_free(Resolved *r) { map_free(&r->links); }

/* ---------------- دکھانا */
void resolver_describe(Str *out, const Name *name) {
    if (name->builtin) { str_printf(out, "%s: زبان کا لفظ\n", name->text); return; }
    const char *missing = name->introduced || name->job == J_CONSTANT ? "" : "، تعارف نہیں";
    if (name->job == J_INDIVIDUAL) { str_printf(out, "%s: فرد%s\n", name->text, missing); return; }
    str_printf(out, "%s: %s", name->text, JOB_NAMES[name->job]);
    if (name->job == J_RELATION && name->sides) str_printf(out, "، %d فریق", name->sides);
    if (name->job == J_LIBRARY) str_printf(out, "، %d خالی جگہیں", name->sides);
    if (*name->dimension) str_printf(out, " (%s)", name->dimension);
    bool constant = name->job == J_CONSTANT;
    if (name->definition) {
        str_printf(out, "، %s سطر %d میں", constant ? "قیمت" : "تعریف", name->defined);
        if (name->nmade) {
            str_add(out, " (");
            for (int i = 0; i < name->nmade; i++) str_printf(out, "%s%s", i ? "، " : "", name->made_of[i]->text);
            str_add(out, " سے)");
        }
        str_add(out, "\n");
    } else if (name->defined) {
        str_printf(out, "، سطر %d میں غلطی ہے\n", name->defined);
    } else {
        str_printf(out, "%s\n", constant ? "، قیمت نہیں رکھی" : *missing ? missing : "، بنیادی لفظ");
    }
}

void resolver_show(Str *out, const char *source, size_t len) {
    Arena a = {0};
    Resolved found = resolve(&a, source, len, NULL);
    for (int i = 0; i < found.nnames; i++) resolver_describe(out, found.names[i]);
    for (int i = 0; i < found.nerrors; i++) str_printf(out, "غلطی: %s\n", parse_error_text(&a, &found.errors[i]));
    resolver_free(&found);
    arena_reset(&a);
}
