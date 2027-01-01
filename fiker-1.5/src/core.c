#include <sys/mman.h>
#include <ucontext.h>
#include <unistd.h>
#include "core.h"
#ifdef __SANITIZE_ADDRESS__
#include <sanitizer/common_interface_defs.h>
#endif

Arena held, scratch;
struct Limits g_limits = {
#define X(name, start) .name = start,
    LIMIT_LIST(X)
#undef X
};
Trap *g_trap;
char *g_stack_floor;

/* ---------------- حدیں */
static unsigned hits;
static const char *const LIMIT_NAMES[LIM_COUNT] = {
    "", "digits", "roots", "pi_power", "power_bits", "poly_degree", "poly_terms", "factor_rest", "search_last",
    "example_tries", "zo_steps", "rows", "multiply_rounds", "al_rows", "solve_rounds",
    "depth", "memory"};

static long long limit_value(const char *name) {
#define X(n, start) if (!strcmp(name, #n)) return g_limits.n;
    LIMIT_LIST(X)
#undef X
    return 0;
}

bool lim_set(const char *name, long long value) {
    if (value < 0) return false;
#define X(n, start) if (!strcmp(name, #n)) { g_limits.n = value; return true; }
    LIMIT_LIST(X)
#undef X
    return false;
}

bool lim_load(const char *path, Str *wrong) {
    FILE *f = fopen(path, "r");
    if (!f) return true;
    char line[256];
    for (int number = 1; fgets(line, sizeof line, f); number++) {
        char name[64], rest[8];
        long long value;
        char *p = line;
        while (*p == ' ' || *p == '\t') p++;
        if (!*p || *p == '\n' || *p == '\r' || *p == '#') continue;
        if (sscanf(p, "%63[a-z_] = %lld %7s", name, &value, rest) != 2 || !lim_set(name, value)) {
            str_printf(wrong, "%s: سطر %d: حد ٹھیک نہیں\n", path, number);
            fclose(f);
            return false;
        }
    }
    fclose(f);
    return true;
}

void lim_hit(LimitId id) { hits |= 1u << id; }
void lim_clear(void) { hits = 0; }

const char *lim_note(void) {
    for (int id = 1; id < LIM_COUNT; id++)
        if (hits & (1u << id))
            return arena_printf(&held, "حد لگی: %s = %lld", LIMIT_NAMES[id], limit_value(LIMIT_NAMES[id]));
    return NULL;
}

const char *with_note(Arena *a, const char *message) {
    size_t limit = base_limit;
    base_limit = 0;                     /* غلطی لکھنے کی جگہ */
    const char *note = lim_note();
    if (note) message = arena_printf(a, "%s۔ %s", message, note);
    base_limit = limit;
    return message;
}

/* ---------------- جال */
void trap_push(Trap *t, unsigned catches) {
    t->catches = catches;
    t->outer = g_trap;
    g_trap = t;
}

void trap_pop(Trap *t) { g_trap = t->outer; }

static _Noreturn void unwind(TrapKind kind, const char *message, LimitId limit, int one, int two) {
    unsigned want = kind;
    if (kind == TRAP_LIMIT)     /* حد وہ سب پکڑتے ہیں جو «جواب نہیں» یا «تھک گیا» پکڑتے ہیں */
        want = limit == LIM_DEPTH ? (TRAP_DEPTH | TRAP_LIMIT) : (TRAP_LIMIT | TRAP_NOANSWER | TRAP_TIRED);
    if (kind == TRAP_MEMORY) want = TRAP_LIMIT;     /* اندرونی جال اسے «معلوم نہیں» نہ بنا سکیں */
    for (Trap *t = g_trap; t; t = t->outer) {
        if (!(t->catches & want)) continue;
        g_trap = t->outer;
        t->kind = kind == TRAP_LIMIT && limit == LIM_DEPTH ? TRAP_DEPTH : kind;
        t->message = message;
        t->limit = limit;
        t->clash[0] = one;
        t->clash[1] = two;
        longjmp(t->jump, 1);
    }
    fprintf(stderr, "fiker: %s\n", message ? message : "اندرونی غلطی");
    exit(70);
}

void trap_raise(TrapKind kind, const char *message) { unwind(kind, message, LIM_NONE, 0, 0); }
void trap_limit(LimitId id) { lim_hit(id); unwind(TRAP_LIMIT, "حد لگی", id, 0, 0); }
void trap_clash(int one, int two) { unwind(TRAP_CLASH, NULL, LIM_NONE, one, two); }
void trap_again(const Trap *caught) {
    TrapKind kind = caught->kind;
    if (kind == TRAP_DEPTH) unwind(TRAP_LIMIT, caught->message, LIM_DEPTH, 0, 0);
    unwind(kind, caught->message, caught->limit, caught->clash[0], caught->clash[1]);
}

void trap_pass_memory(const Trap *caught) {
    if (caught->kind == TRAP_MEMORY || (caught->kind == TRAP_LIMIT && caught->limit == LIM_MEMORY)) trap_again(caught);
}

static void no_memory(void) {
    if (!g_trap) return;
    lim_hit(LIM_MEMORY);
    unwind(TRAP_MEMORY, "حد لگی", LIM_MEMORY, 0, 0);
}

/* ---------------- بڑی stack */
static ucontext_t outside, deep;
static void (*deep_work)(void *);
static void *deep_ctx;
static size_t deep_budget;
#ifdef __SANITIZE_ADDRESS__
static const void *outside_at;
static size_t outside_size;
#endif
/* depth: کام شروع ہونے کی جگہ سے depth × 1 KB stack؛ اس سے نیچے والا حصہ صرف بچاؤ */
static void enter(void) {
#ifdef __SANITIZE_ADDRESS__      /* ASan کو نئی stack کی خبر، ورنہ longjmp کے بعد جھوٹی شکایت */
    __sanitizer_finish_switch_fiber(NULL, &outside_at, &outside_size);
#endif
    g_stack_floor = (char *)__builtin_frame_address(0) - deep_budget;
    deep_work(deep_ctx);
#ifdef __SANITIZE_ADDRESS__
    __sanitizer_start_switch_fiber(NULL, outside_at, outside_size);
#endif
}

void run_deep(void (*work)(void *), void *ctx) {
    base_memory_hook = no_memory;
    long long memory = g_limits.memory;
    if (!memory) memory = (long long)sysconf(_SC_PHYS_PAGES) * sysconf(_SC_PAGESIZE) / 2;   /* حد نہ لکھی ہو تو کمپیوٹر کی آدھی میموری */
    base_limit = (size_t)memory;
    size_t spare = 1 << 20;                 /* اجازت میں نہیں گنا جاتا */
    long long depth = g_limits.depth ? g_limits.depth : 1000000;
    size_t size = (size_t)depth * 1024 + spare;
    char *stack = mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (stack == MAP_FAILED) fiker_die("stack نہیں ملی");
    deep_budget = (size_t)depth * 1024;
    deep_work = work;
    deep_ctx = ctx;
    getcontext(&deep);
    deep.uc_stack.ss_sp = stack;
    deep.uc_stack.ss_size = size;
    deep.uc_link = &outside;
    makecontext(&deep, enter, 0);
#ifdef __SANITIZE_ADDRESS__
    void *own = NULL;
    __sanitizer_start_switch_fiber(&own, stack, size);
#endif
    swapcontext(&outside, &deep);
#ifdef __SANITIZE_ADDRESS__
    __sanitizer_finish_switch_fiber(own, NULL, NULL);
#endif
    g_stack_floor = NULL;
    munmap(stack, size);
}

/* ---------------- فہرست */
void vec_grow(Arena *a, void **at, int *cap, size_t width) {
    int bigger = *cap ? *cap * 2 : 8;
    void *fresh = arena_alloc(a, (size_t)bigger * width);
    if (*cap) memcpy(fresh, *at, (size_t)*cap * width);
    *at = fresh;
    *cap = bigger;
}

Ints *ints_new(Arena *a, int n) {
    Ints *x = arena_alloc(a, sizeof *x + (size_t)n * sizeof *x->at);
    x->n = n;
    return x;
}

Ints *ints_one(Arena *a, int value) {
    Ints *x = ints_new(a, 1);
    x->at[0] = value;
    return x;
}

Ints *ints_union(Arena *a, const Ints *one, const Ints *two) {
    if (!one || !one->n) return two ? (Ints *)two : ints_new(a, 0);
    if (!two || !two->n || one == two) return (Ints *)one;
    Ints *x = ints_new(a, one->n + two->n);
    int i = 0, j = 0, n = 0;
    while (i < one->n || j < two->n) {
        if (j >= two->n || (i < one->n && one->at[i] < two->at[j])) x->at[n++] = one->at[i++];
        else if (i >= one->n || two->at[j] < one->at[i]) x->at[n++] = two->at[j++];
        else { x->at[n++] = one->at[i++]; j++; }
    }
    x->n = n;
    return x;
}

Ints *ints_without(Arena *a, const Ints *one, int value) {
    if (!ints_has(one, value)) return (Ints *)one;
    Ints *x = ints_new(a, one->n);
    int n = 0;
    for (int i = 0; i < one->n; i++)
        if (one->at[i] != value) x->at[n++] = one->at[i];
    x->n = n;
    return x;
}

bool ints_has(const Ints *one, int value) {
    if (!one) return false;
    int lo = 0, hi = one->n;
    while (lo < hi) {
        int mid = (lo + hi) / 2;
        if (one->at[mid] < value) lo = mid + 1;
        else if (one->at[mid] > value) hi = mid;
        else return true;
    }
    return false;
}

List *list_push(Arena *a, const List *old, void *item) {
    int n = old ? old->n : 0;
    List *x = arena_alloc(a, sizeof *x + (size_t)(n + 1) * sizeof *x->at);
    if (n) memcpy(x->at, old->at, (size_t)n * sizeof *x->at);
    x->at[n] = item;
    x->n = n + 1;
    return x;
}

static void merge(char *base, char *spare, size_t n, size_t width, int (*cmp)(const void *, const void *, void *),
                  void *ctx) {
    if (n < 2) return;
    size_t half = n / 2;
    merge(base, spare, half, width, cmp, ctx);
    merge(base + half * width, spare, n - half, width, cmp, ctx);
    memcpy(spare, base, half * width);
    size_t i = 0, j = half, k = 0;
    while (i < half && j < n) {
        if (cmp(base + j * width, spare + i * width, ctx) < 0) memmove(base + k++ * width, base + j++ * width, width);
        else memcpy(base + k++ * width, spare + i++ * width, width);
    }
    while (i < half) memcpy(base + k++ * width, spare + i++ * width, width);
}

void stable_sort(void *base, size_t n, size_t width, int (*cmp)(const void *, const void *, void *), void *ctx) {
    if (n < 2) return;
    char *spare = xrealloc(NULL, (n / 2 + 1) * width);
    merge(base, spare, n, width, cmp, ctx);      /* cmp غلطی نہیں اٹھاتا */
    free(spare);
}

/* ---------------- TMap */
void tm_init(TMap *m, Arena *a) { *m = (TMap){.a = a}; }

static unsigned spot(const Term *key) { return key->same->hash * 2654435761u; }

int tm_index(const TMap *m, const Term *key) {
    if (!m->nslot) return -1;
    unsigned mask = (unsigned)m->nslot - 1;
    for (unsigned i = spot(key) & mask; m->slot[i]; i = (i + 1) & mask) {
        TEntry *e = &m->e[m->slot[i] - 1];
        if (!e->gone && e->key->same == key->same) return m->slot[i] - 1;
    }
    return -1;
}

void *tm_get(const TMap *m, const Term *key) {
    int i = tm_index(m, key);
    return i < 0 ? NULL : m->e[i].val;
}

bool tm_has(const TMap *m, const Term *key) { return tm_index(m, key) >= 0; }

static void place(TMap *m, int at) {
    unsigned mask = (unsigned)m->nslot - 1, i = spot(m->e[at].key) & mask;
    while (m->slot[i]) i = (i + 1) & mask;
    m->slot[i] = at + 1;
}

static void rebuild(TMap *m) {
    int n = 0;
    for (int i = 0; i < m->n; i++)
        if (!m->e[i].gone) m->e[n++] = m->e[i];
    m->n = n;
    int size = m->nslot ? m->nslot : 16;
    while (size < (n + 1) * 3) size *= 2;
    if (size != m->nslot) m->slot = arena_alloc(m->a, (size_t)size * sizeof *m->slot);
    else memset(m->slot, 0, (size_t)size * sizeof *m->slot);
    m->nslot = size;
    for (int i = 0; i < n; i++) place(m, i);
}

void tm_put(TMap *m, Term *key, void *val) {
    int i = tm_index(m, key);
    if (i >= 0) { m->e[i].val = val; return; }
    if (m->n == m->cap) vec_grow(m->a, (void **)&m->e, &m->cap, sizeof *m->e);
    m->e[m->n++] = (TEntry){key, val, false};
    m->live++;
    if (m->n * 2 > m->nslot) rebuild(m);
    else place(m, m->n - 1);
}

void tm_add(TMap *m, Term *key) {
    if (!tm_has(m, key)) tm_put(m, key, INT_VAL(0));
}

void tm_del(TMap *m, const Term *key) {
    int i = tm_index(m, key);
    if (i >= 0) { m->e[i].gone = true; m->live--; }
}

TMap tm_copy(const TMap *m, Arena *a) {
    TMap out = {.a = a};
    if (!m->n) return out;
    out.n = m->n;
    out.live = m->live;
    out.cap = m->n < 8 ? 8 : m->n;
    out.e = arena_alloc(a, (size_t)out.cap * sizeof *out.e);
    memcpy(out.e, m->e, (size_t)m->n * sizeof *out.e);
    out.nslot = m->nslot;
    out.slot = arena_alloc(a, (size_t)m->nslot * sizeof *out.slot);
    memcpy(out.slot, m->slot, (size_t)m->nslot * sizeof *out.slot);
    return out;
}

TermVec tm_keys(const TMap *m, Arena *a) {
    TermVec out = {0};
    for (int i = 0; i < m->n; i++)
        if (!m->e[i].gone) PUSH(a, out, m->e[i].key);
    return out;
}

Term *x_tuple(const char *tag, int n, Term *const *kids) { return term_new(X_TUPLE, tag, NULL, false, n, kids); }
Term *x_tag(const char *tag, Name *name) { return term_new(X_TUPLE, tag, name, false, 0, NULL); }
