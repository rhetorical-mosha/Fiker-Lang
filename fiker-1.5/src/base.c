#include "base.h"
#include "unicode_data.h"

struct Block { Block *next; size_t cap, used; max_align_t data[]; };
Arena keep;
size_t base_total, base_limit;
void (*base_memory_hook)(void);
void base_no_memory(void) {
    if (base_memory_hook) base_memory_hook();
    fiker_die("میموری ختم ہو گئی");
}
void fiker_die(const char *why) { fprintf(stderr, "fiker: %s\n", why); exit(70); }

void *xrealloc(void *p, size_t n) {
    void *q = realloc(p, n ? n : 1);
    if (!q) base_no_memory();
    return q;
}

void *grow_array(Arena *a, void *p, size_t had, size_t want) {
    if (!a) return xrealloc(p, want);
    void *fresh = arena_alloc(a, want);
    if (had) memcpy(fresh, p, had);
    return fresh;
}

void *arena_alloc(Arena *a, size_t n) {
    n = (n + 15) & ~(size_t)15;
    Block *b = a->head;
    if (!b || b->used + n > b->cap) {
        size_t cap = n > 65536 ? n : 65536;
        if (base_limit && base_total + cap > base_limit) base_no_memory();
        b = xrealloc(NULL, sizeof(Block) + cap);
        base_total += cap;
        b->next = a->head; b->cap = cap; b->used = 0;
        a->head = b;
    }
    void *p = (char *)b->data + b->used;
    b->used += n;
    a->used += n;
    memset(p, 0, n);
    return p;
}

Mark arena_mark(Arena *a) { return (Mark){a->head, a->head ? a->head->used : 0}; }

void arena_release(Arena *a, Mark mark) {
    while (a->head != mark.head) {
        Block *next = a->head->next;
        a->used -= a->head->used;
        base_total -= a->head->cap;
        free(a->head);
        a->head = next;
    }
    if (a->head) { a->used -= a->head->used - mark.used; a->head->used = mark.used; }
}

void arena_reset(Arena *a) { arena_release(a, (Mark){NULL, 0}); }

char *arena_strn(Arena *a, const char *s, size_t n) {
    char *p = arena_alloc(a, n + 1);
    memcpy(p, s, n);
    return p;
}

char *arena_printf(Arena *a, const char *format, ...) {
    va_list args, again;
    va_start(args, format);
    va_copy(again, args);
    int n = vsnprintf(NULL, 0, format, args);
    va_end(args);
    char *p = arena_alloc(a, (size_t)n + 1);
    vsnprintf(p, (size_t)n + 1, format, again);
    va_end(again);
    return p;
}

static void str_room(Str *b, size_t n) {
    if (b->len + n + 1 <= b->cap) return;
    size_t cap = b->cap;
    while (b->len + n + 1 > cap) cap = cap ? cap * 2 : 64;
    b->s = grow_array(b->a, b->s, b->cap ? b->len + 1 : 0, cap);
    b->cap = cap;
}

void str_addn(Str *b, const char *s, size_t n) {
    str_room(b, n);
    memcpy(b->s + b->len, s, n);
    b->len += n;
    b->s[b->len] = 0;
}

void str_add(Str *b, const char *s) { str_addn(b, s, strlen(s)); }

void str_char(Str *b, uint32_t c) {
    char u[4];
    int n;
    if (c < 0x80) { u[0] = (char)c; n = 1; }
    else if (c < 0x800) { u[0] = (char)(0xC0 | c >> 6); u[1] = (char)(0x80 | (c & 63)); n = 2; }
    else if (c < 0x10000) {
        u[0] = (char)(0xE0 | c >> 12); u[1] = (char)(0x80 | (c >> 6 & 63)); u[2] = (char)(0x80 | (c & 63)); n = 3;
    } else {
        u[0] = (char)(0xF0 | c >> 18); u[1] = (char)(0x80 | (c >> 12 & 63));
        u[2] = (char)(0x80 | (c >> 6 & 63)); u[3] = (char)(0x80 | (c & 63)); n = 4;
    }
    str_addn(b, u, (size_t)n);
}

void str_printf(Str *b, const char *format, ...) {
    va_list args, again;
    va_start(args, format);
    va_copy(again, args);
    int n = vsnprintf(NULL, 0, format, args);
    va_end(args);
    str_room(b, (size_t)n);
    vsnprintf(b->s + b->len, (size_t)n + 1, format, again);
    va_end(again);
    b->len += (size_t)n;
}

void str_free(Str *b) {
    if (!b->a) free(b->s);
    *b = (Str){.a = b->a};
}

const char *str_done(Str *b, Arena *a) {
    char *out = arena_strn(a, b->s ? b->s : "", b->len);
    str_free(b);
    return out;
}

void vec_push(Vec *v, void *item) {
    if (v->n == v->cap) {
        int cap = v->cap ? v->cap * 2 : 8;
        v->at = grow_array(v->a, v->at, (size_t)v->n * sizeof *v->at, (size_t)cap * sizeof *v->at);
        v->cap = cap;
    }
    v->at[v->n++] = item;
}

void vec_free(Vec *v) {
    if (!v->a) free(v->at);
    *v = (Vec){.a = v->a};
}

static uint64_t hash_str(const char *s) {
    uint64_t h = 1469598103934665603u;
    for (; *s; s++) h = (h ^ (unsigned char)*s) * 1099511628211u;
    return h;
}

static int *map_slot(const Map *m, const char *key) {
    uint64_t i = hash_str(key) & (uint64_t)(m->nslots - 1);
    while (m->slots[i] && strcmp(m->entries[m->slots[i] - 1].key, key))
        i = (i + 1) & (uint64_t)(m->nslots - 1);
    return &m->slots[i];
}

int map_index(const Map *m, const char *key) { return m->nslots ? *map_slot(m, key) - 1 : -1; }

void *map_get(const Map *m, const char *key) {
    int i = map_index(m, key);
    return i < 0 ? NULL : m->entries[i].value;
}

/* key کی لکھائی map سے زیادہ دیر تک رہنی چاہیے */
void map_put(Map *m, const char *key, void *value) {
    int i = map_index(m, key);
    if (i >= 0) { m->entries[i].value = value; return; }
    if (m->n == m->cap) {
        int cap = m->cap ? m->cap * 2 : 8;
        m->entries = grow_array(m->a, m->entries, (size_t)m->n * sizeof *m->entries, (size_t)cap * sizeof *m->entries);
        m->cap = cap;
    }
    m->entries[m->n++] = (Entry){key, value};
    if (m->n * 2 > m->nslots) {
        int nslots = m->nslots ? m->nslots * 2 : 16;
        m->slots = grow_array(m->a, m->slots, 0, (size_t)nslots * sizeof *m->slots);
        m->nslots = nslots;
        memset(m->slots, 0, (size_t)m->nslots * sizeof *m->slots);
        for (int j = 0; j < m->n; j++) *map_slot(m, m->entries[j].key) = j + 1;
    } else {
        *map_slot(m, key) = m->n;
    }
}

void map_free(Map *m) {
    if (!m->a) { free(m->entries); free(m->slots); }
    *m = (Map){.a = m->a};
}

static Map interned;

const char *internn(const char *s, size_t n) {
    char local[128];
    bool small = n < sizeof local;
    char *probe = small ? local : arena_alloc(&keep, n + 1);      /* لمبی لکھائی سیدھی keep میں بنتی ہے */
    memcpy(probe, s, n);
    probe[n] = 0;
    const char *found = map_get(&interned, probe);
    if (found) return found;
    char *stored = arena_strn(&keep, probe, n);
    map_put(&interned, stored, stored);
    return stored;
}

const char *intern(const char *s) { return internn(s, strlen(s)); }

int utf8_get(const char *s, size_t len, uint32_t *c) {
    const unsigned char *u = (const unsigned char *)s;
    if (!len) return 0;
    if (u[0] < 0x80) { *c = u[0]; return 1; }
    int n = (u[0] & 0xE0) == 0xC0 ? 2 : (u[0] & 0xF0) == 0xE0 ? 3 : (u[0] & 0xF8) == 0xF0 ? 4 : 0;
    if (!n || (size_t)n > len) return 0;
    uint32_t value = u[0] & (0x7Fu >> n);
    for (int i = 1; i < n; i++) {
        if ((u[i] & 0xC0) != 0x80) return 0;
        value = value << 6 | (u[i] & 0x3F);
    }
    if (value < (n == 2 ? 0x80u : n == 3 ? 0x800u : 0x10000u) || value > 0x10FFFF || (value >= 0xD800 && value <= 0xDFFF))
        return 0;
    *c = value;
    return n;
}

int utf8_len(const char *s) {
    int n = 0;
    for (; *s; s++) n += (*s & 0xC0) != 0x80;
    return n;
}

static bool in_ranges(const URange *r, size_t n, uint32_t c) {
    size_t lo = 0, hi = n;
    while (lo < hi) {
        size_t mid = (lo + hi) / 2;
        if (c < r[mid].lo) hi = mid;
        else if (c > r[mid].hi) lo = mid + 1;
        else return true;
    }
    return false;
}

#define COUNT(x) (sizeof x / sizeof *x)
bool u_is_letter_or_mark(uint32_t c) { return in_ranges(U_LETTER_MARK, COUNT(U_LETTER_MARK), c); }
bool u_is_space(uint32_t c) { return in_ranges(U_SPACE, COUNT(U_SPACE), c); }
bool u_is_printable(uint32_t c) { return in_ranges(U_PRINTABLE, COUNT(U_PRINTABLE), c); }

static int combining(uint32_t c) {
    size_t lo = 0, hi = COUNT(U_CLASS);
    while (lo < hi) {
        size_t mid = (lo + hi) / 2;
        if (c < U_CLASS[mid].c) hi = mid;
        else if (c > U_CLASS[mid].c) lo = mid + 1;
        else return U_CLASS[mid].ccc;
    }
    return 0;
}

typedef struct { uint32_t *at; size_t n, cap; Arena *a; } Points;

static void point(Points *p, uint32_t c) {
    if (p->n == p->cap) {
        size_t cap = p->cap ? p->cap * 2 : 256;
        p->at = grow_array(p->a, p->at, p->n * sizeof *p->at, cap * sizeof *p->at);
        p->cap = cap;
    }
    p->at[p->n++] = c;
}

static void decompose(Points *out, uint32_t c) {
    if (c >= 0xAC00 && c <= 0xD7A3) {
        uint32_t s = c - 0xAC00;
        point(out, 0x1100 + s / 588);
        point(out, 0x1161 + s % 588 / 28);
        if (s % 28) point(out, 0x11A7 + s % 28);
        return;
    }
    size_t lo = 0, hi = COUNT(U_DECOMP);
    while (lo < hi) {
        size_t mid = (lo + hi) / 2;
        if (c < U_DECOMP[mid].c) hi = mid;
        else if (c > U_DECOMP[mid].c) lo = mid + 1;
        else {
            decompose(out, U_DECOMP[mid].one);
            if (U_DECOMP[mid].two) decompose(out, U_DECOMP[mid].two);
            return;
        }
    }
    point(out, c);
}

static uint32_t composed(uint32_t one, uint32_t two) {
    if (one >= 0x1100 && one <= 0x1112 && two >= 0x1161 && two <= 0x1175)
        return 0xAC00 + ((one - 0x1100) * 21 + (two - 0x1161)) * 28;
    if (one >= 0xAC00 && one <= 0xD7A3 && (one - 0xAC00) % 28 == 0 && two > 0x11A7 && two <= 0x11C2)
        return one + (two - 0x11A7);
    size_t lo = 0, hi = COUNT(U_COMP);
    while (lo < hi) {
        size_t mid = (lo + hi) / 2;
        const UComp *m = &U_COMP[mid];
        if (one < m->one || (one == m->one && two < m->two)) hi = mid;
        else if (one > m->one || two > m->two) lo = mid + 1;
        else return m->c;
    }
    return 0;
}

uint32_t *u_nfc(Arena *a, const uint32_t *in, size_t n, size_t *out_n) {
    Points d = {.a = a};
    for (size_t i = 0; i < n; i++) decompose(&d, in[i]);
    for (size_t i = 1; i < d.n; i++) {          /* اعراب اپنی مقرر ترتیب میں */
        int c = combining(d.at[i]);
        if (!c) continue;
        uint32_t moving = d.at[i];
        size_t j = i;
        for (; j && combining(d.at[j - 1]) > c; j--) d.at[j] = d.at[j - 1];
        d.at[j] = moving;
    }
    uint32_t *out = arena_alloc(a, (d.n + 1) * sizeof *out);
    size_t m = 0, starter = (size_t)-1;
    int last = 0;
    for (size_t i = 0; i < d.n; i++) {
        uint32_t c = d.at[i];
        int k = combining(c);
        uint32_t joined = 0;
        if (starter != (size_t)-1 && (m == starter + 1 || (last < k && last != 0)))
            joined = composed(out[starter], c);
        if (joined) { out[starter] = joined; continue; }
        if (!k) starter = m;
        last = k;
        out[m++] = c;
    }
    *out_n = m;
    return out;
}

const char *error_text(Arena *a, const Error *e) {
    return arena_printf(a, "سطر %d، ٹکڑا %d: «%s» %s", e->line, e->piece, e->text, e->message);
}

typedef struct { Error e; int at; } Sorted;
static int error_order(const void *x, const void *y) {
    const Sorted *one = x, *two = y;
    if (one->e.line != two->e.line) return one->e.line - two->e.line;
    if (one->e.piece != two->e.piece) return one->e.piece - two->e.piece;
    return one->at - two->at;
}

void sort_errors(Error *errors, int n) {
    if (n < 2) return;
    Sorted *s = xrealloc(NULL, (size_t)n * sizeof *s);              /* qsort کے بیچ کوئی چھلانگ نہیں */
    for (int i = 0; i < n; i++) s[i] = (Sorted){errors[i], i};
    qsort(s, (size_t)n, sizeof *s, error_order);
    for (int i = 0; i < n; i++) errors[i] = s[i].e;
    free(s);
}
