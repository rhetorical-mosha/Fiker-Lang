/* Kernel کے بنیادی اوزار: غلطی کے جال، گہرائی، حدیں، فہرست اور باتوں والے جدول۔ */
#ifndef FIKER_CORE_H
#define FIKER_CORE_H
#include <setjmp.h>
#include <limits.h>
#include "term.h"

extern Arena held;          /* سطر کے فیصلے، ثبوت، مثالیں: Report بن جانے تک */
extern Arena scratch;       /* تلاش کی عارضی چیزیں */

/* ---------------- حدیں۔ 0 کا مطلب «کوئی حد نہیں» */
#define LIMIT_LIST(X) \
    X(digits, 0) X(roots, 0) X(pi_power, 0) X(power_bits, 0) X(poly_degree, 0) X(poly_terms, 200) \
    X(factor_trial, 10000) X(factor_rest, 1000000000000LL) X(search_first, 20000) X(search_last, 100000) \
    X(example_tries, 2000) X(things, 12) X(zo_steps, 4000) X(zo_parts, 3000) X(zo_product, 400) X(zo_same, 2000) \
    X(zo_rounds, 500) X(rows, 400) X(multiply_rounds, 6) X(multiply_pairs, 12) X(al_rows, 300) X(al_paired, 6) \
    X(solve_rounds, 30) X(depth, 100000) X(parse_depth, 150) X(piece_marks, 4096) X(memory, 0)
struct Limits {
#define X(name, start) long long name;
    LIMIT_LIST(X)
#undef X
};
extern struct Limits g_limits;
typedef enum {
    LIM_NONE, LIM_DIGITS, LIM_ROOTS, LIM_PI, LIM_POWER, LIM_POLY_DEGREE, LIM_POLY_TERMS, LIM_FACTOR, LIM_SEARCH,
    LIM_EXAMPLE, LIM_ZO, LIM_ROWS, LIM_MULTIPLY, LIM_ALGEBRA, LIM_SOLVE, LIM_DEPTH, LIM_MEMORY, LIM_COUNT
} LimitId;
bool lim_set(const char *name, long long value);
bool lim_load(const char *path, Str *wrong);
void lim_hit(LimitId id);               /* اس سطر میں یہ حد لگی */
void lim_clear(void);
const char *lim_note(void);             /* «حد لگی: نام = عدد» یا NULL */
const char *with_note(Arena *a, const char *message);   /* غلطی کے ساتھ وہی نوٹ، حد سے اوپر کی جگہ میں */

/* ---------------- غلطی کے جال (Python کی exceptions) */
typedef enum {
    TRAP_TIRED = 1, TRAP_CLASH = 2, TRAP_REFUSED = 4, TRAP_NOANSWER = 8, TRAP_MIXED = 16, TRAP_UNDECIDED = 32,
    TRAP_OUTSIDE = 64, TRAP_TOOMANY = 128, TRAP_STUCK = 256, TRAP_DEPTH = 512, TRAP_LIMIT = 1024,
    TRAP_LIBRARY = 2048,
    TRAP_MEMORY = 4096          /* میموری سچ مچ ختم: صرف TRAP_LIMIT مانگنے والے (پورے کام والے) جال پکڑتے ہیں */
} TrapKind;
typedef struct Trap {
    jmp_buf jump;
    unsigned catches;
    struct Trap *outer;
    TrapKind kind;
    const char *message;
    LimitId limit;
    int clash[2];
} Trap;
extern Trap *g_trap;
void trap_push(Trap *t, unsigned catches);
void trap_pop(Trap *t);
_Noreturn void trap_raise(TrapKind kind, const char *message);
_Noreturn void trap_again(const Trap *caught);          /* پکڑی ہوئی غلطی باہر والے جال کو */
_Noreturn void trap_limit(LimitId id);
void trap_pass_memory(const Trap *caught);              /* اندرونی جال میموری کی حد کو «معلوم نہیں» نہ بنائے */
_Noreturn void trap_clash(int one, int two);
#define TRY(t, mask) (trap_push(&(t), (mask)), setjmp((t).jump) == 0)

/* ---------------- گہرائی */
extern char *g_stack_floor;
#define DEEP() do { if ((char *)__builtin_frame_address(0) < g_stack_floor) trap_limit(LIM_DEPTH); } while (0)
void run_deep(void (*work)(void *), void *ctx);         /* بڑی، الگ stack پر */

/* ---------------- فہرست */
void vec_grow(Arena *a, void **at, int *cap, size_t width);
#define VEC(T) struct { T *at; int n, cap; }
#define PUSH(a, v, x) do { \
    if ((v).n == (v).cap) vec_grow((a), (void **)&(v).at, &(v).cap, sizeof *(v).at); \
    (v).at[(v).n++] = (x); } while (0)
typedef VEC(Term *) TermVec;
typedef VEC(int) IntVec;
typedef VEC(const char *) Strs;

/* ایسی فہرست جو بننے کے بعد نہیں بدلتی */
typedef struct { int n; int at[]; } Ints;
typedef struct { int n; void *at[]; } List;
Ints *ints_new(Arena *a, int n);
Ints *ints_one(Arena *a, int value);
Ints *ints_union(Arena *a, const Ints *one, const Ints *two);      /* ترتیب دیے ہوئے، بغیر دہرائے */
Ints *ints_without(Arena *a, const Ints *one, int value);
bool ints_has(const Ints *one, int value);
List *list_push(Arena *a, const List *old, void *item);

void stable_sort(void *base, size_t n, size_t width, int (*cmp)(const void *, const void *, void *), void *ctx);

/* ---------------- باتوں سے قیمت، داخل ہونے کی ترتیب (Python کا dict) */
typedef struct { Term *key; void *val; bool gone; } TEntry;
typedef struct { TEntry *e; int n, cap, live; int *slot; int nslot; Arena *a; } TMap;
void tm_init(TMap *m, Arena *a);
void *tm_get(const TMap *m, const Term *key);
bool tm_has(const TMap *m, const Term *key);
int tm_index(const TMap *m, const Term *key);
void tm_put(TMap *m, Term *key, void *val);
void tm_add(TMap *m, Term *key);                        /* set */
void tm_del(TMap *m, const Term *key);
TMap tm_copy(const TMap *m, Arena *a);
TermVec tm_keys(const TMap *m, Arena *a);
#define TM_EACH(m, i) for (int i = 0; i < (m).n; i++) if (!(m).e[i].gone)
#define INT_VAL(x) ((void *)(intptr_t)((x) + 1))       /* NULL کا مطلب «نہیں» */
#define VAL_INT(p) ((int)(intptr_t)(p) - 1)

Term *x_tuple(const char *tag, int n, Term *const *kids);       /* کئی باتوں کی ایک چابی */
Term *x_tag(const char *tag, Name *name);
#endif
