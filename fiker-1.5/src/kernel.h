/* Kernel کا ثبوت والا حصہ: kernel.py کے وہی فنکشن، وہی ترتیب۔ */
#ifndef FIKER_KERNEL_H
#define FIKER_KERNEL_H
#include "core.h"
#include "elaborator.h"

typedef enum { TV_FALSE, TV_TRUE, TV_UNKNOWN } Tri;

/* ---------------- حساب کرنے والا (arith.c) */
typedef struct Calc Calc;
Term *ar_calc(Calc *c, Term *term);                         /* جواب نہ ہو تو NULL */
Tri ar_less(Calc *c, Term *small, Term *big);
bool ar_measure(Calc *c, Term *term, Term **amount, Term **dims);   /* خالی عدد ہو تو dims = NULL */

/* ---------------- shape.c */
static inline bool is_term(const Term *t) {
    return t->tag >= X_VARIABLE ? t->tag <= X_WITNESS : false;
}
static inline bool is_counted(const Term *t) {
    return t->tag == X_ARITHMETIC || t->tag == X_NEGATIVE || t->tag == X_ROOT || t->tag == X_PI || t->tag == X_LISTED;
}
static inline bool is_fact(const Term *t) {
    return t->tag == X_FORALL || t->tag == X_NAND || t->tag == X_HOLDS || t->tag == X_SAME;
}
static inline bool x_nand2(const Term *t) { return t->tag == X_NAND && t->n == 2; }
static inline bool x_either(const Term *t) { return t->tag == X_NAND && t->flag; }
Term *zero_term(void);
Term *novar(void);
Term *x_bound(int index);
Term *x_same(Term *one, Term *two);
Term *x_every(Term *body);                                  /* بغیر حرف والا «ہر» */

typedef struct { TermVec used; int next; } Spare;
void spare_init(Spare *s, Arena *a, Term *const *nodes, int n);
Term *spare_next(Spare *s);
Term *sh_gate(Term *left, Term *right, bool either);
typedef Term *(*SwapFn)(void *ctx, Term *part, int depth);
Term *sh_change(Term *node, SwapFn swap, void *ctx, int depth);
typedef struct { Term *t; int depth; } Part;
typedef VEC(Part) PartVec;
void sh_inside(Arena *a, Term *node, PartVec *out);         /* out کے آخر میں جوڑتا ہے */
void sh_things_in(Arena *a, Term *fact, TermVec *out);
Term *sh_nameless(Term *node);
Term *sh_put(Term *body, Term *term);
Term *sh_every(Term *variable, Term *fact);
Term *sh_replace(Term *node, Term *old, Term *new_);
void sh_variables(Arena *a, Term *node, TermVec *out);      /* دہرائے بغیر */
bool sh_whole(Term *node);
bool sh_has_counted(Term *node);
int tv_index(const TermVec *v, const Term *t);              /* x_is سے، نہ ہو تو -1 */

/* ---------------- لائبریریاں اور ثبوت */
typedef struct Library Library;
typedef struct { const char *library, *title; Term *fact; } Given;

typedef enum {
    RL_LINE, RL_SUPPOSE, RL_ONE, RL_RESULT, RL_ABSURD, RL_IF, RL_EVERY, RL_EQUAL, RL_SELF, RL_GATE, RL_WITNESS,
    RL_SOME, RL_THING, RL_OR, RL_CASES, RL_SUM, RL_LAW
} Rule;
extern const char *const RULE_TEXT[];

typedef struct {
    Term *fact;
    Rule rule;
    int nuses;
    int *uses;
    int line;                   /* RL_LINE */
    Term *term;                 /* ONE, EVERY, SOME */
    const Given *given;         /* LAW */
    const char *note;           /* "" ہو سکتا ہے */
    bool quiet;
} Step;
typedef VEC(Step) StepVec;

/* سطر → باتیں، داخل ہونے کی ترتیب */
typedef struct { int line, n; Term **facts; } LineRow;
typedef VEC(LineRow) LineFacts;
const LineRow *lf_get(const LineFacts *lines, int line);
void lf_set(Arena *a, LineFacts *lines, int line, Term *const *facts, int n);
TermVec lf_all(Arena *a, const LineFacts *lines);

typedef struct { Step *steps; int nsteps; int *lines; int nlines; } Proof;

/* ---------------- check.c */
bool ck_is_number(Term *t, Calc *calc);
Term *ck_bare(Term *t);
bool ck_measure(Term *t, Calc *calc, Term **amount, Term **dims);
bool ck_measures(Term *one, Term *two, Calc *calc, Term **x, Term **y);
bool ck_by_sum(Calc *calc, Term *fact);
bool ck_exchanged(Term *one, Term *two, Term *left, Term *right);
Proof *ck_check(const LineFacts *lines, Term *goal, const StepVec *steps, Calc *calc, Library *const *libs, int nlibs);

/* ---------------- world.c */
typedef struct {
    TermVec things;
    TMap names;                 /* نام → چیز */
    TMap facts;                 /* Holds(نام، چیزیں) → Tri */
    Tri unsaid;
    Term *missing;
    long long left;
    Calc *calc;
} World;
World *wd_new(Arena *a, Calc *calc, long long left);
Tri wd_truth(Term *node, World *w);
Term *wd_value_of(Term *term, World *w);                    /* «ہر» کے باہر والی چیز */
World *wd_small_world(const TermVec *facts, long long limit, Calc *calc, const int *more, int nmore);
bool wd_fill(const TermVec *facts, World *w);
World *wd_copy(const World *w, Arena *a);

/* ---------------- branch.c اور search.c */
typedef struct Search Search;
typedef struct Branch Branch;
typedef struct { Term *fact; int step, size, nparts; Term **parts; bool mirrored; } Law;
typedef struct { Term *heavy, *light; int why, turn; } Equal;
typedef VEC(int) PathSteps;
typedef struct { Term *fact; int why; } Move;
typedef VEC(Move) PathVec;

struct Branch {
    Search *search;
    TMap known;                 /* بات → قدم */
    TermVec new_;
    int head;
    TMap gates;                 /* بات → قدم */
    TMap used;
    TMap wait;                  /* بات → List (گیٹ) */
    List *laws;                 /* Law* */
    TMap short_;                /* (سچ/جھوٹ، نام) → List (بات) */
    TMap equal;                 /* بھاری → Equal* */
    TMap things;
    TMap tried;
    TMap helped;
};

Branch *br_new(Search *s);
Branch *br_copy(const Branch *b);
void br_learn(Branch *b, Term *fact, int at);
void br_read(Branch *b, const LineFacts *lines);
int br_apart(Branch *b, Term *fact);                        /* -1: معلوم نہیں */
void br_lighter(Branch *b, Term *fact, PathVec *path);
Term *br_lightest(Branch *b, Term *fact);
int br_find(Branch *b, Term *goal);
int br_ready(Branch *b, Term *node);
void br_study(Branch *b);
void br_settle(Branch *b, Term *goal);
void br_meet(Branch *b, Term *node);
bool br_compares(Term *fact);
bool br_literal(Term *fact, bool *positive, Name **name);

struct Search {
    long long left;
    bool first_round;           /* کون سی حد لگی، پیغام کے لیے */
    Calc *calc;
    Library **libs;
    int nlibs;
    bool strict, denying;
    TMap plain;                 /* لائبریریوں کے وہ قدم جو کسی بات پر کھڑے نہیں */
    TMap answers;               /* حساب → Answered* */
    int turns;
    StepVec steps;
    VEC(Ints *) needs;
    Term *goal;
    const LineFacts *lines;
    Spare spare;
    TMap written;
};

void se_init(Search *s, const LineFacts *lines, Term *goal, long long limit, Calc *calc, Library *const *libs, int n);
void se_spend(Search *s);
int se_write(Search *s, Rule rule, Term *fact, const int *uses, int n, const Step *extra, int without);
int se_step(Search *s, Rule rule, Term *fact, int n, int a, int b, int c);     /* بغیر extra */
typedef struct { Term *part, *number; int why; } Summed;
typedef VEC(Summed) SummedVec;
void se_sums(Search *s, Term *fact, SummedVec *out);
int se_suppose(Search *s, Term *fact, const Ints *because);
StepVec *se_run(Search *s);
bool se_help(Search *s, Branch *b, Term *goal);
bool se_contradiction(const LineFacts *lines, Calc *calc, Library *const *libs, int nlibs, Term *const *things,
                      int nthings, IntVec *out);
StepVec se_trim(const StepVec *steps, int last);
typedef struct { int line; const Proof *proof; } LineProof;
typedef VEC(LineProof) ProofList;
StepVec se_expand(const StepVec *steps, const ProofList *proofs);

/* ---------------- لائبریری کا دروازہ */
typedef struct { Search *search; Library *library; Calc *calc; Branch *branch; TMap *plain; } Book;
typedef struct { Term *fact; int step; } KnownFact;
struct Library {
    const char *name;
    Map laws;                                               /* نام → Given* */
    void (*help)(Book *book, const TMap *known, Term *goal, IntVec *out);
    const char *(*reason)(Term *const *facts, int n, bool every);
    Map words;                                              /* لفظ → فریقوں کی تعداد */
    void (*begin)(void);
    const char *(*make_law)(const char *name);              /* مانگنے پر بننے والا قانون (قوت n)؛ خالی ہو سکتا ہے */
};
const Given *lib_law(Library *lib, const char *name);       /* نہ ہو تو make_law سے */
Term *bk_fact(Book *bk, int at);
Term *bk_lightest(Book *bk, Term *fact);
int bk_write(Book *bk, Rule rule, Term *fact, const int *uses, int n, const Step *extra, const char *note, int without);
int bk_law(Book *bk, const char *name, Term *const *things, int n);
int bk_sum(Book *bk, Term *fact, const char *note);
int bk_same(Book *bk, Term *term);
int bk_equal(Book *bk, int why, int before, Term *fact, const char *note);
int bk_result(Book *bk, int at, const int *known, int n, const char *note);
int bk_suppose(Book *bk, Term *fact);
int bk_when(Book *bk, int supposed, int at, const char *note, bool either);
int bk_absurd(Book *bk, int supposed, int one, int two, const char *note);
int bk_both(Book *bk, int one, int two);

/* ---------------- finding.c */
typedef struct { Proof *proof; World *world; bool sums; } Finding;
Finding fd_decide(const LineFacts *lines, Term *goal, const long long *limits, int nlimits, bool clashing, Calc *calc,
                  Library *const *libs, int nlibs, bool provable);
bool fd_counts(Term *part);
Term *fd_count_in(Term *fact, Calc *calc);
bool fd_all_true(const TermVec *facts, const World *w);
bool fd_two_numbers_met(const World *w, Calc *calc);
LineFacts fd_related(Arena *a, const LineFacts *lines, Term *goal);
void fd_marks_in(Term *const *facts, int n, TMap *out);
extern Term *SAME_MARK_TERM(void);
#endif

#ifndef FIKER_FORMS_H
#define FIKER_FORMS_H
/* ---------------- forms.c: شکل، ضرب، اور دنیا کی ضرورت */
typedef struct { const char *figure, *mood; int first, second; } Figure;
typedef enum { FORM_ALL, FORM_NONE, FORM_SOME, FORM_NOT_ALL } Form;
typedef struct { bool ok; Form form; Term *subject; Name *predicate; } Simple;
Term *fm_plain(Form form, Name *one, Name *two);
Simple fm_simple(Term *fact);
bool fm_figure_of(const Proof *proof, Figure *out);
const char *numbers_text(Arena *a, const int *lines, int n);      /* «1، 2 اور 5» */
Term *fm_exists(Name *kind);
Term *fm_said_of_measure(Term *const *facts, int n);
bool fm_logic_only(Term *fact);
bool fm_never_true(const TermVec *facts, World **world);
#endif
