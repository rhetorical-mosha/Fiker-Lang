/* سطر بہ سطر فیصلہ: kernel.py کا Judge اور جواب کے لفظ، Kernel کا ایک ہی struct */
#ifndef FIKER_JUDGE_H
#define FIKER_JUDGE_H
#include "example.h"
#include "zeroone.h"

typedef enum { A_NONE, A_PROVED, A_REFUSED, A_YES, A_NO, A_UNKNOWN, A_LATER, A_FOUND } Answer;
extern const char *const ANSWER_TEXT[];

typedef struct {
    int line;
    Role role;
    Term **facts;
    int nfacts;
    Answer answer;
    const Proof *proof;
    const World *world;
    Strs notes;
    Term *general;
    const char *modality;           /* parser والی لکھائی، یا "" */
    const char *limit;              /* «حد لگی: …»، صرف «معلوم نہیں» اور «ابھی طے نہیں» کے ساتھ */
} Verdict;

/* «2 + 3 ؟» کا جواب */
typedef struct {
    int line;
    const char *written;
    const char *text, *approx;      /* approx خالی ہو سکتا ہے */
    bool words;                     /* نوعوں کے لفظ (ما، أيّ): صفحے پر دائیں سے بائیں، جنس پہلے */
} Value;

typedef struct { int line; const Ints *on; } Based;
typedef struct { Name *word; Name **parts; int n; } Genus;
typedef struct { const Meaning *m; } LinePtr;

typedef struct Judge {
    Calc calc;                      /* حساب، اس پروگرام کی اکائیوں کے ساتھ */
    const Elaborated *el;
    VEC(Verdict) verdicts;
    VEC(Error) errors;
    VEC(const Meaning *) lines;
    LineFacts facts, closed, possible, open, assumed, pending, unsure, waiting;
    IntVec broken, dropped, modelled;
    VEC(Based) based;
    ProofList unfolded;
    World *model;
    bool modelling, clashing, concluded, has_places;
    const Meaning *now;
    Senses meanings;
    RiskVec *risks;                 /* سطر کے نمبر سے */
    int nlines_max;
    Map seen, zeros, units;
    VEC(Genus) genus;
    VEC(Name *) differences;
    VEC(Library *) libs;
    bool libs_loaded;
    Strs unattached;
    VEC(Value) values;
} Judge;

void ju_init(Judge *j, const Elaborated *el);
void ju_run(Judge *j);
const char *ju_modality_word(const char *modality);       /* «ضروری»، «ہمیشہ»، «ممکن» */

/* اندرونی، judge.c اور answers.c کے لیے */
typedef struct { bool ok; Term *node; bool denied; } Statement;
Verdict ju_verdict(Judge *j, const Meaning *m, Answer answer);
void ju_note(Verdict *v, const char *note);
void ju_error(Judge *j, int line, const char *message);
const Proof *ju_decide_proof(Judge *j, const LineFacts *lines, Term *goal);
Finding ju_decide(Judge *j, const LineFacts *lines, Term *goal, const long long *limits, int nlimits, bool clashing);
Finding ju_look(Judge *j, const LineFacts *lines, Term *goal);
const Ints *ju_bases(Judge *j, const int *lines, int n);
const char *ju_modality_of(Judge *j, const Ints *lines);
void ju_add_dropped(Judge *j, int line, Strs *out);
const char *ju_hints(Judge *j, int line, Term *fact, const LineFacts *above);
const Ints *ju_needed(Judge *j, const LineFacts *above, const LineFacts *extra, Term *fact);
const char *ju_waits_on_possible(Judge *j, const LineFacts *above, Term *fact);
Statement ju_statement_of(Judge *j, Term *fact);
bool ju_has_words(Judge *j, Term *node);
Worth ju_value_of(Judge *j, Term *term);                    /* TRAP_MIXED, NOANSWER, UNDECIDED */
Worth ju_total(Judge *j, const Worth *group, Name **genus); /* measure میں گنتی */
TermVec ju_count_overlap(Judge *j, Name *const *kinds, int n);
Term *ju_name_kinds(Judge *j, NameSet parts);
Term *ju_measure_term(Judge *j, const Worth *measure, Name *prefer);
Name *ju_preferred(Term *term);
const char *ju_shown(Judge *j, const Worth *found, Name *prefer);
const Genus *ju_genus_of(const Judge *j, const Name *word);  /* تعریف کی جنس اور فصلیں، نہ ہو تو NULL */
bool ju_is_a(Judge *j, Name *one, Name *two);               /* ہر one، two ہے */
const Proof *ju_all_of(Judge *j, const TermVec *facts);
Branch *ju_gathered(Judge *j, const LineFacts *lines, Term *const *things, int n);
Branch *ju_settled(Judge *j, const LineFacts *lines, Term *const *things, int n);
Term *ju_light(Branch *b, Term *thing);
int ju_answers(Judge *j, const LineFacts *lines, Term *asked, TermVec *out);    /* -1: پتا نہیں */
bool ju_example(Judge *j, const LineFacts *lines, Term *goal, bool strict, TMap *given, World **world);
LineFacts ju_base(Judge *j, const LineFacts *lines);
LineFacts ju_copy_lines(const LineFacts *lines);
LineFacts ju_merge(const LineFacts *one, const LineFacts *two);
void ju_del(LineFacts *lines, int line);

/* libs.c */
void ju_load_libraries(Judge *j);

/* answers.c */
const char *ju_because(Judge *j, const Meaning *m, const LineFacts *lines, const Proof *proof);
Verdict ju_question(Judge *j, const Meaning *m);
Verdict ju_ask(Judge *j, const Meaning *m);
Verdict ju_what(Judge *j, const Meaning *m);                /* ما */
Verdict ju_which(Judge *j, const Meaning *m);               /* أيّ */
void ju_why(Verdict *v);                                    /* لِمَ: سوال کے جواب پر وجہ */
const char *ju_later(Judge *j, int line, Term *fact, const LineFacts *above);

/* display.c */
const char *ds_text(Arena *a, Term *fact, const TMap *named);
void ds_witness_letters(Arena *a, Term *const *facts, int n, TMap *out);
const char *ds_picture(Arena *a, const World *world, Term *goal, const TermVec *facts);
typedef struct { const char *fact, *why; } ProofRow;
typedef VEC(ProofRow) ProofRows;
void ds_proof_rows(Arena *a, const Proof *proof, ProofRows *out);
const char *ds_few(Arena *a, const Strs *items);
#endif
