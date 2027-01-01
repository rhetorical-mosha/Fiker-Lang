/* چند عدد آزما کر مثال (kernel.py) */
#ifndef FIKER_EXAMPLE_H
#define FIKER_EXAMPLE_H
#include "words.h"

typedef struct { Name *name; Term *body, *gates[2]; } Sense;      /* حساب والی تعریف: نام، مطلب، دو گیٹ */
typedef VEC(Sense) Senses;
const Sense *ex_sense(const Senses *s, const Name *name);

Term *ex_core(Term *fact);                                  /* «ہر» ہٹا کر */
bool ex_whole_fact(Term *fact);                             /* اس میں «ہر» نہیں */
Term *ex_opened(Term *fact);                                /* «ہر» والے حرف عام حرف */
Term *ex_unfold(Term *node, const Senses *meanings);
/* نہ ملے تو false۔ given: حرف → عدد (held میں) */
bool ex_example(const LineFacts *lines, Term *goal, const Senses *meanings, bool strict, Calc *calc, TMap *given,
                World **world);
Term *ex_world_value(Term *term, World *world, Calc *calc);
bool ex_true_in(World *world, Term *fact, Calc *calc);
#endif
