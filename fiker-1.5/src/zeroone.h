/* 1 اور 0 کا حساب: سطریں ایک ساتھ سچ ہو سکتی ہیں یا نہیں */
#ifndef FIKER_ZEROONE_H
#define FIKER_ZEROONE_H
#include "poly.h"

typedef struct { Surd factor; Name *base; } Unit;      /* «متر = 100 × سنم» */

typedef struct {
    bool sure;              /* ہر سطر حساب کی پہنچ میں تھی */
    bool multiply;          /* حرف ضرب حرف بھی دیکھنا ہے */
    const Map *units;       /* اکائی کا نام → Unit */
    Map *seen;              /* جو موازنے پہلے دیکھے جا چکے، پورے پروگرام کے لیے (قیمت: 1 سچ، 2 جھوٹ) */
    long spare, left;
} ZeroOne;

extern Arena seen_arena;
void zo_init(ZeroOne *z, const Map *units, Map *seen, bool multiply);
/* سطریں ایک ساتھ پوری نہ ہو سکیں تو true اور ان کے نمبر held میں */
bool zo_is_zero(ZeroOne *z, const LineFacts *lines, IntVec *out);
#endif
