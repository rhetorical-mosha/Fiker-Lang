/* ہر سطر کا جواب، دلیل یا ایرر دکھانا (output.py) */
#ifndef FIKER_OUTPUT_H
#define FIKER_OUTPUT_H
#include <stdbool.h>
#include <stddef.h>

int out_run(const char *path);          /* فائل کا جواب اور صفحہ */
int out_interactive(void);

/* hand.c کے لیے */
void out_answers(const char *source, size_t len, int first);    /* first سے نیچے والی سطروں کا جواب، «سوال 1» سے گن کر */
void out_fresh(void);                   /* نیا پروگرام: پچھلے کی ساری چیزیں چھوڑ دیں */
bool out_valid_utf8(const char *s, size_t len);
char *out_stripped(char *s, size_t n);  /* دونوں طرف کی خالی جگہ نکال کر، وہیں */
#endif
