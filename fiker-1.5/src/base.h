/* بنیادی اوزار: میموری، لکھائی، فہرست اور جدول۔ */
#ifndef FIKER_BASE_H
#define FIKER_BASE_H
#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ---------------- میموری: ایک ساتھ لیتے ہیں اور ایک ساتھ چھوڑتے ہیں */
typedef struct Block Block;
typedef struct { Block *head; size_t used; } Arena;
typedef struct { Block *head; size_t used; } Mark;
void *arena_alloc(Arena *a, size_t n);              /* صفر سے بھری ہوئی */
void arena_reset(Arena *a);
Mark arena_mark(Arena *a);
void arena_release(Arena *a, Mark mark);            /* mark کے بعد لی ہوئی سب چھوڑ دیتا ہے */
char *arena_strn(Arena *a, const char *s, size_t n);
char *arena_printf(Arena *a, const char *format, ...) __attribute__((format(printf, 2, 3)));
extern Arena keep;                                  /* پروگرام ختم ہونے تک رہنے والی چیزیں */
void *xrealloc(void *p, size_t n);
void *grow_array(Arena *a, void *p, size_t had, size_t want);      /* a ہو تو arena میں بڑھاتا ہے، ورنہ heap میں */
void base_no_memory(void) __attribute__((noreturn));
extern size_t base_total, base_limit;               /* arenas میں لی ہوئی میموری اور اس کی حد */
extern void (*base_memory_hook)(void);              /* میموری ختم ہو تو پہلے یہ */

/* ---------------- لکھائی */
typedef struct { char *s; size_t len, cap; Arena *a; } Str;   /* a ہو تو جگہ اسی arena سے، تاکہ چھلانگ پر نہ کھوئے */
void str_free(Str *b);
void str_add(Str *b, const char *s);
void str_addn(Str *b, const char *s, size_t n);
void str_char(Str *b, uint32_t c);                  /* ایک حرف UTF-8 میں */
void str_printf(Str *b, const char *format, ...) __attribute__((format(printf, 2, 3)));
const char *str_done(Str *b, Arena *a);             /* arena میں نقل، اور b خالی */

/* ---------------- فہرست */
typedef struct { void **at; int n, cap; Arena *a; } Vec;
void vec_push(Vec *v, void *item);
void vec_free(Vec *v);

/* ---------------- جدول: لکھے ہوئے لفظ سے قیمت، داخل ہونے کی ترتیب محفوظ */
typedef struct { const char *key; void *value; } Entry;
typedef struct { Entry *entries; int n, cap; int *slots; int nslots; Arena *a; } Map;
void *map_get(const Map *m, const char *key);
int map_index(const Map *m, const char *key);       /* نہ ہو تو -1 */
void map_put(Map *m, const char *key, void *value);
void map_free(Map *m);
const char *intern(const char *s);                  /* ایک جیسی لکھائی کا ایک ہی پتا */
const char *internn(const char *s, size_t n);

/* ---------------- UTF-8 اور یونیکوڈ */
int utf8_get(const char *s, size_t len, uint32_t *c);   /* کتنے بائٹ پڑھے، خراب ہو تو 0 */
int utf8_len(const char *s);                            /* کتنے حرف */
bool u_is_letter_or_mark(uint32_t c);
bool u_is_space(uint32_t c);
bool u_is_printable(uint32_t c);
uint32_t *u_nfc(Arena *a, const uint32_t *in, size_t n, size_t *out_n);

/* ---------------- لکھی ہوئی عبارت کی غلطی */
typedef struct { const char *message, *text; int line, column, piece; } Error;
const char *error_text(Arena *a, const Error *e);   /* سطر 3، ٹکڑا 2: «…» … */
void fiker_die(const char *why) __attribute__((noreturn));

void sort_errors(Error *errors, int n);             /* سطر اور ٹکڑے سے، برابر ہوں تو ترتیب وہی رہتی ہے */
#endif
