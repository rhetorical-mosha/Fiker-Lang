/* سطریں ترتیب سے پڑھتا ہے (kernel.py کا Judge)۔ لائبریریاں libs.c میں، جواب کے لفظ answers.c میں ہیں۔ */
#include "judge.h"

const char *const ANSWER_TEXT[] = {"", "ثابت", "رد", "ہاں", "نہیں", "معلوم نہیں", "ابھی طے نہیں", "قیمت"};

#define NECESSARY "ضروري"
#define ALWAYS "داءم"
#define POSSIBLE "ممكن"
#define CLUE 0                  /* اشارے والی سطر کا نمبر، اصل سطریں 1 سے */

const char *ju_modality_word(const char *m) {
    if (!m || !*m) return "";
    return !strcmp(m, NECESSARY) ? "ضروری" : !strcmp(m, ALWAYS) ? "ہمیشہ" : !strcmp(m, POSSIBLE) ? "ممکن" : "";
}

/* ---------------- سطروں کی فہرستیں */
static bool iv_has(const IntVec *v, int x) {
    for (int i = 0; i < v->n; i++)
        if (v->at[i] == x) return true;
    return false;
}

static void iv_add(IntVec *v, int x) {
    if (!iv_has(v, x)) PUSH(&held, *v, x);
}

LineFacts ju_copy_lines(const LineFacts *lines) {
    LineFacts out = {0};
    for (int i = 0; i < lines->n; i++) PUSH(&held, out, lines->at[i]);
    return out;
}

/* {**one, **two} */
LineFacts ju_merge(const LineFacts *one, const LineFacts *two) {
    LineFacts out = ju_copy_lines(one);
    for (int i = 0; i < two->n; i++) lf_set(&held, &out, two->at[i].line, two->at[i].facts, two->at[i].n);
    return out;
}

void ju_del(LineFacts *lines, int line) {
    int k = 0;
    for (int i = 0; i < lines->n; i++)
        if (lines->at[i].line != line) lines->at[k++] = lines->at[i];
    lines->n = k;
}

static void one_fact(LineFacts *lines, int line, Term *fact) { lf_set(&held, lines, line, &fact, 1); }

static Term *fact_of(const Judge *j, int line) { return lf_get(&j->facts, line)->facts[0]; }

/* لائبریریوں کے اپنے لفظ (جیومیٹری) اس ورژن میں نہیں، اس لیے speaking ہمیشہ خالی ہے */

static const Ints *based_on(const Judge *j, int line) {
    for (int i = 0; i < j->based.n; i++)
        if (j->based.at[i].line == line) return j->based.at[i].on;
    return NULL;
}

static void set_based(Judge *j, int line, const Ints *on) {
    for (int i = 0; i < j->based.n; i++)
        if (j->based.at[i].line == line) { j->based.at[i].on = on; return; }
    Based b = {line, on};
    PUSH(&held, j->based, b);
}

/* نتیجوں کی جگہ وہ اصل سطریں جن پر وہ کھڑے ہیں */
const Ints *ju_bases(Judge *j, const int *lines, int n) {
    const Ints *out = ints_new(&held, 0);
    for (int i = 0; i < n; i++) {
        const Ints *on = based_on(j, lines[i]);
        out = ints_union(&held, out, on ? on : ints_one(&held, lines[i]));
    }
    return out;
}

static const char *nums(const Ints *lines) { return numbers_text(&held, lines->at, lines->n); }

const char *ju_modality_of(Judge *j, const Ints *lines) {
    bool necessary = false, always = false, other = false;
    for (int i = 0; i < lines->n; i++) {
        const char *kind = "";
        for (int k = 0; k < j->el->nlines; k++) {
            const Meaning *m = &j->el->lines[k];
            if (m->line == lines->at[i] && lf_get(&j->facts, m->line)) {
                kind = m->role == R_DEFINITION ? NECESSARY : m->modality ? m->modality : "";
                break;
            }
        }
        if (!strcmp(kind, NECESSARY)) necessary = true;
        else if (!strcmp(kind, ALWAYS)) always = true;
        else other = true;
    }
    if (necessary && !always && !other) return NECESSARY;
    return (necessary || always) && !other ? ALWAYS : "";
}

/* ---------------- فیصلہ اور غلطی */
void ju_note(Verdict *v, const char *note) {
    PUSH(&held, v->notes, note);
}

Verdict ju_verdict(Judge *j, const Meaning *m, Answer answer) {
    const LineRow *row = lf_get(&j->facts, m->line);
    Verdict v = {.line = m->line, .role = m->role, .facts = row ? row->facts : NULL, .nfacts = row ? row->n : 0,
                 .answer = answer, .modality = ""};
    if (m->role == R_CLAIM || m->role == R_ASSUME) v.modality = m->modality ? m->modality : "";
    return v;
}

void ju_error(Judge *j, int line, const char *message) {
    Error e = {message, "", line, 1, 1};
    size_t limit = base_limit;
    base_limit = 0;                     /* حد لگنے کے بعد بھی غلطی لکھی جا سکے */
    PUSH(&held, j->errors, e);
    base_limit = limit;
}

static void too_deep(Judge *j, int line) {
    ju_error(j, line, "یہ سطر بہت الجھی ہوئی ہے، Kernel اسے نہیں جانچ سکا۔ اسے چھوٹی سطروں میں توڑ کر لکھیں");
    size_t limit = base_limit;
    base_limit = 0;
    const char *note = lim_note();
    base_limit = limit;
    if (note) ju_error(j, line, note);
}

static void drop(Judge *j, const Meaning *m, const char *message) {
    ju_error(j, m->line, message);
    iv_add(&j->dropped, m->line);
    ju_del(&j->closed, m->line);
}

/* ---------------- ثبوت، ورنہ مثال */
static bool all_only_words(const LineRow *row) {
    if (!row->n) return false;
    for (int i = 0; i < row->n; i++)
        if (!wo_only_words(row->facts[i])) return false;
    return true;
}

LineFacts ju_base(Judge *j, const LineFacts *lines) {
    LineFacts out = {0};
    for (int i = 0; i < lines->n; i++)
        if (!based_on(j, lines->at[i].line) && !all_only_words(&lines->at[i])) PUSH(&held, out, lines->at[i]);
    return out;
}

bool ju_example(Judge *j, const LineFacts *lines, Term *goal, bool strict, TMap *given, World **world) {
    LineFacts base = ju_base(j, lines);
    return ex_example(&base, goal, &j->meanings, strict, &j->calc, given, world);
}

/* ---------------- 1 اور 0 */
typedef struct { bool found, sure; IntVec lines; } Zero;

static bool zero_sum_once(Judge *j, const LineFacts *lines, bool multiply, IntVec *out, bool *sure) {
    ZeroOne z;
    zo_init(&z, &j->units, &j->seen, multiply);
    bool found = zo_is_zero(&z, lines, out);
    if (sure) *sure = z.sure;
    return found;
}

static int int_down(const void *a, const void *b, void *ctx) {
    (void)ctx;
    return *(const int *)b - *(const int *)a;
}

/* (ایک ساتھ پوری نہ ہو سکنے والی سطریں، حساب پورا تھا یا نہیں)۔ فالتو سطریں ایک ایک کر کے نکل جاتی ہیں */
static Zero zero_or_not(Judge *j, const LineFacts *lines, bool multiply) {
    LineFacts said = {0};
    for (int i = 0; i < lines->n; i++) {
        const LineRow *row = &lines->at[i];
        Term **facts = arena_alloc(&held, (size_t)(row->n + 1) * sizeof *facts);
        for (int k = 0; k < row->n; k++) facts[k] = ex_unfold(row->facts[k], &j->meanings);
        lf_set(&held, &said, row->line, facts, row->n);
    }
    Zero out = {0};
    out.found = zero_sum_once(j, &said, multiply, &out.lines, &out.sure);
    if (out.found) {
        IntVec order = {0};
        for (int i = 0; i < out.lines.n; i++) PUSH(&held, order, out.lines.at[i]);
        stable_sort(order.at, (size_t)order.n, sizeof(int), int_down, NULL);
        for (int i = 0; i < order.n; i++) {
            LineFacts rest = {0};
            IntVec kept = {0}, ignored = {0};
            for (int k = 0; k < out.lines.n; k++) {
                if (out.lines.at[k] == order.at[i]) continue;
                PUSH(&held, kept, out.lines.at[k]);
                const LineRow *row = lf_get(&said, out.lines.at[k]);
                if (row) lf_set(&held, &rest, row->line, row->facts, row->n);
            }
            if (zero_sum_once(j, &rest, multiply, &ignored, NULL)) out.lines = kept;
        }
    }
    for (int i = 0; i < lines->n && out.sure; i++)          /* چھوٹے بڑے کے قانون اس حساب کو نہیں آتے */
        for (int k = 0; k < lines->at[i].n && out.sure; k++) {
            PartVec parts = {0};
            sh_inside(&scratch, lines->at[i].facts[k], &parts);
            for (int p = 0; p < parts.n && out.sure; p++)
                if (fd_counts(parts.at[p].t)) out.sure = false;
        }
    return out;
}

/* انہی سطروں پر ایک بار ہو جائے تو جواب یاد رہتا ہے */
static Zero is_zero(Judge *j, const LineFacts *lines, bool multiply) {
    Str key = {.a = &scratch};
    str_add(&key, multiply ? "1" : "0");
    for (int i = 0; i < lines->n; i++) {
        str_printf(&key, "|%d", lines->at[i].line);
        for (int k = 0; k < lines->at[i].n; k++) str_printf(&key, " %u", lines->at[i].facts[k]->same->id);
    }
    const char *name = intern(str_done(&key, &scratch));
    Zero *known = map_get(&j->zeros, name);
    if (!known) {
        known = arena_alloc(&held, sizeof *known);
        *known = zero_or_not(j, lines, multiply);
        map_put(&j->zeros, name, known);
    }
    return *known;
}

static Finding fd(Judge *j, const LineFacts *lines, Term *goal, const long long *limits, int nlimits, bool clashing,
                  bool with_libs, bool provable) {
    if (with_libs) ju_load_libraries(j);
    return fd_decide(lines, goal, limits, nlimits, clashing, &j->calc, with_libs ? j->libs.at : NULL,
                     with_libs ? j->libs.n : 0, provable);
}

static void limits_now(long long out[2]) {
    out[0] = g_limits.search_first;
    out[1] = g_limits.search_last;
}

/* پہلے زبان خود، پھر لائبریریوں کے ساتھ */
static Finding by_logic(Judge *j, const LineFacts *lines, Term *goal, const long long *limits, int nlimits,
                        bool clashing) {
    if (!clashing) {
        LineFacts near = fd_related(&held, lines, goal);
        LineFacts with = ju_copy_lines(&near);
        one_fact(&with, CLUE, x_opposite(goal));
        Zero core = is_zero(j, &with, false);
        if (!core.found && core.sure) return fd(j, lines, goal, limits, nlimits, clashing, false, false);
        if (core.found && iv_has(&core.lines, 0) && core.lines.n - 1 < near.n) {
            LineFacts few = {0};
            for (int i = 0; i < core.lines.n; i++) {
                const LineRow *row = core.lines.at[i] ? lf_get(lines, core.lines.at[i]) : NULL;
                if (row) lf_set(&held, &few, row->line, row->facts, row->n);
            }
            Finding found = fd(j, &few, goal, limits, 1, false, false, true);
            if (found.proof) return found;
        }
    }
    Finding found = fd(j, lines, goal, limits, nlimits, clashing, false, true);
    if (found.sums) {               /* لائبریریاں پہلی ضرورت پر ہی پڑھی جاتی ہیں */
        ju_load_libraries(j);
        if (j->libs.n) return fd(j, lines, goal, limits, nlimits, clashing, true, true);
    }
    return found;
}

/* «ہر س: س + 3 = 7» کا رد: Kernel کو چند عدد دیے جاتے ہیں۔ ثبوت پھر Kernel ہی بناتا ہے */
static bool by_example(Judge *j, const LineFacts *lines, Term *goal, bool clashing, Finding *out) {
    if (!(x_negation(goal) && goal->kids[0]->tag == X_FORALL)) return false;
    Term *one = goal->kids[0];
    PartVec parts = {0};
    sh_inside(&scratch, ex_unfold(one, &j->meanings), &parts);
    bool sums = false;
    for (int i = 0; i < parts.n && !sums; i++) sums = parts.at[i].t->tag == X_SAME || fd_counts(parts.at[i].t);
    if (!sums) return false;
    LineFacts near = fd_related(&held, lines, goal);
    TMap given;
    World *world = NULL;
    bool found = ju_example(j, &near, one, false, &given, &world);
    TermVec numbers = {0};
    TMap seen;
    tm_init(&seen, &held);
    if (found)
        TM_EACH(given, i)
            if (!tm_has(&seen, given.e[i].val)) {
                tm_add(&seen, given.e[i].val);
                PUSH(&held, numbers, given.e[i].val);
            }
    for (int i = 0; i < 2; i++) {
        Term *digit = x_leaf(X_NUMBER, i ? "1" : "0");
        if (!tm_has(&seen, digit)) {
            tm_add(&seen, digit);
            PUSH(&held, numbers, digit);
        }
    }
    Term **clues = arena_alloc(&held, (size_t)numbers.n * sizeof *clues);
    int nclues = 0;
    for (int i = 1; i < numbers.n; i++) clues[nclues++] = x_opposite(x_same(numbers.at[0], numbers.at[i]));
    LineFacts with = clashing ? ju_copy_lines(lines) : ju_copy_lines(&near);    /* اشارہ بھی دیکھا جائے */
    lf_set(&held, &with, CLUE, clues, nclues);
    long long limits[2];
    limits_now(limits);
    const Proof *proof = by_logic(j, &with, goal, limits, 1, true).proof;
    if (!proof) return false;
    StepVec steps = {0};
    for (int i = 0; i < proof->nsteps; i++) {
        Step step = proof->steps[i];
        if (step.rule == RL_LINE && step.line == CLUE) step.rule = RL_SUM;
        PUSH(&held, steps, step);
    }
    Proof *checked = NULL;
    Trap t;
    if (TRY(t, TRAP_REFUSED)) {
        checked = ck_check(lines, goal, &steps, &j->calc, NULL, 0);
        trap_pop(&t);
    } else return false;
    *out = (Finding){.proof = checked};
    return true;
}

Finding ju_decide(Judge *j, const LineFacts *given, Term *goal, const long long *limits, int nlimits, bool clashing) {
    DEEP();
    long long both[2];
    if (!limits) {
        limits_now(both);
        limits = both;
        nlimits = 2;
    }
    LineFacts lines = ju_copy_lines(given);
    if (!wo_has_names(goal)) {
        int k = 0;
        for (int i = 0; i < lines.n; i++)
            if (!all_only_words(&lines.at[i])) lines.at[k++] = lines.at[i];
        lines.n = k;
    }
    Finding found = by_logic(j, &lines, goal, limits, nlimits, clashing);
    if (found.proof) return found;
    if (!clashing) {
        LineFacts near = fd_related(&held, &lines, goal);
        one_fact(&near, CLUE, x_opposite(goal));
        Zero zero = is_zero(j, &near, false);
        if (!zero.found && zero.sure) return found;
    }
    Finding other;
    return by_example(j, &lines, goal, clashing, &other) ? other : found;
}

const Proof *ju_decide_proof(Judge *j, const LineFacts *lines, Term *goal) {
    return ju_decide(j, lines, goal, NULL, 0, false).proof;
}

static const Proof *decide_short(Judge *j, const LineFacts *lines, Term *goal) {
    long long limits[2];
    limits_now(limits);
    return ju_decide(j, lines, goal, limits, 1, false).proof;
}

static Finding look(Judge *j, const LineFacts *lines, Term *goal, bool clashing) {
    Finding found = ju_decide(j, lines, goal, NULL, 0, clashing);
    if (found.sums) {
        LineFacts near = clashing ? *lines : fd_related(&held, lines, goal);
        TMap given;
        World *world = NULL;
        if (ju_example(j, &near, goal, true, &given, &world)) return (Finding){.world = world};
    }
    return found;
}

Finding ju_look(Judge *j, const LineFacts *lines, Term *goal) { return look(j, lines, goal, false); }

/* ---------------- اشارے */
static const Proof *proven(Judge *j, Term *fact) { return ju_decide_proof(j, &j->closed, fact); }

/* extra کی وہ سطریں جن کے ساتھ fact نکل آتا ہے، ورنہ خالی */
const Ints *ju_needed(Judge *j, const LineFacts *above, const LineFacts *extra, Term *fact) {
    const Ints *out = ints_new(&held, 0);
    if (!extra->n) return out;
    LineFacts all = ju_merge(above, extra);
    const Proof *proof = decide_short(j, &all, fact);
    if (!proof) return out;
    LineFacts together = ju_copy_lines(above);
    for (int i = 0; i < proof->nlines; i++) {
        const LineRow *row = lf_get(extra, proof->lines[i]);
        if (!row) continue;
        out = ints_union(&held, out, ints_one(&held, row->line));
        lf_set(&held, &together, row->line, row->facts, row->n);
    }
    if (out->n && decide_short(j, &together, x_opposite(fact))) return ints_new(&held, 0);
    return out;
}

const char *ju_waits_on_possible(Judge *j, const LineFacts *above, Term *fact) {
    if (!j->possible.n) return NULL;
    const Ints *needed = ju_needed(j, above, &j->possible, fact);
    if (!needed->n) return NULL;
    return arena_printf(&held, "یہ سطر %s پر کھڑا ہے جو «ممکن» ہے، اور «ممکن» سے نتیجہ نکالنے کے قاعدے ابھی طے نہیں",
                        nums(needed));
}

const char *ju_hints(Judge *j, int line, Term *fact, const LineFacts *above) {
    LineFacts below = {0};
    for (int i = 0; i < j->lines.n; i++) {
        const Meaning *m = j->lines.at[i];
        const LineRow *row = lf_get(&j->facts, m->line);
        if (m->role == R_CLAIM && m->line > line) lf_set(&held, &below, m->line, row->facts, row->n);
    }
    const Ints *needed = ju_needed(j, above, &below, fact);
    if (!needed->n) return NULL;
    return arena_printf(&held, "یہ سطر %s سے نکلتا ہے، مگر وہ نیچے ہے۔ اسے اس سطر سے اوپر لکھیں", nums(needed));
}

static int int_up(const void *a, const void *b, void *ctx) {
    (void)ctx;
    return *(const int *)a - *(const int *)b;
}

void ju_add_dropped(Judge *j, int line, Strs *out) {
    IntVec lines = {0};
    for (int i = 0; i < j->dropped.n; i++)
        if (j->dropped.at[i] < line) PUSH(&held, lines, j->dropped.at[i]);
    if (!lines.n) return;
    stable_sort(lines.at, (size_t)lines.n, sizeof(int), int_up, NULL);
    PUSH(&held, *out, arena_printf(&held, "سطر %s غلطی کی وجہ سے شامل نہیں ہوئی، پہلے وہ ٹھیک کریں",
                                   numbers_text(&held, lines.at, lines.n)));
}

/* ---------------- حکم اور فرض */
static const char *against_plain(Judge *j, const int *lines, int n) {
    const Ints *on = ju_bases(j, lines, n);
    return on->n ? arena_printf(&held, "یہ حکم سطر %s کے خلاف ہے، سب ایک ساتھ سچ نہیں ہو سکتے۔ ان میں سے ایک بدلیں",
                                nums(on))
                 : "یہ حکم خود اپنے خلاف ہے، کبھی سچ نہیں ہو سکتا۔ اسے بدلیں";
}

/* حکم کے الٹ کا ثبوت مل گیا، اس کی غلطی کے لفظ (حساب والا روپ) */
static const char *against(Judge *j, const Meaning *m, const Proof *proof) {
    const char *because = ju_because(j, m, &j->closed, proof);
    if (!*because) return against_plain(j, proof->lines, proof->nlines);
    const Ints *on = ju_bases(j, proof->lines, proof->nlines);
    const char *from = on->n ? arena_printf(&held, "سطر %s سے ", nums(on)) : "";
    const char *hint = m->gates[0]->tag == X_FORALL ? "۔ کسی ایک نامعلوم کی بات ہو تو شروع میں فرضٌ لکھیں" : "";
    return arena_printf(&held, "حساب غلط ہے: %s%s%s", from, because, hint);
}

static const char *clash_words(Judge *j, const Meaning *m, const IntVec *lines) {
    IntVec others = {0};
    for (int i = 0; i < lines->n; i++)
        if (lines->at[i] != m->line) PUSH(&held, others, lines->at[i]);
    bool sums = false;
    for (int i = 0; i < lines->n && !sums; i++) {
        const LineRow *row = lf_get(&j->facts, lines->at[i]);
        for (int k = 0; row && k < row->n && !sums; k++) {
            PartVec parts = {0};
            sh_inside(&scratch, row->facts[k], &parts);
            for (int p = 0; p < parts.n && !sums; p++) sums = fd_counts(parts.at[p].t) || parts.at[p].t->tag == X_SAME;
        }
    }
    if (!sums) return against_plain(j, others.at, others.n);
    const char *said = others.n ? arena_printf(&held, "سطر %s سے ", numbers_text(&held, others.at, others.n)) : "";
    if (fact_of(j, m->line)->tag == X_FORALL)
        return arena_printf(&held, "حساب غلط ہے: %sاس کا مطلب ہے کہ ہر عدد کے لیے یہی ہو، اور یہ نہیں ہو سکتا۔ "
                                   "کسی ایک نامعلوم کی بات ہو تو شروع میں فرضٌ لکھیں", said);
    return arena_printf(&held, "حساب غلط ہے: %sیہ کسی عدد پر سچ نہیں ہو سکتا", said);
}

static bool modelled_is_closed(const Judge *j) {
    if (j->modelled.n != j->closed.n) return false;
    for (int i = 0; i < j->closed.n; i++)
        if (!iv_has(&j->modelled, j->closed.at[i].line)) return false;
    return true;
}

/* یاد رکھی ہوئی مثال میں اوپر کی سب سطریں سچ ہیں، اور یہ نئی بات بھی */
static bool true_in_model(Judge *j, Term *fact) {
    if (!(j->model && modelled_is_closed(j) && fm_logic_only(fact))) return false;
    TermVec things = {0}, fresh = {0};
    sh_things_in(&held, fact, &things);
    for (int i = 0; i < things.n; i++)
        if (tv_index(&fresh, things.at[i]) < 0 && !tm_has(&j->model->names, things.at[i]))
            PUSH(&held, fresh, things.at[i]);
    if (fresh.n > 2) return false;
    for (int i = 0; i < fresh.n; i++)
        if (fresh.at[i]->tag != X_INDIVIDUAL) return false;
    /* نیا فرد مثال کی کسی پرانی چیز کا دوسرا نام ہو سکتا ہے */
    int n = j->model->things.n;
    long total = 1;
    for (int i = 0; i < fresh.n; i++) total *= n;
    volatile bool found = false;
    Trap t;
    if (TRY(t, TRAP_TIRED | TRAP_DEPTH)) {
        for (long at = 0; at < total && !found; at++) {
            World *world = wd_copy(j->model, &held);
            long rest = at;
            for (int i = fresh.n - 1; i >= 0; i--, rest /= n) tm_put(&world->names, fresh.at[i], world->things.at[rest % n]);
            World tried = *world;
            tried.left = g_limits.search_last ? g_limits.search_last : LLONG_MAX;
            if (wd_truth(fact, &tried) == TV_TRUE) {
                j->model = world;
                found = true;
            }
        }
        trap_pop(&t);
    }
    return found;
}

/* closed کی سب سطروں کے لیے نئی مثال۔ نہ ملے تو تنبیہ (ثبوت نہیں، اس لیے ایرر نہیں) */
static const char *remodel(Judge *j, int line, Term *fact) {
    TermVec facts = lf_all(&held, &j->closed);
    if (!j->modelling) return NULL;
    for (int i = 0; i < facts.n; i++)
        if (!fm_logic_only(facts.at[i])) return NULL;
    long long limit = g_limits.search_last ? g_limits.search_last : LLONG_MAX;
    World *volatile world = NULL;
    Trap t;
    if (TRY(t, TRAP_TIRED | TRAP_DEPTH)) {
        world = wd_small_world(&facts, limit, NULL, NULL, 0);
        trap_pop(&t);
    } else {
        j->modelling = false;
        return NULL;
    }
    if (!world) {                   /* نئی سطر سے جڑی سطریں دیکھنا کافی ہے */
        LineFacts related = fd_related(&held, &j->closed, fact);
        TermVec near = lf_all(&held, &related);
        volatile bool wrong = false;
        World *volatile example = NULL;
        Trap w;
        if (TRY(w, TRAP_TIRED | TRAP_DEPTH)) {
            if (near.n == facts.n || !wd_small_world(&near, limit, NULL, NULL, 0)) {
                World *seen = NULL;
                wrong = fm_never_true(&near, &seen);
                example = seen;
            }
            trap_pop(&w);
        } else {
            wrong = false;
            example = NULL;
        }
        if (wrong) {
            j->modelling = false;
            return arena_printf(&held, "سطر %d تک کی سطریں شاید ایک ساتھ سچ نہیں ہو سکتیں، انہیں دوبارہ دیکھیں", line);
        }
        if (!example || near.n < facts.n) return NULL;      /* اگلی سطر پر پھر دیکھا جائے گا */
        world = example;
    }
    j->model = world;
    j->modelled.n = 0;
    for (int i = 0; i < j->closed.n; i++) iv_add(&j->modelled, j->closed.at[i].line);
    return NULL;
}

/* فرض اوپر کی سطروں سے ٹکرائے تو یہ بتایا جاتا ہے */
static const char *clash_note(Judge *j) {
    TermVec facts = lf_all(&held, &j->assumed);
    if (!facts.n) return NULL;
    LineFacts all = ju_merge(&j->closed, &j->assumed);
    Zero zero = is_zero(j, &all, true);
    const Ints *lines = NULL;
    if (zero.sure || zero.found) {
        if (zero.found) {
            IntVec kept = {0};
            for (int i = 0; i < zero.lines.n; i++)
                if (!lf_get(&j->assumed, zero.lines.at[i])) PUSH(&held, kept, zero.lines.at[i]);
            lines = ju_bases(j, kept.at, kept.n);
        }
    } else {
        Term *together = facts.at[facts.n - 1];
        for (int i = facts.n - 2; i >= 0; i--) together = x_opposite(sh_gate(facts.at[i], together, false));
        const Proof *found = proven(j, x_opposite(together));
        if (found) lines = ju_bases(j, found->lines, found->nlines);
        else {
            IntVec clash = {0};
            if (se_contradiction(&all, &j->calc, NULL, 0, NULL, 0, &clash)) {
                IntVec kept = {0};
                for (int i = 0; i < clash.n; i++)
                    if (!lf_get(&j->assumed, clash.at[i])) PUSH(&held, kept, clash.at[i]);
                lines = ju_bases(j, kept.at, kept.n);
            }
        }
    }
    j->clashing = lines != NULL;
    if (!j->clashing) return NULL;
    const char *whose = lines->n ? arena_printf(&held, "سطر %s کے", nums(lines)) : "خود اپنے";
    return arena_printf(&held, "فرض %s خلاف ہے۔ یہ غلطی نہیں، خلف کے ثبوت میں ایسا ہی ہوتا ہے", whose);
}

static bool claim(Judge *j, const Meaning *m, Verdict *out) {
    Term *fact = fact_of(j, m->line);
    if (m->modality && !strcmp(m->modality, POSSIBLE)) {
        one_fact(&j->possible, m->line, fact);
        *out = ju_verdict(j, m, A_NONE);
        return true;
    }
    if (true_in_model(j, fact)) {
        one_fact(&j->closed, m->line, fact);
        iv_add(&j->modelled, m->line);
        *out = ju_verdict(j, m, A_NONE);
        const char *note = j->clashing ? NULL : clash_note(j);
        if (note) ju_note(out, note);
        return true;
    }
    LineFacts together = ju_copy_lines(&j->closed);
    one_fact(&together, m->line, fact);
    LineFacts near = fd_related(&held, &together, fact);
    Zero zero = is_zero(j, &near, true);
    const char *message = NULL;
    if (zero.found && iv_has(&zero.lines, m->line)) {
        LineFacts rest = {0};
        for (int i = 0; i < zero.lines.n; i++) {
            const LineRow *row = zero.lines.at[i] != m->line ? lf_get(&near, zero.lines.at[i]) : NULL;
            if (row) lf_set(&held, &rest, row->line, row->facts, row->n);
        }
        long long limits[2];
        limits_now(limits);
        const Proof *proof = fd(j, &rest, x_opposite(fact), limits, 1, false, false, true).proof;
        message = proof ? against(j, m, proof) : clash_words(j, m, &zero.lines);
    } else if (!zero.sure) {    /* جو سطر 1 اور 0 کے حساب میں پوری نہ آئے */
        const Proof *proof = proven(j, x_opposite(fact));
        message = proof ? against(j, m, proof) : NULL;
        if (!message) {
            IntVec clash = {0};
            if (se_contradiction(&near, &j->calc, NULL, 0, NULL, 0, &clash) && iv_has(&clash, m->line)) {
                IntVec others = {0};
                for (int i = 0; i < clash.n; i++)
                    if (clash.at[i] != m->line) PUSH(&held, others, clash.at[i]);
                message = against_plain(j, others.at, others.n);
            }
        }
    }
    if (message) {
        ju_error(j, m->line, message);
        iv_add(&j->dropped, m->line);
        return false;
    }
    one_fact(&j->closed, m->line, fact);
    const char *warning = remodel(j, m->line, fact);
    if (zero.sure) warning = NULL;          /* سب سطریں حساب کی پہنچ میں ہوں تو وہی فیصلہ کافی ہے */
    *out = ju_verdict(j, m, A_NONE);
    if (warning) ju_note(out, warning);
    const char *note = j->clashing ? NULL : clash_note(j);      /* پہلے سے ٹکراؤ ہو تو بتایا جا چکا */
    if (note) ju_note(out, note);
    return true;
}

static void start_proof(Judge *j) {
    j->open = (LineFacts){0};
    j->assumed = (LineFacts){0};
    j->unfolded = (ProofList){0};       /* نتیجے کی سطر سے اس کا پورا ثبوت */
    j->waiting = (LineFacts){0};
    j->unsure = (LineFacts){0};
    j->clashing = false;
    j->concluded = false;
}

/* فرض ختم۔ جو ثابت ہوا وہ «ہر … اگر … تو …» بن کر آگے چلتا ہے */
static void end_proof(Judge *j) {
    for (int i = 0; i < j->waiting.n; i++) {
        int line = j->waiting.at[i].line;
        one_fact(&j->closed, line, j->waiting.at[i].facts[0]);
        const Ints *on = based_on(j, line);
        const Ints *kept = on;
        for (int k = 0; k < on->n; k++)
            if (lf_get(&j->assumed, on->at[k])) kept = ints_without(&held, kept, on->at[k]);
        set_based(j, line, kept);
    }
    if (j->waiting.n) {
        LineRow last = j->waiting.at[j->waiting.n - 1];
        for (int i = 0; i < j->verdicts.n; i++)
            if (j->verdicts.at[i].line == last.line) {
                if (!x_is(last.facts[0], lf_get(&j->open, last.line)->facts[0])) j->verdicts.at[i].general = last.facts[0];
                break;
            }
    }
    for (int i = 0; i < j->unsure.n; i++) {
        Term *fact = j->unsure.at[i].facts[0];
        for (int k = j->assumed.n - 1; k >= 0; k--)
            fact = sh_gate(j->assumed.at[k].facts[0], x_opposite(fact), false);
        TermVec variables = {0};
        sh_variables(&held, fact, &variables);
        for (int k = variables.n - 1; k >= 0; k--) fact = sh_every(variables.at[k], fact);
        one_fact(&j->pending, j->unsure.at[i].line, fact);
    }
    start_proof(j);
}

static void after_broken_line(Judge *j) {
    if (j->concluded) end_proof(j);
    j->concluded = j->assumed.n > 0;
}

static Verdict assume(Judge *j, const Meaning *m) {
    if (j->concluded) end_proof(j);
    const LineRow *row = lf_get(&j->facts, m->line);
    if (m->modality && !strcmp(m->modality, POSSIBLE)) {
        lf_set(&held, &j->possible, m->line, row->facts, row->n);
        return ju_verdict(j, m, A_NONE);
    }
    lf_set(&held, &j->assumed, m->line, row->facts, row->n);
    lf_set(&held, &j->open, m->line, row->facts, row->n);
    Verdict v = ju_verdict(j, m, A_NONE);
    const char *note = clash_note(j);
    if (note) ju_note(&v, note);
    return v;
}

/* قاعدہ 4 اور 5: جو فرض کام آئے وہ «اگر» بنتے ہیں، اور ویری ایبل پر «ہر» لگتا ہے */
static Term *generalise(Judge *j, Term *fact, const Proof *unfolded) {
    StepVec steps = {0};
    for (int i = 0; i < unfolded->nsteps; i++) PUSH(&held, steps, unfolded->steps[i]);
    IntVec used = {0};
    for (int i = 0; i < steps.n; i++)
        if (steps.at[i].rule == RL_LINE && lf_get(&j->assumed, steps.at[i].line)) PUSH(&held, used, i);
    for (int i = used.n - 1; i >= 0; i--) {
        fact = sh_gate(steps.at[used.at[i]].fact, x_opposite(fact), false);
        Step step = {.fact = fact, .rule = RL_IF, .nuses = 2, .note = ""};
        step.uses = arena_alloc(&held, 2 * sizeof(int));
        step.uses[0] = used.at[i];
        step.uses[1] = steps.n - 1;
        PUSH(&held, steps, step);
    }
    TermVec variables = {0};
    sh_variables(&held, fact, &variables);
    for (int i = variables.n - 1; i >= 0; i--) {
        fact = sh_every(variables.at[i], fact);
        Step step = {.fact = fact, .rule = RL_EVERY, .nuses = 1, .term = variables.at[i], .note = ""};
        step.uses = arena_alloc(&held, sizeof(int));
        step.uses[0] = steps.n - 1;
        PUSH(&held, steps, step);
    }
    bool laws = false;
    for (int i = 0; i < steps.n; i++) laws |= steps.at[i].rule == RL_LAW;
    if (laws) ju_load_libraries(j);
    LineFacts all = ju_merge(&j->closed, &j->assumed);
    Proof *proof = ck_check(&all, fact, &steps, &j->calc, laws ? j->libs.at : NULL, laws ? j->libs.n : 0);
    return proof->steps[proof->nsteps - 1].fact;
}

/* نوع یا اکائی کے حساب کی برابری یا چھوٹے بڑے کی بات */
static Term *valued(Judge *j, Term *thing, TermVec *seen);

static bool measured(Judge *j, Term *value, TermVec *seen) {
    if (wo_has_names(value)) return true;
    PartVec parts = {0};
    sh_inside(&held, value, &parts);
    for (int i = 0; i < parts.n; i++) {
        Term *part = parts.at[i].t;
        if (part->tag == X_CONSTANT && tv_index(seen, part) < 0 && valued(j, part, seen)) return true;
    }
    return false;
}

/* کانسٹنٹ، حرف یا فرد کی وہ قیمت جو نوع یا اکائی میں لکھی گئی، ورنہ NULL */
static Term *valued(Judge *j, Term *thing, TermVec *seen) {
    DEEP();
    PUSH(&held, *seen, thing);
    int depth = seen->n;
    for (int l = 0; l < j->closed.n; l++)
        for (int f = 0; f < j->closed.at[l].n; f++) {
            Term *fact = j->closed.at[l].facts[f];
            if (fact->tag != X_SAME) continue;
            for (int side = 0; side < 2; side++) {
                Term *one = fact->kids[side], *other = fact->kids[1 - side];
                if (!x_is(one, thing)) continue;
                PartVec parts = {0};
                sh_inside(&held, other, &parts);
                bool itself = false;
                for (int p = 0; p < parts.n && !itself; p++) itself = x_is(parts.at[p].t, thing);
                if (itself) continue;
                bool good = measured(j, other, seen);
                seen->n = depth;
                if (good) { seen->n--; return other; }
            }
        }
    seen->n = depth - 1;
    return NULL;
}

static bool is_thing_name(const Term *t) {
    return t->tag == X_CONSTANT || t->tag == X_VARIABLE || t->tag == X_INDIVIDUAL;
}

bool ju_has_words(Judge *j, Term *node) {
    if (wo_has_names(node)) return true;
    PartVec parts = {0};
    sh_inside(&scratch, node, &parts);                      /* عارضی: سطر کے ساتھ چھوٹ جاتی ہے */
    for (int i = 0; i < parts.n; i++) {
        TermVec seen = {0};
        if (is_thing_name(parts.at[i].t) && valued(j, parts.at[i].t, &seen)) return true;
    }
    return false;
}

Statement ju_statement_of(Judge *j, Term *fact) {
    bool denied = x_negation(fact);
    Term *node = denied ? fact->kids[0] : fact;
    bool compares = node->tag == X_SAME || (node->tag == X_HOLDS && fd_counts(node));
    if (compares && ju_has_words(j, node)) return (Statement){true, node, denied};
    return (Statement){0};
}

/* ---------------- نوع، افراد اور اکائیاں */
static _Noreturn void mixed_up(const char *why) { trap_raise(TRAP_MIXED, why); }
static _Noreturn void undecided(const char *why) { trap_raise(TRAP_UNDECIDED, why); }

static int by_pointer(const void *a, const void *b, void *ctx) {
    (void)ctx;
    uintptr_t x = (uintptr_t)*(Name *const *)a, y = (uintptr_t)*(Name *const *)b;
    return x < y ? -1 : x > y;
}

static bool set_has(NameSet s, const Name *n) {
    for (int i = 0; i < s.n; i++)
        if (s.at[i] == n) return true;
    return false;
}

static bool set_within(NameSet small, NameSet big) {
    for (int i = 0; i < small.n; i++)
        if (!set_has(big, small.at[i])) return false;
    return true;
}

static NameSet set_union(NameSet one, NameSet two) {
    NameSet out = {arena_alloc(&held, (size_t)(one.n + two.n + 1) * sizeof(Name *)), 0};
    for (int i = 0; i < one.n; i++) out.at[out.n++] = one.at[i];
    for (int i = 0; i < two.n; i++)
        if (!set_has(out, two.at[i])) out.at[out.n++] = two.at[i];
    stable_sort(out.at, (size_t)out.n, sizeof *out.at, by_pointer, NULL);
    return out;
}

static NameSet set_minus(NameSet one, NameSet two) {
    NameSet out = {arena_alloc(&held, (size_t)(one.n + 1) * sizeof(Name *)), 0};
    for (int i = 0; i < one.n; i++)
        if (!set_has(two, one.at[i])) out.at[out.n++] = one.at[i];
    return out;
}

const Genus *ju_genus_of(const Judge *j, const Name *word) {
    for (int i = 0; i < j->genus.n; i++)
        if (j->genus.at[i].word == word) return &j->genus.at[i];
    return NULL;
}

typedef struct Seen { const Name *kind; const struct Seen *outer; } SeenKind;

/* نوع کن بنیادی لفظوں کی ضرب ہے: بشر = حيي × نطق */
static NameSet composition_in(Judge *j, Name *kind, const SeenKind *seen) {
    DEEP();
    if (kind->builtin) return (NameSet){0};
    const Genus *g = ju_genus_of(j, kind);
    bool again = false;
    for (const SeenKind *s = seen; s; s = s->outer) again |= s->kind == kind;
    if (!g || again) {
        NameSet one = {arena_alloc(&held, sizeof(Name *)), 1};
        one.at[0] = kind;
        return one;
    }
    SeenKind more = {kind, seen};
    NameSet out = {0};
    for (int i = 0; i < g->n; i++) out = set_union(out, composition_in(j, g->parts[i], &more));
    return out;
}

static NameSet composition(Judge *j, Name *kind) { return composition_in(j, kind, NULL); }

typedef VEC(Name *) Names;

static bool nv_has(const Names *v, const Name *n) {
    for (int i = 0; i < v->n; i++)
        if (v->at[i] == n) return true;
    return false;
}

static void nv_add(Names *v, Name *n) {
    if (!nv_has(v, n)) PUSH(&held, *v, n);
}

/* ہر one، two ہے: تعریف سے، یا اوپر کے حکموں سے Kernel کے ثبوت سے */
bool ju_is_a(Judge *j, Name *one, Name *two) {
    if (two->builtin || one == two) return true;
    if (set_within(composition(j, two), composition(j, one))) return true;
    return proven(j, fm_plain(FORM_ALL, one, two)) != NULL;
}

/* وہ لکھی ہوئی «لا شيءَ» والی بات جس سے one اور two کا کوئی فرد مشترک نہیں */
static Term *exclusion(Judge *j, Name *one, Name *two) {
    for (int l = 0; l < j->closed.n; l++)
        for (int f = 0; f < j->closed.at[l].n; f++) {
            Term *fact = j->closed.at[l].facts[f];
            Simple s = fm_simple(fact);
            if (!s.ok || s.form != FORM_NONE || s.subject->tag != X_NAME) continue;
            Name *first = s.subject->name, *second = s.predicate;
            if ((ju_is_a(j, one, first) && ju_is_a(j, two, second)) || (ju_is_a(j, one, second) && ju_is_a(j, two, first)))
                return fact;
        }
    return NULL;
}

TermVec ju_count_overlap(Judge *j, Name *const *kinds, int n) {
    TermVec used = {0};
    for (int at = 0; at < n; at++)
        for (int k = at + 1; k < n; k++) {
            Name *one = kinds[at], *two = kinds[k];
            if (ju_is_a(j, one, two) || ju_is_a(j, two, one)) {
                bool first = ju_is_a(j, one, two);
                undecided(arena_printf(&held, "ہر %s، %s ہے، اس لیے ایک ہی فرد دو بار گنا جا سکتا ہے",
                                       (first ? one : two)->text, (first ? two : one)->text));
            }
            Term *fact = exclusion(j, one, two);
            if (!fact)
                undecided(arena_printf(&held, "یہ نہیں لکھا کہ %s اور %s کا کوئی فرد مشترک نہیں، اس لیے ایک ہی "
                                              "فرد دو بار گنا جا سکتا ہے۔ ان کی یا ان کی فصلوں کی ضد لکھیں، "
                                              "جیسے لا شيءَ %sٍ %sٌ", one->text, two->text, one->text, two->text));
            PUSH(&held, used, fact);
        }
    return used;
}

/* سب سے قریب مشترک جنس، کوئی نہ ہو تو شيء */
static Name *common_genus(Judge *j, Name *const *kinds, int n) {
    Names generas = {0}, said = {0}, pool = {0}, common = {0};
    for (int i = 0; i < j->genus.n; i++) nv_add(&generas, j->genus.at[i].parts[0]);
    for (int l = 0; l < j->closed.n; l++)
        for (int f = 0; f < j->closed.at[l].n; f++) {
            Simple s = fm_simple(j->closed.at[l].facts[f]);
            if (s.ok && s.form == FORM_ALL) PUSH(&held, said, s.predicate);
        }
    for (int i = 0; i < j->genus.n; i++) nv_add(&pool, j->genus.at[i].word);
    for (int i = 0; i < j->genus.n; i++) nv_add(&pool, j->genus.at[i].parts[0]);
    for (int i = 0; i < said.n; i++) nv_add(&pool, said.at[i]);
    for (int i = 0; i < pool.n; i++) {
        Name *g = pool.at[i];
        if (g->builtin) continue;
        if (nv_has((const Names *)(const void *)&j->differences, g) && !nv_has(&generas, g) && !ju_genus_of(j, g)) continue;
        bool all = true;
        for (int k = 0; k < n && all; k++) all = ju_is_a(j, kinds[k], g);
        if (all) PUSH(&held, common, g);
    }
    if (!common.n) return &EVERYTHING;
    for (int i = 0; i < common.n; i++) {
        bool near = true;
        for (int k = 0; k < common.n && near; k++) near = ju_is_a(j, common.at[i], common.at[k]);
        if (near) return common.at[i];
    }
    Str list = {.a = &scratch};
    for (int i = 0; i < common.n; i++) str_printf(&list, "%s%s", i ? "، " : "", common.at[i]->text);
    undecided(arena_printf(&held, "مشترک جنسیں ایک سے زیادہ ہیں اور ان میں قریب والی طے نہیں: %s", str_done(&list, &held)));
}

/* سب افراد ایک گنتی میں: 2 بشرٌ + 3 فرسٌ سے (5، حيي) */
Worth ju_total(Judge *j, const Worth *group, Name **genus) {
    Worth out = {.type = W_MEASURE};
    if (group->ncounts == 1) {
        out.amount = group->counts[0];
        *genus = group->kinds[0];
        return out;
    }
    ju_count_overlap(j, group->kinds, group->ncounts);
    Surd many = sd_rat(q_of(0));
    for (int i = 0; i < group->ncounts; i++) many = sd_plus(many, group->counts[i]);
    out.amount = many;
    *genus = common_genus(j, group->kinds, group->ncounts);
    return out;
}

static Worth measure_of(Surd amount, const Dim *dims, int ndims) {
    Worth w = {.type = W_MEASURE, .amount = amount, .ndims = ndims};
    w.dims = arena_alloc(&held, (size_t)(ndims + 1) * sizeof *dims);
    if (ndims) memcpy(w.dims, dims, (size_t)ndims * sizeof *dims);
    return w;
}

static Worth kinds_of(NameSet parts) { return (Worth){.type = W_KINDS, .parts = parts}; }

static Worth group_new(int room) {
    Worth w = {.type = W_GROUP};
    w.kinds = arena_alloc(&held, (size_t)(room + 1) * sizeof *w.kinds);
    w.counts = arena_alloc(&held, (size_t)(room + 1) * sizeof *w.counts);
    return w;
}

static int group_at(const Worth *g, const Name *kind) {
    for (int i = 0; i < g->ncounts; i++)
        if (g->kinds[i] == kind) return i;
    return -1;
}

static Surd minus_one(void) { return sd_rat(q_of(-1)); }

static Worth add_kinds(Judge *j, const Worth *one, const Worth *two, bool plus) {
    Worth sum = group_new(one->ncounts + two->ncounts);
    for (int i = 0; i < one->ncounts; i++) {
        sum.kinds[i] = one->kinds[i];
        sum.counts[i] = one->counts[i];
    }
    sum.ncounts = one->ncounts;
    for (int i = 0; i < two->ncounts; i++) {
        Name *kind = two->kinds[i];
        int at = group_at(&sum, kind);
        if (plus) {
            if (at < 0) {
                at = sum.ncounts++;
                sum.kinds[at] = kind;
                sum.counts[at] = sd_rat(q_of(0));
            }
            sum.counts[at] = sd_plus(sum.counts[at], two->counts[i]);
            continue;
        }
        for (int k = 0; at < 0 && k < sum.ncounts; k++)
            if (ju_is_a(j, kind, sum.kinds[k])) at = k;
        if (at < 0) {
            Str list = {.a = &scratch};
            for (int k = 0; k < sum.ncounts; k++) str_printf(&list, "%s%s", k ? " یا " : "", sum.kinds[k]->text);
            mixed_up(arena_printf(&held, "%s کا ہر فرد %s کے اندر نہیں، اس لیے منفی نہیں ہوتا", kind->text,
                                  str_done(&list, &held)));
        }
        sum.counts[at] = sd_plus(sum.counts[at], sd_times(two->counts[i], minus_one()));
        if (sum.counts[at].n && !sd_positive(sum.counts[at]))
            mixed_up(arena_printf(&held, "%s جتنے ہیں ان سے زیادہ نہیں گھٹائے جا سکتے", sum.kinds[at]->text));
    }
    int live = 0;
    for (int i = 0; i < sum.ncounts; i++) live += sum.counts[i].n != 0;
    if (!live) return sum;
    int k = 0;
    for (int i = 0; i < sum.ncounts; i++)
        if (sum.counts[i].n) {
            sum.kinds[k] = sum.kinds[i];
            sum.counts[k++] = sum.counts[i];
        }
    sum.ncounts = k;
    return sum;
}

static void kind_names(const Judge *j, Names *out) {
    for (int i = 0; i < j->genus.n; i++) {
        const Genus *g = &j->genus.at[i];
        if (!g->word->builtin) nv_add(out, g->word);
        for (int k = 0; k < g->n; k++)
            if (!g->parts[k]->builtin) nv_add(out, g->parts[k]);
    }
}

static int by_name_text(const void *a, const void *b, void *ctx) {
    (void)ctx;
    return strcmp((*(Name *const *)a)->text, (*(Name *const *)b)->text);
}

typedef struct { Name *name; NameSet set; } Composed;

static int longest_first(const void *a, const void *b, void *ctx) {
    (void)ctx;
    return ((const Composed *)b)->set.n - ((const Composed *)a)->set.n;
}

/* مفہوم کو لفظوں میں */
Term *ju_name_kinds(Judge *j, NameSet parts) {
    if (!parts.n) return x_name(&EVERYTHING);
    Names names = {0};
    kind_names(j, &names);
    Composed *known = arena_alloc(&held, (size_t)(names.n + 1) * sizeof *known);
    for (int i = 0; i < names.n; i++) known[i] = (Composed){names.at[i], composition(j, names.at[i])};
    for (int i = 0; i < names.n; i++)
        if (known[i].set.n == parts.n && set_within(known[i].set, parts)) return x_name(known[i].name);
    stable_sort(known, (size_t)names.n, sizeof *known, longest_first, NULL);
    Names chosen = {0};
    NameSet covered = {0};
    for (int i = 0; i < names.n; i++)
        if (set_within(known[i].set, parts) && !set_within(known[i].set, covered)) {
            PUSH(&held, chosen, known[i].name);
            covered = set_union(covered, known[i].set);
        }
    NameSet left = set_minus(parts, covered);
    stable_sort(left.at, (size_t)left.n, sizeof *left.at, by_name_text, NULL);
    for (int i = 0; i < left.n; i++) PUSH(&held, chosen, left.at[i]);
    Term *term = x_name(chosen.at[0]);
    for (int i = 1; i < chosen.n; i++) term = x_arithmetic("×", term, x_name(chosen.at[i]));
    return term;
}

static const Unit *unit_of(const Judge *j, const Name *unit) { return map_get(&j->units, unit->text); }

/* اتنی اکائیاں، بنیادی اکائی میں */
static Worth unit_value(Judge *j, Surd many, Name *unit) {
    const Unit *u = unit_of(j, unit);
    Dim dim = {u ? u->base : unit, 1};
    return measure_of(u ? sd_times(many, u->factor) : many, &dim, 1);
}

static Surd count_of(Term *term) { return ar_one(ar_count(term)); }

static Worth divide_kind(Judge *j, const Worth *one, const Worth *two) {
    if (!set_within(two->parts, one->parts))
        mixed_up(arena_printf(&held, "تعریف میں %s، %s کے اندر نہیں، اس لیے تقسیم نہیں ہوتی",
                              ju_shown(j, two, NULL), ju_shown(j, one, NULL)));
    return kinds_of(set_minus(one->parts, two->parts));
}

static _Noreturn void no_such_sum(Term *term) {
    mixed_up(arena_printf(&held, "%s پر یہ حساب نہیں ہوتا", term_text(&scratch, term)));
}

static Worth worked(Judge *j, Term *term, const Worth *one, Term *right) {
    const char *sign = term->s;
    /* متر ÷ طول = 100 سنم: پیمانے سے تقسیم کریں تو بنیادی اکائیوں کی گنتی بچتی ہے */
    if (!strcmp(sign, "÷") && right->tag == X_NAME && right->name->job == J_MEASURE && !unit_of(j, right->name)
        && one->type == W_MEASURE && one->ndims == 1 && one->dims[0].power == 1
        && !strcmp(one->dims[0].unit->dimension, wo_bare_name(&scratch, right->name)))
        return *one;
    Worth two_ = ju_value_of(j, right), *two = &two_;
    bool plus = !strcmp(sign, "+"), minus = !strcmp(sign, "−"), times = !strcmp(sign, "×"), over = !strcmp(sign, "÷");
    bool mm = one->type == W_MEASURE && two->type == W_MEASURE;
    if ((plus || minus) && mm) {
        if (!wo_same_dims(one->dims, one->ndims, two->dims, two->ndims))
            mixed_up(arena_printf(&held, "ایک طرف %s ہے اور دوسری طرف %s، یہ جمع یا تفریق نہیں ہوتے",
                                  wo_unit_text(&scratch, one->dims, one->ndims),
                                  wo_unit_text(&scratch, two->dims, two->ndims)));
        return measure_of(sd_plus(one->amount, plus ? two->amount : sd_times(two->amount, minus_one())),
                          one->dims, one->ndims);
    }
    if ((plus || minus) && one->type == W_GROUP && two->type == W_GROUP) return add_kinds(j, one, two, plus);
    if ((times || over) && mm) {
        Dim *dims = arena_alloc(&held, (size_t)(one->ndims + two->ndims + 1) * sizeof *dims);
        Surd amount = sd_times(one->amount, times ? two->amount : sd_under_one(two->amount));
        int n = wo_joined(one->dims, one->ndims, two->dims, two->ndims, times ? 1 : -1, dims);
        return measure_of(amount, dims, n);
    }
    if (times && one->type == W_KINDS && two->type == W_KINDS) return kinds_of(set_union(one->parts, two->parts));
    if (times && one->type == W_KINDS && two->type == W_MEASURE && !two->ndims && sd_eq(two->amount, sd_rat(q_of(1))))
        return *one;
    if (times && two->type == W_KINDS && one->type == W_MEASURE && !one->ndims && sd_eq(one->amount, sd_rat(q_of(1))))
        return *two;
    const Worth *group = NULL;
    Surd by = {0};
    if (times && one->type == W_MEASURE && !one->ndims && two->type == W_GROUP) group = two, by = one->amount;
    else if (times && one->type == W_GROUP && two->type == W_MEASURE && !two->ndims) group = one, by = two->amount;
    else if (over && one->type == W_GROUP && two->type == W_MEASURE && !two->ndims)
        group = one, by = sd_under_one(two->amount);
    if (group) {
        Worth out = group_new(group->ncounts);
        out.ncounts = group->ncounts;
        for (int i = 0; i < group->ncounts; i++) {
            out.kinds[i] = group->kinds[i];
            out.counts[i] = sd_times(group->counts[i], by);
        }
        return out;
    }
    if (over && one->type == W_KINDS && two->type == W_KINDS) return divide_kind(j, one, two);
    no_such_sum(term);
}

/* حساب کا جواب Measure، Group یا Kinds */
Worth ju_value_of(Judge *j, Term *term) {
    DEEP();
    switch (term->tag) {
    case X_NUMBER: case X_PI:
        return measure_of(count_of(term), NULL, 0);
    case X_NAME:
        if (wo_is_unit_job(term->name)) return unit_value(j, sd_rat(q_of(1)), term->name);
        if (term->name->job == J_KIND) return kinds_of(composition(j, term->name));
        break;
    case X_QUANTITY: {
        Name *kind = term->kids[1]->name;
        if (wo_is_unit_job(kind)) return unit_value(j, count_of(term->kids[0]), kind);
        if (kind->job == J_KIND) {
            Worth g = group_new(1);
            g.ncounts = 1;
            g.kinds[0] = kind;
            g.counts[0] = count_of(term->kids[0]);
            return g;
        }
        break;
    }
    case X_CONSTANT: case X_VARIABLE: case X_INDIVIDUAL: {
        TermVec seen = {0};
        Term *other = valued(j, term, &seen);
        if (other) return ju_value_of(j, other);
        Branch *branch = ju_settled(j, &j->closed, &term, 1);
        Term *answer = ju_light(branch, term);
        if (ck_is_number(answer, &j->calc) && answer->tag != X_LISTED) return measure_of(count_of(answer), NULL, 0);
        undecided(arena_printf(&held, "%s کی قیمت معلوم نہیں", term_text(&scratch, term)));
    }
    case X_NEGATIVE: {
        Worth inner = ju_value_of(j, term->kids[0]);
        if (inner.type == W_MEASURE) return measure_of(sd_times(inner.amount, minus_one()), inner.dims, inner.ndims);
        break;
    }
    case X_ROOT: {
        Worth inner = ju_value_of(j, term->kids[0]);
        bool even = inner.type == W_MEASURE;
        for (int i = 0; even && i < inner.ndims; i++) even = inner.dims[i].power % 2 == 0;
        if (even) {
            Worth out = measure_of(sd_root(inner.amount), inner.dims, inner.ndims);
            for (int i = 0; i < out.ndims; i++) out.dims[i].power /= 2;
            return out;
        }
        mixed_up(arena_printf(&held, "%s کا جذر نہیں ہوتا، جذر عدد اور مربع ناپ کا ہوتا ہے",
                              term_text(&scratch, term->kids[0])));
    }
    case X_ARITHMETIC: {
        if (!strcmp(term->s, "^") && term->kids[1]->tag == X_NUMBER) {
            Worth base = ju_value_of(j, term->kids[0]);
            if (base.type == W_KINDS) return base;          /* مفہوم دہرانے سے نہیں بدلتا */
            if (base.type == W_MEASURE) {
                const char *digits = term->kids[1]->s;
                size_t len = strlen(digits);
                if (!len || strspn(digits, "0123456789") != len) trap_raise(TRAP_NOANSWER, "جواب نہیں");
                Int times = in_parse(digits, len);
                Worth out = measure_of(sd_power(base.amount, times), base.dims, base.ndims);
                for (int i = 0; i < out.ndims; i++) {
                    long long p;
                    if (times.b || __builtin_mul_overflow(out.dims[i].power, times.v, &p))
                        trap_raise(TRAP_NOANSWER, "جواب نہیں");
                    out.dims[i].power = p;
                }
                return out;
            }
            break;
        }
        Worth one = ju_value_of(j, term->kids[0]);
        return worked(j, term, &one, term->kids[1]);
    }
    default: break;
    }
    no_such_sum(term);
}

/* ناپ کو زبان کی لکھائی میں۔ prefer: وہ اکیلی اکائی جو پوچھنے والے نے لکھی */
static int by_power(const void *a, const void *b, void *ctx) {
    (void)ctx;
    long long x = ((const Dim *)a)->power, y = ((const Dim *)b)->power;
    return x > y ? -1 : x < y;
}

static long long magnitude(long long v) { return v == LLONG_MIN ? LLONG_MAX : v < 0 ? -v : v; }

Term *ju_measure_term(Judge *j, const Worth *measure, Name *prefer) {
    Surd amount = measure->amount;
    int n = measure->ndims;
    Dim *dims = arena_alloc(&held, (size_t)(n + 1) * sizeof *dims);
    if (n) memcpy(dims, measure->dims, (size_t)n * sizeof *dims);
    if (prefer && n == 1) {
        const Unit *u = unit_of(j, prefer);
        Name *base = u ? u->base : prefer;
        Surd factor = u ? u->factor : sd_rat(q_of(1));
        long long p = dims[0].power;
        if (dims[0].unit == base) {
            amount = sd_times(amount, p > 0 ? sd_power(sd_under_one(factor), in_of(p))
                                            : sd_power(factor, in_of(magnitude(p))));
            dims[0].unit = prefer;
        }
    }
    Term *term = ar_surd_term(amount);
    if (!n) return term;
    if (n == 1 && dims[0].power == 1 && term->tag == X_NUMBER) return x_two(X_QUANTITY, term, x_name(dims[0].unit));
    stable_sort(dims, (size_t)n, sizeof *dims, by_power, NULL);
    for (int i = 0; i < n; i++) {
        long long size = magnitude(dims[i].power);
        Term *piece = x_name(dims[i].unit);
        if (size != 1) piece = x_arithmetic("^", piece, x_leaf(X_NUMBER, arena_printf(&scratch, "%lld", size)));
        term = x_arithmetic(dims[i].power > 0 ? "×" : "÷", term, piece);
    }
    return term;
}

/* حساب میں ایک ہی اکائی لکھی ہو تو جواب اسی میں */
Name *ju_preferred(Term *term) {
    if (term->tag != X_ARITHMETIC && term->tag != X_NEGATIVE) return NULL;
    PartVec parts = {0};
    sh_inside(&scratch, term, &parts);
    Name *found = NULL;
    for (int i = 0; i < parts.n; i++) {
        Term *part = parts.at[i].t;
        Name *unit = part->tag == X_QUANTITY ? part->kids[1]->name : part->tag == X_NAME ? part->name : NULL;
        if (!unit || !wo_is_unit_job(unit)) continue;
        if (found && found != unit) return NULL;
        found = unit;
    }
    return found;
}

const char *ju_shown(Judge *j, const Worth *found, Name *prefer) {
    if (found->type == W_MEASURE) return term_text(&held, ju_measure_term(j, found, prefer));
    if (found->type == W_KINDS) return term_text(&held, ju_name_kinds(j, found->parts));
    Str out = {.a = &scratch};
    str_add(&out, "");
    for (int i = 0; i < found->ncounts; i++)
        str_printf(&out, "%s%s %s", i ? " + " : "", term_text(&scratch, ar_surd_term(found->counts[i])),
                   found->kinds[i]->text);
    return str_done(&out, &held);
}

static bool same_group(const Worth *a, const Worth *b) {
    if (a->ncounts != b->ncounts) return false;
    for (int i = 0; i < a->ncounts; i++) {
        int at = group_at(b, a->kinds[i]);
        if (at < 0 || !sd_eq(a->counts[i], b->counts[at])) return false;
    }
    return true;
}

static bool same_value(Judge *j, const Worth *one, const Worth *two) {
    if (one->type == W_MEASURE && two->type == W_MEASURE) {
        if (!wo_same_dims(one->dims, one->ndims, two->dims, two->ndims))
            mixed_up(arena_printf(&held, "ایک طرف %s ہے اور دوسری طرف %s، یہ برابر نہیں ہو سکتے",
                                  wo_unit_text(&scratch, one->dims, one->ndims),
                                  wo_unit_text(&scratch, two->dims, two->ndims)));
        return sd_eq(one->amount, two->amount);
    }
    if (one->type == W_KINDS && two->type == W_KINDS)
        return one->parts.n == two->parts.n && set_within(one->parts, two->parts);
    const Worth *kinds = one->type == W_KINDS ? one : two->type == W_KINDS ? two : NULL;
    const Worth *number = one->type == W_MEASURE ? one : two->type == W_MEASURE ? two : NULL;
    if (kinds && number && !number->ndims && (!number->amount.n || sd_eq(number->amount, sd_rat(q_of(1)))))
        return number->amount.n && !kinds->parts.n;             /* 1 شيء ہے، 0 لا شيء */
    if (one->type == W_GROUP && two->type == W_GROUP) {
        if (same_group(one, two)) return true;
        Name *genus, *kind;
        Surd many = ju_total(j, one, &genus).amount, other = ju_total(j, two, &kind).amount;
        if (genus == kind) return sd_eq(many, other);
        if (!sd_eq(many, other) && (ju_is_a(j, genus, kind) || ju_is_a(j, kind, genus))) return false;
        if (ju_is_a(j, genus, kind)) return true;                  /* بائیں والا ہر فرد دائیں والی نوع ہے */
        undecided(arena_printf(&held, "%s اور %s کی گنتی آپس میں طے نہیں ہوتی", genus->text, kind->text));
    }
    const Worth *group = one->type == W_GROUP ? one : two->type == W_GROUP ? two : NULL;
    if (group && number && !number->ndims) {
        Name *genus;
        return sd_eq(ju_total(j, group, &genus).amount, number->amount);
    }
    mixed_up("یہ دو الگ قسم کی چیزیں ہیں، برابر نہیں ہو سکتیں");
}

static bool smaller(Judge *j, const Worth *one, const Worth *two) {
    Worth a = *one, b = *two;
    Name *genus;
    if (a.type == W_GROUP) a = ju_total(j, one, &genus);
    if (b.type == W_GROUP) b = ju_total(j, two, &genus);
    if (!(a.type == W_MEASURE && b.type == W_MEASURE && wo_same_dims(a.dims, a.ndims, b.dims, b.ndims)))
        mixed_up("چھوٹا بڑا صرف ایک ہی ناپ کے عدد ہوتے ہیں");
    return sd_positive(sd_plus(b.amount, sd_times(a.amount, minus_one())));
}

/* (سچ یا جھوٹ، حساب کے لفظ) */
static bool weigh(Judge *j, Term *node, const char **note) {
    Term *sides[2] = {node->kids[0], node->kids[1]};
    Worth found[2];
    for (int i = 0; i < 2; i++) found[i] = ju_value_of(j, sides[i]);
    Str out = {.a = &scratch};
    str_add(&out, "");
    for (int i = 0; i < 2; i++) {
        const char *answer = ju_shown(j, &found[i], ju_preferred(sides[i]));
        const char *written = term_text(&held, sides[i]);
        if (strcmp(answer, written)) str_printf(&out, "%s%s = %s", out.len ? "، " : "", written, answer);
    }
    bool holds = node->tag == X_SAME ? same_value(j, &found[0], &found[1]) : smaller(j, &found[0], &found[1]);
    if (!out.len) str_printf(&out, "%s اور %s", term_text(&scratch, sides[0]), term_text(&scratch, sides[1]));
    *note = str_done(&out, &held);
    return holds;
}

/* نوع یا اکائی والی سطر کی غلطی کے لفظ، ورنہ NULL */
static const char *word_trouble(Judge *j, const Meaning *m) {
    Trap t;
    if (TRY(t, TRAP_MIXED | TRAP_NOANSWER | TRAP_UNDECIDED)) {
        const char *why = NULL;
        if (m->asked) ju_value_of(j, ar_tidy(m->asked));
        else {
            const LineRow *row = lf_get(&j->facts, m->line);
            for (int i = 0; i < row->n && !why; i++) {
                Statement s = ju_statement_of(j, row->facts[i]);
                if (!s.ok) continue;
                const char *note;
                bool holds = weigh(j, s.node, &note);
                if (holds == s.denied && (m->role == R_CLAIM || m->role == R_ASSUME))
                    why = arena_printf(&held, "حساب غلط ہے: %s", note);
            }
        }
        trap_pop(&t);
        return why;
    }
    if (t.kind == TRAP_MIXED) return t.message;
    if (t.kind == TRAP_NOANSWER) return "اس حساب کا کوئی جواب نہیں: صفر سے تقسیم، منفی کا جذر، یا بہت بڑا عدد";
    return NULL;
}

static Verdict therefore_words(Judge *j, const Meaning *m, const Statement *s) {
    j->now = m;
    j->concluded = true;
    const char *volatile note = NULL;
    volatile bool holds = false;
    Trap t;
    if (TRY(t, TRAP_UNDECIDED | TRAP_NOANSWER)) {
        const char *said;
        holds = weigh(j, s->node, &said);
        note = said;
        trap_pop(&t);
    } else {
        Verdict v = ju_verdict(j, m, A_LATER);
        ju_note(&v, t.kind == TRAP_UNDECIDED ? t.message : "یہ حساب نہیں نکلا");
        return v;
    }
    if (holds == s->denied) {
        ju_error(j, m->line, arena_printf(&held, "یہ نتیجہ غلط ہے۔ %s", note));
        Verdict v = ju_verdict(j, m, A_REFUSED);
        ju_note(&v, note);
        return v;
    }
    Verdict v = ju_verdict(j, m, A_LATER);
    ju_note(&v, note);
    ju_note(&v, "حساب ٹھیک ہے، مگر نوع اور اکائی والے حساب کا ثبوت Kernel ابھی نہیں جانچتا۔ اسے سوال (؟) سے پوچھیں");
    return v;
}

static Verdict question_words(Judge *j, const Meaning *m, const Statement *s) {
    Trap t;
    if (TRY(t, TRAP_UNDECIDED | TRAP_MIXED | TRAP_NOANSWER)) {
        const char *note;
        bool holds = weigh(j, s->node, &note);
        Verdict v = ju_verdict(j, m, holds != s->denied ? A_YES : A_NO);
        ju_note(&v, note);
        trap_pop(&t);
        return v;
    }
    Verdict v = ju_verdict(j, m, t.kind == TRAP_UNDECIDED ? A_UNKNOWN : A_LATER);
    ju_note(&v, t.kind == TRAP_NOANSWER ? "یہ حساب نہیں نکلا" : t.message);
    return v;
}

/* سب باتیں ایک ساتھ، اور ان کا ثبوت */
const Proof *ju_all_of(Judge *j, const TermVec *facts) {
    TermVec unique = {0};
    for (int i = 0; i < facts->n; i++)
        if (tv_index(&unique, facts->at[i]) < 0) PUSH(&held, unique, facts->at[i]);
    if (!unique.n) return NULL;
    Term *together = unique.at[unique.n - 1];
    for (int i = unique.n - 2; i >= 0; i--) together = x_opposite(x_nand(unique.at[i], together, false));
    return proven(j, together);
}

/* ---------------- ثبوت */

/* نتیجہ ثابت نہ ہوا تو جواب، وجہ اور الٹ کا ثبوت (حساب والا روپ) */
static Verdict why_not(Judge *j, const Meaning *m, Term *fact, const LineFacts *above, const Finding *found) {
    int line = m->line;
    const Proof *opposite = ju_decide_proof(j, above, x_opposite(fact));
    if (opposite) {
        Verdict v = ju_verdict(j, m, A_REFUSED);
        v.proof = opposite;
        const char *because = ju_because(j, j->now, above, opposite);
        ju_note(&v, *because ? because : arena_printf(&held, "اس کا الٹ نکلتا ہے: %s",
                                                      ds_text(&held, x_opposite(fact), NULL)));
        return v;
    }
    if (found->sums) {
        Verdict v = ju_verdict(j, m, A_LATER);
        ju_note(&v, ju_later(j, line, fact, above));
        return v;
    }
    LineFacts unsure = ju_merge(&j->pending, &j->unsure);
    if (unsure.n) {
        const Ints *needed = ju_needed(j, above, &unsure, fact);
        if (needed->n) {
            Verdict v = ju_verdict(j, m, A_LATER);
            ju_note(&v, arena_printf(&held, "یہ سطر %s پر کھڑا ہے، اور وہ ابھی طے نہیں", nums(needed)));
            return v;
        }
    }
    const char *waits = ju_waits_on_possible(j, above, fact);
    if (waits) {
        Verdict v = ju_verdict(j, m, A_UNKNOWN);
        ju_note(&v, waits);
        return v;
    }
    const char *hint = ju_hints(j, line, fact, above);
    Verdict v = ju_verdict(j, m, A_UNKNOWN);
    if (hint) ju_note(&v, hint);
    Strs dropped = {0};
    ju_add_dropped(j, line, &dropped);
    if (dropped.n) {
        ju_note(&v, dropped.at[0]);
        return v;
    }
    if (!found->world) {
        if (!hint) ju_note(&v, "ثبوت نہیں ملا، اور یہ بھی طے نہیں ہوا کہ ہے ہی نہیں۔ بیچ کا کوئی إذنْ لکھیں");
        return v;
    }
    LineFacts near = fd_related(&held, above, fact);
    TermVec facts = lf_all(&held, &near);
    const char *example = ds_picture(&held, found->world, fact, &facts);
    v.answer = A_REFUSED;
    v.world = found->world;
    if (!hint) ju_note(&v, arena_printf(&held, "ہو سکتا ہے کہ اوپر کی سب سطریں سچ ہوں اور یہ نہ ہو۔ مثال: %s", example));
    return v;
}

static Verdict therefore(Judge *j, const Meaning *m) {
    int line = m->line;
    Term *fact = fact_of(j, line);
    Statement s = ju_statement_of(j, fact);
    if (s.ok) return therefore_words(j, m, &s);
    j->now = m;
    j->concluded = true;
    LineFacts above = ju_merge(&j->closed, &j->open);
    Finding found = look(j, &above, fact, j->clashing);
    if (found.proof) {
        const Ints *on = ju_bases(j, found.proof->lines, found.proof->nlines);
        set_based(j, line, on);
        StepVec steps = {0};
        for (int i = 0; i < found.proof->nsteps; i++) PUSH(&held, steps, found.proof->steps[i]);
        StepVec whole = se_expand(&steps, &j->unfolded);
        Proof *unfolded = arena_alloc(&held, sizeof *unfolded);
        unfolded->nsteps = whole.n;
        unfolded->steps = arena_alloc(&held, (size_t)(whole.n + 1) * sizeof *unfolded->steps);
        for (int i = 0; i < whole.n; i++) {
            Step step = whole.at[i];
            if (step.nuses) {
                int *uses = arena_alloc(&held, (size_t)step.nuses * sizeof *uses);
                memcpy(uses, step.uses, (size_t)step.nuses * sizeof *uses);
                step.uses = uses;
            }
            unfolded->steps[i] = step;
        }
        LineProof entry = {line, unfolded};
        PUSH(&held, j->unfolded, entry);
        one_fact(&j->waiting, line, generalise(j, fact, unfolded));
        one_fact(&j->open, line, fact);
        Verdict v = ju_verdict(j, m, A_PROVED);
        v.proof = found.proof;
        v.modality = ju_modality_of(j, on);
        return v;
    }
    Verdict v = why_not(j, m, fact, &above, &found);
    if (v.answer == A_LATER) one_fact(&j->unsure, line, fact);
    else if (v.answer == A_REFUSED)
        ju_error(j, line, arena_printf(&held, "یہ نتیجہ اوپر کی سطروں سے نہیں نکلتا۔ %s", v.notes.n ? v.notes.at[0] : ""));
    return v;
}

/* ---------------- حساب جو ہو ہی نہیں سکتا */
static bool names_in(const Judge *j, const RiskVec *risks) {
    (void)j;
    for (int i = 0; i < risks->n; i++)
        if (risks->at[i].why == R_NUM && risks->at[i].thing->tag == X_INDIVIDUAL) return true;
    return false;
}

Term *ju_light(Branch *b, Term *thing) { return br_lightest(b, ar_tidy(thing)); }

/* کسی سطر میں ایسا حساب جو صرف عددوں سے طے نہیں ہوتا، جیسے س + 3 = 7 */
static bool letters_in(const LineFacts *lines) {
    for (int l = 0; l < lines->n; l++)
        for (int f = 0; f < lines->at[l].n; f++) {
            PartVec parts = {0};
            sh_inside(&scratch, lines->at[l].facts[f], &parts);
            for (int p = 0; p < parts.n; p++) {
                if (!fd_counts(parts.at[p].t)) continue;
                PartVec inner = {0};
                sh_inside(&scratch, parts.at[p].t, &inner);
                for (int i = 0; i < inner.n; i++)
                    if (inner.at[i].t->tag == X_CONSTANT || inner.at[i].t->tag == X_VARIABLE) return true;
            }
        }
    return false;
}

static void set_left(Search *s, long long limit) { s->left = limit ? limit : LLONG_MAX; }

/* ان چیزوں سے متعلق سطروں سے جو کچھ نکلتا ہے۔ سطریں آپس میں ٹکرائیں تو NULL */
Branch *ju_gathered(Judge *j, const LineFacts *given, Term *const *things, int n) {
    Term *about = x_same(things[0], things[0]);
    for (int i = 1; i < n; i++) about = x_nand(about, x_same(things[i], things[i]), false);
    LineFacts *lines = arena_alloc(&held, sizeof *lines);
    *lines = fd_related(&held, given, about);
    bool with = letters_in(lines);
    if (with) ju_load_libraries(j);
    Search *search = arena_alloc(&held, sizeof *search);
    se_init(search, lines, about, g_limits.search_first, &j->calc, with ? j->libs.at : NULL, with ? j->libs.n : 0);
    search->strict = true;                          /* سطریں ٹکرائیں تو پکڑا جائے */
    Branch *volatile branch = br_new(search);
    Trap t;
    if (TRY(t, TRAP_CLASH | TRAP_TIRED)) {
        for (int l = 0; l < lines->n; l++)
            for (int f = 0; f < lines->at[l].n; f++) {
                Term *fact = lines->at[l].facts[f];
                Step extra = {.line = lines->at[l].line};
                br_learn(branch, fact, se_write(search, RL_LINE, fact, NULL, 0, &extra, -1));
            }
        br_settle(branch, NULL);
        while (se_help(search, branch, NULL)) br_settle(branch, NULL);
        trap_pop(&t);
    } else {
        if (t.kind == TRAP_CLASH) return NULL;
        branch = br_new(search);
    }
    set_left(search, g_limits.search_last);
    return branch;
}

Branch *ju_settled(Judge *j, const LineFacts *lines, Term *const *things, int n) {
    Branch *branch = ju_gathered(j, lines, things, n);
    if (branch) return branch;
    LineFacts *none = arena_alloc(&held, sizeof *none);
    Search *search = arena_alloc(&held, sizeof *search);
    se_init(search, none, things[0], g_limits.search_last, &j->calc, NULL, 0);
    return br_new(search);
}

typedef struct { Branch *branch; } Light;
static Term *light_of(void *ctx, Term *term) {
    Branch *b = ctx;
    return b ? ju_light(b, term) : term;
}

typedef struct { Risk risk; Term *answer; const Ints *because; bool found; } Bad;

/* پہلا بگڑا ہوا حساب */
static Bad first_bad(Judge *j, const RiskVec *all, const LineFacts *lines) {
    RiskVec found = {0};
    for (int i = 0; i < all->n; i++)
        if (all->at[i].why != R_KIND || j->has_places) PUSH(&held, found, all->at[i]);
    if (!found.n) return (Bad){0};
    TermVec names = {0}, things = {0};
    for (int i = 0; i < found.n; i++) {
        if (found.at[i].why != R_KIND) continue;
        PartVec parts = {0};
        sh_inside(&held, found.at[i].thing, &parts);
        for (int p = 0; p < parts.n; p++)
            if (is_thing_name(parts.at[p].t)) PUSH(&held, names, parts.at[p].t);
    }
    for (int i = 0; i < found.n; i++)
        if (found.at[i].why != R_KIND) {
            Term *thing = ar_tidy(found.at[i].thing);
            if (tv_index(&things, thing) < 0) PUSH(&held, things, thing);
        }
    for (int i = 0; i < names.n; i++)
        if (tv_index(&things, names.at[i]) < 0) PUSH(&held, things, names.at[i]);
    Branch *lightest = things.n ? ju_settled(j, lines, things.at, things.n) : NULL;
    for (int i = 0; i < found.n; i++) {
        Risk *risk = &found.at[i];
        if (risk->why == R_KIND) {
            const char *why = wo_mixed(risk->whole, light_of, lightest);
            if (why) return (Bad){*risk, (Term *)(void *)x_leaf(X_VARIABLE, why), ints_new(&held, 0), true};
            continue;
        }
        Term *answer = light_of(lightest, risk->thing);
        if (wo_broken(risk, answer)) {
            const Proof *proof = ju_decide_proof(j, lines, x_same(ar_tidy(risk->thing), answer));
            return (Bad){*risk, answer, proof ? ju_bases(j, proof->lines, proof->nlines) : ints_new(&held, 0), true};
        }
    }
    return (Bad){0};
}

static const char *never(RiskWhy why) {
    return why == R_DIV ? "صفر سے تقسیم نہیں ہوتی" : "منفی عدد کا جذر نہیں ہوتا";
}

static const char *bad_sum(Judge *j, const Meaning *m, const LineFacts *lines) {
    int line = m->line;
    Bad bad = first_bad(j, &j->risks[line], lines);
    if (bad.found) {
        const Risk *risk = &bad.risk;
        if (risk->why == R_KIND) return bad.answer->s;          /* وجہ کے لفظ */
        if (risk->why == R_NUM && risk->thing->tag == X_INDIVIDUAL) return wo_no_worth(risk->thing);
        const char *because = bad.because->n ? arena_printf(&held, "سطر %s سے ", nums(bad.because)) : "";
        const char *thing = term_text(&held, risk->thing);
        if (risk->why == R_NUM)
            return arena_printf(&held, "%s عدد نہیں، %sوہ %s ہے۔ حساب صرف عددوں کا ہوتا ہے", thing, because,
                                term_text(&held, bad.answer));
        const char *why = x_is(ar_tidy(risk->thing), bad.answer) ? ""
            : arena_printf(&held, "، کیونکہ %s%s = %s ہے", because, thing, term_text(&held, bad.answer));
        return arena_printf(&held, "%s کا کوئی جواب نہیں%s۔ %s", term_text(&held, risk->whole), why, never(risk->why));
    }
    if (m->role == R_CLAIM || m->role == R_ASSUME) {       /* اس سطر سے اوپر کا کوئی حساب تو نہیں بگڑا */
        RiskVec above = {0};
        for (int l = 0; l < lines->n; l++) {
            int at = lines->at[l].line;
            if (at == line || at <= 0 || at > j->nlines_max) continue;
            for (int i = 0; i < j->risks[at].n; i++)
                if (j->risks[at].at[i].thing->tag != X_INDIVIDUAL) PUSH(&held, above, j->risks[at].at[i]);
        }
        for (int i = 0; i < j->risks[line].n; i++)
            if (j->risks[line].at[i].thing->tag != X_INDIVIDUAL) PUSH(&held, above, j->risks[line].at[i]);
        LineFacts with = ju_copy_lines(lines);
        const LineRow *row = lf_get(&j->facts, line);
        lf_set(&held, &with, line, row->facts, row->n);
        bad = first_bad(j, &above, &with);
    }
    if (bad.found) {
        const Risk *risk = &bad.risk;
        if (risk->why == R_KIND)
            return risk->line == line ? bad.answer->s
                : arena_printf(&held, "اس سے سطر %d کا حساب نہیں رہتا: %s", risk->line, bad.answer->s);
        const char *whole = risk->whole->tag == X_HOLDS && fd_counts(risk->whole)
            ? ds_text(&held, risk->whole, NULL) : term_text(&held, risk->whole);
        const char *thing = term_text(&held, risk->thing);
        if (risk->why == R_NUM)
            return arena_printf(&held, "اس سے %s عدد نہیں رہتا، %s بن جاتا ہے، مگر سطر %d میں %s ہے۔ "
                                       "حساب صرف عددوں کا ہوتا ہے", thing, term_text(&held, bad.answer), risk->line, whole);
        return arena_printf(&held, "اس سے %s = %s ہو جاتا ہے، اور سطر %d میں %s ہے۔ %s", thing,
                            term_text(&held, bad.answer), risk->line, whole, never(risk->why));
    }
    return NULL;
}

/* «'زيد' ؟» پر غلطی، جب 'زيد' کا نہ ناپ لکھا ہو نہ جگہ */
static const char *asked_without_worth(Judge *j, const Meaning *m) {
    Term *asked = m->asked;
    if (asked->tag != X_INDIVIDUAL) return NULL;
    Branch *branch = ju_settled(j, &j->closed, &asked, 1);
    if (wo_has_size(asked, light_of, branch)) return NULL;
    return wo_no_worth(asked);
}

/* صفر سے تقسیم، منفی کا جذر، یا حساب میں عدد کی جگہ فرد */
static const char *trouble_of(Judge *j, const Meaning *m) {
    int line = m->line;
    if (m->asks == ASK_WHAT || m->asks == ASK_WHICH) return NULL;       /* ان کا جواب خود وجہ بتاتا ہے، ایرر نہیں */
    if (m->role == R_UNIT && !map_get(&j->units, m->told->text)) return "اکائی صفر یا بے حد بڑے عدد سے نہیں بنتی";
    const LineRow *row = lf_get(&j->facts, line);
    if (m->role != R_DEFINITION) {
        bool words = m->asked && ju_has_words(j, m->asked);
        for (int i = 0; !m->asked && row && i < row->n && !words; i++) words = ju_has_words(j, row->facts[i]);
        if (words) return word_trouble(j, m);
    }
    LineFacts lines = m->role == R_QUESTION || m->role == R_ASK ? j->closed : ju_merge(&j->closed, &j->open);
    const char *why;
    if (m->asked && (why = asked_without_worth(j, m))) return why;
    return bad_sum(j, m, &lines);
}

/* ---------------- ایک سطر */
static bool judge_line(Judge *j, const Meaning *m, Verdict *out) {
    int line = m->line;
    const char *trouble = NULL;
    if (!lf_get(&j->closed, line) || names_in(j, &j->risks[line])) trouble = trouble_of(j, m);
    if (trouble) {
        drop(j, m, trouble);
        if (m->role == R_ASSUME || m->role == R_THEREFORE) after_broken_line(j);
        return false;
    }
    switch (m->role) {
    case R_CLAIM: return claim(j, m, out);
    case R_ASSUME: *out = assume(j, m); return true;
    case R_THEREFORE: *out = therefore(j, m); return true;
    case R_QUESTION: {
        Statement s = ju_statement_of(j, fact_of(j, line));
        *out = s.ok ? question_words(j, m, &s) : ju_question(j, m);
        if (m->asks == ASK_WHY) ju_why(out);
        return true;
    }
    case R_ASK:
        *out = m->asks == ASK_WHAT ? ju_what(j, m) : m->asks == ASK_WHICH ? ju_which(j, m) : ju_ask(j, m);
        return true;
    default: *out = ju_verdict(j, m, A_NONE); return true;
    }
}

void ju_run(Judge *j) {
    volatile int before = 0;
    for (volatile int i = 0; i < j->lines.n; i++) {
        const Meaning *m = j->lines.at[i];
        int line = m->line;
        volatile bool broke = false;
        for (int k = 0; k < j->broken.n; k++)
            if (j->broken.at[k] > before && j->broken.at[k] < line) { broke = true; break; }
        before = line;
        lim_clear();
        /* ایک سطر پورا کام ہے: اس کی عارضی چیزیں فیصلہ محفوظ ہونے کے بعد ہی چھوڑی جاتی ہیں */
        Mark temporary = arena_mark(&scratch), numbers = arena_mark(&num_arena);
        Verdict found;
        volatile bool good = false;
        Trap t;
        if (TRY(t, TRAP_DEPTH | TRAP_LIMIT | TRAP_TIRED | TRAP_NOANSWER)) {
            if (broke) after_broken_line(j);
            good = judge_line(j, m, &found);
            if (good) {
                if (found.answer == A_UNKNOWN || found.answer == A_LATER) found.limit = lim_note();
                PUSH(&held, j->verdicts, found);
            }
            trap_pop(&t);
        } else {
            arena_release(&scratch, temporary);         /* پہلے جگہ خالی، پھر غلطی */
            arena_release(&num_arena, numbers);
            if (t.kind == TRAP_LIMIT) lim_hit(t.limit);
            iv_add(&j->dropped, line);
            too_deep(j, line);
        }
        arena_release(&scratch, temporary);
        arena_release(&num_arena, numbers);
    }
    volatile int last = j->lines.n ? j->lines.at[j->lines.n - 1]->line : 0;
    lim_clear();
    Trap t;
    if (TRY(t, TRAP_DEPTH | TRAP_LIMIT | TRAP_TIRED | TRAP_NOANSWER)) {
        end_proof(j);
        trap_pop(&t);
    } else too_deep(j, last);
}

/* ---------------- شروع */
/* جن ناموں کی تعریف میں حساب ہے */
static void sum_definitions(Judge *j) {
    Senses waiting = {0};
    for (int i = 0; i < j->lines.n; i++) {
        const Meaning *m = j->lines.at[i];
        const LineRow *row = lf_get(&j->facts, m->line);
        if (m->role != R_DEFINITION || row->n != 2) continue;
        Term *core = ex_core(row->facts[0]);
        if (!(core->tag == X_NAND && core->n == 2 && core->kids[0]->tag == X_HOLDS)) continue;
        Term *body = x_opposite(core->kids[1]);
        for (Term *depth = row->facts[0]; depth->tag == X_FORALL; depth = depth->kids[1]) body = x_every(body);
        Sense sense = {core->kids[0]->name, body, {row->facts[0], row->facts[1]}};
        int at = 0;
        while (at < waiting.n && waiting.at[at].name != sense.name) at++;
        if (at < waiting.n) waiting.at[at] = sense;
        else PUSH(&held, waiting, sense);
    }
    for (;;) {
        Senses more = {0};
        for (int i = 0; i < waiting.n; i++) {
            if (ex_sense(&j->meanings, waiting.at[i].name)) continue;
            PartVec parts = {0};
            sh_inside(&held, waiting.at[i].body, &parts);
            bool sums = false;
            for (int p = 0; p < parts.n && !sums; p++) {
                Term *part = parts.at[p].t;
                sums = is_counted(part) || (part->tag == X_HOLDS && ex_sense(&j->meanings, part->name));
            }
            if (sums) PUSH(&held, more, waiting.at[i]);
        }
        if (!more.n) break;
        for (int i = 0; i < more.n; i++) PUSH(&held, j->meanings, more.at[i]);
    }
}

/* «مترٌ = 100 × سنمٌ» والی سطریں، آخر والی بنیاد تک */
static void unit_table(Judge *j) {
    for (int i = 0; i < j->lines.n; i++) {
        const Meaning *m = j->lines.at[i];
        if (m->role != R_UNIT) continue;
        const Unit *under = map_get(&j->units, m->unit_base->text);
        Trap t;
        if (!TRY(t, TRAP_NOANSWER)) continue;
        Surd factor = sd_times(count_of(x_leaf(X_NUMBER, m->unit_count)), under ? under->factor : sd_rat(q_of(1)));
        trap_pop(&t);
        if (!factor.n) continue;
        Unit *u = arena_alloc(&held, sizeof *u);
        *u = (Unit){factor, under ? under->base : m->unit_base};
        map_put(&j->units, m->told->text, u);
    }
}

/* ہر نوع کی جنس اور فصلیں، اور وہ سب لفظ جو کہیں فصل بنے */
static void kind_table(Judge *j) {
    for (int i = 0; i < j->lines.n; i++) {
        const Meaning *m = j->lines.at[i];
        if (m->role != R_DEFINITION || m->nfacts < 2) continue;
        Name *word = NULL;
        Names parts = {0};
        for (int f = 0; f + 1 < m->nfacts; f++) {       /* آخری بات الٹی طرف والی ہے */
            Term *fact = m->facts[f];
            if (fact->tag != X_FORALL || fact->kids[1]->tag != X_IFTHEN) continue;
            Term *one = fact->kids[1]->kids[0], *two = fact->kids[1]->kids[1];
            if (one->tag != X_HOLDS || one->n != 1 || two->tag != X_HOLDS || two->n != 1 || one->name->job != J_KIND)
                continue;
            if (!word) word = one->name;
            PUSH(&held, parts, two->name);
        }
        if (!word) continue;
        Genus g = {word, parts.at, parts.n};
        int at = 0;
        while (at < j->genus.n && j->genus.at[at].word != word) at++;
        if (at < j->genus.n) j->genus.at[at] = g;
        else PUSH(&held, j->genus, g);
        for (int k = 1; k < parts.n; k++) nv_add((Names *)(void *)&j->differences, parts.at[k]);
    }
}

static bool has_listed(Term *node) {
    Mark temporary = arena_mark(&scratch);
    PartVec parts = {0};
    sh_inside(&scratch, node, &parts);
    bool found = false;
    for (int i = 0; i < parts.n && !found; i++) found = parts.at[i].t->tag == X_LISTED;
    arena_release(&scratch, temporary);
    return found;
}

/* حساب، ناپ اور گنتی: تعریفیں، اکائیاں، نوعیں، اور وہ سطریں جن کا حساب ہو ہی نہیں سکتا */
static void begin_sums(Judge *j) {
    sum_definitions(j);
    unit_table(j);
    kind_table(j);
    int top = 0;
    for (int i = 0; i < j->el->nlines; i++)
        if (j->el->lines[i].line > top) top = j->el->lines[i].line;
    j->nlines_max = top;
    j->risks = arena_alloc(&held, (size_t)(top + 2) * sizeof *j->risks);
    for (int i = 0; i < j->lines.n; i++) {
        const Meaning *m = j->lines.at[i];
        int n = m->asked ? 1 : m->nfacts;           /* Python کے meaning.gates: حرف اپنے نام کے ساتھ */
        for (int k = 0; k < n; k++) {
            Term *node = m->asked ? m->asked : m->gates[k];
            j->has_places |= has_listed(node);
        }
        RiskVec risks = {0};
        Mark walks = arena_mark(&scratch);                  /* خطرے held میں جاتے ہیں، درخت کی فہرستیں عارضی */
        for (int k = 0; k < n; k++) wo_risks(&held, m->line, m->asked ? m->asked : m->gates[k], &risks);
        arena_release(&scratch, walks);
        j->risks[m->line] = risks;
    }
    for (int i = 0; i < j->lines.n;) {
        const Meaning *m = j->lines.at[i];
        RiskVec every = j->risks[m->line], some = {0};
        for (int k = 0; k < every.n; k++)
            if (!(every.at[k].why == R_NUM && every.at[k].thing->tag == X_INDIVIDUAL)) PUSH(&held, some, every.at[k]);
        j->risks[m->line] = some;
        const char *volatile trouble = NULL;
        if (lf_get(&j->closed, m->line)) {              /* تعریفیں سب سے پہلے */
            Trap t;
            lim_clear();
            if (TRY(t, TRAP_DEPTH | TRAP_LIMIT | TRAP_TIRED | TRAP_NOANSWER)) {
                trouble = trouble_of(j, m);
                trap_pop(&t);
            } else too_deep(j, m->line);
        }
        j->risks[m->line] = every;
        if (trouble) {
            drop(j, m, trouble);
            for (volatile int k = i; k + 1 < j->lines.n; k++) j->lines.at[k] = j->lines.at[k + 1];
            j->lines.n--;
        } else i++;
    }
}

void ju_init(Judge *j, const Elaborated *el) {
    memset(j, 0, sizeof *j);
    j->seen.a = j->zeros.a = j->units.a = &held;
    j->el = el;
    j->calc.court = j;
    tm_init(&j->calc.found, &held);
    j->modelling = true;
    for (int i = 0; i < el->nlines; i++) {
        const Meaning *m = &el->lines[i];
        Term *measure = fm_said_of_measure(m->gates, m->nfacts);
        if (measure) {
            ju_error(j, m->line, arena_printf(&held, "«%s» ناپ یا گنتی ہے، کوئی چیز یا فرد نہیں، اس لیے اس پر یہ حکم نہیں لگتا",
                                              term_text(&scratch, measure)));
            continue;
        }
        Trap t;
        lim_clear();
        if (TRY(t, TRAP_DEPTH | TRAP_LIMIT)) {
            Term **facts = arena_alloc(&held, (size_t)(m->nfacts + 1) * sizeof *facts);
            for (int k = 0; k < m->nfacts; k++) facts[k] = ar_tidy(m->gates[k]);
            lf_set(&held, &j->facts, m->line, facts, m->nfacts);
            PUSH(&held, j->lines, m);
            trap_pop(&t);
        } else too_deep(j, m->line);
    }
    for (int i = 0; i < el->nerrors; i++) iv_add(&j->broken, el->errors[i].line);
    for (int i = 0; i < j->errors.n; i++) iv_add(&j->broken, j->errors.at[i].line);
    for (int i = 0; i < j->broken.n; i++) iv_add(&j->dropped, j->broken.at[i]);
    for (int i = 0; i < j->lines.n; i++) {
        const Meaning *m = j->lines.at[i];
        if (m->role != R_DEFINITION && m->role != R_VALUE) continue;
        const LineRow *row = lf_get(&j->facts, m->line);
        lf_set(&held, &j->closed, m->line, row->facts, row->n);
    }
    start_proof(j);
    begin_sums(j);
}

/* ناپ اکائیوں سے (kernel.py کا Sums) */
static bool measure_work(Judge *j, Term *term, Measured *out) {
    if (ck_is_number(term, &j->calc)) {
        if (term->tag == X_LISTED) return false;
        *out = (Measured){term, NULL};
        return true;
    }
    Mark walk = arena_mark(&scratch);               /* حصوں کی فہرست صرف اسی جانچ تک */
    PartVec parts = {0};
    sh_inside(&scratch, term, &parts);
    bool unit = false, other = false;
    for (int i = 0; i < parts.n && !other; i++) {
        Term *part = parts.at[i].t;
        other = is_thing_name(part) || part->tag == X_WITNESS || part->tag == X_HOLDS || part->tag == X_LISTED;
        if (part->tag == X_QUANTITY && wo_is_unit_job(part->kids[1]->name)) unit = true;
        if (part->tag == X_NAME && wo_is_unit_job(part->name)) unit = true;
    }
    arena_release(&scratch, walk);
    if (other || !unit || !(term->tag == X_QUANTITY || term->tag == X_NAME || term->tag == X_ARITHMETIC
                   || term->tag == X_NEGATIVE || term->tag == X_ROOT))
        return false;
    volatile bool good = false;
    Trap t;
    if (TRY(t, TRAP_MIXED | TRAP_NOANSWER | TRAP_UNDECIDED)) {
        Worth found = ju_value_of(j, term);
        if (found.type == W_MEASURE) {
            Term *amount = ar_surd_term(found.amount);
            if (amount) {
                Term *dims = NULL;
                if (found.ndims) {
                    Term **each = arena_alloc(&scratch, (size_t)found.ndims * sizeof *each);
                    for (int i = 0; i < found.ndims; i++) {
                        Term *kids[2] = {x_name(found.dims[i].unit),
                                         x_leaf(X_NUMBER, arena_printf(&scratch, "%lld", found.dims[i].power))};
                        each[i] = x_tuple("dim", 2, kids);
                    }
                    dims = x_tuple("dims", found.ndims, each);
                }
                *out = (Measured){amount, dims};
                good = true;
            }
        }
        trap_pop(&t);
    }
    return good;
}

bool ar_measure(Calc *c, Term *term, Term **amount, Term **dims) {
    if (!c || !c->court) return false;
    Measured *found = tm_get(&c->found, term);
    if (!found) {
        found = arena_alloc(&held, sizeof *found);
        Measured out = {0};
        *found = measure_work(c->court, term, &out) ? out : (Measured){0};
        tm_put(&c->found, term, found);
    }
    if (!found->amount) return false;
    *amount = found->amount;
    *dims = found->dims;
    return true;
}

/* asked کی وہ قیمتیں جو ان سطروں سے نکلتی ہیں: ایک، یا «س = 3 یا س = −3» سے دو۔ یہ صرف تلاش ہے، ثبوت الگ بنتا ہے۔
   سطروں کے ساتھ کوئی بھی نہ چلے تو 0، پتا نہ چلے تو -1 */
int ju_answers(Judge *j, const LineFacts *lines, Term *asked, TermVec *out) {
    Branch *branch = ju_gathered(j, lines, &asked, 1);
    if (!branch) return 0;
    Term *answer = br_lightest(branch, asked);
    if (ck_is_number(answer, &j->calc)) {
        PUSH(&held, *out, answer);
        return 1;
    }
    TermVec gates = tm_keys(&branch->gates, &held);
    for (int g = 0; g < gates.n; g++) {
        Term *fact = gates.at[g], *letter = NULL;
        TermVec found = {0};
        while (fact->tag == X_NAND && fact->n == 2) {
            PUSH(&held, found, x_opposite(fact->kids[0]));
            fact = x_opposite(fact->kids[1]);
        }
        PUSH(&held, found, fact);
        bool all = true;
        for (int i = 0; i < found.n && all; i++) {
            Term *one = found.at[i];
            all = one->tag == X_SAME && (one->kids[0]->tag == X_CONSTANT || one->kids[0]->tag == X_VARIABLE)
                  && ck_is_number(one->kids[1], &j->calc) && (!letter || x_is(letter, one->kids[0]));
            if (all) letter = one->kids[0];
        }
        if (!all || !letter) continue;
        TermVec each = {0};
        bool numbers = true;
        for (int i = 0; i < found.n; i++) {
            Term *value = br_lightest(branch, sh_replace(answer, letter, found.at[i]->kids[1]));
            numbers &= ck_is_number(value, &j->calc);
            if (tv_index(&each, value) < 0) PUSH(&held, each, value);
        }
        if (!numbers) continue;
        for (int i = 0; i < each.n; i++)
            if (!ju_decide_proof(j, lines, x_opposite(x_same(asked, each.at[i])))) PUSH(&held, *out, each.at[i]);
        return out->n;
    }
    return -1;
}
