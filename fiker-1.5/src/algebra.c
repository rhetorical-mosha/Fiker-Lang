/* فکر لینگ کی الجبرا لائبریری (libraries/algebra.py)

   یہ خود کوئی فیصلہ نہیں سناتی۔ زبان پوچھتی ہے کہ «ان باتوں سے اور کیا نکلتا ہے؟»، یہ ثبوت کے قدم لکھ کر دیتی ہے، اور
   زبان ہر قدم جانچ کر مانتی ہے۔ ہر قدم زبان کے چھ قاعدوں میں سے ایک ہے، یا عددوں کا حساب، یا نیچے LAWS کا کوئی قانون۔

   پہلا حصہ سادہ شکل، دوسرا مساوات حل کرنا، تیسرا چھوٹا بڑا، چوتھا زبان سے بات چیت (help اور reason)۔ */
#include "lib.h"
#include "arith.h"

static const LawText LAWS[] = {
    {"جمع کی ترتیب", "س + ص = ص + س"},
    {"جمع کے بریکٹ", "(س + ص) + ع = س + (ص + ع)"},
    {"صفر جمع", "س + 0 = س"},
    {"گھٹانا", "س − ص = س + ص × (−1)"},
    {"نشان بدلنا", "−س = س × (−1)"},
    {"ضرب کی ترتیب", "س × ص = ص × س"},
    {"ضرب کے بریکٹ", "(س × ص) × ع = س × (ص × ع)"},
    {"ایک سے ضرب", "س × 1 = س"},
    {"صفر سے ضرب", "س × 0 = 0"},
    {"بریکٹ کھولنا", "س × (ص + ع) = س × ص + س × ع"},
    {"بانٹنا", "إنْ لا ص = 0 فَ س ÷ ص = س × (1 ÷ ص)"},
    {"بانٹ کر ضرب", "إنْ لا ص = 0 فَ (1 ÷ ص) × ص = 1"},
    {"مربع", "س^2 = س × س"},
    {"قوت 3", "س^3 = س^2 × س"}, {"قوت 4", "س^4 = س^3 × س"}, {"قوت 5", "س^5 = س^4 × س"},
    {"قوت 6", "س^6 = س^5 × س"}, {"قوت 7", "س^7 = س^6 × س"}, {"قوت 8", "س^8 = س^7 × س"},
    {"قوت 9", "س^9 = س^8 × س"}, {"قوت 10", "س^10 = س^9 × س"},
    {"جذر کا مربع", "إنْ لا س < 0 فَ (√س)^2 = س"},
    {"صفر والی ضرب", "إنْ س × ص = 0 فَ س = 0 أوْ ص = 0"},
    {"مربع منفی نہیں", "إنْ س × ص < 0 فَ لا س = ص"},
    {"جذر منفی نہیں", "إنْ لا س < 0 فَ لا √س < 0"},
    {"ایک طرف کا چھوٹا", "إنْ س < ص فَ لا ص < س"},
    {"چھوٹے سے چھوٹا", "إنْ لا ص < س وَ ص < ع فَ س < ع"},
    {"تین میں سے ایک", "إنْ لا س < ص وَ لا ص < س فَ س = ص"},
    {"چھوٹے میں جمع", "إنْ س < ص فَ س + ع < ص + ع"},
    {"چھوٹے کو ضرب", "إنْ 0 < ع وَ س < ص فَ س × ع < ص × ع"},
};

/* 11 اور اس سے بڑی قوت کا قانون مانگنے پر بنتا ہے */
static const char *make_law(const char *title) {
    static const char HEAD[] = "قوت ";
    if (strncmp(title, HEAD, sizeof HEAD - 1)) return NULL;
    char *end;
    long long n = strtoll(title + sizeof HEAD - 1, &end, 10);
    if (*end || n < 11) return NULL;
    return arena_printf(&held, "س^%lld = س^%lld × س", n, n - 1);
}

/* ---------------- چھوٹے اوزار */
static Term *digit(const char *text) { return x_leaf(X_NUMBER, text); }
#define ZERO digit("0")
#define ONE digit("1")
#define MINUS digit("−1")
#define TWO digit("2")

static Term *plus(Term *a, Term *b) { return x_arithmetic("+", a, b); }
static Term *minus(Term *a, Term *b) { return x_arithmetic("−", a, b); }
static Term *times(Term *a, Term *b) { return x_arithmetic("×", a, b); }
static Term *over(Term *a, Term *b) { return x_arithmetic("÷", a, b); }
static Term *squared(Term *a) { return x_arithmetic("^", a, TWO); }
static Term *root_of(Term *a) { return x_one(X_ROOT, a); }
static Term *negative(Term *a) { return x_one(X_NEGATIVE, a); }
static Term *less(Term *a, Term *b) { return x_less(a, b, false); }
static Term *nothing_below(void) { return x_opposite(less(ZERO, ZERO)); }

static bool arithmetic(const Term *t, const char *sign) { return t->tag == X_ARITHMETIC && !strcmp(t->s, sign); }
static bool is_letter(const Term *t) { return t->tag == X_CONSTANT || t->tag == X_VARIABLE; }
static const char *tt(Term *t) { return term_text(&held, t); }

static _Noreturn void stuck(void) { trap_raise(TRAP_STUCK, "الجبرا کے بس کی نہیں"); }

/* بات کے حرف، ہر ایک ایک بار */
static TermVec letters_of(Term *node) {
    TermVec out = {0};
    PartVec parts = {0};
    sh_inside(&scratch, node, &parts);
    for (int i = 0; i < parts.n; i++)
        if (is_letter(parts.at[i].t) && tv_index(&out, parts.at[i].t) < 0) PUSH(&scratch, out, parts.at[i].t);
    return out;
}
static bool lettered(Term *node) { return letters_of(node).n > 0; }

static bool has_tag(Term *node, XTag tag) {
    PartVec parts = {0};
    sh_inside(&scratch, node, &parts);
    for (int i = 0; i < parts.n; i++)
        if (parts.at[i].t->tag == tag) return true;
    return false;
}

/* ان میں کہیں کسی حرف سے بانٹا گیا ہے */
static bool below_letter(Term *const *terms, int n) {
    for (int t = 0; t < n; t++) {
        PartVec parts = {0};
        sh_inside(&scratch, terms[t], &parts);
        for (int i = 0; i < parts.n; i++)
            if (arithmetic(parts.at[i].t, "÷") && lettered(parts.at[i].t->kids[1])) return true;
    }
    return false;
}

/* ---------------- حالت */
typedef struct {
    Book *book;
    TMap known;                 /* بات → قدم */
    Calc *calc;
    TMap memo;                  /* جملہ → Made */
    TMap asked;                 /* بات → قدم، یا «نہیں» */
} Algebra;

typedef struct { Term *t; int at; } Made;          /* (پکی شکل، قدم) */

static Term *fact_at(Algebra *a, int at) { return bk_fact(a->book, at); }
static bool knows(Algebra *a, Term *fact) { return tm_has(&a->known, fact); }
static int known_at(Algebra *a, Term *fact) { return VAL_INT(tm_get(&a->known, fact)); }

static int law(Algebra *a, const char *name, int n, Term *x, Term *y, Term *z) {
    Term *things[] = {x, y, z};
    return bk_law(a->book, name, things, n);
}
#define LAW1(name, x) law(a, name, 1, x, NULL, NULL)
#define LAW2(name, x, y) law(a, name, 2, x, y, NULL)
#define LAW3(name, x, y, z) law(a, name, 3, x, y, z)

static int result1(Algebra *a, int at, int known, const char *note) { return bk_result(a->book, at, &known, 1, note); }
static int equal_step(Algebra *a, int why, int before, Term *fact) { return bk_equal(a->book, why, before, fact, ""); }
static int need(int at) {
    if (at < 0) stuck();
    return at;
}

static Term *number(Algebra *a, Term *term) {
    Term *answer = ar_calc(a->calc, term);
    if (!answer) stuck();
    return answer;
}

static bool is_number(Algebra *a, Term *term) { return ck_is_number(term, a->calc); }

/* −1، 0 یا 1 */
static int sign_of(Algebra *a, Term *value) {
    if (x_is(value, ZERO)) return 0;
    return ar_less(a->calc, value, ZERO) == TV_TRUE ? -1 : 1;
}

static int sure(Algebra *a, Term *fact);
static int compare(Algebra *a, Term *goal);

/* «term = 0 نہیں» کا قدم، نہ ملے تو -1 */
static int not_zero(Algebra *a, Term *term) {
    Book *bk = a->book;
    if (is_number(a, term)) return x_is(term, ZERO) ? -1 : bk_sum(bk, x_opposite(x_same(term, ZERO)), "");
    for (int way = 0; way < 2; way++) {
        Term *fact = x_opposite(way ? x_same(ZERO, term) : x_same(term, ZERO));
        if (!knows(a, fact)) continue;
        if (x_is(fact->kids[0]->kids[0], term)) return known_at(a, fact);
        int supposed = bk_suppose(bk, x_same(term, ZERO));
        int same = bk_same(bk, term);
        int turned = equal_step(a, supposed, same, x_same(ZERO, term));
        return bk_absurd(bk, supposed, turned, known_at(a, fact), "");
    }
    for (int way = 0; way < 2; way++) {
        int at = sure(a, way ? less(term, ZERO) : less(ZERO, term));
        if (at < 0) continue;
        int supposed = bk_suppose(bk, x_same(term, ZERO));
        int wrong = equal_step(a, supposed, at, less(ZERO, ZERO));
        int right = bk_sum(bk, nothing_below(), "");
        return bk_absurd(bk, supposed, wrong, right, "");
    }
    return -1;
}

static int not_negative(Algebra *a, Term *term) { return sure(a, x_opposite(less(term, ZERO))); }
static int positive(Algebra *a, Term *term) { return sure(a, less(ZERO, term)); }

static bool any_less(Term *fact) {
    PartVec parts = {0};
    sh_inside(&scratch, fact, &parts);
    for (int i = 0; i < parts.n; i++)
        if (x_less_holds(parts.at[i].t)) return true;
    return false;
}

/* چھوٹے بڑے کی بات کا قدم: معلوم ہو، حساب سے ہو، یا معلوم باتوں سے نکلے */
static int sure(Algebra *a, Term *fact) {
    DEEP();
    if (knows(a, fact)) return known_at(a, fact);
    if (!lettered(fact)) return ck_by_sum(a->calc, fact) ? bk_sum(a->book, fact, "") : -1;
    bool clues = false;
    TM_EACH(a->known, i)
        if (any_less(a->known.e[i].key)) { clues = true; break; }
    if (!clues) {                   /* مربع منفی نہیں ہوتا، یہ بتائے بغیر معلوم ہے */
        PartVec parts = {0};
        sh_inside(&scratch, fact, &parts);
        for (int i = 0; i < parts.n && !clues; i++) clues = arithmetic(parts.at[i].t, "^");
    }
    if (!tm_has(&a->asked, fact) && clues) {
        TMap memo = tm_copy(&a->memo, &scratch);
        tm_put(&a->asked, fact, INT_VAL(-1));       /* یہی بات پھر پوچھی جائے تو «معلوم نہیں» */
        Trap t;
        if (TRY(t, TRAP_STUCK)) {
            int at = compare(a, fact);
            tm_put(&a->asked, fact, INT_VAL(at));
            trap_pop(&t);
        }
        a->memo = memo;
    }
    void *found = tm_get(&a->asked, fact);
    return found ? VAL_INT(found) : -1;
}

/* ================================================================ پہلا حصہ: سادہ شکل
   ہر جملہ ایک ہی پکی شکل میں: ٹکڑا + (ٹکڑا + (... + 0))۔ ہر ٹکڑا «حرف × (حرف × (... × 1)) × عدد» */

/* برابریوں کی زنجیر: first = ... = now، at اس کا قدم ہے */
typedef struct { Algebra *a; Term *first, *now; int at; } Chain;

static Chain chain(Algebra *a, Term *first) { return (Chain){a, first, first, -1}; }

static Made chain_end(Chain *c) {
    return (Made){c->now, c->at < 0 ? bk_same(c->a->book, c->first) : c->at};
}

static void to(Chain *c, Term *now, int why) {
    need(why);
    if (x_is(now, c->now)) return;
    Term *fact = x_same(c->first, now);
    if (c->at < 0 && x_is(fact_at(c->a, why), fact)) c->at = why;
    else c->at = equal_step(c->a, why, chain_end(c).at, fact);
    c->now = now;
}

static void to_made(Chain *c, Made made) { to(c, made.t, made.at); }

/* order(atom): پہلے حرف، پھر باقی، لکھائی سے */
static int order_cmp(Term *x, Term *y) {
    bool wx = has_tag(x, X_WITNESS), wy = has_tag(y, X_WITNESS);
    bool fx = wx || !is_letter(x), fy = wy || !is_letter(y);
    if (fx != fy) return fx - fy;
    int c = strcmp(term_text(&scratch, x), term_text(&scratch, y));
    if (c) return c;
    return x->same->id < y->same->id ? -1 : x->same->id > y->same->id;
}

/* «س × (ص × 1)» سے (س، ص) */
static TermVec atoms(Term *product) {
    TermVec out = {0};
    while (!x_is(product, ONE)) {
        if (product->tag != X_ARITHMETIC) stuck();
        PUSH(&scratch, out, product->kids[0]);
        product = product->kids[1];
    }
    return out;
}

/* بڑی قوت والا ٹکڑا پہلے: rank(one) < rank(two) */
static bool rank_less(Term *one, Term *two) {
    TermVec x = atoms(one), y = atoms(two);
    if (x.n != y.n) return x.n > y.n;
    for (int i = 0; i < x.n; i++) {
        int c = order_cmp(x.at[i], y.at[i]);
        if (c) return c < 0;
    }
    return false;
}

/* پکی شکل سے {حرفوں کی ضرب: عدد} */
typedef struct { Term *key, *value; } Piece_;
typedef VEC(Piece_) Pieces;

static Term *piece_get(const Pieces *p, const Term *key) {
    for (int i = 0; i < p->n; i++)
        if (x_is(p->at[i].key, key)) return p->at[i].value;
    return NULL;
}

static void piece_put(Pieces *p, Term *key, Term *value) {
    for (int i = 0; i < p->n; i++)
        if (x_is(p->at[i].key, key)) { p->at[i].value = value; return; }
    Piece_ one = {key, value};
    PUSH(&scratch, *p, one);
}

static Pieces pieces(Term *total) {
    Pieces out = {0};
    while (!x_is(total, ZERO)) {
        if (total->tag != X_ARITHMETIC || total->kids[0]->tag != X_ARITHMETIC) stuck();
        piece_put(&out, total->kids[0]->kids[0], total->kids[0]->kids[1]);
        total = total->kids[1];
    }
    return out;
}

static bool minus_digits(const Term *t) { return t->tag == X_NUMBER && !strncmp(t->s, "−", strlen("−")); }

/* پکی شکل سے پڑھنے والی شکل، جیسے س² + 5 × س − 6 */
static Term *pretty(Term *total) {
    Term *whole = NULL;
    Pieces all = pieces(total);
    for (int p = 0; p < all.n; p++) {
        TermVec found = atoms(all.at[p].key);
        Term *value = all.at[p].value;
        bool below = minus_digits(value);
        Term *size = below ? digit(value->s + strlen("−")) : value;
        Term *term = found.n && x_is(size, ONE) ? NULL : size;
        for (int i = 0; i < found.n; i++) {
            bool seen = false;
            for (int k = 0; k < i && !seen; k++) seen = x_is(found.at[k], found.at[i]);
            if (seen) continue;
            int power = 0;
            for (int k = 0; k < found.n; k++) power += x_is(found.at[k], found.at[i]);
            Term *atom = found.at[i];
            if (power != 1) atom = x_arithmetic("^", atom, digit(arena_printf(&scratch, "%d", power)));
            term = term ? times(term, atom) : atom;
        }
        if (whole) whole = below ? minus(whole, term) : plus(whole, term);
        else if (below)                                 /* −3، −س یا −3 × س */
            whole = !found.n ? value : x_is(size, ONE) ? negative(term) : sh_replace(term, size, value);
        else whole = term;
    }
    return whole ? whole : ZERO;
}

static Made normal(Algebra *a, Term *term);
static Made make_normal(Algebra *a, Term *term);
static Made add(Algebra *a, Term *one, Term *two);
static Made multiply(Algebra *a, Term *one, Term *two);
static Made spread(Algebra *a, Term *piece, Term *total);
static Made pair(Algebra *a, Term *one, Term *two);
static Made merge(Algebra *a, Term *one, Term *two);
static Made cancel(Algebra *a, Chain *line, Term *first, Term *rest);
static Term *ratio(Algebra *a, Term *one, Term *two);
static int equal(Algebra *a, Term *one, Term *two, const char *note);

/* دونوں حصوں کی پکی شکل بنا کر انہیں جوڑنا یا ضرب دینا */
static Made joined(Algebra *a, Chain *line, Made (*how)(Algebra *, Term *, Term *), Term *left, Term *right) {
    const char *sign = line->now->s;
    Made one = normal(a, left);
    to(line, x_arithmetic(sign, one.t, right), one.at);
    Made two = normal(a, right);
    to(line, x_arithmetic(sign, one.t, two.t), two.at);
    to_made(line, how(a, one.t, two.t));
    return chain_end(line);
}

/* above ÷ below، جب below صفر نہیں */
static Made divide(Algebra *a, Chain *line, Term *above, Term *below, int fine) {
    Term *part = over(ONE, below);
    if (!is_number(a, below)) {             /* اوپر نیچے والے کا کوئی گنا ہو تو کٹ جاتا ہے */
        Term *x = normal(a, above).t;
        Term *y = normal(a, below).t;
        Term *value = ratio(a, x, y);
        if (value) {
            Term *many = times(value, below);
            to(line, over(many, below), equal(a, above, many, ""));
            to(line, times(many, part), result1(a, LAW2("بانٹنا", below, many), fine, ""));
            to(line, times(value, times(below, part)), LAW3("ضرب کے بریکٹ", value, below, part));
            to(line, times(value, times(part, below)), LAW2("ضرب کی ترتیب", below, part));
            to(line, times(value, ONE), result1(a, LAW1("بانٹ کر ضرب", below), fine, ""));
            to_made(line, normal(a, line->now));
            return chain_end(line);
        }
    }
    to(line, times(above, part), result1(a, LAW2("بانٹنا", below, above), fine, ""));
    return joined(a, line, multiply, above, part);
}

static Made normal(Algebra *a, Term *term) {
    DEEP();
    Made *found = tm_get(&a->memo, term);
    if (found) return *found;
    Term *key = x_tuple("سادہ", 1, &term);
    Made *saved = tm_get(a->book->plain, key);
    if (!saved) {
        Made made = make_normal(a, term);
        saved = arena_alloc(&scratch, sizeof *saved);
        *saved = made;
        bool local = a->book->search->needs.at[made.at]->n > 0;
        PartVec parts = {0};
        sh_inside(&scratch, term, &parts);
        for (int i = 0; i < parts.n && !local; i++)
            local = parts.at[i].t->tag == X_ROOT || arithmetic(parts.at[i].t, "÷");
        if (local) {                        /* صرف ان باتوں کے ہوتے ہوئے ٹھیک ہے */
            tm_put(&a->memo, term, saved);
            return made;
        }
        tm_put(a->book->plain, key, saved);
    }
    tm_put(&a->memo, term, saved);
    return *saved;
}

static Made make_normal(Algebra *a, Term *term) {
    Chain line = chain(a, term);
    Term *answer = ar_calc(a->calc, term);
    if (answer) {
        if (!x_is(answer, term)) to(&line, answer, bk_sum(a->book, x_same(term, answer), ""));
        if (x_is(answer, ZERO)) return chain_end(&line);
        Term *one = times(ONE, answer);
        to(&line, times(answer, ONE), LAW1("ایک سے ضرب", answer));
        to(&line, one, LAW2("ضرب کی ترتیب", answer, ONE));
        to(&line, plus(one, ZERO), LAW1("صفر جمع", one));
        return chain_end(&line);
    }
    Term *left = term->n > 0 ? term->kids[0] : NULL, *right = term->n > 1 ? term->kids[1] : NULL;
    if (arithmetic(term, "+")) return joined(a, &line, add, left, right);
    if (arithmetic(term, "−")) {
        Term *turned = times(right, MINUS);
        to(&line, plus(left, turned), LAW2("گھٹانا", left, right));
        return joined(a, &line, add, left, turned);
    }
    if (term->tag == X_NEGATIVE) {
        to(&line, times(left, MINUS), LAW1("نشان بدلنا", left));
        return joined(a, &line, multiply, left, MINUS);
    }
    if (arithmetic(term, "×")) return joined(a, &line, multiply, left, right);
    if (arithmetic(term, "^")) {
        /* قوت 2 یا اس سے بڑا پورا عدد؛ 1 پر الجبرا کچھ نہیں کرتا */
        if (right->tag != X_NUMBER || strspn(right->s, "0123456789") != strlen(right->s) || strlen(right->s) > 15) stuck();
        long long least = strtoll(right->s, NULL, 10) - 1;
        if (least < 1) stuck();
        se_spend(a->book->search);
        Term *below = least == 1 ? left : x_arithmetic("^", left, digit(arena_printf(&scratch, "%lld", least)));
        const char *name = least == 1 ? "مربع" : arena_printf(&scratch, "قوت %lld", least + 1);
        to(&line, times(below, left), LAW1(name, left));
        return joined(a, &line, multiply, below, left);
    }
    if (arithmetic(term, "÷") && (!x_is(left, ONE) || is_number(a, right))) {
        int fine = not_zero(a, right);
        if (fine >= 0) return divide(a, &line, left, right, fine);
    }
    Term *whole = times(term, ONE);             /* ایک حرف، یا وہ چیز جسے کھولا نہیں جا سکتا */
    to(&line, whole, LAW1("ایک سے ضرب", term));
    to(&line, times(whole, ONE), LAW1("ایک سے ضرب", whole));
    to(&line, plus(times(whole, ONE), ZERO), LAW1("صفر جمع", times(whole, ONE)));
    return chain_end(&line);
}

/* one = عدد × two ہو تو وہ عدد */
static Term *ratio(Algebra *a, Term *one, Term *two) {
    Pieces x = pieces(one), y = pieces(two);
    bool same = x.n == y.n;
    for (int i = 0; i < x.n && same; i++) same = x_is(x.at[i].key, y.at[i].key);
    if (!y.n || !same) return y.n && !x.n ? ZERO : NULL;
    Term *found = NULL;
    for (int i = 0; i < x.n; i++) {
        Term *value = ar_calc(a->calc, over(x.at[i].value, piece_get(&y, x.at[i].key)));
        if (!value || (found && !x_is(found, value))) return NULL;
        found = value;
    }
    return found;
}

/* دو پکی شکلوں کی جمع */
static Made add(Algebra *a, Term *one, Term *two) {
    DEEP();
    Chain line = chain(a, plus(one, two));
    if (x_is(two, ZERO)) {
        to(&line, one, LAW1("صفر جمع", one));
        return chain_end(&line);
    }
    if (x_is(one, ZERO)) {
        to(&line, plus(two, ZERO), LAW2("جمع کی ترتیب", ZERO, two));
        to(&line, two, LAW1("صفر جمع", two));
        return chain_end(&line);
    }
    Term *first = one->kids[0], *second = two->kids[0];
    if (rank_less(second->kids[0], first->kids[0])) {       /* دوسری کا پہلا ٹکڑا آگے آتا ہے */
        to(&line, plus(plus(one, second), two->kids[1]), LAW3("جمع کے بریکٹ", one, second, two->kids[1]));
        to(&line, plus(plus(second, one), two->kids[1]), LAW2("جمع کی ترتیب", one, second));
        to(&line, plus(second, plus(one, two->kids[1])), LAW3("جمع کے بریکٹ", second, one, two->kids[1]));
        Made rest = add(a, one, two->kids[1]);
        to(&line, plus(second, rest.t), rest.at);
        return chain_end(&line);
    }
    Made rest = add(a, one->kids[1], two);
    to(&line, plus(first, plus(one->kids[1], two)), LAW3("جمع کے بریکٹ", first, one->kids[1], two));
    to(&line, plus(first, rest.t), rest.at);
    if (!x_is(first->kids[0], second->kids[0])) return chain_end(&line);
    Term *product = first->kids[0];
    Term *value = number(a, plus(first->kids[1], second->kids[1]));
    Term *tail = rest.t->kids[1];
    to(&line, plus(plus(first, second), tail), LAW3("جمع کے بریکٹ", first, second, tail));
    Term *both = plus(first->kids[1], second->kids[1]);
    to(&line, plus(times(product, both), tail), LAW3("بریکٹ کھولنا", product, first->kids[1], second->kids[1]));
    to(&line, plus(times(product, value), tail), bk_sum(a->book, x_same(both, value), ""));
    if (!x_is(value, ZERO)) return chain_end(&line);
    to(&line, plus(ZERO, tail), LAW1("صفر سے ضرب", product));
    to_made(&line, add(a, ZERO, tail));
    return chain_end(&line);
}

/* دو پکی شکلوں کی ضرب */
static Made multiply(Algebra *a, Term *one, Term *two) {
    DEEP();
    Chain line = chain(a, times(one, two));
    if (x_is(one, ZERO)) {
        to(&line, times(two, ZERO), LAW2("ضرب کی ترتیب", ZERO, two));
        to(&line, ZERO, LAW1("صفر سے ضرب", two));
        return chain_end(&line);
    }
    Term *first = one->kids[0], *rest = one->kids[1];
    if (x_is(rest, ZERO)) {
        to(&line, times(first, two), LAW1("صفر جمع", first));
        to_made(&line, spread(a, first, two));
        return chain_end(&line);
    }
    to(&line, times(two, one), LAW2("ضرب کی ترتیب", one, two));
    to(&line, plus(times(two, first), times(two, rest)), LAW3("بریکٹ کھولنا", two, first, rest));
    to(&line, plus(times(first, two), times(two, rest)), LAW2("ضرب کی ترتیب", two, first));
    to(&line, plus(times(first, two), times(rest, two)), LAW2("ضرب کی ترتیب", two, rest));
    Made left = spread(a, first, two);
    to(&line, plus(left.t, times(rest, two)), left.at);
    Made right = multiply(a, rest, two);
    to(&line, plus(left.t, right.t), right.at);
    to_made(&line, add(a, left.t, right.t));
    return chain_end(&line);
}

/* ایک ٹکڑے کی ضرب پوری پکی شکل سے */
static Made spread(Algebra *a, Term *piece, Term *total) {
    DEEP();
    Chain line = chain(a, times(piece, total));
    if (x_is(total, ZERO)) {
        to(&line, ZERO, LAW1("صفر سے ضرب", piece));
        return chain_end(&line);
    }
    Term *first = total->kids[0], *rest = total->kids[1];
    to(&line, plus(times(piece, first), times(piece, rest)), LAW3("بریکٹ کھولنا", piece, first, rest));
    Made one = pair(a, piece, first);
    to(&line, plus(one.t, times(piece, rest)), one.at);
    Made more = spread(a, piece, rest);
    to(&line, plus(one.t, more.t), more.at);
    if (x_is(more.t, ZERO) || rank_less(one.t->kids[0], more.t->kids[0]->kids[0])) return chain_end(&line);
    to(&line, plus(plus(one.t, ZERO), more.t), LAW1("صفر جمع", one.t));
    to_made(&line, add(a, plus(one.t, ZERO), more.t));
    return chain_end(&line);
}

/* دو ٹکڑوں کی ضرب: (حرف × عدد) × (حرف × عدد) */
static Made pair(Algebra *q, Term *one, Term *two) {
    Algebra *a = q;
    Chain line = chain(a, times(one, two));
    Term *x = one->kids[0], *c = one->kids[1], *b = two->kids[0], *d = two->kids[1];
    to(&line, times(x, times(c, two)), LAW3("ضرب کے بریکٹ", x, c, two));
    to(&line, times(x, times(times(c, b), d)), LAW3("ضرب کے بریکٹ", c, b, d));
    to(&line, times(x, times(times(b, c), d)), LAW2("ضرب کی ترتیب", c, b));
    to(&line, times(x, times(b, times(c, d))), LAW3("ضرب کے بریکٹ", b, c, d));
    to(&line, times(times(x, b), times(c, d)), LAW3("ضرب کے بریکٹ", x, b, times(c, d)));
    Term *value = number(a, times(c, d));
    to(&line, times(times(x, b), value), bk_sum(a->book, x_same(times(c, d), value), ""));
    Made product = merge(a, x, b);
    to(&line, times(product.t, value), product.at);
    return chain_end(&line);
}

/* حرفوں کی دو ضربیں ایک ترتیب میں */
static Made merge(Algebra *a, Term *one, Term *two) {
    DEEP();
    Chain line = chain(a, times(one, two));
    if (x_is(two, ONE)) {
        to(&line, one, LAW1("ایک سے ضرب", one));
        return chain_end(&line);
    }
    if (x_is(one, ONE)) {
        to(&line, times(two, ONE), LAW2("ضرب کی ترتیب", ONE, two));
        to(&line, two, LAW1("ایک سے ضرب", two));
        return chain_end(&line);
    }
    Term *first = one->kids[0], *second = two->kids[0];
    Made rest;
    if (order_cmp(first, second) <= 0) {
        to(&line, times(first, times(one->kids[1], two)), LAW3("ضرب کے بریکٹ", first, one->kids[1], two));
        rest = merge(a, one->kids[1], two);
    } else {
        to(&line, times(times(one, second), two->kids[1]), LAW3("ضرب کے بریکٹ", one, second, two->kids[1]));
        to(&line, times(times(second, one), two->kids[1]), LAW2("ضرب کی ترتیب", one, second));
        to(&line, times(second, times(one, two->kids[1])), LAW3("ضرب کے بریکٹ", second, one, two->kids[1]));
        first = second;
        rest = merge(a, one, two->kids[1]);
    }
    to(&line, times(first, rest.t), rest.at);
    return cancel(a, &line, first, rest.t);
}

/* س × (1 ÷ س) کٹ کر 1 رہ جاتا ہے، اور √س × √س سے س */
static Made cancel(Algebra *a, Chain *line, Term *first, Term *rest) {
    Book *bk = a->book;
    Term *part = over(ONE, first);
    TermVec found = atoms(rest);
    if (first->tag == X_ROOT && is_letter(first->kids[0]) && tv_index(&found, first) >= 0) {
        Term *inner = first->kids[0], *last = rest->kids[1];
        int fine = not_negative(a, inner);
        if (fine >= 0) {
            to(line, times(times(first, first), last), LAW3("ضرب کے بریکٹ", first, first, last));
            int whole = result1(a, LAW1("جذر کا مربع", inner), fine, "");
            int square = LAW1("مربع", first);
            to(line, times(inner, last), equal_step(a, square, whole, x_same(times(first, first), inner)));
            to(line, times(times(inner, ONE), last), LAW1("ایک سے ضرب", inner));
            to_made(line, merge(a, times(inner, ONE), last));
            return chain_end(line);
        }
    }
    int at = tv_index(&found, part);
    if (at < 0) return chain_end(line);
    Term *others = ONE;
    for (int i = found.n - 1; i >= 0; i--)
        if (i != at) others = times(found.at[i], others);
    Made again = merge(a, times(part, ONE), others);        /* rest = (1 ÷ س) × باقی */
    if (!x_is(again.t, rest)) stuck();
    to(line, times(first, times(times(part, ONE), others)), again.at);
    to(line, times(first, times(part, others)), LAW1("ایک سے ضرب", part));
    to(line, times(times(first, part), others), LAW3("ضرب کے بریکٹ", first, part, others));
    to(line, times(times(part, first), others), LAW2("ضرب کی ترتیب", first, part));
    int fine = need(not_zero(a, first));
    (void)bk;
    to(line, times(ONE, others), result1(a, LAW1("بانٹ کر ضرب", first), fine, ""));
    to(line, times(others, ONE), LAW2("ضرب کی ترتیب", ONE, others));
    to(line, others, LAW1("ایک سے ضرب", others));
    return chain_end(line);
}

/* «one = two» کا قدم، اگر یہ ہر عدد پر سچ ہے، ورنہ -1 */
static int equal(Algebra *a, Term *one, Term *two, const char *note) {
    Made left = normal(a, one);
    Made right = normal(a, two);
    return x_is(left.t, right.t) ? bk_equal(a->book, right.at, left.at, x_same(one, two), note) : -1;
}

/* ================================================================ دوسرا حصہ: مساوات حل کرنا */

typedef struct { Term *left, *right; } Pair;

/* Python کے lambda: کام اور اس کی یاد رکھی ہوئی چیزیں */
typedef struct Prover Prover;
struct Prover {
    int (*run)(Algebra *a, const Prover *self, int at, const char *note);
    Term *t[6];
    int at[2];
    const Prover *inner[2];
    Pair old[2], new_[2];
    bool flag;
};

typedef struct { const char *note; int nnew; Pair new_[2]; const Prover *prove; bool some; } Turn;

static const Turn NO_TURN = {0};

static Prover *prover(int (*run)(Algebra *, const Prover *, int, const char *)) {
    Prover *p = arena_alloc(&scratch, sizeof *p);
    p->run = run;
    return p;
}

static int prove_with(Algebra *a, const Prover *p, int at, const char *note) {
    DEEP();                 /* ہر Prover ایک ثبوت کا قدم ہے، اور اگلا prover اسی سے ہو کر چلتا ہے */
    return p->run(a, p, at, note);
}

static Turn move(Algebra *a, Term *letter, Term *left, Term *right, bool alone);
static Turn peel(Algebra *a, Term *letter, Term *left, Term *right, bool alone);
static Turn collect(Algebra *a, Term *letter, Term *left, Term *right);
static int cases(Algebra *a, int at, const Pair *old, const Pair *new_, const Prover *const *proves, const char *note);

/* پہلے طرفیں بدلو، پھر اندر والا کام */
static int run_turned(Algebra *a, const Prover *p, int at, const char *note) {
    Term *left = p->t[0], *right = p->t[1];
    int same = bk_same(a->book, left);
    int turned = equal_step(a, at, same, x_same(right, left));
    return prove_with(a, p->inner[0], turned, note);
}

static Turn turned(Turn found, Term *left, Term *right) {
    Prover *p = prover(run_turned);
    p->t[0] = left;
    p->t[1] = right;
    p->inner[0] = found.prove;
    found.prove = p;
    return found;
}

static int run_answer(Algebra *a, const Prover *p, int at, const char *note) {
    Term *right = p->t[0], *answer = p->t[1], *left = p->t[2];
    int sum = bk_sum(a->book, x_same(right, answer), "");
    return bk_equal(a->book, sum, at, x_same(left, answer), note);
}

/* دونوں طرف ایک ہی کام: نئی برابری کا فرق پرانی کے فرق کا گنا ہے */
static int run_balance(Algebra *a, const Prover *p, int at, const char *note) {
    Term *one = p->t[0], *two = p->t[1], *left = p->t[2], *right = p->t[3], *many = p->t[4];
    Term *before = plus(times(many, minus(left, right)), two), *after = plus(times(many, minus(right, right)), two);
    int first = need(equal(a, one, before, ""));
    int step = equal_step(a, at, first, x_same(one, after));
    int second = need(equal(a, after, two, ""));
    return bk_equal(a->book, second, step, x_same(one, two), note);
}

static const Prover *balance(Algebra *a, Pair old, Pair new_) {
    Term *x = normal(a, minus(new_.left, new_.right)).t;
    Term *y = normal(a, minus(old.left, old.right)).t;
    Term *many = ratio(a, x, y);
    if (!many || x_is(many, ZERO)) stuck();
    Prover *p = prover(run_balance);
    p->t[0] = new_.left;
    p->t[1] = new_.right;
    p->t[2] = old.left;
    p->t[3] = old.right;
    p->t[4] = many;
    return p;
}

static Turn step(Algebra *a, const char *note, Pair old, Term *left, Term *right) {
    Turn m = {.note = note, .nnew = 1, .new_ = {{left, right}}, .some = true};
    m.prove = balance(a, old, m.new_[0]);
    return m;
}

static int run_root_never(Algebra *a, const Prover *p, int at, const char *note) {
    (void)at;
    return result1(a, LAW1("جذر منفی نہیں", p->t[0]), p->at[0], note);
}

static int run_square(Algebra *a, const Prover *p, int at, const char *note) {
    Term *one = p->t[0], *left = p->t[1], *right = p->t[2];
    int why = result1(a, LAW1("جذر کا مربع", one), p->at[0], "");
    int same = bk_same(a->book, one);
    int turn = equal_step(a, why, same, x_same(one, squared(left)));
    return bk_equal(a->book, at, turn, x_same(one, squared(right)), note);
}

/* one² = right سے one × one = right */
static int product_of(Algebra *a, Term *one, Term *right, int at) {
    int square = LAW1("مربع", one);
    return equal_step(a, square, at, x_same(times(one, one), right));
}

static int run_zero_square(Algebra *a, const Prover *p, int at, const char *note) {
    Term *one = p->t[0];
    int split = LAW2("صفر والی ضرب", one, one);
    int product = product_of(a, one, p->t[1], at);
    return result1(a, split, product, note);
}

/* one² منفی ہو تو one = one بھی نہ رہے */
static int run_never(Algebra *a, const Prover *p, int at, const char *note) {
    (void)at;
    Term *one = p->t[0];
    int supposed = bk_suppose(a->book, less(squared(one), ZERO));
    int not_below = LAW2("مربع منفی نہیں", one, one);
    int square = LAW1("مربع", one);
    int below = equal_step(a, square, supposed, less(times(one, one), ZERO));
    int wrong = result1(a, not_below, below, "");
    int same = bk_same(a->book, one);
    return bk_absurd(a->book, supposed, same, wrong, note);
}

static int run_roots(Algebra *a, const Prover *p, int at, const char *note) {
    Term *one = p->t[0], *right = p->t[1];
    Term *split = times(p->old[0].left, p->old[1].left);
    const Prover *to_split = balance(a, (Pair){squared(one), right}, (Pair){split, ZERO});
    at = prove_with(a, to_split, at, "");
    int zero = LAW2("صفر والی ضرب", p->old[0].left, p->old[1].left);
    int either = result1(a, zero, at, "");
    return cases(a, either, p->old, p->new_, p->inner, note);
}

/* one² = right */
static Turn both_roots(Algebra *a, Term *one, Term *right) {
    if (sign_of(a, right) == 0) {
        Prover *p = prover(run_zero_square);
        p->t[0] = one;
        p->t[1] = right;
        return (Turn){.note = "صرف 0 کا مربع 0 ہے", .nnew = 1, .new_ = {{one, ZERO}}, .prove = p, .some = true};
    }
    if (sign_of(a, right) < 0) {
        Prover *p = prover(run_never);
        p->t[0] = one;
        return (Turn){.note = "کوئی مربع منفی نہیں ہوتا", .nnew = 0, .prove = p, .some = true};
    }
    Term *root = root_of(right), *answer = number(a, root_of(right));
    Prover *p = prover(run_roots);
    p->t[0] = one;
    p->t[1] = right;
    p->old[0] = (Pair){minus(one, answer), ZERO};
    p->old[1] = (Pair){plus(one, answer), ZERO};
    p->new_[0] = (Pair){one, root};
    p->new_[1] = (Pair){one, negative(root)};
    for (int i = 0; i < 2; i++) p->inner[i] = balance(a, p->old[i], p->new_[i]);
    return (Turn){.note = "دونوں طرف کا جذر لیا", .nnew = 2, .new_ = {p->new_[0], p->new_[1]}, .prove = p, .some = true};
}

static int run_lifted(Algebra *a, const Prover *p, int at, const char *note) {
    Term *left = p->t[0], *right = p->t[1], *new_ = p->t[2];
    Term *above = left->kids[0], *below = left->kids[1];
    Term *under = over(ONE, below);             /* (اوپر ÷ نیچے) × نیچے = اوپر، قانونوں سے ایک ایک کر کے */
    Chain line = chain(a, times(left, below));
    int split = LAW2("بانٹنا", below, above);
    int fine = need(not_zero(a, below));
    to(&line, times(times(above, under), below), result1(a, split, fine, ""));
    to(&line, times(above, times(under, below)), LAW3("ضرب کے بریکٹ", above, under, below));
    int undo = LAW1("بانٹ کر ضرب", below);
    fine = need(not_zero(a, below));
    to(&line, times(above, ONE), result1(a, undo, fine, ""));
    to(&line, above, LAW1("ایک سے ضرب", above));
    int why = chain_end(&line).at;
    int moved = equal_step(a, at, why, x_same(times(right, below), above));
    if (!x_is(new_, times(right, below))) {
        int first = need(equal(a, times(right, below), new_, ""));
        moved = equal_step(a, first, moved, x_same(new_, above));
    }
    if (!p->flag) {
        int same = bk_same(a->book, new_);
        moved = equal_step(a, moved, same, x_same(above, new_));
    }
    int same = bk_same(a->book, new_);
    return bk_equal(a->book, same, moved, fact_at(a, moved), note);
}

/* «اوپر ÷ نیچے = دائیں» سے «اوپر = دائیں × نیچے»۔ نیچے والا حصہ 0 نہ ہو، یہ معلوم ہونا چاہیے */
static Turn lifted(Algebra *a, Term *left, Term *right, bool turn) {
    Term *above = left->kids[0], *below = left->kids[1];
    need(not_zero(a, below));
#define MANY(n) (x_is(n, ONE) ? below : times(n, below))
    Term *new_ = x_is(right, ZERO) ? ZERO : MANY(right);
    if (arithmetic(right, "÷") && lettered(right->kids[1])) new_ = over(MANY(right->kids[0]), right->kids[1]);
#undef MANY
    Prover *p = prover(run_lifted);
    p->t[0] = left;
    p->t[1] = right;
    p->t[2] = new_;
    p->flag = turn;
    Turn m = {.note = arena_printf(&held, "دونوں طرف کو %s سے ضرب دی", tt(below)), .nnew = 1, .prove = p, .some = true};
    m.new_[0] = turn ? (Pair){new_, above} : (Pair){above, new_};
    return m;
}

static int run_cleared(Algebra *a, const Prover *p, int at, const char *note) {
    Term *w0 = p->t[0], *w1 = p->t[1], *n0 = p->t[2], *n1 = p->t[3];
    int same = bk_same(a->book, w0);
    int at_ = equal_step(a, at, same, x_same(w0, w1));
    int first = need(equal(a, w0, n0, ""));
    at_ = equal_step(a, first, at_, x_same(n0, w1));
    int second = need(equal(a, w1, n1, ""));
    return bk_equal(a->book, second, at_, x_same(n0, n1), note);
}

/* حرف ÷ کے نیچے بھی ہے: دونوں طرف کو نیچے والے حصے سے ضرب دے کر اسے ہٹانا */
static Turn cleared(Algebra *a, Term *left, Term *right) {
    if (arithmetic(left, "÷") && lettered(left->kids[1])) return lifted(a, left, right, false);
    if (arithmetic(right, "÷") && lettered(right->kids[1])) return turned(lifted(a, right, left, false), left, right);
    Term *below = NULL;
    for (int side = 0; side < 2 && !below; side++) {
        PartVec parts = {0};
        sh_inside(&scratch, side ? right : left, &parts);
        for (int i = 0; i < parts.n && !below; i++)
            if (arithmetic(parts.at[i].t, "÷") && lettered(parts.at[i].t->kids[1])) below = parts.at[i].t->kids[1];
    }
    if (!below) stuck();
    Term *whole[2] = {times(left, below), times(right, below)}, *new_[2];
    for (int i = 0; i < 2; i++) new_[i] = pretty(normal(a, whole[i]).t);
    if (below_letter(new_, 2)) stuck();
    Prover *p = prover(run_cleared);
    p->t[0] = whole[0];
    p->t[1] = whole[1];
    p->t[2] = new_[0];
    p->t[3] = new_[1];
    return (Turn){.note = arena_printf(&held, "دونوں طرف کو %s سے ضرب دی", tt(below)), .nnew = 1,
                  .new_ = {{new_[0], new_[1]}}, .prove = p, .some = true};
}

/* س + 3، یا عدد منفی ہو تو س − 3 */
static Term *shifted(Algebra *a, Term *letter, Term *value) {
    if (x_is(value, ZERO)) return letter;
    if (sign_of(a, value) > 0) return plus(letter, value);
    return minus(letter, number(a, negative(value)));
}

static int occurrences(Term *term, Term *letter) {
    PartVec parts = {0};
    sh_inside(&scratch, term, &parts);
    int n = 0;
    for (int i = 0; i < parts.n; i++) n += x_is(parts.at[i].t, letter);
    return n;
}

/* ایک برابری کا اگلا قدم: (وجہ کے لفظ، نئی برابریاں، ثبوت لکھنے والا)۔ حل ہو چکی ہو تو some = false */
static Turn move(Algebra *a, Term *letter, Term *left, Term *right, bool alone) {
    DEEP();
    int here = occurrences(left, letter), there = occurrences(right, letter);
    if (!here && there) {                       /* نامعلوم بائیں طرف نہیں، دائیں طرف ہے */
        Turn found = move(a, letter, right, left, alone);
        return found.some ? turned(found, left, right) : NO_TURN;
    }
    if (!there) {
        Term *answer = number(a, right);
        if (!x_is(answer, right)) {
            Prover *p = prover(run_answer);
            p->t[0] = right;
            p->t[1] = answer;
            p->t[2] = left;
            return (Turn){.note = "حساب", .nnew = 1, .new_ = {{left, answer}}, .prove = p, .some = true};
        }
    }
    if (here + there == 1) return x_is(left, letter) ? NO_TURN : peel(a, letter, left, right, alone);
    if (!alone) stuck();
    return here + there ? collect(a, letter, left, right) : NO_TURN;
}

/* نامعلوم ایک ہی بار ہے: اس کے گرد سے ایک چیز ہٹانا */
static Turn peel(Algebra *a, Term *letter, Term *left, Term *right, bool alone) {
    Pair old = {left, right};
#define HAS(t) (occurrences(t, letter) > 0)
    if (left->tag == X_NEGATIVE)
        return step(a, "دونوں طرف کا نشان بدلا", old, left->kids[0], number(a, negative(right)));
    Term *one = left->n > 0 ? left->kids[0] : NULL, *two = left->n > 1 ? left->kids[1] : NULL;
    if (arithmetic(left, "+")) {
        if (!HAS(one)) { Term *x = one; one = two; two = x; }
        const char *note = arena_printf(&held, "دونوں طرف سے %s گھٹایا", tt(two));
        Term *value = !x_is(right, ZERO) ? minus(right, two) : number(a, negative(two));
        return step(a, note, old, one, value);
    }
    if (arithmetic(left, "−") && HAS(one))
        return step(a, arena_printf(&held, "دونوں طرف %s جمع کیا", tt(two)), old, one,
                    !x_is(right, ZERO) ? plus(right, two) : two);
    if (arithmetic(left, "−")) {
        const char *first = tt(two), *second = tt(right);
        return step(a, arena_printf(&held, "دونوں طرف %s جمع کیا اور %s گھٹایا", first, second), old, two,
                    minus(one, right));
    }
    if (arithmetic(left, "×")) {
        if (!HAS(one)) { Term *x = one; one = two; two = x; }
        if (x_is(number(a, two), ZERO)) return collect(a, letter, left, right);
        return step(a, arena_printf(&held, "دونوں طرف کو %s سے بانٹا", tt(two)), old, one, over(right, two));
    }
    if (arithmetic(left, "÷") && HAS(one))
        return step(a, arena_printf(&held, "دونوں طرف کو %s سے ضرب دی", tt(two)), old, one, times(right, two));
    if (arithmetic(left, "÷")) return lifted(a, left, right, true);
#undef HAS
    if (left->tag == X_ROOT) {
        int fine = not_negative(a, one);
        if (fine >= 0) {
            if (sign_of(a, right) < 0) {
                Prover *p = prover(run_root_never);
                p->t[0] = one;
                p->at[0] = fine;
                return (Turn){.note = "جذر کبھی منفی نہیں ہوتا", .nnew = 0, .prove = p, .some = true};
            }
            Prover *p = prover(run_square);
            p->t[0] = one;
            p->t[1] = left;
            p->t[2] = right;
            p->at[0] = fine;
            return (Turn){.note = "دونوں طرف کا مربع لیا", .nnew = 1, .new_ = {{one, squared(right)}}, .prove = p,
                          .some = true};
        }
    }
    if (arithmetic(left, "^") && two->tag == X_NUMBER && !strcmp(two->s, "2") && alone) return both_roots(a, one, right);
    stuck();
}

static int run_split(Algebra *a, const Prover *p, int at, const char *note) {
    return result1(a, LAW2("صفر والی ضرب", p->t[0], p->t[1]), at, note);
}

/* نامعلوم کئی بار ہے: ایک جیسے حصے جمع کر کے سیدھی یا مربع والی مساوات بنانا */
static Turn collect(Algebra *a, Term *letter, Term *left, Term *right) {
    Pair old = {left, right};
    const char *name = tt(letter);
    if (x_is(right, ZERO) && arithmetic(left, "×") && lettered(left->kids[0]) && lettered(left->kids[1])) {
        Prover *p = prover(run_split);
        p->t[0] = left->kids[0];
        p->t[1] = left->kids[1];
        return (Turn){.note = "ضرب 0 ہے تو ایک حصہ 0 ہے", .nnew = 2,
                      .new_ = {{left->kids[0], ZERO}, {left->kids[1], ZERO}}, .prove = p, .some = true};
    }
    Term *sides[2] = {left, right}, *cut[2];
    for (int i = 0; i < 2; i++) cut[i] = pretty(normal(a, sides[i]).t);
    if (below_letter(sides, 2) && !below_letter(cut, 2))
        return step(a, "اوپر نیچے سے ایک جیسا حصہ کٹا", old, cut[0], cut[1]);
    if (below_letter(sides, 2)) return cleared(a, left, right);
    Pieces gaps = pieces(normal(a, minus(left, right)).t);
    Term *size[3] = {NULL, NULL, NULL};
    for (int i = 0; i < gaps.n; i++) {
        TermVec found = atoms(gaps.at[i].key);
        bool only = true;
        for (int k = 0; k < found.n; k++) only &= x_is(found.at[k], letter);
        /* Python: size کی چابی ایک ہی قوت دو بار نہیں آ سکتی، اور 2 سے بڑی قوت نہیں */
        if (!only || found.n > 2 || size[found.n]) stuck();
        size[found.n] = gaps.at[i].value;
    }
    Term *third = size[0] ? size[0] : ZERO, *second = size[1] ? size[1] : ZERO, *first = size[2] ? size[2] : ZERO;
#define NEG(n) number(a, negative(n))
    if (x_is(first, ZERO) && x_is(second, ZERO)) {
        if (x_is(third, ZERO)) return NO_TURN;          /* ہر عدد پر سچ ہے، اس سے کچھ نہیں نکلتا */
        Turn m = {.note = arena_printf(&held, "%s دونوں طرف سے کٹ گیا", name), .nnew = 0, .some = true};
        m.prove = balance(a, old, (Pair){third, ZERO});
        return m;
    }
    if (x_is(first, ZERO)) {
        if (sign_of(a, second) < 0) {                   /* −3 × س = −9 کی جگہ 3 × س = 9 */
            Term *x = NEG(second);
            Term *y = NEG(third);
            second = x;
            third = y;
        }
        Term *line = x_is(second, ONE) ? letter : times(second, letter);
        const char *note = lettered(right) ? arena_printf(&held, "%s والے حصے ایک طرف، عدد دوسری طرف", name)
                                           : arena_printf(&held, "%s والے حصے جمع کیے", name);
        return step(a, note, old, line, NEG(third));
    }
    Term *half = number(a, over(second, times(TWO, first)));
    Term *rest = number(a, over(third, first));
    if (x_is(second, ZERO))
        return step(a, arena_printf(&held, "%s² ایک طرف، عدد دوسری طرف", name), old, squared(letter), NEG(rest));
    Term *gap = number(a, minus(squared(half), rest));
    Term *root = sign_of(a, gap) > 0 ? ar_calc(a->calc, root_of(gap)) : NULL;
    Term *whole = pretty(normal(a, minus(left, right)).t);
    Term *square = pretty(normal(a, over(minus(left, right), first)).t);
    if (!((x_is(left, whole) || x_is(left, square)) && x_is(right, ZERO)))
        return step(a, "سب کچھ ایک طرف کیا", old, whole, ZERO);
    if (!x_is(left, square))
        return step(a, arena_printf(&held, "دونوں طرف کو %s سے بانٹا", tt(first)), old, square, ZERO);
    if (root && root->tag == X_NUMBER) {                /* دو سیدھے عدد، تو دو حصوں کی ضرب بنتی ہے */
        bool low = sign_of(a, half) < 0;                /* چھوٹا جواب پہلے */
        Term *parts[2];
        for (int i = 0; i < 2; i++) {
            bool add_ = (i == 0) == low;
            parts[i] = shifted(a, letter, number(a, add_ ? plus(half, root) : minus(half, root)));
        }
        return step(a, "دو حصوں کی ضرب بنائی", old, times(parts[0], parts[1]), ZERO);
    }
#undef NEG
    return step(a, "مربع پورا کیا", old, squared(shifted(a, letter, half)), gap);
}

/* «پہلی یا دوسری» سے «نئی پہلی یا نئی دوسری»: پہلی نہ ہو تو دوسری ہے */
static int cases(Algebra *a, int at, const Pair *old, const Pair *new_, const Prover *const *proves, const char *note) {
    Book *bk = a->book;
    Term *first = x_same(old[0].left, old[0].right);
    Term *one = x_same(new_[0].left, new_[0].right);
    int denied = bk_suppose(bk, x_opposite(one));
    int supposed = bk_suppose(bk, first);
    int found = proves[0] ? prove_with(a, proves[0], supposed, "") : supposed;
    int against = bk_absurd(bk, supposed, found, denied, "");
    int other = result1(a, at, against, "");
    int last = proves[1] ? prove_with(a, proves[1], other, "") : other;
    return bk_when(bk, denied, last, note, true);
}

/* اس برابری (یا «یا» والی دو برابریوں) سے جو آخر میں نکلتا ہے: قدموں کے نمبر */
static void solve(Algebra *a, Pair *given, int n, int at, IntVec *out) {
    TermVec letters = letters_of(x_same(given[0].left, given[0].right));
    if (letters.n != 1) stuck();
    Term *letter = letters.at[0];
    Pair sides[2] = {given[0], n > 1 ? given[1] : given[0]};
    int start = at;
    long long rounds = g_limits.solve_rounds;
    for (long long round = 0;; round++) {
        if (rounds && round >= rounds) {             /* چکر کی حد */
            lim_hit(LIM_SOLVE);
            break;
        }
        Turn moves[2] = {0};
        for (int i = 0; i < n; i++) moves[i] = move(a, letter, sides[i].left, sides[i].right, n == 1);
        bool sums = false, any = false;
        for (int i = 0; i < n; i++) sums |= moves[i].some && !strcmp(moves[i].note, "حساب");
        if (sums)                                   /* پہلے ادھورا حساب پورا */
            for (int i = 0; i < n; i++)
                if (moves[i].some && strcmp(moves[i].note, "حساب")) moves[i] = NO_TURN;
        for (int i = 0; i < n; i++) any |= moves[i].some;
        if (!any) break;
        se_spend(a->book->search);
        if (n == 1) {
            int before = at;
            at = prove_with(a, moves[0].prove, at, moves[0].note);
            n = moves[0].nnew;
            if (!n) {
                PUSH(&scratch, *out, before);
                PUSH(&scratch, *out, at);
                return;
            }
            sides[0] = moves[0].new_[0];
            if (n > 1) sides[1] = moves[0].new_[1];
        } else {
            const char *x = moves[0].some ? moves[0].note : NULL, *y = moves[1].some ? moves[1].note : NULL;
            const char *note = (x && y && !strcmp(x, y)) || !y ? x : !x ? y
                               : arena_printf(&held, "پہلی میں %s، دوسری میں %s", x, y);
            if ((moves[0].some && !moves[0].nnew) || (moves[1].some && !moves[1].nnew)) break;   /* ایک حصہ ناممکن */
            Pair new_[2];
            const Prover *proves[2];
            for (int i = 0; i < 2; i++) {
                new_[i] = moves[i].some ? moves[i].new_[0] : sides[i];
                proves[i] = moves[i].some ? moves[i].prove : NULL;
            }
            at = cases(a, at, sides, new_, proves, note);
            sides[0] = new_[0];
            sides[1] = new_[1];
            n = x_is(new_[0].left, new_[1].left) && x_is(new_[0].right, new_[1].right) ? 1 : 2;
        }
    }
    if (at != start) PUSH(&scratch, *out, at);
}

/* ================================================================ تیسرا حصہ: چھوٹا بڑا
   ہر بات «0 < فرق» یا «فرق < 0 نہیں» بنتی ہے۔ انہیں ضرب دے کر جمع کرنے سے سب حرف کٹ جائیں اور «0 < 0» جیسی بات رہ جائے
   تو وہ سب ایک ساتھ سچ نہیں۔ */

typedef struct { Term *gap; bool strict; const Prover *prove; } Order;
typedef VEC(Order) Orders;

/* «دونوں باتیں معلوم ہوں» والا قانون */
static int known_both(Algebra *a, int rule, int one, int two) {
    bool same = x_is(fact_at(a, one), fact_at(a, two));     /* «اگر ایک اور وہی ایک» خود «اگر ایک» لکھا جاتا ہے */
    return result1(a, rule, same ? one : bk_both(a->book, one, two), "");
}

/* دونوں طرف more جمع کرنا، «چھوٹا ہے» یا «چھوٹا نہیں» دونوں میں */
static int shift(Algebra *a, Term *left, Term *right, int at, Term *more, bool strict) {
    if (strict) {
        int rule = LAW3("چھوٹے میں جمع", left, right, more);
        return result1(a, rule, at, "");
    }
    Term *one = plus(left, more), *two = plus(right, more), *back = times(more, MINUS);
    int supposed = bk_suppose(a->book, less(one, two));
    int rule = LAW3("چھوٹے میں جمع", one, two, back);
    int fact = result1(a, rule, supposed, "");
    int first = need(equal(a, plus(one, back), left, ""));
    fact = equal_step(a, first, fact, less(left, plus(two, back)));
    int second = need(equal(a, plus(two, back), right, ""));
    fact = equal_step(a, second, fact, less(left, right));
    return bk_absurd(a->book, supposed, fact, at, "");
}

static int run_both_positive(Algebra *a, const Prover *p, int unused, const char *note) {
    (void)unused; (void)note;
    Term *term = p->t[0], *one = p->t[1], *two = p->t[2];
    int rule = LAW3("چھوٹے کو ضرب", two, ZERO, one);
    int x = need(positive(a, two));
    int y = need(positive(a, one));
    int fact = known_both(a, rule, x, y);
    int zero = need(equal(a, times(ZERO, two), ZERO, ""));
    fact = equal_step(a, zero, fact, less(ZERO, times(one, two)));
    if (x_is(term, times(one, two))) return fact;
    int square = LAW1("مربع", one);
    return equal_step(a, square, fact, less(ZERO, term));
}

/* دو مثبت چیزوں کی ضرب مثبت ہے */
static Order both_positive(Term *term, Term *one, Term *two) {
    Prover *p = prover(run_both_positive);
    p->t[0] = term;
    p->t[1] = one;
    p->t[2] = two;
    return (Order){term, true, p};
}

static int run_root_sign(Algebra *a, const Prover *p, int unused, const char *note) {
    (void)unused; (void)note;
    Term *root = p->t[0], *base = p->t[1];
    int fine = p->at[0], at = p->at[1];
    Book *bk = a->book;
    int low = result1(a, LAW1("جذر منفی نہیں", base), fine, "");
    if (at < 0) return low;
    int supposed = bk_suppose(bk, x_opposite(less(ZERO, root)));
    int rule = LAW2("تین میں سے ایک", root, ZERO);
    int both = bk_both(bk, low, supposed);
    int zero = result1(a, rule, both, "");
    int square = result1(a, LAW1("جذر کا مربع", base), fine, "");
    int back = equal_step(a, zero, square, x_same(squared(ZERO), base));
    int sum = bk_sum(bk, x_same(squared(ZERO), ZERO), "");
    back = equal_step(a, sum, back, x_same(ZERO, base));
    int wrong = equal_step(a, back, at, less(ZERO, ZERO));
    int right = bk_sum(bk, nothing_below(), "");
    return bk_absurd(bk, supposed, wrong, right, "");
}

/* جذر منفی نہیں ہوتا، اور مثبت چیز کا جذر مثبت ہے */
static Order root_sign(Algebra *a, Term *root, Term *base, int fine) {
    Prover *p = prover(run_root_sign);
    p->t[0] = root;
    p->t[1] = base;
    p->at[0] = fine;
    p->at[1] = positive(a, base);
    return (Order){root, p->at[1] >= 0, p};
}

static int grown_by(Algebra *a, const Prover *p, int at) {
    Term *left = p->t[0], *right = p->t[1];
    int rule = LAW3("چھوٹے کو ضرب", right, ZERO, left);
    int fine = prove_with(a, p->inner[1], -1, "");
    int fact = known_both(a, rule, fine, at);
    int zero = need(equal(a, times(ZERO, right), ZERO, ""));
    return equal_step(a, zero, fact, less(ZERO, times(left, right)));
}

static int run_product(Algebra *a, const Prover *p, int unused, const char *note) {
    (void)unused; (void)note;
    Term *left = p->t[0], *right = p->t[1];
    Book *bk = a->book;
    if (p->flag) return grown_by(a, p, prove_with(a, p->inner[0], -1, ""));
    int supposed = bk_suppose(bk, less(times(left, right), ZERO));
    int bigger = bk_suppose(bk, less(ZERO, left));
    int rule = LAW2("ایک طرف کا چھوٹا", ZERO, times(left, right));
    int grown = grown_by(a, p, bigger);
    int flipped = result1(a, rule, grown, "");
    int small = bk_absurd(bk, bigger, supposed, flipped, "");
    int three = LAW2("تین میں سے ایک", left, ZERO);
    int held_ = prove_with(a, p->inner[0], -1, "");
    int both = bk_both(bk, held_, small);
    int zero = result1(a, three, both, "");
    int wrong = equal_step(a, zero, supposed, less(times(ZERO, right), ZERO));
    int same = need(equal(a, times(ZERO, right), ZERO, ""));
    wrong = equal_step(a, same, wrong, less(ZERO, ZERO));
    int right_ = bk_sum(bk, nothing_below(), "");
    return bk_absurd(bk, supposed, wrong, right_, "");
}

/* دو معلوم باتوں کی ضرب، جن میں کم سے کم ایک سختی سے مثبت ہے */
static Order product(Order one, Order two) {
    if (!two.strict) { Order x = one; one = two; two = x; }
    Prover *p = prover(run_product);
    p->t[0] = one.gap;
    p->t[1] = two.gap;
    p->flag = one.strict;
    p->inner[0] = one.prove;
    p->inner[1] = two.prove;
    return (Order){times(one.gap, two.gap), one.strict, p};
}

static int run_gap(Algebra *a, const Prover *p, int unused, const char *note) {
    (void)unused; (void)note;
    Term *left = p->t[0], *right = p->t[1], *one = p->t[2], *two = p->t[3], *gap = p->t[4];
    bool strict = p->flag;
    int fact = shift(a, left, right, p->at[0], times(one, MINUS), strict);
    int zero = need(equal(a, plus(one, times(one, MINUS)), ZERO, ""));
    int why = need(equal(a, plus(two, times(one, MINUS)), gap, ""));
    Term *new_ = strict ? less(ZERO, plus(two, times(one, MINUS)))
                        : x_opposite(less(plus(two, times(one, MINUS)), ZERO));
    fact = equal_step(a, zero, fact, new_);
    return equal_step(a, why, fact, strict ? less(ZERO, gap) : x_opposite(less(gap, ZERO)));
}

/* left < right سے «0 < right − left»، اور اس کی نفی سے «left − right < 0 نہیں» */
static Order gap_of(Term *holds, bool strict, int at) {
    Term *left = holds->kids[0], *right = holds->kids[1];
    Term *one = strict ? left : right, *two = strict ? right : left;            /* one ≤ two */
    Prover *p = prover(run_gap);
    p->t[0] = left;
    p->t[1] = right;
    p->t[2] = one;
    p->t[3] = two;
    p->t[4] = minus(two, one);
    p->at[0] = at;
    p->flag = strict;
    return (Order){p->t[4], strict, p};
}

/* مثبت عدد سے ضرب */
static Term *grown(Algebra *a, Term *gap, bool strict, int at, Term *value, int *out) {
    Book *bk = a->book;
    Term *new_ = times(gap, value);
    if (x_is(value, ONE)) {
        *out = at;
        return gap;
    }
    int above = bk_sum(bk, less(ZERO, value), "");
    if (strict) {
        int rule = LAW3("چھوٹے کو ضرب", value, ZERO, gap);
        int fact = known_both(a, rule, above, at);
        int zero = need(equal(a, times(ZERO, value), ZERO, ""));
        *out = equal_step(a, zero, fact, less(ZERO, new_));
        return new_;
    }
    Term *back = number(a, over(ONE, value));
    int supposed = bk_suppose(bk, less(new_, ZERO));
    int rule = LAW3("چھوٹے کو ضرب", back, new_, ZERO);
    int sum = bk_sum(bk, less(ZERO, back), "");
    int fact = known_both(a, rule, sum, supposed);
    int first = need(equal(a, times(new_, back), gap, ""));
    fact = equal_step(a, first, fact, less(gap, times(ZERO, back)));
    int second = need(equal(a, times(ZERO, back), ZERO, ""));
    fact = equal_step(a, second, fact, less(gap, ZERO));
    *out = bk_absurd(bk, supposed, fact, at, "");
    return new_;
}

typedef struct { Term *gap; bool strict; int at; } Sum_;

/* «0 < ایک» اور «0 < دوسرا» سے «0 < ایک + دوسرا»، اور نفی والی باتوں سے بھی */
static Sum_ joined_orders(Algebra *a, Sum_ one, Sum_ two) {
    DEEP();
    if (two.strict && !one.strict) return joined_orders(a, two, one);
    Book *bk = a->book;
    Term *left = one.gap, *right = two.gap, *whole = plus(left, right);
    int zero = need(equal(a, plus(ZERO, right), right, ""));
    if (one.strict) {                       /* right < left + right، اور right منفی نہیں */
        int moved = shift(a, ZERO, left, one.at, right, true);
        int fact = equal_step(a, zero, moved, less(right, whole));
        int fine = two.at;
        if (two.strict) {
            int rule = LAW2("ایک طرف کا چھوٹا", ZERO, right);
            fine = result1(a, rule, two.at, "");
        }
        int rule = LAW3("چھوٹے سے چھوٹا", right, ZERO, whole);
        return (Sum_){whole, true, known_both(a, rule, fine, fact)};
    }
    int supposed = bk_suppose(bk, less(whole, ZERO));   /* left + right < right نہیں، تو right < 0 نکلتا ہے */
    int moved = shift(a, left, ZERO, one.at, right, false);
    int fact = equal_step(a, zero, moved, x_opposite(less(whole, right)));
    int rule = LAW3("چھوٹے سے چھوٹا", whole, right, ZERO);
    fact = known_both(a, rule, fact, supposed);
    return (Sum_){whole, false, bk_absurd(bk, supposed, fact, two.at, "")};
}

static int run_level(Algebra *a, const Prover *p, int unused, const char *note) {
    (void)unused; (void)note;
    Term *two = p->t[0], *gap = p->t[1];
    Book *bk = a->book;
    int same_gap = bk_same(bk, gap);
    int same = equal_step(a, p->at[0], same_gap, x_same(gap, minus(two, two)));
    int nil = need(equal(a, minus(two, two), ZERO, ""));
    int zero = equal_step(a, nil, same, x_same(gap, ZERO));
    int sum = bk_sum(bk, nothing_below(), "");
    return equal_step(a, zero, sum, x_opposite(less(gap, ZERO)));
}

/* برابری سے «one − two < 0 نہیں» */
static Order level(Term *one, Term *two, int at) {
    Prover *p = prover(run_level);
    p->t[0] = two;
    p->t[1] = minus(one, two);
    p->at[0] = at;
    return (Order){p->t[1], false, p};
}

static int run_square_sign(Algebra *a, const Prover *p, int unused, const char *note) {
    (void)unused; (void)note;
    Turn never = both_roots(a, p->t[0], MINUS);
    return prove_with(a, never.prove, -1, "");
}

/* «base² < 0 نہیں» */
static Order never_negative(Term *base) {
    Prover *p = prover(run_square_sign);
    p->t[0] = base;
    return (Order){squared(base), false, p};
}

static bool counting_fact(Term *fact) {
    return x_less_holds(fact) || (x_negation(fact) && x_less_holds(fact->kids[0]));
}

/* چھوٹے بڑے کی معلوم باتیں: (فرق، سختی سے ہے؟، ثبوت لکھنے والا) */
static Orders orders(Algebra *a, Term *goal) {
    Orders found = {0};
    TermVec squares = {0};
    TM_EACH(a->known, i) {
        Term *fact = a->known.e[i].key;
        int at = VAL_INT(a->known.e[i].val);
        if (counting_fact(fact)) {
            if (!lettered(fact)) continue;
            bool plain_ = x_less_holds(fact);
            Order one = gap_of(plain_ ? fact : fact->kids[0], plain_, at);
            PUSH(&scratch, found, one);
        } else if (fact->tag == X_SAME && lettered(fact) && !has_tag(fact, X_INDIVIDUAL)
                   && (fact->kids[0]->tag == X_ARITHMETIC || fact->kids[1]->tag == X_ARITHMETIC)) {
            Order one = level(fact->kids[0], fact->kids[1], at);
            PUSH(&scratch, found, one);
            Order two = level(fact->kids[1], fact->kids[0], at);
            PUSH(&scratch, found, two);
        }
    }
    PartVec shown = {0};
    TM_EACH(a->known, i)
        if (counting_fact(a->known.e[i].key)) sh_inside(&scratch, a->known.e[i].key, &shown);
    if (goal && counting_fact(goal)) sh_inside(&scratch, goal, &shown);
    for (int i = 0; i < shown.n; i++) {
        Term *part = shown.at[i].t;
        Term *one = part->n > 0 ? part->kids[0] : NULL, *two = part->n > 1 ? part->kids[1] : NULL;
        if (arithmetic(part, "^") && two->tag == X_NUMBER && lettered(one)
            && (!strcmp(two->s, "2") || !strcmp(two->s, "4") || !strcmp(two->s, "6") || !strcmp(two->s, "8")
                || !strcmp(two->s, "10"))) {
            int half = (int)strtol(two->s, NULL, 10) / 2;
            Term *base = half == 1 ? one : x_arithmetic("^", one, digit(arena_printf(&scratch, "%d", half)));
            if (tv_index(&squares, base) < 0) PUSH(&scratch, squares, base);
        } else if (arithmetic(part, "×") && x_is(one, two) && lettered(one)) {
            if (tv_index(&squares, one) < 0) PUSH(&scratch, squares, one);
        } else if (arithmetic(part, "×")) {
            int x = positive(a, one);
            int y = positive(a, two);
            if (x >= 0 && y >= 0) {
                Order made = both_positive(part, one, two);
                PUSH(&scratch, found, made);
            }
        } else if (part->tag == X_ROOT && lettered(one)) {
            int fine = not_negative(a, one);
            if (fine >= 0) {
                Order made = root_sign(a, part, one, fine);
                PUSH(&scratch, found, made);
            }
        }
    }
    for (int i = 0; i < squares.n; i++)
        if (positive(a, squares.at[i]) >= 0) {
            Order made = both_positive(squared(squares.at[i]), squares.at[i], squares.at[i]);
            PUSH(&scratch, found, made);
        }
    for (int i = 0; i < squares.n; i++) {
        Order made = never_negative(squares.at[i]);
        PUSH(&scratch, found, made);
    }
    return found;
}

typedef struct { int at; Term *value; } Use;
typedef VEC(Use) Uses;
typedef struct { Pieces gap; bool strict; Uses used; } Row_;
typedef VEC(Row_) Rows_;

static Term *coefficient(const Pieces *gap, Term *product_) {
    Term *found = piece_get(gap, product_);
    return found ? found : ZERO;
}

static Term *combine(Algebra *a, Term *x, Term *m, Term *y, Term *n) {
    return number(a, plus(times(x, m), times(y, n)));
}

/* وہ باتیں اور ان کے گنا جن کی جمع میں سب حرف کٹ جاتے ہیں اور ناممکن بات بچتی ہے */
static bool clash(Algebra *a, const Order *all, int n, Uses *out) {
    Rows_ rows = {0};
    for (int at = 0; at < n; at++) {
        Row_ row = {.gap = pieces(normal(a, all[at].gap).t), .strict = all[at].strict};
        Use use = {at, ONE};
        PUSH(&scratch, row.used, use);
        PUSH(&scratch, rows, row);
    }
    for (;;) {
        TermVec products = {0};
        TMap seen;
        tm_init(&seen, &scratch);
        for (int r = 0; r < rows.n; r++) {
            const Row_ *row = &rows.at[r];
            bool letters = false;
            for (int i = 0; i < row->gap.n; i++) letters |= !x_is(row->gap.at[i].key, ONE);
            if (!letters) {
                int sign = sign_of(a, coefficient(&row->gap, ONE));
                if (sign < 0 || (row->strict && sign == 0)) {
                    *out = row->used;
                    return true;
                }
            }
        }
        for (int r = 0; r < rows.n; r++)
            for (int i = 0; i < rows.at[r].gap.n; i++) {
                Term *key = rows.at[r].gap.at[i].key;
                if (!x_is(key, ONE) && !tm_has(&seen, key)) {
                    tm_add(&seen, key);
                    PUSH(&scratch, products, key);
                }
            }
        if (!products.n) return false;
        if (g_limits.al_rows && rows.n > g_limits.al_rows) {
            lim_hit(LIM_ALGEBRA);
            return false;
        }
        Term *chosen = NULL;
        long long best = 0;
        for (int p = 0; p < products.n; p++) {
            long long up = 0, down = 0;
            for (int r = 0; r < rows.n; r++) {
                int sign = sign_of(a, coefficient(&rows.at[r].gap, products.at[p]));
                up += sign == 1;
                down += sign == -1;
            }
            if (!chosen || up * down < best) {
                chosen = products.at[p];
                best = up * down;
            }
        }
        Rows_ up = {0}, down = {0}, rest = {0};
        for (int r = 0; r < rows.n; r++) {
            int sign = sign_of(a, coefficient(&rows.at[r].gap, chosen));
            if (sign == 1) PUSH(&scratch, up, rows.at[r]);
            else if (sign == -1) PUSH(&scratch, down, rows.at[r]);
            else PUSH(&scratch, rest, rows.at[r]);
        }
        for (int i = 0; i < up.n; i++)
            for (int k = 0; k < down.n; k++) {
                const Row_ *x = &up.at[i], *y = &down.at[k];
                Term *m = number(a, negative(piece_get(&y->gap, chosen))), *w = piece_get(&x->gap, chosen);
                Row_ mixed = {.strict = x->strict || y->strict};
                for (int side = 0; side < 2; side++) {
                    const Pieces *from = side ? &y->gap : &x->gap;
                    for (int e = 0; e < from->n; e++) {
                        Term *key = from->at[e].key;
                        if (side && piece_get(&x->gap, key)) continue;
                        Term *value = combine(a, coefficient(&x->gap, key), m, coefficient(&y->gap, key), w);
                        if (!x_is(value, ZERO)) {
                            Piece_ one = {key, value};
                            PUSH(&scratch, mixed.gap, one);
                        }
                    }
                }
                for (int side = 0; side < 2; side++) {
                    const Uses *from = side ? &y->used : &x->used;
                    for (int e = 0; e < from->n; e++) {
                        int at = from->at[e].at;
                        Term *first = ZERO, *second = ZERO;
                        bool in_first = false;
                        for (int q = 0; q < x->used.n; q++)
                            if (x->used.at[q].at == at) first = x->used.at[q].value, in_first = true;
                        for (int q = 0; q < y->used.n; q++)
                            if (y->used.at[q].at == at) second = y->used.at[q].value;
                        if (side && in_first) continue;
                        Term *value = combine(a, first, m, second, w);
                        if (!x_is(value, ZERO)) {
                            Use one = {at, value};
                            PUSH(&scratch, mixed.used, one);
                        }
                    }
                }
                se_spend(a->book->search);
                PUSH(&scratch, rest, mixed);
            }
        rows = rest;
    }
}

typedef struct { int at; Uses used; Term *value; } Impossible;

/* ان باتوں سے «0 < عدد» یا «عدد < 0 نہیں» کا قدم جو خود غلط ہے */
static bool impossible(Algebra *a, const Order *all, int n, const char *note, Impossible *out) {
    Uses used = {0};
    if (!n || !clash(a, all, n, &used) || !used.n) return false;
    Sum_ whole = {0};
    bool first = true;
    for (int i = 0; i < used.n; i++) {
        const Order *one = &all[used.at[i].at];
        int proven = prove_with(a, one->prove, -1, "");
        int fact;
        Term *gap = grown(a, one->gap, one->strict, proven, used.at[i].value, &fact);
        Sum_ next = {gap, one->strict, fact};
        whole = first ? next : joined_orders(a, whole, next);
        first = false;
    }
    Term *value = number(a, pretty(normal(a, whole.gap).t));
    Term *fact = whole.strict ? less(ZERO, value) : x_opposite(less(value, ZERO));
    int same = need(equal(a, whole.gap, value, ""));
    *out = (Impossible){bk_equal(a->book, same, whole.at, fact, note), used, value};
    return true;
}

static bool uses_any(const Uses *used, const IntVec *mined) {
    for (int i = 0; i < used->n; i++)
        for (int k = 0; k < mined->n; k++)
            if (used->at[i].at == mined->at[k]) return true;
    return false;
}

/* چھوٹے بڑے کی بات ثابت کرنا: اس کا الٹ مان کر ناممکن بات نکالنا */
static int compare(Algebra *a, Term *goal) {
    DEEP();
    if (knows(a, goal)) return known_at(a, goal);
    bool plain_ = goal->tag == X_HOLDS;
    if (!plain_ && !x_negation(goal)) stuck();
    Term *core = plain_ ? goal : goal->kids[0];
    Term *denied = plain_ ? x_opposite(goal) : goal->kids[0];
    if (!x_less_holds(core)) stuck();
    int supposed = bk_suppose(a->book, denied);
    Order mine = gap_of(core, !plain_, supposed);
    Orders others = orders(a, goal);
    Orders all = {0};
    PUSH(&scratch, all, mine);
    Uses alone = {0};
    if (!clash(a, &mine, 1, &alone))
        for (int i = 0; i < others.n; i++) PUSH(&scratch, all, others.at[i]);
    IntVec mined = {0};                 /* وہ باتیں جو الٹ پر کھڑی ہیں۔ ٹکراؤ ان کے بغیر ہو تو یہ خلف نہیں */
    PUSH(&scratch, mined, 0);
    Impossible wrong;
    bool found = impossible(a, all.at, all.n, "", &wrong);
    if (found && !uses_any(&wrong.used, &mined)) found = false;
    bool curved = false;
    for (int i = 0; !found && i < all.n && !curved; i++) {
        Pieces gap = pieces(normal(a, all.at[i].gap).t);
        for (int k = 0; k < gap.n && !curved; k++) curved = atoms(gap.at[k].key).n > 1;
    }
    if (!found && curved) {
        int paired = all.n;
        if (g_limits.al_paired && paired > g_limits.al_paired) paired = (int)g_limits.al_paired;
        Order *first = arena_alloc(&scratch, (size_t)(paired + 1) * sizeof *first);
        memcpy(first, all.at, (size_t)paired * sizeof *first);
        for (int at = 0; at < paired; at++)
            for (int other = at; other < paired; other++) {
                if (!first[at].strict && !first[other].strict) continue;
                if (at == 0) PUSH(&scratch, mined, all.n);      /* پہلی بات الٹ ہی ہے */
                Order made = product(first[at], first[other]);
                PUSH(&scratch, all, made);
            }
        found = impossible(a, all.at, all.n, "", &wrong);      /* جیسے س > 0 اور س² > 4 سے س > 2 */
    }
    if (!found || !uses_any(&wrong.used, &mined)) return -1;
    int squares = 0;
    for (int i = 0; i < wrong.used.n; i++) {
        const Order *one = &all.at[wrong.used.at[i].at];
        squares += wrong.used.at[i].at && !one->strict && arithmetic(one->gap, "^");
    }
    const char *note = wrong.used.n == 1 ? "دونوں طرف کا فرق نکالا"
                       : squares == wrong.used.n - 1 ? "کوئی مربع منفی نہیں ہوتا"
                       : wrong.used.n > 2 ? "اوپر کی باتیں جوڑ کر"
                       : x_is(wrong.value, ZERO) ? "دونوں طرف ایک جیسا عمل کیا" : "اوپر کی بات سے نکلا";
    int sum = bk_sum(a->book, x_opposite(fact_at(a, wrong.at)), "");
    return bk_absurd(a->book, supposed, wrong.at, sum, note);
}

/* ================================================================ چوتھا حصہ: زبان سے بات چیت */

/* ایک نامعلوم والی سیدھی مساوات۔ یہ حل ہی ہو جاتی ہے */
static bool straight(Algebra *a, Term *fact) {
    Pieces gap = pieces(normal(a, minus(fact->kids[0], fact->kids[1])).t);
    if (letters_of(fact).n != 1) return false;
    for (int i = 0; i < gap.n; i++)
        if (atoms(gap.at[i].key).n >= 2) return false;
    return true;
}

/* برابری ثابت کرنا: ہر عدد پر سچ ہو، کسی معلوم مساوات کا گنا ہو، یا نہ چھوٹا نکلے نہ بڑا */
static int same(Algebra *a, Term *left, Term *right) {
    int at = equal(a, left, right, "دونوں طرف کھول کر ایک ہی چیز بنتی ہے");
    if (at >= 0) return at;
    Term *gap = normal(a, minus(left, right)).t;
    TM_EACH(a->known, i) {
        Term *fact = a->known.e[i].key;
        if (fact->tag != X_SAME || !lettered(fact) || straight(a, fact)) continue;
        if (!ratio(a, gap, normal(a, minus(fact->kids[0], fact->kids[1])).t)) continue;
        const Prover *p = balance(a, (Pair){fact->kids[0], fact->kids[1]}, (Pair){left, right});
        return prove_with(a, p, VAL_INT(a->known.e[i].val), "دونوں طرف ایک جیسا عمل کیا");
    }
    bool orderly = false, equation = false;
    TM_EACH(a->known, i) {
        Term *fact = a->known.e[i].key;
        if (fact->tag == X_SAME) equation |= lettered(fact);
        else orderly |= x_less_holds(fact) || (fact->tag == X_NAND && x_less_holds(fact->kids[0]));
    }
    if (orderly && !equation) {
        int one = compare(a, x_opposite(less(left, right)));
        int two = compare(a, x_opposite(less(right, left)));
        if (one >= 0 && two >= 0) {
            int rule = LAW2("تین میں سے ایک", left, right);
            int both = bk_both(a->book, one, two);
            return result1(a, rule, both, "نہ چھوٹا ہے نہ بڑا");
        }
    }
    return -1;
}

/* اس بات کا قدم، نہ بنے تو -1 */
static int prove(Algebra *a, Term *goal) {
    Term *volatile core = x_negation(goal) ? goal->kids[0] : goal;
    if (!lettered(goal) || has_tag(goal, X_INDIVIDUAL)) return -1;
    volatile int out = -1;
    Trap t;
    if (TRY(t, TRAP_STUCK)) {
        if (goal->tag == X_SAME) out = same(a, goal->kids[0], goal->kids[1]);
        else if (x_less_holds(core)) out = compare(a, goal);
        trap_pop(&t);
    } else out = -1;
    return out;
}

/* ایک معلوم بات سے جو نکلتا ہے، قدموں کے نمبر */
static void follow(Algebra *a, Term *fact, int at, IntVec *out) {
    Pair sides[2];
    int n = 0;
    if (fact->tag == X_SAME) sides[n++] = (Pair){fact->kids[0], fact->kids[1]};
    else if (fact->tag == X_NAND && fact->n == 2 && x_negation(fact->kids[0]) && x_negation(fact->kids[1])
             && fact->kids[0]->kids[0]->tag == X_SAME && fact->kids[1]->kids[0]->tag == X_SAME) {
        for (int i = 0; i < 2; i++) {
            Term *one = fact->kids[i]->kids[0];
            sides[n++] = (Pair){one->kids[0], one->kids[1]};
        }
    } else if (x_negation(fact) && fact->kids[0]->tag == X_SAME && lettered(fact)) {
        Term *one = fact->kids[0];
        int found = equal(a, one->kids[0], one->kids[1], "دونوں طرف کھول کر ایک ہی چیز بنتی ہے");
        if (found >= 0) PUSH(&scratch, *out, found);
        return;
    }
    if (!n || has_tag(fact, X_INDIVIDUAL)) return;
    if (letters_of(fact).n == 1) {      /* «یا» کا جو حصہ صرف عددوں کا ہو اسے زبان خود طے کر لیتی ہے */
        for (int i = 0; i < n; i++)
            if (!lettered(x_same(sides[i].left, sides[i].right))) return;
        solve(a, sides, n, at, out);
        return;
    }
    if (n != 1) return;
    Term *split, *side;
    if (arithmetic(sides[0].left, "×")) split = sides[0].left, side = sides[0].right;
    else if (arithmetic(sides[0].right, "×")) split = sides[0].right, side = sides[0].left;
    else return;
    Term *one = split->kids[0], *two = split->kids[1];
    if (!x_is(side, ZERO) || !lettered(one) || !lettered(two)) return;
    int turned_ = at;
    if (x_is(fact->kids[0], ZERO)) {
        int zero = bk_same(a->book, ZERO);
        turned_ = equal_step(a, at, zero, x_same(times(one, two), ZERO));
    }
    int rule = LAW2("صفر والی ضرب", one, two);
    int made = result1(a, rule, turned_, "ضرب 0 ہے تو ایک حصہ 0 ہے");
    PUSH(&scratch, *out, made);
}

/* قدموں کے نمبر، جن کی باتیں زبان کو بتانی ہیں */
static void work(Algebra *a, Term *goal, IntVec *out) {
    if (goal) {
        int at = prove(a, goal);
        if (at >= 0) {
            PUSH(&scratch, *out, at);
            return;
        }
    }
    IntVec found = {0};
    TM_EACH(a->known, i) {
        Term *fact = a->known.e[i].key;
        int at = VAL_INT(a->known.e[i].val);
        Term *kids[2] = {fact, x_number(X_BOUND, at)};
        Term *key = x_tuple("آگے", 2, kids);
        IntVec *volatile saved = tm_get(a->book->plain, key);
        if (!saved) {
            saved = arena_alloc(&scratch, sizeof *saved);
            Trap t;
            if (TRY(t, TRAP_STUCK)) {
                IntVec made = {0};
                follow(a, fact, at, &made);
                *saved = made;
                trap_pop(&t);
            }
            tm_put(a->book->plain, key, saved);
        }
        for (int k = 0; k < saved->n; k++) PUSH(&scratch, found, saved->at[k]);
    }
    bool any = false;
    for (int i = 0; i < found.n; i++)
        if (!knows(a, fact_at(a, found.at[i]))) {
            PUSH(&scratch, *out, found.at[i]);
            any = true;
        }
    if (any) return;
    TM_EACH(a->known, i) {
        Term *fact = a->known.e[i].key;
        if (fact->tag != X_NAND || fact->n != 2) continue;      /* «اگر» والی بات کی شرط خود الجبرا سے ثابت ہو تو */
        for (int k = 0; k < 2; k++) {
            if (knows(a, fact->kids[k])) continue;
            int at = prove(a, fact->kids[k]);
            if (at >= 0) {
                PUSH(&scratch, *out, at);
                any = true;
            }
        }
    }
    if (any) return;
    bool orderly = false;
    TM_EACH(a->known, i)
        if (any_less(a->known.e[i].key)) { orderly = true; break; }
    if (!orderly) return;
    Trap t;
    if (TRY(t, TRAP_STUCK)) {
        Orders all = orders(a, NULL);
        Impossible wrong;
        if (impossible(a, all.at, all.n, "اوپر کی باتیں جوڑ کر", &wrong)) PUSH(&scratch, *out, wrong.at);
        trap_pop(&t);
    }
}

/* known باتوں سے اور کیا نکلتا ہے۔ goal خالی ہو تو ٹکراؤ ڈھونڈا جا رہا ہے */
static void help(Book *book, const TMap *known, Term *goal, IntVec *out) {
    Algebra a = {.book = book, .calc = book->calc};
    tm_init(&a.known, &scratch);
    tm_init(&a.memo, &scratch);
    tm_init(&a.asked, &scratch);
    TM_EACH(*known, i) {
        Term *fact = known->e[i].key;
        if (fact->tag == X_SAME || fact->tag == X_NAND || fact->tag == X_HOLDS)
            tm_put(&a.known, fact, known->e[i].val);
    }
    work(&a, goal, out);
}

/* اس حساب میں حرف زیادہ سے زیادہ کس قوت تک جاتا ہے */
static long long degree(Term *term, Term *letter) {
    DEEP();
    if (arithmetic(term, "×")) return degree(term->kids[0], letter) + degree(term->kids[1], letter);
    if (arithmetic(term, "^") && term->kids[1]->tag == X_NUMBER) {
        long long base = degree(term->kids[0], letter), power = strtoll(term->kids[1]->s, NULL, 10), out;
        return __builtin_mul_overflow(base, power, &out) ? LLONG_MAX : out;
    }
    if (term->tag == X_ARITHMETIC) {
        long long x = degree(term->kids[0], letter), y = degree(term->kids[1], letter);
        return x > y ? x : y;
    }
    if (term->tag == X_NEGATIVE || term->tag == X_ROOT) return degree(term->kids[0], letter);
    return x_is(term, letter);
}

/* بات کیوں طے نہ ہوئی۔ وجہ معلوم نہ ہو تو خالی۔ every: پوچھی ہوئی بات خود «ہر» والی ہے */
static const char *reason(Term *const *facts, int n, bool every) {
    PartVec parts = {0};
    for (int i = 0; i < n; i++) sh_inside(&scratch, facts[i], &parts);
    for (int i = 0; i < parts.n; i++) {
        Term *part = parts.at[i].t, *term, *fact;
        bool zero;
        if (arithmetic(part, "÷") && lettered(part->kids[1])) {
            term = part->kids[1];
            fact = x_same(term, ZERO);
            zero = true;
        } else if (part->tag == X_ROOT && arithmetic(part->kids[0], "^") && lettered(part)
                   && x_is(part->kids[0]->kids[1], TWO)) {           /* مربع منفی ہوتا ہی نہیں */
            return arena_printf(&held, "%s ابھی سادہ نہیں ہوتا، جذر کے اندر حرف کا مربع ابھی نہیں کھلتا", tt(part));
        } else if (part->tag == X_ROOT && lettered(part->kids[0])) {
            term = part->kids[0];
            fact = less(term, ZERO);
            zero = false;
        } else continue;
        Term *denied = x_opposite(fact), *above = less(ZERO, term);
        bool told = false;
        for (int k = 0; k < parts.n && !told; k++) told = x_is(parts.at[k].t, denied) || x_is(parts.at[k].t, above);
        if (told) continue;
        const char *name = tt(term);
        const char *fine = arena_printf(&held, "لا %s %s 0", name, zero ? "=" : "<");
        TermVec letters = letters_of(term);
        bool constants = true;
        for (int k = 0; k < letters.n; k++) constants &= letters.at[k]->tag == X_CONSTANT;
        const char *line = constants ? fine : every ? arena_printf(&held, "إنْ %s فَ ...", fine)
                                                    : arena_printf(&held, "فرضٌ %s", fine);
        return arena_printf(&held, "%s میں %s %s نہیں ہو سکتا، یہ شرط بھی لکھیں: %s", tt(part), name,
                            zero ? "صفر" : "منفی", line);
    }
    if (every) return "";
    for (int i = 0; i < n; i++)
        if (facts[i]->tag == X_SAME && letters_of(facts[i]).n > 1) return "ایک سے زیادہ نامعلوم والی مساوات ابھی حل نہیں ہوتی";
    for (int i = 0; i < parts.n; i++) {
        if (parts.at[i].t->tag != X_ARITHMETIC) continue;
        TermVec letters = letters_of(parts.at[i].t);
        for (int k = 0; k < letters.n; k++)
            if (degree(parts.at[i].t, letters.at[k]) > 2)
                return "ابھی صرف سیدھی اور مربع والی مساوات حل ہوتی ہے، اس سے بڑی قوت والی نہیں";
    }
    TermVec every_part = {0};
    for (int i = 0; i < parts.n; i++) PUSH(&scratch, every_part, parts.at[i].t);
    bool rooted = false;
    for (int i = 0; i < parts.n; i++) rooted |= parts.at[i].t->tag == X_ROOT && lettered(parts.at[i].t);
    if (below_letter(every_part.at, every_part.n) || rooted)
        return "حرف کئی جگہ ÷ یا √ کے نیچے ہو تو مساوات ابھی حل نہیں ہوتی";
    return "";
}

const LibDef fiker_library = {"الجبرا", LAWS, (int)(sizeof LAWS / sizeof *LAWS), make_law, help, reason};
