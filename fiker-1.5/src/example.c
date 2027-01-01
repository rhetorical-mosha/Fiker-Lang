#include "example.h"

const Sense *ex_sense(const Senses *s, const Name *name) {
    for (int i = 0; i < s->n; i++)
        if (s->at[i].name == name) return &s->at[i];
    return NULL;
}

Term *ex_core(Term *fact) {
    while (fact->tag == X_FORALL) fact = fact->kids[1];
    return fact;
}

bool ex_whole_fact(Term *fact) {
    PartVec parts = {0};
    sh_inside(&scratch, fact, &parts);
    for (int i = 0; i < parts.n; i++)
        if (parts.at[i].t->tag == X_FORALL) return false;
    return true;
}

Term *ex_opened(Term *fact) {
    Spare letters;
    spare_init(&letters, &scratch, &fact, 1);
    while (fact->tag == X_FORALL) fact = sh_put(fact->kids[1], spare_next(&letters));
    return fact;
}

/* fact ان میں سے کسی تعریف کا گیٹ ہو تو اس کا نام */
static Name *defines(Term *fact, const Senses *meanings) {
    for (int i = 0; i < meanings->n; i++)
        if (x_is(fact, meanings->at[i].gates[0]) || x_is(fact, meanings->at[i].gates[1])) return meanings->at[i].name;
    return NULL;
}

static Term *unfold_swap(void *ctx, Term *part, int depth) {
    (void)depth;
    const Senses *meanings = ctx;
    if (part->tag != X_HOLDS) return NULL;
    const Sense *sense = ex_sense(meanings, part->name);
    if (!sense) return NULL;
    for (int i = 0; i < part->n; i++)
        if (!sh_whole(part->kids[i])) return NULL;
    Term *body = sense->body;
    for (int i = 0; i < part->n; i++) body = sh_put(body->kids[1], part->kids[i]);
    return ex_unfold(body, meanings);
}

Term *ex_unfold(Term *node, const Senses *meanings) {
    DEEP();
    if (!meanings || !meanings->n) return node;
    return sh_change(node, unfold_swap, (void *)meanings, 0);
}

static Term *names_swap(void *ctx, Term *part, int depth) {
    (void)depth;
    return part->tag == X_CONSTANT || part->tag == X_VARIABLE ? tm_get(ctx, part) : NULL;
}

static Term *replace_all(Term *node, TMap *names) { return sh_change(node, names_swap, names, 0); }

Term *ex_world_value(Term *term, World *world, Calc *calc) {
    return wd_value_of(fd_count_in(replace_all(term, &world->names), calc), world);
}

bool ex_true_in(World *world, Term *fact, Calc *calc) {
    TermVec one = {0};
    PUSH(&scratch, one, fd_count_in(replace_all(fact, &world->names), calc));
    return fd_all_true(&one, world);
}

/* دو الگ عددوں کی برابری، جو کبھی سچ نہیں */
static bool two_numbers(Term *fact, Calc *calc) {
    if (fact->tag != X_SAME) return false;
    Term *x, *y;
    if (ck_measures(fact->kids[0], fact->kids[1], calc, &x, &y)) return !x_is(ck_bare(x), ck_bare(y));
    return ck_is_number(fact->kids[0], calc) && ck_is_number(fact->kids[1], calc)
           && !x_is(ck_bare(fact->kids[0]), ck_bare(fact->kids[1]));
}

/* 5 = 6، 5 < 3، یا «5 = 5 نہیں» */
static bool plainly_false(Term *fact, Calc *calc) {
    if (fact->tag == X_HOLDS) return fd_counts(fact) && ar_less(calc, fact->kids[0], fact->kids[1]) == TV_FALSE;
    if (x_negation(fact)) {
        Term *inner = fact->kids[0];
        if (inner->tag == X_HOLDS) return fd_counts(inner) && ar_less(calc, inner->kids[0], inner->kids[1]) == TV_TRUE;
        if (inner->tag == X_SAME) return x_is(inner->kids[0], inner->kids[1]);
    }
    return two_numbers(fact, calc);
}

/* ---------------- اندازے: دونوں طرف برابر کرنے والے عدد، دوسری قوت تک */
static void guessed(const TermVec *facts, Term *letter, TermVec *out) {
    PartVec parts = {0};
    for (int i = 0; i < facts->n; i++) sh_inside(&scratch, facts->at[i], &parts);
    for (int i = 0; i < parts.n; i++) {
        Term *part = parts.at[i].t;
        if (part->tag != X_SAME) continue;
        Term *gap = x_arithmetic("−", part->kids[0], part->kids[1]);
        Trap t;
        if (!TRY(t, TRAP_NOANSWER)) continue;
        static const char *const TRIED[] = {"0", "1", "−1"};
        Surd at[3];
        for (int k = 0; k < 3; k++)
            at[k] = ar_one(ar_count(sh_replace(gap, letter, x_leaf(X_NUMBER, TRIED[k]))));
        Surd half = sd_rat(q_frac(1, 2)), minus = sd_rat(q_of(-1));
        Surd one = sd_times(half, at[1]), other = sd_times(half, at[2]);
        Surd first = sd_plus(sd_plus(one, other), sd_times(at[0], minus));
        Surd second = sd_plus(one, sd_times(other, minus));
        if (!first.n) {
            PUSH(&scratch, *out, ar_surd_term(sd_times(sd_times(at[0], minus), sd_under_one(second))));
        } else {
            Surd middle = sd_times(sd_times(second, sd_under_one(first)), sd_rat(q_frac(-1, 2)));
            Surd root = sd_root(sd_plus(sd_times(middle, middle),
                                        sd_times(sd_times(at[0], sd_under_one(first)), minus)));
            PUSH(&scratch, *out, ar_surd_term(sd_plus(middle, root)));
            PUSH(&scratch, *out, ar_surd_term(sd_plus(middle, sd_times(root, minus))));
        }
        trap_pop(&t);
    }
}

typedef struct { Term *letter, *answer; } Chosen;
typedef struct {
    Calc *calc;
    long long tries;
    Chosen *chosen;
    int nletters, depth;
    Term **letters;
    /* باہر والی چیزیں */
    const LineFacts *lines;
    Term *goal;
    const Senses *meanings;
    TMap *given;
    TMap *given_out;
    World **world_out;
    bool done, found;
} Try;

static void attempt(Try *x, const TermVec *facts) {
    if (g_limits.example_tries && x->tries >= g_limits.example_tries) {
        lim_hit(LIM_EXAMPLE);
        x->done = true;
        return;
    }
    x->tries++;
    World *volatile world = NULL;
    Trap t;
    if (TRY(t, TRAP_TIRED)) {
        world = wd_small_world(facts, g_limits.search_first / 10, x->calc, NULL, 0);
        trap_pop(&t);
    } else {
        return;
    }
    if (!world || !fd_all_true(facts, world)) return;
    TMap given = tm_copy(x->given, &held);
    for (int i = 0; i < x->nletters; i++) tm_put(&given, x->chosen[i].letter, x->chosen[i].answer);
    TM_EACH(given, i) tm_put(&world->names, given.e[i].key, given.e[i].val);
    PartVec parts = {0};
    sh_inside(&scratch, x->goal, &parts);
    for (int l = 0; l < x->lines->n; l++)
        for (int f = 0; f < x->lines->at[l].n; f++) sh_inside(&scratch, x->lines->at[l].facts[f], &parts);
    TMap seen;
    tm_init(&seen, &scratch);
    for (int i = 0; i < parts.n; i++) {
        Term *part = parts.at[i].t;
        if (part->tag != X_HOLDS || tm_has(&seen, part)) continue;
        tm_add(&seen, part);
        if (ex_sense(x->meanings, part->name) && sh_whole(part)
            && ex_true_in(world, ex_unfold(part, x->meanings), x->calc)) {
            Term **sides = arena_alloc(&scratch, (size_t)(part->n + 1) * sizeof *sides);
            for (int s = 0; s < part->n; s++) sides[s] = ex_world_value(part->kids[s], world, x->calc);
            tm_put(&world->facts, x_holds(part->name, part->n, sides, false), INT_VAL(TV_TRUE));
        }
    }
    *x->given_out = given;
    *x->world_out = world;
    x->done = x->found = true;
}

static bool all_numbers(const TermVec *facts, Calc *calc) {
    PartVec parts = {0};
    for (int i = 0; i < facts->n; i++) sh_inside(&scratch, facts->at[i], &parts);
    for (int i = 0; i < parts.n; i++)
        if (is_counted(parts.at[i].t) && !ck_is_number(parts.at[i].t, calc)) return false;
    return true;
}

static void add_answer(TMap *seen, TermVec *answers, Term *term) {
    Term *answer = ar_plain_calc(term);
    if (!answer || tm_has(seen, answer)) return;
    tm_add(seen, answer);
    PUSH(&scratch, *answers, answer);
}

static void chosen_numbers(Try *x, const TermVec *facts, int at) {
    DEEP();
    if (at == x->nletters) {
        if (all_numbers(facts, x->calc)) attempt(x, facts);
        return;
    }
    static const char *const SMALL[] = {"0", "1", "2", "3", "4", "5", "6", "7", "8", "9", "10", "−1", "0.5"};
    enum { NSMALL = 13 };
    Term *letter = x->letters[at];
    PartVec parts = {0};
    for (int i = 0; i < facts->n; i++) sh_inside(&scratch, facts->at[i], &parts);
    TermVec seen_numbers = {0};
    TMap had;
    tm_init(&had, &scratch);
    for (int i = 0; i < parts.n; i++) {
        Term *part = parts.at[i].t;
        if (!tm_has(&had, part) && ck_is_number(part, x->calc)) {
            tm_add(&had, part);
            PUSH(&scratch, seen_numbers, part);
        }
    }
    TermVec guesses = {0};
    int rest = x->nletters - at - 1;
    if (!rest) {
        guessed(facts, letter, &guesses);
        for (int i = 0; i < seen_numbers.n; i++) PUSH(&scratch, guesses, seen_numbers.at[i]);
        for (int i = 0; i < seen_numbers.n; i++) PUSH(&scratch, guesses, x_one(X_NEGATIVE, seen_numbers.at[i]));
        static const char *const STEPS[] = {"1", "0.1"};
        for (int s = 0; s < 2; s++)
            for (int i = 0; i < seen_numbers.n; i++) {
                PUSH(&scratch, guesses, x_arithmetic("+", seen_numbers.at[i], x_leaf(X_NUMBER, STEPS[s])));
                PUSH(&scratch, guesses, x_arithmetic("−", seen_numbers.at[i], x_leaf(X_NUMBER, STEPS[s])));
            }
    }
    TermVec answers = {0};
    TMap unique;
    tm_init(&unique, &scratch);
    int first = NSMALL / (x->nletters - at) + 1;
    for (int i = 0; i < first && i < NSMALL; i++) add_answer(&unique, &answers, x_leaf(X_NUMBER, SMALL[i]));
    add_answer(&unique, &answers, x_leaf(X_NUMBER, SMALL[NSMALL - 2]));
    for (int i = 0; i < guesses.n; i++) add_answer(&unique, &answers, guesses.at[i]);
    for (int a = 0; a < answers.n && !x->done; a++) {
        Mark mark = arena_mark(&scratch);
        TermVec new_ = {0};
        bool wrong = false;
        for (int i = 0; i < facts->n; i++) {
            Term *fact = fd_count_in(sh_replace(facts->at[i], letter, answers.at[a]), x->calc);
            PUSH(&scratch, new_, fact);
        }
        for (int i = 0; i < new_.n && !wrong; i++) wrong = plainly_false(new_.at[i], x->calc);
        if (!wrong) {
            x->chosen[at] = (Chosen){letter, answers.at[a]};
            chosen_numbers(x, &new_, at + 1);
        }
        arena_release(&scratch, mark);
    }
}

bool ex_example(const LineFacts *lines, Term *goal, const Senses *meanings, bool strict, Calc *calc, TMap *given_out,
                World **world_out) {
    TermVec said = lf_all(&scratch, lines);
    TermVec spare_from = {0};
    PUSH(&scratch, spare_from, goal);
    for (int i = 0; i < said.n; i++) PUSH(&scratch, spare_from, said.at[i]);
    Spare spare;
    spare_init(&spare, &scratch, spare_from.at, spare_from.n);
    TMap fresh;
    tm_init(&fresh, &scratch);
    TermVec plain = {0};
    for (int i = 0; i < spare_from.n; i++) PUSH(&scratch, plain, ex_unfold(spare_from.at[i], meanings));
    TermVec kept = {0};
    for (int i = 1; i < plain.n; i++)
        if (!defines(plain.at[i], meanings)) PUSH(&scratch, kept, plain.at[i]);
    /* left: جن ناموں کا ذکر نتیجے یا بچی ہوئی باتوں میں ہے */
    PartVec parts = {0};
    sh_inside(&scratch, plain.at[0], &parts);
    for (int i = 0; i < kept.n; i++) sh_inside(&scratch, kept.at[i], &parts);
    TermVec waiting = {0};                  /* stack: آخر والی پہلے */
    TermVec ordered = {0};
    PUSH(&scratch, ordered, x_opposite(plain.at[0]));
    for (int i = 0; i < kept.n; i++) PUSH(&scratch, ordered, kept.at[i]);
    for (int i = 1; i < plain.n; i++) {
        Name *name = defines(plain.at[i], meanings);
        bool mentioned = false;
        for (int p = 0; name && p < parts.n && !mentioned; p++)
            mentioned = parts.at[p].t->tag == X_HOLDS && parts.at[p].t->name == name;
        if (mentioned) PUSH(&scratch, ordered, plain.at[i]);
    }
    for (int i = ordered.n - 1; i >= 0; i--) PUSH(&scratch, waiting, ordered.at[i]);
    TermVec facts = {0};
    while (waiting.n) {
        Term *fact = waiting.at[--waiting.n];
        if (x_negation(fact) && fact->kids[0]->tag == X_FORALL) {
            Term *letter = spare_next(&spare);
            tm_add(&fresh, letter);
            PUSH(&scratch, waiting, ex_unfold(x_opposite(sh_put(fact->kids[0]->kids[1], letter)), meanings));
        } else if (x_negation(fact) && fact->kids[0]->tag == X_NAND) {
            Vec both = {.a = &scratch};
            x_together(fact, &both);
            if (both.n == 1 && both.at[0] == (void *)fact) PUSH(&scratch, facts, fd_count_in(fact, calc));
            else
                for (int i = both.n - 1; i >= 0; i--) PUSH(&scratch, waiting, (Term *)both.at[i]);
            vec_free(&both);
        } else {
            PUSH(&scratch, facts, fd_count_in(fact, calc));
        }
    }
    TMap given;
    tm_init(&given, &held);
    for (bool again = true; again;) {       /* جس حرف کی قیمت لکھی ہے وہ پہلے */
        again = false;
        for (int i = 0; i < facts.n && !again; i++) {
            Term *fact = facts.at[i];
            if (fact->tag != X_SAME) continue;
            for (int side = 0; side < 2; side++) {
                Term *letter = fact->kids[side], *answer = fact->kids[1 - side];
                if ((letter->tag != X_CONSTANT && letter->tag != X_VARIABLE) || !ck_is_number(answer, calc)) continue;
                tm_put(&given, letter, answer);
                again = true;
                for (int k = 0; k < facts.n; k++) facts.at[k] = fd_count_in(sh_replace(facts.at[k], letter, answer), calc);
                break;
            }
        }
    }
    if (!strict) {
        int live = 0;
        for (int i = 0; i < facts.n; i++) {
            PartVec inner = {0};
            sh_inside(&scratch, facts.at[i], &inner);
            bool whole = true;
            for (int p = 0; p < inner.n && whole; p++)
                if (fd_counts(inner.at[p].t)) whole = sh_whole(inner.at[p].t);
            if (whole) facts.at[live++] = facts.at[i];
        }
        facts.n = live;
    }
    PartVec inner = {0};
    for (int i = 0; i < facts.n; i++) sh_inside(&scratch, facts.at[i], &inner);
    TermVec counted = {0};
    for (int i = 0; i < inner.n; i++)
        if (fd_counts(inner.at[i].t)) {
            if (!sh_whole(inner.at[i].t)) return false;     /* حساب «ہر» کے اندر ہے */
            PUSH(&scratch, counted, inner.at[i].t);
        }
    TermVec letters = {0};
    TMap had;
    tm_init(&had, &scratch);
    TMap walked;                                        /* کسی بڑے حساب کے اندر دیکھا جا چکا حصہ دوبارہ نہیں */
    tm_init(&walked, &scratch);
    for (int i = 0; i < counted.n; i++) {
        if (tm_has(&walked, counted.at[i])) continue;
        PartVec deep = {0};
        sh_inside(&scratch, counted.at[i], &deep);
        for (int p = 0; p < deep.n; p++) {
            Term *part = deep.at[p].t;
            if (fd_counts(part)) tm_add(&walked, part);
            if ((part->tag == X_CONSTANT || part->tag == X_VARIABLE) && !tm_has(&had, part)) {
                tm_add(&had, part);
                PUSH(&scratch, letters, part);
            }
        }
    }
    for (int i = 0; i < inner.n; i++) {
        Term *part = inner.at[i].t;
        if (part->tag != X_SAME) continue;
        for (int side = 0; side < 2; side++)
            if (tm_has(&fresh, part->kids[side]) && !tm_has(&had, part->kids[side])) {
                tm_add(&had, part->kids[side]);
                PUSH(&scratch, letters, part->kids[side]);
            }
    }
    Try x = {.calc = calc, .nletters = letters.n, .letters = letters.at, .lines = lines, .goal = goal,
             .meanings = meanings, .given = &given, .given_out = given_out, .world_out = world_out};
    x.chosen = arena_alloc(&scratch, (size_t)(letters.n + 1) * sizeof *x.chosen);
    chosen_numbers(&x, &facts, 0);
    return x.found;
}
