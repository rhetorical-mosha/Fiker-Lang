/* ثبوت یا مثال */
#include "kernel.h"

bool fd_counts(Term *part) {
    return is_counted(part) || (part->tag == X_HOLDS && part->name == &LESS_NAME);
}

static Term *count_swap(void *ctx, Term *part, int depth) {
    (void)depth;
    return is_counted(part) ? ar_calc(ctx, part) : NULL;
}

Term *fd_count_in(Term *fact, Calc *calc) { return calc ? sh_change(fact, count_swap, calc, 0) : fact; }

/* part حساب ہو تو اس دنیا میں اس کے حرفوں کے عدد رکھ کر جواب نکل آتا ہے */
static bool counted(Term *part, World *w) {
    if (!fd_counts(part) || part->tag == X_PI || part->tag == X_LISTED) return true;
    if (!w->calc || !sh_whole(part)) return false;
    if (part->tag == X_HOLDS)
        return ar_less(w->calc, wd_value_of(part->kids[0], w), wd_value_of(part->kids[1], w)) != TV_UNKNOWN;
    Term *values[2];
    for (int i = 0; i < part->n; i++) values[i] = wd_value_of(part->kids[i], w);
    return ar_calc(w->calc, term_new(part->tag, part->s, part->name, part->flag, part->n, values)) != NULL;
}

bool fd_all_true(const TermVec *facts, const World *w) {
    bool all = true;
    Trap t;
    if (TRY(t, TRAP_TIRED | TRAP_DEPTH)) {
        for (int i = 0; i < facts->n && all; i++) {
            World copy = *w;
            copy.left = g_limits.search_last ? g_limits.search_last : LLONG_MAX;
            copy.missing = NULL;
            all = wd_truth(facts->at[i], &copy) == TV_TRUE;
        }
        trap_pop(&t);
        return all;
    }
    return false;
}

/* دنیا میں دو الگ عدد ایک ہی چیز نکلے */
bool fd_two_numbers_met(const World *w, Calc *calc) {
    TermVec all = tm_keys(&w->names, &scratch);
    for (int i = 0; i < w->things.n; i++)
        if (!tm_has(&w->names, w->things.at[i])) PUSH(&scratch, all, w->things.at[i]);
    TMap things;
    tm_init(&things, &scratch);
    int count = 0;
    for (int i = 0; i < all.n; i++) {
        if (!ck_is_number(all.at[i], calc)) continue;
        Term *place = tm_get(&w->names, all.at[i]);
        tm_add(&things, place ? place : all.at[i]);
        count++;
    }
    return things.live < count;
}

void fd_marks_in(Term *const *facts, int n, TMap *out) {
    for (int f = 0; f < n; f++) {
        PartVec parts = {0};
        sh_inside(&scratch, facts[f], &parts);
        for (int i = 0; i < parts.n; i++) {
            Term *part = parts.at[i].t;
            switch (part->tag) {
            case X_HOLDS:
                if (!part->name->builtin) tm_add(out, x_tag("name", part->name));
                break;
            case X_SAME:
                if (!(sh_whole(part->kids[0]) && sh_whole(part->kids[1]))) tm_add(out, x_tag("same", NULL));
                break;
            case X_INDIVIDUAL: case X_CONSTANT: case X_VARIABLE: case X_NUMBER:
                tm_add(out, part);
                break;
            default: break;
            }
        }
    }
}

/* صرف وہ سطریں جن کا goal سے کسی نام کے راستے تعلق ہے */
LineFacts fd_related(Arena *a, const LineFacts *lines, Term *goal) {
    TMap *marks = arena_alloc(&scratch, (size_t)(lines->n + 1) * sizeof *marks);
    TMap reached;
    tm_init(&reached, &scratch);
    fd_marks_in(&goal, 1, &reached);
    bool same = tm_has(&reached, x_tag("same", NULL));
    for (int i = 0; i < lines->n; i++) {
        tm_init(&marks[i], &scratch);
        fd_marks_in(lines->at[i].facts, lines->at[i].n, &marks[i]);
        same |= tm_has(&marks[i], x_tag("same", NULL));
    }
    bool *chosen = arena_alloc(&scratch, (size_t)lines->n + 1);
    for (bool grown = !same; grown;) {
        grown = false;
        IntVec fresh = {0};
        for (int i = 0; i < lines->n; i++) {
            if (chosen[i]) continue;
            bool touches = !marks[i].live;
            TM_EACH(marks[i], k)
                if (tm_has(&reached, marks[i].e[k].key)) { touches = true; break; }
            if (touches) PUSH(&scratch, fresh, i);
        }
        for (int k = 0; k < fresh.n; k++) {
            chosen[fresh.at[k]] = true;
            TM_EACH(marks[fresh.at[k]], m) tm_add(&reached, marks[fresh.at[k]].e[m].key);
            grown = true;
        }
    }
    LineFacts out = {0};
    for (int i = 0; i < lines->n; i++)
        if (same || chosen[i]) PUSH(a, out, lines->at[i]);
    return out;
}

static Finding decide_in(const LineFacts *given, Term *goal, const long long *limits, int nlimits, bool clashing,
                         Calc *calc, Library *const *libs, int nlibs, bool provable) {
    LineFacts near = clashing ? *given : fd_related(&scratch, given, goal);
    TermVec facts = {0};
    PUSH(&scratch, facts, fd_count_in(x_opposite(goal), calc));
    TermVec said = lf_all(&scratch, &near);
    for (int i = 0; i < said.n; i++) PUSH(&scratch, facts, fd_count_in(said.at[i], calc));
    for (int l = 0; l < nlimits; l++) {
        long long limit = limits[l] ? limits[l] : LLONG_MAX;
        PartVec parts = {0};
        for (int i = 0; i < facts.n; i++) sh_inside(&scratch, facts.at[i], &parts);
        volatile bool sums = false;
        for (int i = 0; i < parts.n && !sums; i++) sums = fd_counts(parts.at[i].t);
        Trap t;
        if (TRY(t, TRAP_TIRED | TRAP_REFUSED | TRAP_DEPTH)) {
            if (provable) {
                Search *s = arena_alloc(&scratch, sizeof *s);
                se_init(s, &near, goal, limit, calc, libs, nlibs);
                s->first_round = l + 1 < nlimits;
                StepVec *steps = se_run(s);
                if (steps) {
                    Proof *proof = ck_check(&near, goal, steps, calc, libs, nlibs);
                    trap_pop(&t);
                    return (Finding){.proof = proof};
                }
            }
            trap_pop(&t);
        }
        if (sums) {                 /* صرف عددوں والا حساب ہو تو مثال بن سکتی ہے */
            World *nothing = wd_new(&scratch, calc, 0);
            bool all = true;
            for (int i = 0; i < parts.n && all; i++) all = counted(parts.at[i].t, nothing);
            sums = !all;
        }
        World *volatile world = NULL;
        Trap w;
        if (TRY(w, TRAP_TIRED | TRAP_DEPTH)) {
            if (!sums) world = wd_small_world(&facts, limit, calc, NULL, 0);
            trap_pop(&w);
        } else {
            world = NULL;
        }
        if (sums || (world && fd_two_numbers_met(world, calc))) return (Finding){.sums = true};
        if (world && fd_all_true(&facts, world)) return (Finding){.world = world};
    }
    return (Finding){0};
}

Finding fd_decide(const LineFacts *lines, Term *goal, const long long *limits, int nlimits, bool clashing, Calc *calc,
                  Library *const *libs, int nlibs, bool provable) {
    Mark mark = arena_mark(&scratch);
    Finding found = decide_in(lines, goal, limits, nlimits, clashing, calc, libs, nlibs, provable);
    arena_release(&scratch, mark);
    return found;
}
