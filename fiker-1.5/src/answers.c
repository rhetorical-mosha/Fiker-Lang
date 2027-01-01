/* جج کا حصہ (Kernel): سوال اور قیمت کے جواب، اور وجہ کے لفظ */
#include "judge.h"

#define NO_NUMBER "کوئی عدد نہیں"

static const char *tt(Term *t) { return term_text(&held, t); }
static bool thing_name(const Term *t) { return t->tag == X_CONSTANT || t->tag == X_VARIABLE || t->tag == X_INDIVIDUAL; }
static bool is_number(Judge *j, Term *t) { return ck_is_number(t, &j->calc); }
static Term *fact_of(Judge *j, int line) { return lf_get(&j->facts, line)->facts[0]; }

static const char *near_or_null(Term *t) {
    const char *volatile out = NULL;
    Trap trap;
    if (TRY(trap, TRAP_NOANSWER)) {
        out = ar_near(&held, t);
        trap_pop(&trap);
    }
    return out;
}

static const char *with_near(Term *t) {
    const char *about = near_or_null(t), *text = tt(t);
    return about ? arena_printf(&held, "%s (تقریباً %s)", text, about) : text;
}

static const char *join(const Strs *items, const char *between) {
    Str s = {.a = &scratch};
    str_add(&s, "");
    for (int i = 0; i < items->n; i++) str_printf(&s, "%s%s", i ? between : "", items->at[i]);
    return str_done(&s, &held);
}


static Term *light1(Judge *j, const LineFacts *lines, Term *const *things, int n, Branch **branch) {
    *branch = ju_settled(j, lines, things, n);
    return ju_light(*branch, things[0]);
}

static const Proof *decide(Judge *j, const LineFacts *lines, Term *goal) { return ju_decide_proof(j, lines, goal); }

static int ints_of(Judge *j, const Proof *proof, const Ints **out) {
    *out = ju_bases(j, proof->lines, proof->nlines);
    return (*out)->n;
}

/* ---------------- غلط بات کی وجہ، عددوں کے ساتھ */
static const char *name_of(Term *term, Term *answer) {
    const char *what = answer->tag == X_LISTED && term->tag == X_INDIVIDUAL ? "کی جگہ" : thing_name(term) ? "کی قیمت" : "کا جواب";
    return arena_printf(&held, "%s %s", tt(term), what);
}

static const char *not_equal(Judge *j, Term *left, Term *right, Term *one, Term *two) {
    if (!(is_number(j, one) && is_number(j, two))) return "";
    bool first = is_number(j, ar_tidy(left)), second = is_number(j, ar_tidy(right));
    if (first && second)
        return arena_printf(&held, "%s اور %s ایک %s نہیں", tt(one), tt(two), one->tag == X_LISTED ? "جگہ" : "عدد");
    if (first) {
        Term *x = left; left = right; right = x;
        x = one; one = two; two = x;
    }
    if (first || second) return arena_printf(&held, "%s %s ہے، %s نہیں", name_of(left, one), with_near(one), tt(two));
    return arena_printf(&held, "%s %s ہے اور %s %s", name_of(left, one), with_near(one), name_of(right, two),
                        with_near(two));
}

/* 2 + 3 < 4 پر: «2 + 3 کا جواب 5 ہے اور 5، 4 سے بڑا ہے» */
static const char *compared(Judge *j, Term *left, Term *right, Branch *lightest) {
    Term *one = ju_light(lightest, left), *two = ju_light(lightest, right);
    if (!(is_number(j, one) && is_number(j, two))) return "";
    Strs said = {0};
    if (!x_is(ar_tidy(left), one)) PUSH(&held, said, arena_printf(&held, "%s %s ہے", name_of(left, one), with_near(one)));
    if (!x_is(ar_tidy(right), two)) PUSH(&held, said, arena_printf(&held, "%s %s ہے", name_of(right, two), with_near(two)));
    const char *how = x_is(one, two) ? "کے برابر" : ar_less(&j->calc, one, two) == TV_TRUE ? "سے چھوٹا" : "سے بڑا";
    const char *last = arena_printf(&held, "%s، %s %s ہے", tt(one), tt(two), how);
    return said.n ? arena_printf(&held, "%s اور %s", join(&said, "، "), last) : last;
}

/* ثبوت میں «ہر» والی بات جن چیزوں پر رکھی گئی، پہلے تین */
typedef struct { Term **things; int n; } Choice;
typedef struct { Choice at[3]; int n, depth; Term **now; const Proof *proof; } Choices;

static void chosen_things(Choices *c, Term *fact, int depth) {
    DEEP();
    if (c->n == 3) return;
    if (fact->tag != X_FORALL || depth >= c->depth) {
        Term **copy = arena_alloc(&held, (size_t)(depth + 1) * sizeof *copy);
        for (int i = 0; i < depth; i++) copy[i] = c->now[i];
        c->at[c->n++] = (Choice){copy, depth};
        return;
    }
    const Proof *proof = c->proof;
    for (int i = 0; i < proof->nsteps && c->n < 3; i++) {
        const Step *s = &proof->steps[i];
        if (s->rule == RL_ONE && x_is(proof->steps[s->uses[0]].fact, fact)) {
            c->now[depth] = s->term;
            chosen_things(c, s->fact, depth + 1);
        } else if (s->rule == RL_SOME && x_is(s->fact, x_opposite(fact))) {   /* «بعض س پر نہیں» سیدھا ایک چیز سے */
            c->now[depth] = s->term;
            chosen_things(c, x_opposite(proof->steps[s->uses[0]].fact), depth + 1);
        }
    }
}

const char *ju_because(Judge *j, const Meaning *m, const LineFacts *lines, const Proof *proof) {
    Term *node = m->gates[0];
    Branch *branch;
    if (node->tag == X_SAME) {
        Term *things[2] = {ar_tidy(node->kids[0]), ar_tidy(node->kids[1])};
        light1(j, lines, things, 2, &branch);
        return not_equal(j, node->kids[0], node->kids[1], ju_light(branch, node->kids[0]), ju_light(branch, node->kids[1]));
    }
    if (x_negation(node) && node->kids[0]->tag == X_SAME) {
        Term *left = node->kids[0]->kids[0], *right = node->kids[0]->kids[1];
        Term *things[2] = {ar_tidy(left), ar_tidy(right)};
        light1(j, lines, things, 2, &branch);
        Term *answer = ju_light(branch, left);
        if (!is_number(j, answer)) return "";
        if (is_number(j, ar_tidy(left))) left = right;
        return arena_printf(&held, "%s %s ہی ہے", name_of(left, answer), with_near(answer));
    }
    Term *holds = x_negation(node) ? node->kids[0] : node;
    if (holds->tag == X_HOLDS && fd_counts(holds)) {
        Term **things = arena_alloc(&held, (size_t)(holds->n + 1) * sizeof *things);
        for (int i = 0; i < holds->n; i++) things[i] = ar_tidy(holds->kids[i]);
        light1(j, lines, things, holds->n, &branch);
        bool turned = holds->flag;
        return compared(j, holds->kids[turned ? 1 : 0], holds->kids[turned ? 0 : 1], branch);
    }
    if (node->tag != X_FORALL) return "";
    PartVec parts = {0};
    sh_inside(&held, node, &parts);
    bool sums = false;
    for (int i = 0; i < parts.n && !sums; i++) sums = parts.at[i].t->tag == X_SAME || fd_counts(parts.at[i].t);
    if (!sums) return "";
    Strs letters = {0};
    for (Term *body = node; body->tag == X_FORALL; body = body->kids[1]) PUSH(&held, letters, body->kids[0]->s);
    Term *tidy = ar_tidy(node);
    Choices c = {.depth = letters.n, .proof = proof};
    c.now = arena_alloc(&held, (size_t)(letters.n + 1) * sizeof *c.now);
    chosen_things(&c, tidy, 0);
    for (int k = 0; k < c.n; k++) {
        Term **things = c.at[k].things;
        int n = c.at[k].n;
        bool witness = false;
        for (int i = 0; i < n; i++) witness |= things[i]->tag == X_WITNESS;
        if (witness) continue;                          /* «بعض» کی مثالی چیز عدد نہیں */
        for (int i = 0; i < n; i++)
            if (things[i]->tag == X_VARIABLE) things[i] = x_leaf(X_NUMBER, "1");
        Term *one = tidy;
        for (int i = 0; i < n && one->tag == X_FORALL; i++) one = sh_put(one->kids[1], things[i]);
        if (n == letters.n && decide(j, lines, x_opposite(one))) {
            Strs chosen = {0};
            for (int i = 0; i < n; i++) PUSH(&held, chosen, arena_printf(&held, "%s = %s", letters.at[i], tt(things[i])));
            return arena_printf(&held, "اس کا مطلب ہے کہ ہر %s کے لیے یہی ہو، مگر %s پر یہ غلط ہے", join(&letters, "، "),
                                join(&chosen, "، "));
        }
    }
    return arena_printf(&held, "اس کا مطلب ہے کہ ہر %s کے لیے یہی ہو، اور یہ نہیں ہو سکتا", join(&letters, "، "));
}

/* ---------------- قیمت نہ ملے تو وجہ */
static void constants(Term *node, TermVec *out) {
    PartVec parts = {0};
    sh_inside(&held, node, &parts);
    for (int i = 0; i < parts.n; i++)
        if (parts.at[i].t->tag == X_CONSTANT && tv_index(out, parts.at[i].t) < 0) PUSH(&held, *out, parts.at[i].t);
}

static Term *settled_one(Judge *j, const LineFacts *lines, Term *thing) {
    Branch *branch;
    return light1(j, lines, &thing, 1, &branch);
}

/* وہ کانسٹنٹ جن کی قیمت لکھنے سے nodes کی قیمت نکل آئے */
static TermVec unknown(Judge *j, const TermVec *nodes) {
    TermVec first = {0}, found = {0}, waiting = {0}, seen = {0};
    for (int i = 0; i < nodes->n; i++) constants(nodes->at[i], &first);
    if (!first.n) return found;
    TermVec ones = {0}, others = {0};
    for (int l = 0; l < j->closed.n; l++) {
        if (!j->closed.at[l].n) continue;
        Term *fact = j->closed.at[l].facts[0];
        if (fact->tag != X_SAME) continue;
        for (int side = 0; side < 2; side++) {
            PUSH(&held, ones, fact->kids[side]);
            PUSH(&held, others, fact->kids[1 - side]);
        }
    }
    for (int i = 0; i < first.n; i++) PUSH(&held, waiting, first.at[i]);
    int head = 0;
    while (head < waiting.n) {
        Term *letter = waiting.at[head++];
        if (tv_index(&seen, letter) >= 0) continue;
        PUSH(&held, seen, letter);
        if (is_number(j, settled_one(j, &j->closed, letter))) continue;
        TermVec behind = {0};
        for (int i = 0; i < ones.n; i++) {
            if (!x_is(ones.at[i], letter)) continue;
            TermVec here = {0};
            constants(others.at[i], &here);
            if (tv_index(&here, letter) >= 0) continue;
            for (int k = 0; k < here.n; k++) PUSH(&held, behind, here.at[k]);
        }
        if (behind.n) {
            for (int i = head; i < waiting.n; i++) PUSH(&held, behind, waiting.at[i]);
            waiting = behind;
            head = 0;
        } else PUSH(&held, found, letter);
    }
    if (found.n) return found;
    for (int i = 0; i < first.n; i++)
        if (!is_number(j, settled_one(j, &j->closed, first.at[i]))) PUSH(&held, found, first.at[i]);
    return found;
}

/* جن کانسٹنٹ کی قیمت معلوم نہیں، ان کی خبر */
static Strs missing(Judge *j, const Meaning *m) {
    TermVec nodes = {0};
    if (m->asked) PUSH(&held, nodes, m->asked);
    else {
        const LineRow *row = lf_get(&j->facts, m->line);
        for (int f = 0; f < row->n; f++) {
            PartVec parts = {0};
            sh_inside(&held, ex_unfold(row->facts[f], &j->meanings), &parts);
            for (int i = 0; i < parts.n; i++) {
                Term *node = parts.at[i].t;
                if (node->tag != X_SAME) continue;
                PartVec inner = {0};
                sh_inside(&held, node, &inner);
                bool counted = false;
                for (int k = 0; k < inner.n && !counted; k++)
                    counted = is_counted(inner.at[k].t) || inner.at[k].t->tag == X_NUMBER;
                if (counted) PUSH(&held, nodes, node);
            }
        }
    }
    Strs out = {0};
    TermVec letters = unknown(j, &nodes);
    if (!letters.n) return out;
    LineFacts all = ju_merge(&j->closed, &j->open);
    Branch *opened = ju_settled(j, &all, letters.at, letters.n);
    for (int i = 0; i < letters.n; i++) {
        Term *letter = letters.at[i], *value = ju_light(opened, letter);
        if (is_number(j, value)) {
            PUSH(&held, out, arena_printf(&held, "%s کی قیمت صرف فرضٌ میں ہے، سوال کا جواب فرض سے نہیں دیا جاتا", letter->s));
        } else if (value->tag == X_INDIVIDUAL) {
            PUSH(&held, out, arena_printf(&held, "%s عدد نہیں، %s ہے", letter->s, tt(value)));
        } else {
            TermVec both = {0};
            if (ju_answers(j, &j->closed, letter, &both) > 0) {
                Strs texts = {0};
                for (int k = 0; k < both.n; k++) PUSH(&held, texts, tt(both.at[k]));
                PUSH(&held, out, arena_printf(&held, "%s کی ایک قیمت طے نہیں، %s ہے", letter->s, join(&texts, " یا ")));
            } else {
                PUSH(&held, out, arena_printf(&held, "%s کی قیمت معلوم نہیں۔ اوپر لکھیں، جیسے %s = 5", letter->s, letter->s));
            }
        }
    }
    return out;
}

/* لائبریری سے پوچھنا کہ ان باتوں سے بات طے کیوں نہ ہوئی */
static const char *reason(Judge *j, const LineFacts *facts, bool every) {
    TermVec said = {0};
    for (int l = 0; l < facts->n; l++)
        for (int f = 0; f < facts->at[l].n; f++) PUSH(&held, said, ex_opened(facts->at[l].facts[f]));
    ju_load_libraries(j);
    for (int i = 0; i < j->libs.n; i++) {
        const char *why = j->libs.at[i]->reason ? j->libs.at[i]->reason(said.at, said.n, every) : NULL;
        if (why && *why) return why;
    }
    return "";
}

/* جذر کے اندر ایسا عدد جس میں خود جذر رہ جاتا ہے */
static bool nested(Term *term) {
    PartVec parts = {0};
    sh_inside(&held, term, &parts);
    for (int i = 0; i < parts.n; i++) {
        Term *part = parts.at[i].t;
        Rat q;
        if (part->tag == X_ROOT && !ar_exact(part->kids[0], &q) && ar_plain_calc(part->kids[0])) return true;
    }
    return false;
}

typedef struct { int at; Term *part; } Summing;

/* طے نہ ہونے کی وجہ */
const char *ju_later(Judge *j, int line, Term *fact, const LineFacts *above) {
    LineFacts facts = {0};
    lf_set(&held, &facts, line, &fact, 1);
    LineFacts near = fd_related(&held, above, fact);
    LineFacts base = ju_base(j, &near);
    for (int i = 0; i < base.n; i++) lf_set(&held, &facts, base.at[i].line, base.at[i].facts, base.at[i].n);
    VEC(Summing) sums = {0};
    for (int l = 0; l < facts.n; l++)
        for (int f = 0; f < facts.at[l].n; f++) {
            PartVec parts = {0};
            sh_inside(&held, fd_count_in(ex_unfold(facts.at[l].facts[f], &j->meanings), &j->calc), &parts);
            for (int i = 0; i < parts.n; i++)
                if (fd_counts(parts.at[i].t) && !wo_has_names(parts.at[i].t)) {
                    Summing s = {facts.at[l].line, parts.at[i].t};
                    PUSH(&held, sums, s);
                }
        }
    Strs letters = {0};
    bool unwhole = false;
    for (int i = 0; i < sums.n; i++) {
        PartVec parts = {0};
        sh_inside(&held, sums.at[i].part, &parts);
        for (int p = 0; p < parts.n; p++) {
            Term *part = parts.at[p].t;
            if (!sh_whole(sums.at[i].part) || (part->tag != X_CONSTANT && part->tag != X_VARIABLE)) continue;
            bool had = false;
            for (int k = 0; k < letters.n; k++) had |= !strcmp(letters.at[k], part->s);
            if (!had) PUSH(&held, letters, part->s);
        }
        unwhole |= !sh_whole(sums.at[i].part);
    }
    if (letters.n || unwhole) {
        const char *asked = letters.n
            ? arena_printf(&held, "%s کی قیمت معلوم ہوئے بغیر یہ حساب طے نہیں ہوا", join(&letters, " اور "))
            : "یہ حساب ہر عدد کے بارے میں ہے";
        ju_load_libraries(j);
        if (j->unattached.n && !j->libs.n) return arena_printf(&held, "%s۔ %s", asked, j->unattached.at[0]);
        if (!j->libs.n)
            return arena_printf(&held, "%s۔ اس کے لیے الجبرا کی لائبریری چاہیے: algebra.so کو fiker کے ساتھ رکھیں", asked);
        const char *why = reason(j, &facts, !ex_whole_fact(fact));
        return arena_printf(&held, "%s۔ %s", asked, *why ? why : "لائبریری بھی اسے طے نہیں کر سکی");
    }
    for (int i = 0; i < sums.n; i++) {
        Term *part = sums.at[i].part;
        const char *where = sums.at[i].at == line ? "یہ حساب" : arena_printf(&held, "سطر %d کا حساب", sums.at[i].at);
        if (nested(part)) return arena_printf(&held, "%s جذر کے اندر جذر کا ہے، یہ ابھی نہیں نکلتا", where);
        PartVec parts = {0};
        sh_inside(&held, part, &parts);
        for (int p = 0; p < parts.n; p++)
            if (parts.at[p].t->tag == X_PI)
                return arena_printf(&held, "%s π والے جوڑ سے تقسیم یا اس کے جذر کا ہے، جیسے 1 ÷ (1 + π)، یہ ابھی نہیں نکلتا",
                                    where);
        if (part->tag == X_HOLDS ? ar_less(&j->calc, part->kids[0], part->kids[1]) != TV_UNKNOWN
                                 : ar_calc(&j->calc, part) != NULL)
            continue;
        if (g_limits.digits)
            return arena_printf(&held, "%s بہت بڑے عدد تک جاتا ہے۔ %lld سے زیادہ ہندسوں کا حساب نہیں ہوتا", where,
                                g_limits.digits);
        return arena_printf(&held, "%s بہت بڑے عدد تک جاتا ہے", where);
    }
    return "حساب کی وجہ سے نہ یہ بات ثابت ہوئی نہ اس کا الٹ";
}

/* ---------------- سوال */

/* بغیر کسی اور سطر کے ثابت سطریں، جیسے س + ص = ص + س */
static IntVec idle(Judge *j) {
    IntVec out = {0};
    for (int l = 0; l < j->closed.n; l++) {
        const LineRow row = j->closed.at[l];
        bool sums = false;
        for (int f = 0; f < row.n && !sums; f++) {
            PartVec parts = {0};
            sh_inside(&held, row.facts[f], &parts);
            for (int i = 0; i < parts.n && !sums; i++) sums = fd_counts(parts.at[i].t);
        }
        if (!sums) continue;
        bool all = true;
        LineFacts none = {0};
        for (int f = 0; f < row.n && all; f++) all = decide(j, &none, row.facts[f]) != NULL;
        if (all) PUSH(&held, out, row.line);
    }
    return out;
}

/* جواب صرف closed سے، عارضی فرض سے نہیں */
static Verdict question(Judge *j, const Meaning *m) {
    int line = m->line;
    Term *fact = fact_of(j, line);
    Finding found[2];
    for (int i = 0; i < 2; i++) {
        found[i] = ju_look(j, &j->closed, i ? x_opposite(fact) : fact);
        const Proof *proof = found[i].proof;
        if (proof) {
            const Ints *on;
            ints_of(j, proof, &on);
            Verdict v = ju_verdict(j, m, i ? A_NO : A_YES);
            v.proof = proof;
            v.modality = ju_modality_of(j, on);
            return v;
        }
    }
    if (found[0].sums || found[1].sums) {
        Verdict v = ju_verdict(j, m, A_LATER);
        ju_note(&v, ju_later(j, line, fact, &j->closed));
        return v;
    }
    Verdict v = ju_verdict(j, m, A_UNKNOWN);
    const char *note = ju_waits_on_possible(j, &j->closed, fact);
    if (!note) note = ju_waits_on_possible(j, &j->closed, x_opposite(fact));
    if (!note) note = ju_hints(j, line, fact, &j->closed);
    if (!note) note = ju_hints(j, line, x_opposite(fact), &j->closed);
    if (note) ju_note(&v, note);
    int before = v.notes.n;
    ju_add_dropped(j, line, &v.notes);
    if (v.notes.n == before && !note && !(found[0].world && found[1].world))
        ju_note(&v, "نہ بات ثابت ہوئی نہ اس کا الٹ، اور یہ بھی طے نہیں ہوا کہ ثبوت ہے ہی نہیں");
    if (!v.notes.n) ju_note(&v, "اوپر کی سطروں کے ساتھ یہ بات بھی ہو سکتی ہے اور اس کا الٹ بھی");
    return v;
}

Verdict ju_question(Judge *j, const Meaning *m) {
    Verdict found = question(j, m);
    if (found.answer == A_LATER) {
        IntVec skip = idle(j);
        if (skip.n) {
            LineFacts whole = j->closed;
            j->closed = ju_copy_lines(&whole);
            for (int i = 0; i < skip.n; i++) ju_del(&j->closed, skip.at[i]);
            found = question(j, m);
            j->closed = whole;
        }
    }
    if (found.answer == A_NO) {
        const char *because = ju_because(j, m, &j->closed, found.proof);
        if (*because) {
            Strs notes = {0};
            PUSH(&held, notes, because);
            for (int i = 0; i < found.notes.n; i++) PUSH(&held, notes, found.notes.at[i]);
            found.notes = notes;
        }
    }
    if (found.answer == A_UNKNOWN) {
        Strs none = missing(j, m);
        if (none.n && !ju_hints(j, m->line, fact_of(j, m->line), &j->closed)) {
            ju_add_dropped(j, m->line, &none);
            found.notes = none;
            return found;
        }
    }
    if (found.answer == A_LATER) ju_add_dropped(j, m->line, &found.notes);
    return found;
}

/* ---------------- قیمت */
static void add_value(Judge *j, int line, Term *asked, const Rat *exact, const char *text, const char *approx) {
    Value v = {.line = line, .written = tt(asked), .text = text, .approx = approx};
    PUSH(&held, j->values, v);
}

/* فرض پر پورا اترنے والا کوئی عدد نہیں، اور اس کا ثبوت */
static Verdict no_number(Judge *j, const Meaning *m, Term *asked) {
    Term *together = NULL;
    for (int i = j->assumed.n - 1; i >= 0; i--) {
        Term *fact = j->assumed.at[i].facts[0];
        together = together ? x_opposite(x_nand(fact, together, false)) : fact;
    }
    const Proof *proof = together ? decide(j, &j->closed, x_opposite(together)) : NULL;
    if (!proof) {
        Verdict v = ju_verdict(j, m, A_LATER);
        LineFacts all = ju_merge(&j->closed, &j->open);
        ju_note(&v, ju_later(j, m->line, x_same(asked, asked), &all));
        return v;
    }
    add_value(j, m->line, m->asked, NULL, NO_NUMBER, NULL);
    Verdict v = ju_verdict(j, m, A_FOUND);
    v.proof = proof;
    ju_note(&v, "جو فرض کیا وہ کسی عدد پر سچ نہیں");
    v.facts = arena_alloc(&held, sizeof *v.facts);
    v.facts[0] = x_opposite(together);
    v.nfacts = 1;
    return v;
}

/* دو الگ قیمتیں جن میں سے ہر ایک کے ساتھ سب سطریں سچ رہتی ہیں۔ 2 ملیں تو 2، نہ عدد ہوں تو 0، پتا نہ چلے تو -1 */
static int two_values(Judge *j, const LineFacts *lines, Term *asked, Term *out[2]) {
    TMap given;
    World *world = NULL;
    if (!ju_example(j, lines, x_nand(x_same(asked, asked), NULL, false), true, &given, &world)) return -1;
    out[0] = ex_world_value(asked, world, &j->calc);
    if (!out[0] || !is_number(j, out[0])) return 0;
    if (!ju_example(j, lines, x_same(asked, out[0]), true, &given, &world)) return -1;
    out[1] = ex_world_value(asked, world, &j->calc);
    if (!out[1] || !is_number(j, out[1])) return 0;
    return 2;
}

static bool whole_facts(const LineRow *row) {
    for (int i = 0; i < row->n; i++)
        if (!ex_whole_fact(row->facts[i])) return false;
    return true;
}

/* اوپر کی سطروں سے asked کی ایک قیمت طے نہیں ہوتی */
static bool can_vary(Judge *j, Term *asked) {
    TermVec one_node = {0};
    PUSH(&held, one_node, asked);
    TermVec wanted = unknown(j, &one_node);
    bool above = false;
    for (int l = 0; l < j->closed.n && !above; l++)
        for (int f = 0; f < j->closed.at[l].n && !above; f++) {
            PartVec parts = {0};
            sh_inside(&held, j->closed.at[l].facts[f], &parts);
            for (int i = 0; i < parts.n && !above; i++) above = tv_index(&wanted, parts.at[i].t) >= 0;
        }
    LineFacts lines = ju_copy_lines(&j->closed);
    if (!above) {                       /* جس حرف کا اوپر ذکر ہی نہیں اسے «ہر» والی باتیں نہیں روکتیں */
        lines.n = 0;
        for (int l = 0; l < j->closed.n; l++)
            if (whole_facts(&j->closed.at[l])) PUSH(&held, lines, j->closed.at[l]);
    }
    TMap given;
    World *world = NULL;
    if (!ju_example(j, &lines, x_nand(x_same(asked, asked), NULL, false), true, &given, &world)) return false;
    Term *one = ex_world_value(asked, world, &j->calc);
    if (!one || !is_number(j, one)) return true;
    return ju_example(j, &lines, x_same(asked, one), true, &given, &world);
}

static void variables_of(Term *node, TermVec *out) { sh_variables(&held, node, out); }

static Verdict no_value(Judge *j, const Meaning *m, Term *asked) {
    int line = m->line;
    TermVec free_ = {0};
    variables_of(asked, &free_);
    bool mentioned = false;
    for (int l = 0; l < j->open.n && !mentioned; l++)
        for (int f = 0; f < j->open.at[l].n && !mentioned; f++) {
            TermVec here = {0};
            variables_of(j->open.at[l].facts[f], &here);
            for (int i = 0; i < free_.n && !mentioned; i++) mentioned = tv_index(&here, free_.at[i]) >= 0;
        }
    if (free_.n && !mentioned) {
        const char *letter = free_.at[0]->s;
        Verdict v = ju_verdict(j, m, A_UNKNOWN);
        ju_note(&v, arena_printf(&held, "%s کے بارے میں اوپر کوئی فرضٌ نہیں۔ پہلے لکھیں، جیسے فرضٌ %s + 3 = 7", letter, letter));
        ju_add_dropped(j, line, &v.notes);
        return v;
    }
    if (free_.n) {
        LineFacts above = ju_merge(&j->closed, &j->open);
        Term *two[2];
        int found = two_values(j, &above, asked, two);
        if (found >= 0) {
            const char *like = found ? arena_printf(&held, "، %s بھی ہو سکتی ہے اور %s بھی", tt(two[0]), tt(two[1])) : "";
            LineFacts near = fd_related(&held, &above, x_same(asked, asked));
            LineFacts facts = ju_base(j, &near);
            TermVec letters = {0};
            for (int l = 0; l < facts.n; l++)
                for (int f = 0; f < facts.at[l].n; f++) variables_of(facts.at[l].facts[f], &letters);
            bool alone = true;
            for (int i = 0; i < letters.n && alone; i++) alone = tv_index(&free_, letters.at[i]) >= 0;
            for (int i = 0; i < free_.n && alone; i++) alone = tv_index(&letters, free_.at[i]) >= 0;
            bool equation = false;
            for (int l = 0; alone && l < facts.n && !equation; l++)
                for (int f = 0; f < facts.at[l].n && !equation; f++) {
                    TermVec here = {0};
                    variables_of(facts.at[l].facts[f], &here);
                    equation = facts.at[l].facts[f]->tag == X_SAME && here.n;
                }
            const char *why = equation ? reason(j, &facts, false) : "";  /* سب قیمتیں نکل سکتی تھیں، نہ نکلیں تو کیوں */
            Verdict v = ju_verdict(j, m, A_UNKNOWN);
            ju_note(&v, arena_printf(&held, "%s کی ایک قیمت طے نہیں ہوتی%s", tt(asked), like));
            if (*why) ju_note(&v, arena_printf(&held, "سب قیمتیں ابھی نہیں نکلیں۔ %s", why));
            ju_add_dropped(j, line, &v.notes);
            return v;
        }
        Verdict v = ju_verdict(j, m, A_LATER);
        ju_note(&v, ju_later(j, line, x_same(asked, asked), &above));
        ju_add_dropped(j, line, &v.notes);
        return v;
    }
    LineFacts below = {0};
    for (int i = 0; i < j->lines.n; i++) {
        const Meaning *other = j->lines.at[i];
        const LineRow *row = lf_get(&j->facts, other->line);
        if (other->role == R_CLAIM && other->line > line) lf_set(&held, &below, other->line, row->facts, row->n);
    }
    LineFacts all = ju_merge(&j->closed, &below);
    Term *answer = settled_one(j, &all, asked);
    if (is_number(j, answer)) {
        const Ints *needed = ju_needed(j, &j->closed, &below, x_same(asked, answer));
        if (needed->n) {
            Verdict v = ju_verdict(j, m, A_UNKNOWN);
            ju_note(&v, arena_printf(&held, "یہ قیمت سطر %s سے نکلتی ہے، مگر وہ نیچے ہے۔ اسے اس سطر سے اوپر لکھیں",
                                     numbers_text(&held, needed->at, needed->n)));
            return v;
        }
    }
    Strs none = missing(j, m);
    if (none.n && can_vary(j, asked)) {
        Verdict v = ju_verdict(j, m, A_UNKNOWN);
        v.notes = none;
        ju_add_dropped(j, line, &v.notes);
        return v;
    }
    Verdict v = ju_verdict(j, m, A_LATER);
    ju_note(&v, ju_later(j, line, x_same(asked, asked), &j->closed));
    ju_add_dropped(j, line, &v.notes);
    return v;
}

/* «2 بشرٌ + 3 فرسٌ ؟»، «2 مترٌ + 30 سنمٌ ؟» */
static Verdict ask_words(Judge *j, const Meaning *m) {
    int line = m->line;
    Term *asked = ar_tidy(m->asked);
    Verdict out = ju_verdict(j, m, A_FOUND);
    Trap t;
    if (TRY(t, TRAP_UNDECIDED | TRAP_MIXED | TRAP_NOANSWER)) {
        Worth found = ju_value_of(j, asked);
        Term *term = NULL;
        const Proof *proof = NULL;
        Rat whole;
        bool has_whole = false;
        const char *about = NULL;
        Strs notes = {0};
        if (found.type == W_GROUP) {
            Name *genus;
            Surd many = ju_total(j, &found, &genus).amount;
            Term *amount = ar_surd_term(many);
            term = amount->tag == X_NUMBER ? x_two(X_QUANTITY, amount, x_name(genus))
                                           : x_arithmetic("×", amount, x_name(genus));
            about = near_or_null(amount);
            if (found.ncounts > 1) {
                Strs each = {0};
                for (int i = 0; i < found.ncounts; i++)
                    PUSH(&held, each, arena_printf(&held, "%s %s", tt(ar_surd_term(found.counts[i])), found.kinds[i]->text));
                PUSH(&held, notes, arena_printf(&held, "الگ الگ: %s", join(&each, "، ")));
                TermVec facts = {0};
                for (int i = 0; i < found.ncounts; i++)
                    if (!genus->builtin) PUSH(&held, facts, fm_plain(FORM_ALL, found.kinds[i], genus));
                TermVec used = ju_count_overlap(j, found.kinds, found.ncounts);
                for (int i = 0; i < used.n; i++) PUSH(&held, facts, used.at[i]);
                proof = ju_all_of(j, &facts);
            }
            if (about) about = arena_printf(&held, "%s %s", about, genus->text);
        } else if (found.type == W_KINDS) {
            term = ju_name_kinds(j, found.parts);
            if (asked->tag == X_ARITHMETIC && !strcmp(asked->s, "÷") && asked->kids[0]->tag == X_NAME) {
                Name *kind = asked->kids[0]->name;
                PartVec parts = {0};
                sh_inside(&held, term, &parts);
                TermVec facts = {0};
                for (int i = 0; i < parts.n; i++)
                    if (parts.at[i].t->tag == X_NAME && !parts.at[i].t->name->builtin)
                        PUSH(&held, facts, fm_plain(FORM_ALL, kind, parts.at[i].t->name));
                proof = ju_all_of(j, &facts);
            }
        } else {
            /* «2 مترٌ ؟» کا جواب لکھی ہوئی اکائی ہی میں */
            term = ju_measure_term(j, &found, asked->tag == X_QUANTITY ? asked->kids[1]->name : ju_preferred(asked));
            if (!found.ndims) {
                has_whole = ar_exact(term, &whole);
                about = near_or_null(term);
            } else if (term->tag == X_QUANTITY) {
                const char *near = near_or_null(term->kids[0]);
                if (near) about = arena_printf(&held, "%s %s", near, term->kids[1]->name->text);
            }
        }
        add_value(j, line, m->asked, has_whole ? &whole : NULL, tt(term), about);
        if (about) PUSH(&held, notes, arena_printf(&held, "تقریباً %s", about));
        if (proof) {
            const Ints *on;
            ints_of(j, proof, &on);
            out.modality = ju_modality_of(j, on);
        }
        out.proof = proof;
        out.notes = notes;
        out.facts = arena_alloc(&held, sizeof *out.facts);
        out.facts[0] = x_same(asked, term);
        out.nfacts = 1;
        trap_pop(&t);
        return out;
    }
    Verdict v = ju_verdict(j, m, t.kind == TRAP_UNDECIDED ? A_UNKNOWN : A_LATER);
    ju_note(&v, t.kind == TRAP_NOANSWER ? "یہ حساب نہیں نکلا" : t.message);
    return v;
}

/* قیمت کا سوال */
Verdict ju_ask(Judge *j, const Meaning *m) {
    if (ju_has_words(j, m->asked)) return ask_words(j, m);
    int line = m->line;
    Term *asked = ar_tidy(m->asked);
    LineFacts lines = j->closed;
    TermVec free_ = {0};
    variables_of(asked, &free_);
    if (free_.n) {
        j->concluded = true;
        lines = ju_merge(&j->closed, &j->open);
    }
    TermVec answers = {0};
    int count = ju_answers(j, &lines, asked, &answers);
    if (count == 0 && free_.n) return no_number(j, m, asked);
    if (count > 0) {
        Term *fact = x_same(asked, answers.at[count - 1]);
        for (int i = count - 2; i >= 0; i--)
            fact = x_nand(x_opposite(x_same(asked, answers.at[i])), x_opposite(fact), true);
        const Proof *proof = decide(j, &lines, fact);
        if (proof) {
            bool any = false;
            Strs about = {0}, texts = {0};
            for (int i = 0; i < count; i++) {
                const char *near = near_or_null(answers.at[i]);
                any |= near != NULL;
                PUSH(&held, about, near ? near : tt(answers.at[i]));
                PUSH(&held, texts, tt(answers.at[i]));
            }
            const char *approx = any ? join(&about, " یا ") : NULL;
            Rat exact;
            bool has = count == 1 && ar_exact(answers.at[0], &exact);
            add_value(j, line, m->asked, has ? &exact : NULL, join(&texts, " یا "), approx);
            Verdict v = ju_verdict(j, m, A_FOUND);
            v.proof = proof;
            if (approx) ju_note(&v, arena_printf(&held, "تقریباً %s", approx));
            v.facts = arena_alloc(&held, sizeof *v.facts);
            v.facts[0] = fact;
            v.nfacts = 1;
            return v;
        }
    }
    /* دو عددوں کے بیچ والا جواب (squeezed) صرف لفظ والی لائبریری (جیومیٹری) سے آتا ہے، وہ اس ورژن میں نہیں */
    return no_value(j, m, asked);
}

/* ---------------- ما، أيّ، لِمَ */
static Verdict not_known(Judge *j, const Meaning *m, const char *note) {
    Verdict v = ju_verdict(j, m, A_UNKNOWN);
    ju_note(&v, note);
    return v;
}

/* ملا ہوا جواب: قیمت، ثبوت، جہت */
static Verdict told(Judge *j, const Meaning *m, Term *term, const Proof *proof) {
    Verdict v = ju_verdict(j, m, A_FOUND);
    add_value(j, m->line, m->asked, NULL, tt(term), NULL);
    j->values.at[j->values.n - 1].words = term->tag != X_QUANTITY;
    v.proof = proof;
    if (proof) {
        const Ints *on;
        ints_of(j, proof, &on);
        v.modality = ju_modality_of(j, on);
    }
    return v;
}

static Term *product_of(Name *const *names, int n) {
    Term *term = x_name(names[0]);
    for (int i = 1; i < n; i++) term = x_arithmetic("×", term, x_name(names[i]));
    return term;
}

/* تعریف نہ ہونے کی وجہ */
static const char *undefined(const Name *name) {
    if (name->builtin) return arena_printf(&held, "%s زبان کا اپنا لفظ ہے، ہر چیز %s ہے، اس کی تعریف نہیں ہوتی", name->text, name->text);
    if (name->defined) return arena_printf(&held, "%s کی تعریف سطر %d میں ہے، مگر اس میں غلطی ہے۔ پہلے وہ ٹھیک کریں", name->text, name->defined);
    if (name->job != J_KIND) return arena_printf(&held, "%s بنیادی %s ہے، یہ کسی اور سے نہیں بنتا", name->text, JOB_NAMES[name->job]);
    return arena_printf(&held, "%s بنیادی لفظ ہے، اس کی تعریف نہیں لکھی۔ اوپر لکھیں، جیسے %sٌ : جنسٌ × فصلٌ", name->text, name->text);
}

/* ما بشرٌ ؟ : تعریف جیسی لکھی گئی، پوری تعریف کے ثبوت کے ساتھ */
static Verdict what_kind(Judge *j, const Meaning *m, Name *name) {
    const Genus *g = ju_genus_of(j, name);
    const LineRow *row = g ? lf_get(&j->closed, name->defined) : NULL;
    if (!row) return not_known(j, m, undefined(name));
    TermVec facts = {0};
    for (int i = 0; i < row->n; i++) PUSH(&held, facts, row->facts[i]);
    LineFacts own = {0};                                    /* ثبوت کو بس اپنی ہی سطر چاہیے، باقی پروگرام نہیں */
    PUSH(&held, own, *row);
    Term *whole = facts.at[facts.n - 1];
    for (int i = facts.n - 2; i >= 0; i--) whole = x_opposite(x_nand(facts.at[i], whole, false));
    const Proof *proof = ju_decide_proof(j, &own, whole);
    if (!proof) proof = ju_all_of(j, &facts);
    if (!proof) return not_known(j, m, "تعریف کا ثبوت حد کے اندر نہیں ملا");
    return told(j, m, product_of(g->parts, g->n), proof);
}

/* ما مترٌ ؟ */
static Verdict what_unit(Judge *j, const Meaning *m, const Name *name) {
    for (int i = 0; i < j->lines.n; i++) {
        const Meaning *unit = j->lines.at[i];
        if (unit->role == R_UNIT && unit->told == name && map_get(&j->units, name->text))
            return told(j, m, x_two(X_QUANTITY, x_leaf(X_NUMBER, unit->unit_count), x_name(unit->unit_base)), NULL);
    }
    return not_known(j, m, undefined(name));
}

/* ---------------- ما 'سقراط' ؟ : سب سے خاص ثابت نوع
   ہر نوع کا ہر دوسری سے الگ ثبوت مانگنا بڑے پروگرام پر بہت مہنگا ہے، اس لیے دو کام پہلے ہوتے ہیں:
   1. «ہر الف ب ہے»، تعریفیں اور فرد کی سیدھی باتیں ایک بار پڑھ کر ان پر چل لیا جاتا ہے (follow)۔ یہ «ہاں» بتاتا ہے۔
      «نہیں» تب، جب ایک نئی چیز، جس میں بس وہی نوعیں ہوں جن تک پہنچے، سب سطروں کے ساتھ رہ سکے (stands)۔
   2. جو رہ جائے وہ Kernel سے ایک ہی سوال میں پوچھا جاتا ہے (sift)۔ ایک مثال سب نوعوں کو ایک ساتھ رد کر دیتی ہے،
      نہ ملے تو آدھی آدھی کر کے، اور آخر میں ایک ایک کر کے۔
   جواب کے ساتھ جو ثبوت چھپتا ہے وہ ہمیشہ Kernel کا ہے۔ */
typedef VEC(Name *) Names;
typedef struct { const int *from; int n, to; } Path;        /* from سب ہوں تو to بھی */
typedef struct {
    Judge *j;
    Term *thing;
    int n;                                                  /* سب نام */
    TMap places;                                            /* نام → el->names میں جگہ */
    bool possible, own;                                     /* سطریں ایک ساتھ سچ ہو سکتی ہیں: Kernel کی مثال، یا own: اپنی */
    TMap types;                                             /* own: چیز → اس کی نوعیں */
    VEC(bool *) world;                                      /* own: وہی، اور «کوئی … ہے» والی بے نام چیزیں */
    VEC(Path) paths;
    IntVec *users;                                          /* نام → وہ راستے جن میں وہ شرط ہے */
} Roads;

static int place_of(const Roads *r, const Name *name) {
    void *at = tm_get(&r->places, x_name((Name *)name));
    return at ? VAL_INT(at) : -1;
}

static bool kind_of_one(const Term *t, const Term *one) {
    return t->tag == X_HOLDS && t->n == 1 && t->name->job == J_KIND && x_is(t->kids[0], one);
}

static void add_path(Roads *r, const IntVec *from, int to) {
    if (to < 0) return;
    int *own = arena_alloc(&scratch, (size_t)(from->n + 1) * sizeof *own);
    for (int i = 0; i < from->n; i++) {
        own[i] = from->at[i];
        PUSH(&scratch, r->users[own[i]], r->paths.n);
    }
    PUSH(&scratch, r->paths, ((Path){own, from->n, to}));
}

/* بات «اگر … تو … نوع ہے» جیسی ہو تو راستہ، ورنہ چھوڑ دیتا ہے۔ چھوڑی ہوئی بات Kernel خود دیکھتا ہے */
static void read_road(Roads *r, Term *fact, Term *one, IntVec from) {
    DEEP();
    if (kind_of_one(fact, one)) {
        if (!fact->name->builtin) add_path(r, &from, place_of(r, fact->name));
        return;
    }
    if (x_negation(fact) && x_nand2(fact->kids[0])) {       /* دونوں باتیں */
        read_road(r, fact->kids[0]->kids[0], one, from);
        read_road(r, fact->kids[0]->kids[1], one, from);
        return;
    }
    if (!x_nand2(fact)) return;
    Vec conditions = {.a = &scratch};
    x_together(fact->kids[0], &conditions);
    IntVec more = {0};
    for (int i = 0; i < from.n; i++) PUSH(&scratch, more, from.at[i]);
    for (int i = 0; i < conditions.n; i++) {
        Term *t = conditions.at[i];
        if (!kind_of_one(t, one)) return;
        if (t->name->builtin) continue;
        int at = place_of(r, t->name);
        if (at < 0) return;
        PUSH(&scratch, more, at);
    }
    read_road(r, x_opposite(fact->kids[1]), one, more);
}

static Roads roads_of(Judge *j, Term *thing) {
    Roads r = {.j = j, .thing = thing, .n = j->el->nnames};
    r.users = arena_alloc(&scratch, (size_t)(r.n + 1) * sizeof *r.users);
    tm_init(&r.places, &scratch);
    for (int i = 0; i < r.n; i++) tm_put(&r.places, x_name(j->el->names[i]), INT_VAL(i));
    for (int l = 0; l < j->closed.n; l++)
        for (int f = 0; f < j->closed.at[l].n; f++) {
            Term *fact = j->closed.at[l].facts[f];
            if (fact->tag == X_FORALL) read_road(&r, fact->kids[1], x_bound(0), (IntVec){0});
        }
    for (int i = 0; i < j->genus.n; i++) {                  /* تعریف دونوں طرف سے */
        const Genus *g = &j->genus.at[i];
        IntVec whole = {0}, parts = {0};
        PUSH(&scratch, whole, place_of(&r, g->word));
        if (whole.at[0] < 0) continue;
        for (int k = 0; k < g->n; k++) {
            if (g->parts[k]->builtin) continue;
            int at = place_of(&r, g->parts[k]);
            add_path(&r, &whole, at);
            PUSH(&scratch, parts, at);
        }
        bool known = true;
        for (int k = 0; k < parts.n; k++) known &= parts.at[k] >= 0;
        if (known) add_path(&r, &parts, whole.at[0]);
    }
    return r;
}

/* from سے جو کچھ راستوں پر چل کر نکلتا ہے۔ thing ہو تو اس کی لکھی ہوئی باتوں سے */
static bool *follow(const Roads *r, const Term *thing, const int *from, int n) {
    bool *reached = arena_alloc(&scratch, (size_t)r->n + 1);
    int *left = arena_alloc(&scratch, (size_t)(r->paths.n + 1) * sizeof *left);
    IntVec queue = {0};
#define REACH(at) do { int at_ = (at); if (!reached[at_]) { reached[at_] = true; PUSH(&scratch, queue, at_); } } while (0)
    for (int i = 0; i < r->paths.n; i++) {
        left[i] = r->paths.at[i].n;
        if (!left[i]) REACH(r->paths.at[i].to);
    }
    for (int i = 0; i < n; i++) REACH(from[i]);
    if (thing)
        for (int l = 0; l < r->j->closed.n; l++)
            for (int f = 0; f < r->j->closed.at[l].n; f++) {
                Vec parts = {.a = &scratch};
                x_together(r->j->closed.at[l].facts[f], &parts);
                for (int i = 0; i < parts.n; i++) {
                    const Term *t = parts.at[i];
                    int at = kind_of_one(t, thing) ? place_of(r, t->name) : -1;
                    if (at >= 0) REACH(at);
                }
            }
    for (int i = 0; i < queue.n; i++) {
        const IntVec *users = &r->users[queue.at[i]];
        for (int k = 0; k < users->n; k++)
            if (!--left[users->at[k]]) REACH(r->paths.at[users->at[k]].to);
    }
#undef REACH
    return reached;
}

/* بات اپنی دنیا (types، world) میں۔ has: «ہر» کے اندر والی چیز کی نوعیں، ورنہ NULL */
static Tri true_here(const Roads *r, const Term *t, const bool *has) {
    DEEP();
    if (t->tag == X_HOLDS && t->n == 1 && t->name->job == J_KIND) {
        if (t->name->builtin) return TV_TRUE;
        const bool *type = x_is(t->kids[0], x_bound(0)) ? has : r->own ? tm_get(&r->types, t->kids[0]) : NULL;
        int at = place_of(r, t->name);
        return !type || at < 0 ? TV_UNKNOWN : type[at] ? TV_TRUE : TV_FALSE;
    }
    Tri all = TV_TRUE;
    if (t->tag == X_FORALL && !has) {
        for (int i = 0; i < r->world.n && all != TV_FALSE; i++) {
            Tri one = true_here(r, t->kids[1], r->world.at[i]);
            if (one != TV_TRUE) all = one;
        }
        return all;
    }
    if (t->tag != X_NAND) return TV_UNKNOWN;
    for (int i = 0; i < t->n && all != TV_FALSE; i++) {
        Tri one = true_here(r, t->kids[i], has);
        if (one != TV_TRUE) all = one;
    }
    return all == TV_UNKNOWN ? TV_UNKNOWN : all == TV_TRUE ? TV_FALSE : TV_TRUE;
}

static void add_thing(Roads *r, const Term *thing, const int *from, int n) {
    bool *type = arena_alloc(&scratch, (size_t)r->n + 1);
    Mark mark = arena_mark(&scratch);
    memcpy(type, follow(r, thing, from, n), (size_t)r->n);
    arena_release(&scratch, mark);
    if (thing) tm_put(&r->types, (Term *)thing, type);
    PUSH(&scratch, r->world, type);
}

/* سب سے چھوٹی دنیا: ہر چیز میں بس وہی نوعیں جو راستوں سے نکلتی ہیں۔ سب سطریں اس میں سچ ہوں تو possible */
static void own_world(Roads *r) {
    const LineFacts *lines = &r->j->closed;
    tm_init(&r->types, &scratch);
    add_thing(r, r->thing, NULL, 0);
    for (int l = 0; l < lines->n; l++)
        for (int f = 0; f < lines->at[l].n; f++) {
            Term *fact = lines->at[l].facts[f];
            PartVec parts = {0};
            sh_inside(&scratch, fact, &parts);
            for (int i = 0; i < parts.n; i++) {
                const Term *t = parts.at[i].t;
                if (t->tag == X_HOLDS && t->n == 1 && t->kids[0]->tag != X_BOUND && !tm_has(&r->types, t->kids[0]))
                    add_thing(r, t->kids[0], NULL, 0);
            }
            if (!x_negation(fact) || fact->kids[0]->tag != X_FORALL) continue;
            Vec both = {.a = &scratch};                     /* «کوئی … ہے» */
            IntVec from = {0};
            x_together(x_opposite(fact->kids[0]->kids[1]), &both);
            for (int i = 0; i < both.n; i++) {
                int at = kind_of_one(both.at[i], x_bound(0)) ? place_of(r, ((Term *)both.at[i])->name) : -1;
                if (at >= 0) PUSH(&scratch, from, at);
            }
            add_thing(r, NULL, from.at, from.n);
        }
    r->own = true;
    for (int l = 0; l < lines->n && r->own; l++)
        for (int f = 0; f < lines->at[l].n && r->own; f++) r->own = true_here(r, lines->at[l].facts[f], NULL) == TV_TRUE;
    r->possible = r->own;
}

/* نئی چیز آنے سے بات نہیں بدلتی: اس کا ہر «ہر» نئی چیز پر بھی سچ ہے */
static bool unmoved(const Roads *r, const Term *t, const bool *has) {
    DEEP();
    if (t->tag == X_FORALL) return true_here(r, t->kids[1], has) == TV_TRUE;
    if (t->tag == X_NAND)
        for (int i = 0; i < t->n; i++)
            if (!unmoved(r, t->kids[i], has)) return false;
    return true;
}

/* has والی نئی چیز سب سطروں کے ساتھ رہ سکتی ہے، یعنی has سے باہر کی کوئی نوع has سے نہیں نکلتی */
static bool stands(const Roads *r, const bool *has) {
    if (!r->possible) return false;
    for (int l = 0; l < r->j->closed.n; l++)
        for (int f = 0; f < r->j->closed.at[l].n; f++) {
            const Term *fact = r->j->closed.at[l].facts[f];
            bool exists = x_negation(fact) && fact->kids[0]->tag == X_FORALL;   /* «کوئی … ہے» نئی چیز سے نہیں ٹوٹتا */
            if (!exists && !unmoved(r, fact, has)) return false;
        }
    return true;
}

typedef enum { SIFT_THING, SIFT_ABOVE, SIFT_BELOW } SiftKind;  /* فرد names میں سے ہے؛ ہر one، name ہے؛ ہر name، one ہے */

static Term *sift_goal(SiftKind kind, Term *thing, Name *one, Name *const *names, int n) {
    Term *at = kind == SIFT_THING ? thing : x_bound(0), *all = NULL;
    for (int i = n - 1; i >= 0; i--) {                      /* THING، ABOVE: کوئی بھی نہیں۔ BELOW: سب */
        Term *t = x_holds(names[i], 1, &at, false);
        if (kind != SIFT_BELOW) t = x_opposite(t);
        all = all ? x_opposite(x_nand(t, all, false)) : t;
    }
    if (kind == SIFT_THING) return x_opposite(all);
    Term *own = x_holds(one, 1, &at, false);
    return x_every(kind == SIFT_ABOVE ? x_nand(own, all, false) : x_nand(all, x_opposite(own), false));
}

/* ہر نام کا جواب out میں: TV_TRUE ثابت، TV_FALSE رد، TV_UNKNOWN طے نہیں */
static void sift(Roads *r, SiftKind kind, Name *one, Name *const *names, int n, Tri *out) {
    DEEP();
    if (!n) return;
    Judge *j = r->j;
    Mark mark = arena_mark(&scratch);
    if (n == 1 && kind != SIFT_THING) {
        *out = (kind == SIFT_ABOVE ? ju_is_a(j, one, names[0]) : ju_is_a(j, names[0], one)) ? TV_TRUE : TV_FALSE;
        arena_release(&scratch, mark);
        return;
    }
    Finding found = ju_look(j, &j->closed, sift_goal(kind, r->thing, one, names, n));
    bool refuted = !found.proof && found.world;
    r->possible |= refuted;
    arena_release(&scratch, mark);
    if (n == 1) *out = found.proof ? TV_TRUE : refuted ? TV_FALSE : TV_UNKNOWN;
    else if (refuted) for (int i = 0; i < n; i++) out[i] = TV_FALSE;
    else {
        sift(r, kind, one, names, n / 2, out);
        sift(r, kind, one, names + n / 2, n - n / 2, out + n / 2);
    }
}

/* وہ وجہ کہ اوپر سے کوئی نوع ثابت نہیں ہوئی: پہلی نوع جو «ممکن» یا نیچے والی سطر سے نکلتی ہے */
static const char *kind_hint(Judge *j, const Meaning *m, const LineFacts *all, Name *const *names, int n) {
    DEEP();
    if (!n) return NULL;
    Mark mark = arena_mark(&scratch);
    if (n > 1) {
        Finding found = ju_look(j, all, sift_goal(SIFT_THING, m->asked, NULL, names, n));
        arena_release(&scratch, mark);
        if (!found.proof && found.world) return NULL;
        const char *first = kind_hint(j, m, all, names, n / 2);
        return first ? first : kind_hint(j, m, all, names + n / 2, n - n / 2);
    }
    Term *thing = m->asked, *fact = x_holds(names[0], 1, &thing, false);
    const char *note = ju_waits_on_possible(j, &j->closed, fact);
    if (!note) note = ju_hints(j, m->line, fact, &j->closed);
    if (note) note = arena_printf(&held, "%s: %s", fact_text(&held, fact), note);
    arena_release(&scratch, mark);
    return note;
}

/* ثابت نوعوں میں سے سب سے خاص، پروگرام کی ترتیب میں۔ ایک ہی بات کے کئی نام ہوں تو پہلا */
static bool *most_specific(Roads *r, const Names *proved, const int *place) {
    int n = proved->n, s = 0;
    bool *kept = arena_alloc(&scratch, (size_t)n + 1);
    if (n > 1 && !r->possible) own_world(r);
    bool **up = arena_alloc(&scratch, (size_t)(n + 1) * sizeof *up);        /* راستوں سے: ہر i، k ہے */
    for (int i = 0; i < n; i++) {
        bool *row = arena_alloc(&scratch, (size_t)n + 1);
        Mark walk = arena_mark(&scratch);
        const bool *reached = follow(r, NULL, &place[i], 1);
        for (int k = 0; k < n; k++) row[k] = reached[place[k]];
        arena_release(&scratch, walk);
        up[i] = row;
    }
    /* راستوں سے جن کے نیچے کوئی نہیں، ہر گروہ کا پہلا نام۔ ہر سب سے خاص نوع ان میں سے کسی کے برابر ہے */
    int *low = arena_alloc(&scratch, (size_t)(n + 1) * sizeof *low);
    for (int i = 0; i < n; i++) {
        bool least = true;
        for (int k = 0; k < n && least; k++) least = k == i || !up[k][i] || (up[i][k] && i < k);
        if (least) low[s++] = i;
    }
    Tri *above = arena_alloc(&scratch, (size_t)(s * s + 1) * sizeof *above);
    Name **names = arena_alloc(&scratch, (size_t)(n + 1) * sizeof *names);
    Tri *said = arena_alloc(&scratch, (size_t)(n + 1) * sizeof *said);
    for (int a = 0; a < s; a++) {
        int count = 0;
        Mark mark = arena_mark(&scratch);
        bool sure = stands(r, follow(r, NULL, &place[low[a]], 1));
        arena_release(&scratch, mark);
        if (sure) {                                         /* راستوں سے low آپس میں الگ ہیں */
            for (int b = 0; b < s; b++) above[a * s + b] = b == a ? TV_TRUE : TV_FALSE;
            continue;
        }
        for (int b = 0; b < s; b++)
            if (b != a) names[count++] = proved->at[low[b]];
        sift(r, SIFT_ABOVE, proved->at[low[a]], names, count, said);
        for (int b = 0, k = 0; b < s; b++) above[a * s + b] = b == a ? TV_TRUE : said[k++];
    }
    for (int a = 0; a < s; a++) {
        bool least = true;
        int first = low[a];
        for (int b = 0; b < s && least; b++)
            if (above[b * s + a] == TV_TRUE) least = above[a * s + b] == TV_TRUE && b >= a;
        if (!least) continue;
        IntVec earlier = {0};
        for (int i = 0; i < first; i++) {
            bool near = false;
            for (int b = 0; b < s && !near; b++) near = above[a * s + b] == TV_TRUE && above[b * s + a] == TV_TRUE && up[low[b]][i];
            if (!near) continue;
            Mark mark = arena_mark(&scratch);
            bool sure = !up[i][first] && stands(r, follow(r, NULL, &place[i], 1));      /* برابر نہیں */
            arena_release(&scratch, mark);
            if (sure) continue;
            names[earlier.n] = proved->at[i];
            PUSH(&scratch, earlier, i);
        }
        sift(r, SIFT_BELOW, proved->at[first], names, earlier.n, said);
        for (int i = 0; i < earlier.n; i++)
            if (said[i] == TV_TRUE) { first = earlier.at[i]; break; }
        kept[first] = true;
    }
    return kept;
}

/* ایسی کئی الگ نوعیں ہوں تو تعریف والی کو ترجیح، باقی نوٹ میں */
static Verdict what_individual(Judge *j, const Meaning *m) {
    Term *thing = m->asked;
    Names asked = {0}, proved = {0}, kept = {0};
    IntVec place = {0};
    Strs open = {0};                                        /* جن کا نہ ثبوت ملا نہ مثال */
    Roads roads = roads_of(j, thing);
    const bool *known = follow(&roads, thing, NULL, 0);
    for (int i = 0; i < j->el->nnames; i++) {
        Name *name = j->el->names[i];
        if (name->job != J_KIND || name->builtin || !name->introduced || name->introduced > m->line) continue;
        if (!known[i]) PUSH(&scratch, asked, name);
    }
    Tri *said = arena_alloc(&scratch, (size_t)(asked.n + 1) * sizeof *said);
    sift(&roads, SIFT_THING, NULL, asked.at, asked.n, said);
    for (int i = 0, k = 0; i < j->el->nnames; i++) {
        Name *name = j->el->names[i];
        if (name->job != J_KIND || name->builtin || !name->introduced || name->introduced > m->line) continue;
        Tri holds = known[i] ? TV_TRUE : said[k++];
        if (holds == TV_TRUE) {
            PUSH(&scratch, proved, name);
            PUSH(&scratch, place, i);
        } else if (holds == TV_UNKNOWN) PUSH(&held, open, name->text);
    }
    const bool *least = most_specific(&roads, &proved, place.at);
    bool defined = false;
    for (int i = 0; i < proved.n; i++) defined |= least[i] && ju_genus_of(j, proved.at[i]);
    for (int i = 0; i < proved.n; i++)
        if (least[i] && (!defined || ju_genus_of(j, proved.at[i]))) PUSH(&scratch, kept, proved.at[i]);
    if (kept.n) {
        TermVec facts = {0};
        for (int i = 0; i < kept.n; i++) PUSH(&held, facts, x_holds(kept.at[i], 1, &thing, false));
        const Proof *proof = ju_all_of(j, &facts);
        if (!proof) return not_known(j, m, arena_printf(&held, "%s کی نوع کا ثبوت حد کے اندر نہیں ملا", tt(thing)));
        Verdict v = told(j, m, product_of(kept.at, kept.n), proof);
        bool *under = arena_alloc(&scratch, (size_t)proved.n + 1);
        for (int k = 0; k < kept.n; k++) {                  /* کون سی باقی نوعیں اسی جواب سے نکل آتی ہیں */
            const int from = place_of(&roads, kept.at[k]);
            const bool *reached = follow(&roads, NULL, &from, 1);
            const bool sure = stands(&roads, reached);
            Names rest = {0};
            IntVec where = {0};
            for (int i = 0; i < proved.n; i++) {
                under[i] |= reached[place.at[i]];
                if (under[i] || sure) continue;
                PUSH(&scratch, rest, proved.at[i]);
                PUSH(&scratch, where, i);
            }
            Tri *answers = arena_alloc(&scratch, (size_t)(rest.n + 1) * sizeof *answers);
            sift(&roads, SIFT_ABOVE, kept.at[k], rest.at, rest.n, answers);
            for (int i = 0; i < rest.n; i++) under[where.at[i]] |= answers[i] == TV_TRUE;
        }
        Strs more = {0};
        for (int i = 0; i < proved.n; i++)
            if (!under[i]) PUSH(&held, more, proved.at[i]->text);
        if (open.n) ju_note(&v, arena_printf(&held, "یہ طے نہیں ہوا کہ %s ہے یا نہیں، اس لیے اس سے خاص نوع بھی ہو سکتی ہے", join(&open, "، ")));
        if (more.n) ju_note(&v, arena_printf(&held, "یہ بھی ثابت ہے: %s", join(&more, "، ")));
        return v;
    }
    TermVec worth = {0};
    if (ju_answers(j, &j->closed, thing, &worth) > 0) return ju_ask(j, m);      /* 'زيد' = 20 */
    LineFacts all = ju_merge(&j->closed, &j->possible);
    for (int i = 0; i < j->lines.n; i++) {
        const Meaning *below = j->lines.at[i];
        const LineRow *row = lf_get(&j->facts, below->line);
        if (below->role == R_CLAIM && below->line > m->line) lf_set(&held, &all, below->line, row->facts, row->n);
    }
    const char *note = all.n > j->closed.n ? kind_hint(j, m, &all, asked.at, asked.n) : NULL;
    if (note) return not_known(j, m, note);
    const char *text = tt(thing);
    Verdict v = not_known(j, m, arena_printf(&held, "اوپر کی سطروں سے ثابت نہیں ہوتا کہ %s کون سی نوع ہے۔ پہلے لکھیں، جیسے %s بشرٌ", text, text));
    ju_add_dropped(j, m->line, &v.notes);
    return v;
}

Verdict ju_what(Judge *j, const Meaning *m) {
    if (m->asked->tag != X_NAME) return what_individual(j, m);
    Name *name = m->asked->name;
    return name->job == J_KIND ? what_kind(j, m, name) : what_unit(j, m, name);
}

/* أييُ حييٍ بشرٌ ؟ : «بشرٌ ÷ حييٌ» */
Verdict ju_which(Judge *j, const Meaning *m) {
    Name *kind = m->asked->kids[0]->name, *genus = m->asked->kids[1]->name;
    if (!ju_genus_of(j, kind)) return not_known(j, m, undefined(kind));
    if (genus->builtin) return what_kind(j, m, kind);                   /* شيء میں سے کون سی: پوری تعریف */
    Trap t;
    if (TRY(t, TRAP_MIXED)) {
        Worth left = ju_value_of(j, m->asked);
        trap_pop(&t);
        if (!left.parts.n) return not_known(j, m, arena_printf(&held, "%s اور %s کی تعریف ایک ہی ہے، ان میں کوئی فصل نہیں", kind->text, genus->text));
        Verdict v = ask_words(j, m);
        if (v.answer == A_FOUND) j->values.at[j->values.n - 1].words = true;
        return v;
    }
    return not_known(j, m, arena_printf(&held, "%s کی تعریف میں %s نہیں آتا، اس لیے یہ فصل تعریف سے نہیں نکلتی", kind->text, genus->text));
}

/* لِمَ: «ہاں» پر وہ سطریں جن پر ثبوت کھڑا ہے، «نہیں» پر یہ کہ بات سچ ہی نہیں */
void ju_why(Verdict *v) {
    if (v->answer == A_NO) {
        ju_note(v, v->proof ? "یہ بات سچ ہی نہیں، اس لیے اس کی وجہ نہیں۔ نیچے اس کے الٹ کی دلیل ہے"
                            : "یہ بات سچ ہی نہیں، اس لیے اس کی وجہ نہیں");
        return;
    }
    if (v->answer != A_YES || !v->proof) return;
    Strs why = {0};
    for (int i = 0; i < v->proof->nsteps; i++) {
        const Step *s = &v->proof->steps[i];
        if (s->rule != RL_LINE) continue;
        const char *text = arena_printf(&held, "%s (سطر %d)", ds_text(&held, s->fact, NULL), s->line);
        bool had = false;
        for (int k = 0; k < why.n; k++) had |= !strcmp(why.at[k], text);
        if (!had) PUSH(&held, why, text);
    }
    ju_note(v, why.n ? arena_printf(&held, "کیونکہ %s", join(&why, "؛ اور "))
                     : "یہ بات کسی سطر پر نہیں کھڑی، زبان کے قاعدوں سے خود ثابت ہے");
}
