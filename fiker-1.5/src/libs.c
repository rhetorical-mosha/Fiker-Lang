/* لائبریریاں جوڑنا (Kernel کا حصہ): algebra.so وغیرہ کو ڈھونڈنا، کھولنا، اور ہر قانون فکر لینگ سے پڑھ کر آزمانا */
#include <dirent.h>
#include <dlfcn.h>
#include <sys/stat.h>
#include <unistd.h>
#include "judge.h"
#include "lib.h"

/* ---------------- لائبریری جوڑنا */
typedef struct { const char *file; const LibDef *def; const char *failed; } Plugin;
static VEC(Plugin) plugins;
static bool scanned;

static void open_plugin(const char *path, const char *file) {
    for (int i = 0; i < plugins.n; i++)
        if (!strcmp(plugins.at[i].file, file)) return;
    Plugin p = {arena_strn(&keep, file, strlen(file)), NULL, NULL};
    void *handle = dlopen(path, RTLD_NOW | RTLD_LOCAL);
    if (!handle) {
        const char *why = dlerror();
        p.failed = arena_printf(&keep, "%s نہیں چلی (%s)", file, why ? why : "");
    } else {
        p.def = dlsym(handle, "fiker_library");
        if (!p.def) { dlclose(handle); return; }
    }
    PUSH(&keep, plugins, p);
}

static int by_string(const void *a, const void *b) { return strcmp(*(char *const *)a, *(char *const *)b); }

/* اسی فولڈر کی، اور ساتھ والے فولڈر کی وہ فائل جس کا نام فولڈر والا ہو */
static void scan(void) {
    if (scanned) return;
    char here[4096];
    ssize_t n = readlink("/proc/self/exe", here, sizeof here - 1);
    if (n <= 0) return;
    here[n] = 0;
    char *slash = strrchr(here, '/');
    if (!slash) return;
    *slash = 0;
    for (int beside = 0; beside < 2; beside++) {
        const char *folder = beside ? arena_printf(&keep, "%s/..", here) : here;
        DIR *dir = opendir(folder);
        if (!dir) continue;
        char *names[512];
        int count = 0;
        for (struct dirent *entry; count < 512 && (entry = readdir(dir));) {
            size_t len = strlen(entry->d_name);
            if (beside ? entry->d_name[0] == '.' : len < 4 || strcmp(entry->d_name + len - 3, ".so")) continue;
            names[count++] = arena_strn(&keep, entry->d_name, len);
        }
        closedir(dir);
        qsort(names, (size_t)count, sizeof *names, by_string);
        for (int i = 0; i < count; i++) {
            const char *file = beside ? arena_printf(&keep, "%s.so", names[i]) : names[i];
            const char *path = beside ? arena_printf(&keep, "%s/%s/%s", folder, names[i], file)
                                      : arena_printf(&keep, "%s/%s", folder, file);
            struct stat st;
            if (!stat(path, &st) && S_ISREG(st.st_mode)) open_plugin(path, file);
        }
    }
    scanned = true;
}

/* بغیر حرف والی بات سچ ہے یا نہیں؛ حساب نہ ہو سکے تو TV_UNKNOWN */
static Tri truly(Term *fact) {
    DEEP();
    if (fact->tag == X_SAME) {
        Term *one = ar_plain_calc(fact->kids[0]), *two = ar_plain_calc(fact->kids[1]);
        return !one || !two ? TV_UNKNOWN : x_is(one, two) ? TV_TRUE : TV_FALSE;
    }
    if (fact->tag == X_HOLDS) return fd_counts(fact) ? ar_less(NULL, fact->kids[0], fact->kids[1]) : TV_UNKNOWN;
    if (fact->tag == X_NAND) {
        bool any_false = false, unknown = false;
        for (int i = 0; i < fact->n; i++) {
            Tri part = truly(fact->kids[i]);
            any_false |= part == TV_FALSE;
            unknown |= part == TV_UNKNOWN;
        }
        return any_false ? TV_TRUE : unknown ? TV_UNKNOWN : TV_FALSE;
    }
    return TV_UNKNOWN;
}

/* قانون کا مطلب، چند عددوں پر آزما کر۔ غلط ہو تو NULL اور وجہ */
static Term *law(const char *library, const char *title, const char *text, const char **failed) {
    const char *bad = arena_printf(&held, "لائبریری «%s» نہیں جڑی، اس کا قانون «%s»", library, title);
    Elaborated read = elaborate(&held, text, strlen(text), NULL);
    if (read.nerrors || read.nlines != 1 || read.lines[0].role != R_CLAIM) {
        *failed = arena_printf(&held, "%s پڑھا نہیں گیا: %s", bad, text);
        return NULL;
    }
    Term *fact = ar_tidy(read.lines[0].gates[0]);
    int letters = 0;
    for (Term *body = fact; body->tag == X_FORALL; body = body->kids[1]) letters++;
    static const char *const SAMPLE[] = {"2", "0.5", "−3", "0", "1", "−1", "7"};
    Term *samples[8];
    for (int i = 0; i < 7; i++) samples[i] = ar_plain_calc(x_leaf(X_NUMBER, SAMPLE[i]));
    samples[7] = ar_plain_calc(x_one(X_ROOT, x_leaf(X_NUMBER, "2")));
    int choices = letters < 3 ? 8 : letters < 5 ? 5 : 3;
    int *at = arena_alloc(&held, (size_t)(letters + 1) * sizeof *at);
    for (;;) {
        Term *one = fact;
        for (int i = 0; i < letters; i++) one = sh_put(one->kids[1], samples[at[i]]);
        if (truly(one) == TV_FALSE) {
            Str s = {.a = &scratch};
            for (int i = 0; i < letters; i++)
                str_printf(&s, "%s%s", i ? "، " : "", term_text(&scratch, samples[at[i]]));
            *failed = arena_printf(&held, "%s %s پر غلط نکلتا ہے: %s", bad, str_done(&s, &held), text);
            return NULL;
        }
        int i = letters - 1;
        while (i >= 0 && ++at[i] == choices) at[i--] = 0;
        if (i < 0) return fact;
    }
}

typedef struct { Library lib; const LibDef *def; } Attached;

static const Given *give(const char *library, const char *title, Term *fact) {
    Given *g = arena_alloc(&held, sizeof *g);
    *g = (Given){library, title, fact};
    return g;
}

const Given *lib_law(Library *lib, const char *name) {
    const Given *given = map_get(&lib->laws, name);
    if (given || !lib->make_law) return given;
    const char *text = lib->make_law(name);
    if (!text) return NULL;
    const char *failed = NULL, *title = intern(name);
    Term *fact = law(lib->name, title, text, &failed);
    if (!fact) return NULL;
    given = give(lib->name, title, fact);
    map_put(&lib->laws, title, (void *)given);
    return given;
}

/* جڑی ہوئی لائبریریاں، پہلی ضرورت پر */
void ju_load_libraries(Judge *j) {
    if (j->libs_loaded) return;
    j->libs.n = j->unattached.n = 0;        /* پچھلی بار بیچ میں رک گیا ہو تو شروع سے */
    scan();
    for (int i = 0; i < plugins.n; i++) {
        const Plugin *p = &plugins.at[i];
        if (p->failed) { PUSH(&held, j->unattached, p->failed); continue; }
        const LibDef *def = p->def;
        Library *lib = arena_alloc(&held, sizeof *lib);
        lib->name = def->name;
        lib->help = def->help;
        lib->reason = def->reason;
        lib->make_law = def->make_law;
        const char *failed = NULL;
        for (int k = 0; k < def->nlaws && !failed; k++) {
            Term *fact = law(def->name, def->laws[k].title, def->laws[k].text, &failed);
            if (fact) map_put(&lib->laws, def->laws[k].title, (void *)give(def->name, def->laws[k].title, fact));
        }
        if (failed) PUSH(&held, j->unattached, failed);
        else PUSH(&held, j->libs, lib);
    }
    j->libs_loaded = true;                  /* نشان کامیابی کے بعد */
}

/* ---------------- چھوٹے اوزار */
