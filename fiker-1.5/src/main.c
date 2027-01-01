/* فکر لینگ 1.5 */
#include <unistd.h>
#include "core.h"
#include "output.h"
#include "hand.h"

#define VERSION "1.5"

static const char USAGE[] =
    "Fiker Lang 1.5: write statements, draw conclusions, and get each answer with its proof.\n"
    "\n"
    "    ./fiker sample.txt             answer every line of a file, and write sample.output.html beside it\n"
    "    ./fiker                        type the lines yourself\n"
    "    ./fiker --agent folder [file]  answer from the library in that folder, ask you what it does not know, and save it\n"
    "    ./fiker --limit name=number    change a limit (0 means no limit); also read from the file fiker.limits\n"
    "    ./fiker --version              show the version";

/* fiker کے ساتھ والی فائل fiker.limits */
static bool load_limits(void) {
    char here[4096];
    ssize_t n = readlink("/proc/self/exe", here, sizeof here - 16);
    if (n <= 0) return true;
    here[n] = 0;
    char *slash = strrchr(here, '/');
    if (!slash) return true;
    strcpy(slash + 1, "fiker.limits");
    Str wrong = {0};
    bool good = lim_load(here, &wrong);
    if (!good) fputs(wrong.s, stderr);
    free(wrong.s);
    return good;
}

static bool set_limit(const char *text) {
    const char *equals = strchr(text, '=');
    char name[64];
    if (!equals || (size_t)(equals - text) >= sizeof name) return false;
    memcpy(name, text, (size_t)(equals - text));
    name[equals - text] = 0;
    char *end;
    long long value = strtoll(equals + 1, &end, 10);
    return end != equals + 1 && !*end && lim_set(name, value);
}

int main(int argc, char **argv) {
    if (!load_limits()) return 2;
    const char *file = NULL, *agent = NULL;
    int files = 0;
    for (int i = 1; i < argc; i++) {
        if (argc == 2 && (!strcmp(argv[i], "--version") || !strcmp(argv[i], "-V"))) {
            puts("Fiker Lang " VERSION);
            return 0;
        }
        if (!strcmp(argv[i], "--limit")) {
            if (++i >= argc || !set_limit(argv[i])) {
                fprintf(stderr, "حد ٹھیک نہیں: --limit نام=عدد لکھیں\n");
                return 2;
            }
        } else if (!strcmp(argv[i], "--agent")) {
            if (++i >= argc || agent || !*argv[i]) {
                fprintf(stderr, "ایجنٹ کا فولڈر لکھیں: --agent فولڈر\n");
                return 2;
            }
            agent = argv[i];
        } else if (argv[i][0] == '-') {
            puts(USAGE);
            return argc == 2 && (!strcmp(argv[i], "-h") || !strcmp(argv[i], "--help")) ? 0 : 2;
        } else {
            file = argv[i];
            files++;
        }
    }
    if (files > 1) {
        puts(USAGE);
        return 2;
    }
    if (agent) return hand_run(agent, file);
    return file ? out_run(file) : out_interactive();
}
