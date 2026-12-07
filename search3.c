/* Exhaustive search over pure O-sequences of codimension 3 and type T (T = 2, 3 or 4).
 *
 * For each socle degree e in [emin, emax] it runs through every set of T distinct
 * monomials of degree e in x, y, z in which all three variables occur. It computes the
 * h-vector by inclusion-exclusion over the gcds (the divisors common to a set of monomials
 * are exactly the divisors of their gcd), and reports every h-vector that is not
 * log-concave, i.e. has h[i-1] * h[i+1] > h[i]^2 for some 0 < i < e.
 *
 * Symmetry: the variables are permuted so that the first generator is the
 * lexicographically largest of the set under the 6 permutations. This is a sound
 * reduction: every set has an image under some permutation whose first element is the
 * maximum over all images of all of its elements.
 *
 * usage: search3 T emin emax [maxprint]
 * Output: the first maxprint non-log-concave examples (default 20), as lines
 *   NONLC e=.. i=.. gens: (a,b,c) ... h: h_0 ... h_e
 * and one summary line per socle degree, then a TOTAL line.
 * The 'sets' count is of sets in the reduced enumeration, not of orbits.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXE 96

static int E;
static int nm;
static int mon[(MAXE + 1) * (MAXE + 2) / 2][3];
/* cnt[a][b][c][d]: number of divisors of x^a y^b z^c of degree d (a+b+c <= E). */
static int *cnt;
static inline int *C(int a, int b, int c) { return cnt + (((size_t)a * (E + 1) + b) * (E + 1) + c) * (E + 1); }

static void fill_counts(void) {
    size_t n = (size_t)(E + 1) * (E + 1) * (E + 1) * (E + 1);
    cnt = calloc(n, sizeof(int));
    if (!cnt) { fprintf(stderr, "out of memory\n"); exit(2); }
    for (int a = 0; a <= E; a++)
        for (int b = 0; a + b <= E; b++)
            for (int c = 0; a + b + c <= E; c++) {
                int *v = C(a, b, c);
                /* convolution of three boxes */
                int tmp[MAXE + 1];
                memset(tmp, 0, sizeof tmp);
                for (int i = 0; i <= a; i++)
                    for (int j = 0; j <= b; j++) tmp[i + j]++;
                for (int s = 0; s <= a + b; s++)
                    if (tmp[s])
                        for (int k = 0; k <= c; k++) v[s + k] += tmp[s];
            }
}

static inline int mn(int a, int b) { return a < b ? a : b; }

static int perms[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};

/* is (p) lexicographically greater than (q)? */
static inline int lexgt(const int *p, const int *q) {
    for (int k = 0; k < 3; k++) { if (p[k] != q[k]) return p[k] > q[k]; }
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: search3 T emin emax [maxprint]\n"); return 2; }
    int T = atoi(argv[1]), emin = atoi(argv[2]), emax = atoi(argv[3]);
    long maxprint = argc > 4 ? atol(argv[4]) : 20;
    if (T < 2 || T > 4 || emin < 2 || emax > MAXE || emin > emax) { fprintf(stderr, "bad args\n"); return 2; }
    long total_bad = 0;
    for (E = emin; E <= emax; E++) {
        nm = 0;
        for (int a = E; a >= 0; a--)
            for (int b = E - a; b >= 0; b--) { mon[nm][0] = a; mon[nm][1] = b; mon[nm][2] = E - a - b; nm++; }
        /* mon[] is in decreasing lex order */
        fill_counts();
        long sets = 0, bad = 0;
        int h[MAXE + 1];
        /* first generator i0 is the lex-max over all permuted images of all generators;
           since mon[] is in decreasing lex order, other generators have larger index (smaller lex),
           and we require: no permuted image of any generator is lex-greater than mon[i0]. */
        for (int i0 = 0; i0 < nm; i0++) {
            const int *m0 = mon[i0];
            /* m0 itself must be the max over its own permutations */
            int okm0 = 1;
            for (int p = 1; p < 6 && okm0; p++) {
                int q[3] = {m0[perms[p][0]], m0[perms[p][1]], m0[perms[p][2]]};
                if (lexgt(q, m0)) okm0 = 0;
            }
            if (!okm0) continue;
            /* enumerate i1 < i2 < ... with index > i0 whose permuted images do not exceed m0 */
            int cand[(MAXE + 1) * (MAXE + 2) / 2], nc = 0;
            for (int j = i0 + 1; j < nm; j++) {
                int fine = 1;
                for (int p = 0; p < 6 && fine; p++) {
                    int q[3] = {mon[j][perms[p][0]], mon[j][perms[p][1]], mon[j][perms[p][2]]};
                    if (lexgt(q, m0)) fine = 0;
                }
                if (fine) cand[nc++] = j;
            }
            int k1, k2, k3;
            for (k1 = 0; k1 < nc; k1++) {
                for (k2 = (T >= 3 ? k1 + 1 : nc); k2 < (T >= 3 ? nc : nc + 1); k2++) {
                    for (k3 = (T >= 4 ? k2 + 1 : nc); k3 < (T >= 4 ? nc : nc + 1); k3++) {
                        int g[4][3];
                        memcpy(g[0], mon[i0], sizeof g[0]);
                        memcpy(g[1], mon[cand[k1]], sizeof g[1]);
                        int ng = 2;
                        if (T >= 3) { memcpy(g[2], mon[cand[k2]], sizeof g[2]); ng = 3; }
                        if (T >= 4) { memcpy(g[3], mon[cand[k3]], sizeof g[3]); ng = 4; }
                        /* all three variables must occur */
                        int occ[3] = {0, 0, 0};
                        for (int s = 0; s < ng; s++) for (int v = 0; v < 3; v++) if (g[s][v]) occ[v] = 1;
                        if (!(occ[0] && occ[1] && occ[2])) continue;
                        sets++;
                        memset(h, 0, sizeof(int) * (E + 1));
                        /* inclusion-exclusion over nonempty subsets */
                        for (int mask = 1; mask < (1 << ng); mask++) {
                            int gc[3] = {E, E, E}, bits = 0;
                            for (int s = 0; s < ng; s++) if (mask >> s & 1) {
                                bits++;
                                for (int v = 0; v < 3; v++) gc[v] = mn(gc[v], g[s][v]);
                            }
                            int *cv = C(gc[0], gc[1], gc[2]);
                            int deg = gc[0] + gc[1] + gc[2];
                            int sign = (bits & 1) ? 1 : -1;
                            for (int d = 0; d <= deg; d++) h[d] += sign * cv[d];
                        }
                        for (int i = 1; i < E; i++) {
                            if ((long)h[i - 1] * h[i + 1] > (long)h[i] * h[i]) {
                                bad++;
                                if (total_bad + bad <= maxprint) {
                                    printf("NONLC e=%d i=%d gens:", E, i);
                                    for (int s = 0; s < ng; s++) printf(" (%d,%d,%d)", g[s][0], g[s][1], g[s][2]);
                                    printf(" h:");
                                    for (int d = 0; d <= E; d++) printf(" %d", h[d]);
                                    printf("\n");
                                }
                                break;
                            }
                        }
                    }
                }
            }
        }
        total_bad += bad;
        printf("e=%d type=%d sets=%ld nonlogconcave=%ld\n", E, T, sets, bad);
        fflush(stdout);
        free(cnt);
    }
    printf("TOTAL nonlogconcave=%ld\n", total_bad);
    return 0;
}
