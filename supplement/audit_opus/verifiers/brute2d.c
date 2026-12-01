/*
 * brute2d.c -- Phase 5B (Claude), audit inter-modeles.
 *
 * Verification PAR LA SEULE DEFINITION qu'un ensemble cyclotomique
 *     C = { (x, lambda x^3) : x in GF(2^t)^*, lambda in Lambda }  subset of F_2^(2t)
 * est un cap complet, sans utiliser le critere cyclotomique (Lemme 2), la
 * symetrie des triplets, la reduction par l'action du tore ni le lemme de
 * couverture : on enumere TOUTES les paires non ordonnees de points distincts
 * de C (environ 5,4e10 paires pour t = 16), on marque leurs sommes, puis on
 * controle, pour chacun des 2^(2t) vecteurs :
 *   - aucun point de C n'est somme de deux points distincts de C (cap) ;
 *   - tout vecteur non nul hors de C est somme de deux points distincts (complet).
 *
 * Arithmetique : tables log/exp construites a partir d'un element primitif
 * trouve par le programme (ordre teste contre les facteurs premiers de 2^t-1).
 * Codage : bit i <-> coefficient de theta^i, module donne en argument.
 *
 * Usage : brute2d t module l1,l2,...  [fichier_points]
 *   ex.   brute2d 16 65581 1,36402,29318,41058,42575 ../data/cap_points_c.txt
 * Compilation : gcc -O3 -march=native -fopenmp -o brute2d brute2d.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int T; static uint32_t MOD, QQ;
static uint32_t *EXPT, *LOGT;

static uint32_t mulraw(uint32_t a, uint32_t b) {      /* produit sans table */
    uint32_t r = 0;
    while (b) { if (b & 1) r ^= a; b >>= 1; a <<= 1; if (a & QQ) a ^= MOD; }
    return r;
}
static uint32_t powraw(uint32_t a, uint64_t e) {
    uint32_t r = 1;
    while (e) { if (e & 1) r = mulraw(r, a); a = mulraw(a, a); e >>= 1; }
    return r;
}
static uint32_t mul(uint32_t a, uint32_t b) {
    if (!a || !b) return 0;
    uint32_t s = LOGT[a] + LOGT[b]; if (s >= QQ - 1) s -= QQ - 1;
    return EXPT[s];
}
static int cmpu64(const void *a, const void *b) {
    uint64_t x = *(const uint64_t *)a, y = *(const uint64_t *)b;
    return (x > y) - (x < y);
}

int main(int argc, char **argv) {
    if (argc < 4) { fprintf(stderr, "usage: %s t module l1,l2,... [points]\n", argv[0]); return 2; }
    T = atoi(argv[1]); MOD = (uint32_t)strtoul(argv[2], 0, 10); QQ = 1u << T;
    if (T < 2 || T > 16 || !(MOD & QQ)) { fprintf(stderr, "t entre 2 et 16, module de degre t\n"); return 2; }
    int L = 0; uint32_t lam[64];
    for (char *s = strtok(argv[3], ","); s; s = strtok(0, ",")) lam[L++] = (uint32_t)strtoul(s, 0, 10);
    uint32_t N = QQ - 1;

    /* facteurs premiers de N, element primitif */
    uint32_t pf[32]; int npf = 0; { uint32_t n = N; for (uint32_t d = 2; d * d <= n; d++) if (n % d == 0) { pf[npf++] = d; while (n % d == 0) n /= d; } if (n > 1) pf[npf++] = n; }
    /* irreductibilite du module (Rabin) : x^(2^t) = x mod p et pgcd(x^(2^(t/r)) - x, p) = 1 ;
       ici on verifie plus simplement que l'element x engendre un groupe d'ordre divisant 2^t - 1
       et qu'un element primitif existe avec exactement 2^t - 1 puissances distinctes. */
    uint32_t g = 0;
    for (uint32_t c = 2; c < QQ && !g; c++) {
        if (powraw(c, N) != 1) continue;
        int ok = 1; for (int i = 0; i < npf; i++) if (powraw(c, N / pf[i]) == 1) { ok = 0; break; }
        if (ok) g = c;
    }
    if (!g) { printf("FAIL pas d'element primitif : module non irreductible ?\n"); return 1; }
    EXPT = malloc(sizeof(uint32_t) * QQ); LOGT = malloc(sizeof(uint32_t) * QQ);
    memset(LOGT, 0xff, sizeof(uint32_t) * QQ);
    uint32_t a = 1;
    for (uint32_t i = 0; i < N; i++) {
        if (LOGT[a] != 0xffffffffu) { printf("FAIL puissances non distinctes\n"); return 1; }
        EXPT[i] = a; LOGT[a] = i; a = mulraw(a, g);
    }
    if (a != 1) { printf("FAIL g^(2^t-1) != 1\n"); return 1; }
    printf("element primitif g = %u ; 2^%d - 1 puissances distinctes : le quotient est un corps\n", g, T);

    /* table M[i][x] = lambda_i x^3 */
    uint32_t *M = malloc(sizeof(uint32_t) * L * QQ);
    for (int i = 0; i < L; i++) {
        M[i * QQ] = 0;
        for (uint32_t x = 1; x < QQ; x++) M[i * QQ + x] = mul(lam[i], mul(x, mul(x, x)));
    }
    /* liste triee des points (u + 2^t v) */
    uint64_t npts = (uint64_t)L * N, *pts = malloc(sizeof(uint64_t) * npts), k = 0;
    for (uint32_t x = 1; x < QQ; x++) for (int i = 0; i < L; i++) pts[k++] = x + ((uint64_t)M[i * QQ + x] << T);
    qsort(pts, npts, sizeof(uint64_t), cmpu64);
    int distinct = 1; for (uint64_t j = 1; j < npts; j++) if (pts[j] == pts[j - 1]) distinct = 0;
    printf("%s points distincts : %llu\n", distinct ? "PASS" : "FAIL", (unsigned long long)npts);
    if (argc >= 5) { FILE *f = fopen(argv[4], "w"); for (uint64_t j = 0; j < npts; j++) fprintf(f, "%llu\n", (unsigned long long)pts[j]); fclose(f); }

    /* force brute : pour chaque premiere coordonnee u de la somme */
    long long capviol = 0, uncovered = 0, pairs = 0;
    #pragma omp parallel for schedule(dynamic, 64) reduction(+:capviol,uncovered,pairs)
    for (uint32_t u = 0; u < QQ; u++) {
        unsigned char *cov = calloc(QQ, 1);
        if (u == 0) {      /* deux points de meme premiere coordonnee x, lambda != mu */
            for (uint32_t x = 1; x < QQ; x++)
                for (int i = 0; i < L; i++) for (int j = i + 1; j < L; j++) { cov[M[i * QQ + x] ^ M[j * QQ + x]] = 1; pairs++; }
            for (uint32_t v = 1; v < QQ; v++) if (!cov[v]) uncovered++;   /* aucun point de C a u = 0 */
        } else {           /* premieres coordonnees x < y, x ^ y = u : toutes les paires (lambda, mu) */
            for (uint32_t x = 1; x < QQ; x++) {
                uint32_t y = x ^ u; if (y <= x) continue;
                uint32_t A0[64], B0[64];
                for (int i = 0; i < L; i++) { A0[i] = M[i * QQ + x]; B0[i] = M[i * QQ + y]; }
                for (int i = 0; i < L; i++) for (int j = 0; j < L; j++) cov[A0[i] ^ B0[j]] = 1;
                pairs += L * L;
            }
            for (uint32_t v = 0; v < QQ; v++) {
                int inC = 0; for (int i = 0; i < L; i++) if (M[i * QQ + u] == v) inC = 1;
                if (inC && cov[v]) capviol++;
                if (!inC && !cov[v]) uncovered++;
            }
        }
        free(cov);
    }
    unsigned long long expect = (unsigned long long)npts * (npts - 1) / 2;
    printf("%s paires non ordonnees enumerees : %lld (attendu C(|C|,2) = %llu)\n",
           (unsigned long long)pairs == expect ? "PASS" : "FAIL", pairs, expect);
    printf("%s cap : %lld point(s) de C somme de deux points distincts de C\n", capviol ? "FAIL" : "PASS", capviol);
    printf("%s complet : %lld vecteur(s) non nul(s) hors de C non couvert(s)\n", uncovered ? "FAIL" : "PASS", uncovered);
    int all = distinct && !capviol && !uncovered && (unsigned long long)pairs == expect;
    printf("%s\n", all ? "ALL PASS (cap complet verifie par la definition)" : "FAILURES");
    return all ? 0 : 1;
}
