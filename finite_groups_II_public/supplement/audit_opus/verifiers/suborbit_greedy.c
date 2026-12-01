/*
 * suborbit_greedy.c -- Phase 5B (Claude).  EXPERIENCE EXPLORATOIRE (non utilisee
 * dans aucune preuve) pour la piste « carre 3-pour-1 » du rapport, section 7.3.
 *
 * t pair, F = GF(2^t), D = cubes de F^*, chi : F^* -> Z/3 (classe modulo D).
 * Pour Omega subset F^* x Z/3, on pose
 *     S(Omega) = { (x, lambda x^3) : x in F^*, (lambda, chi(x)) in Omega }.
 * Une sous-orbite (lambda, i) a (2^t - 1)/3 points.  Si (1, 0) est dans Omega et
 * S(Omega) est un cap complet de F_2^(2t), alors S(Omega) est un LMPFS du groupe
 * d'ordre 2^(3t) de loi (x,u,z)(y,v,w) = (x+y, u+v+x y^2, z+w+x y^8), dont les
 * carres sont (0, x^3, x^9) in {(y, y^3) : y in D} = sous-orbite (1, 0).
 * Rapport |G|/k^3 = 27 / |Omega|^3 (contre 1/125 = 27/15^3 pour la famille GPT).
 *
 * Glouton randomise : on part de Omega = {(1,0)} et on ajoute la sous-orbite
 * admissible (cap preserve) couvrant le plus de points nouveaux.  Tout succes est
 * ensuite RE-VERIFIE par force brute sur toutes les paires de points.
 *
 * Usage : suborbit_greedy t module essais graine [rho]  (rho : tolerance du choix aleatoire, defaut 0)
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int T; static uint32_t MOD, Q, N;
static uint32_t *EXPT, *LOGT, *CUBE; static uint8_t *CHI;
static uint32_t mulraw(uint32_t a, uint32_t b) { uint32_t r = 0; while (b) { if (b & 1) r ^= a; b >>= 1; a <<= 1; if (a & Q) a ^= MOD; } return r; }
static inline uint32_t mul(uint32_t a, uint32_t b) { if (!a || !b) return 0; uint32_t s = LOGT[a] + LOGT[b]; if (s >= N) s -= N; return EXPT[s]; }

static uint8_t *IN;          /* IN[lambda*3+i] */
static int *COV;             /* COV[j*Q + c] : nombre de sommes couvrant (classe j, coefficient c) */
static int *COVV;            /* couverture verticale COVV[v] */
static int OM[64][2], NOM; static double RHO = 0.0;

/* nouvelles sommes horizontales creees par l'ajout de (l, i) ; mode 0 : compter
   les nouveaux points couverts (et detecter une violation du cap) ; mode 1 : appliquer */
static long add_h(uint32_t l, int i, int mode, int *viol) {
    long gain = 0;
    for (int j = 0; j < 3; j++) for (uint32_t a = 2; a < Q; a++) {
        uint32_t b = a ^ 1; int ia = (CHI[a] + j) % 3, ib = (CHI[b] + j) % 3;
        /* paires (point de la nouvelle sous-orbite en position a, autre en position b) */
        for (int pass = 0; pass < 2; pass++) {
            uint32_t pa = pass ? b : a, pb = pass ? a : b; int ipa = pass ? ib : ia, ipb = pass ? ia : ib;
            if (ipa != i) continue;
            for (int k = 0; k <= NOM; k++) {
                uint32_t m; int im;
                if (k < NOM) { m = OM[k][0]; im = OM[k][1]; } else { m = l; im = i; }
                if (im != ipb) continue;
                if (k == NOM && pass == 1) continue;           /* paire (nouveau, nouveau) comptee une fois */
                uint32_t c = mul(l, CUBE[pa]) ^ mul(m, CUBE[pb]);
                if (IN[c * 3 + j] || (c == l && j == i)) { *viol = 1; if (!mode) return -1; }
                if (mode) COV[j * Q + c]++; else if (!COV[j * Q + c]) gain++;
            }
        }
    }
    return gain;
}
static long add_v(uint32_t l, int i, int mode) {
    long gain = 0;
    for (int k = 0; k < NOM; k++) if (OM[k][1] == i && OM[k][0] != l) {
        uint32_t s = l ^ OM[k][0];
        for (uint32_t x = 1; x < Q; x++) if (CHI[x] == i) { uint32_t v = mul(s, CUBE[x]); if (mode) COVV[v]++; else if (!COVV[v]) gain++; }
    }
    return gain;
}
static long uncovered(void) {
    long u = 0;
    for (int j = 0; j < 3; j++) for (uint32_t c = 0; c < Q; c++) if (!COV[j * Q + c] && !IN[c * 3 + j]) u++;
    for (uint32_t v = 1; v < Q; v++) if (!COVV[v]) u++;
    return u;
}
/* re-verification par la definition : toutes les paires de points de S(Omega) */
static int brute(void) {
    uint32_t np = 0; uint64_t *P = malloc(sizeof(uint64_t) * 64 * Q);
    for (uint32_t x = 1; x < Q; x++) for (int k = 0; k < NOM; k++) if (OM[k][1] == CHI[x]) P[np++] = x | ((uint64_t)mul(OM[k][0], CUBE[x]) << 32);
    uint8_t *inS = calloc((size_t)Q * Q / 8 + 1, 1), *sum = calloc((size_t)Q * Q / 8 + 1, 1);
    for (uint32_t p = 0; p < np; p++) { uint64_t key = (P[p] & 0xffffffff) | ((P[p] >> 32) << T); inS[key >> 3] |= 1 << (key & 7); }
    for (uint32_t p = 0; p < np; p++) for (uint32_t r = p + 1; r < np; r++) {
        uint64_t u = (P[p] ^ P[r]) & 0xffffffff, v = (P[p] >> 32) ^ (P[r] >> 32), key = u | (v << T);
        sum[key >> 3] |= 1 << (key & 7);
    }
    long capv = 0, unc = 0;
    for (uint64_t key = 1; key < (uint64_t)Q * Q; key++) {
        int s = (sum[key >> 3] >> (key & 7)) & 1, in = (inS[key >> 3] >> (key & 7)) & 1;
        if (in && s) capv++; if (!in && !s) unc++;
    }
    free(P); free(inS); free(sum);
    printf("    force brute : |S| = %u, violations du cap = %ld, vecteurs non couverts = %ld\n", np, capv, unc);
    return !capv && !unc;
}

int main(int argc, char **argv) {
    if (argc < 5) { fprintf(stderr, "usage: %s t module essais graine\n", argv[0]); return 2; }
    T = atoi(argv[1]); MOD = strtoul(argv[2], 0, 10); Q = 1u << T; N = Q - 1;
    int runs = atoi(argv[3]); srand(atoi(argv[4])); if (argc >= 6) RHO = atof(argv[5]);
    EXPT = malloc(4 * Q); LOGT = malloc(4 * Q); CUBE = malloc(4 * Q); CHI = malloc(Q);
    /* element primitif */
    uint32_t g = 0;
    for (uint32_t c = 2; c < Q && !g; c++) { uint32_t a = 1, k; for (k = 1; k <= N; k++) { a = mulraw(a, c); if (a == 1) break; } if (k == N) g = c; }
    uint32_t a = 1; for (uint32_t i = 0; i < N; i++) { EXPT[i] = a; LOGT[a] = i; a = mulraw(a, g); }
    for (uint32_t x = 1; x < Q; x++) { CUBE[x] = mul(x, mul(x, x)); CHI[x] = LOGT[x] % 3; }
    CUBE[0] = 0; CHI[0] = 0;
    IN = malloc(3 * Q); COV = malloc(sizeof(int) * 3 * Q); COVV = malloc(sizeof(int) * Q);
    int best = 1000;
    for (int run = 0; run < runs; run++) {
        memset(IN, 0, 3 * Q); memset(COV, 0, sizeof(int) * 3 * Q); memset(COVV, 0, sizeof(int) * Q); NOM = 0;
        int viol = 0; add_h(1, 0, 1, &viol); IN[1 * 3 + 0] = 1; OM[NOM][0] = 1; OM[NOM][1] = 0; NOM++;
        while (uncovered() > 0 && NOM < 40) {
            long bg = -1; uint32_t bl = 0; int bi = 0, ties = 0;
            static long *SC = 0; if (!SC) SC = malloc(sizeof(long) * 3 * Q);
            for (uint32_t l = 1; l < Q; l++) for (int i = 0; i < 3; i++) {
                SC[l * 3 + i] = -1;
                if (IN[l * 3 + i] || COV[i * Q + l]) continue;      /* deja present, ou deja couvert : interdit (cap) */
                int v = 0; long gh = add_h(l, i, 0, &v); if (v) continue;
                long gv = add_v(l, i, 0), gsc = gh + gv + 1;   /* +1 : le point lui-meme cesse d etre non couvert */
                SC[l * 3 + i] = gsc; if (gsc > bg) bg = gsc;
            }
            long thr = (long)(bg * (1.0 - RHO));         /* choix aleatoire parmi les quasi-meilleurs */
            for (uint32_t l = 1; l < Q; l++) for (int i = 0; i < 3; i++)
                if (SC[l * 3 + i] >= thr && SC[l * 3 + i] > 0 && rand() % (++ties) == 0) { bl = l; bi = i; }
            if (bg <= 0) break;
            int v = 0; add_h(bl, bi, 1, &v); add_v(bl, bi, 1);
            IN[bl * 3 + bi] = 1; OM[NOM][0] = bl; OM[NOM][1] = bi; NOM++;
        }
        long u = uncovered();
        printf("essai %d : |Omega| = %d, non couverts = %ld", run, NOM, u);
        if (u == 0) {
            printf(" -> COMPLET ; Omega =");
            for (int k = 0; k < NOM; k++) printf(" (%u,%d)", OM[k][0], OM[k][1]);
            printf("\n");
            int ok = brute();
            if (ok && NOM < best) best = NOM;
        } else {
            printf(" (bloque) ; restants :");
            int shown = 0;
            for (int j = 0; j < 3; j++) for (uint32_t c = 0; c < Q; c++) if (!COV[j * Q + c] && !IN[c * 3 + j] && shown++ < 4) printf(" (classe %d, c=%u)", j, c);
            for (uint32_t v = 1; v < Q; v++) if (!COVV[v] && shown++ < 4) printf(" (vertical v=%u)", v);
            printf("\n");
        }
    }
    printf("t=%d : meilleur |Omega| verifie = %d unites de (2^t-1)/3 ; rapport 27/|Omega|^3 = %.5f (famille GPT : 0.00800)\n",
           T, best, best < 1000 ? 27.0 / ((double)best * best * best) : 0.0);
    return 0;
}
