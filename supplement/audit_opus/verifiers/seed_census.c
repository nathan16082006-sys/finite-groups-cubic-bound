/*
 * seed_census.c -- Phase 5B (Claude).  Recensement EXHAUSTIF des graines du
 * lemme de prolongement en degre s (pair) :
 *   Lambda = {1, l2, l3, l4, l5} subset GF(2^s)^*, |Lambda| = 5, avec
 *   (D) somme des 1/lambda = 0 ; (T) Tr(mu/lambda) = 1 pour lambda != mu ;
 *   (I) les 10 cubiques (l+m)X^3 + m X^2 + m X + (m+n) sans racine dans GF(2^s) ;
 *   (V) les l+m (l != m) rencontrent les trois classes de cubes.
 * Par le lemme de couverture (D) => |Lambda| impair et toute graine de taille 5
 * est un circuit ; 5 est le minimum (obstruction de longueur 3).
 *
 * Enumeration : l2 < l3 < l4 dans A = {x : Tr(x) = Tr(1/x) = 1}, conditions de
 * trace deux a deux, l5 = 1/(1 + 1/l2 + 1/l3 + 1/l4) impose, l5 > l4 (chaque
 * ensemble compte une fois).  Racines des cubiques : pgcd(P, X^(2^s) - X) via
 * X^(2^s) mod P (s elevations au carre).
 * Sortie : nombre d'ensembles contenant 1, nombre de classes sous l'action
 * Lambda -> Lambda/mu (mu dans Lambda) et Frobenius, et un representant par classe.
 *
 * Usage : seed_census s module [graine]   ex. seed_census 16 65581 1,36402,29318,41058,42575
 * Compilation : gcc -O3 -march=native -fopenmp -o seed_census seed_census.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int S; static uint32_t MOD, QQ, NN;
static uint32_t *EXPT, *LOGT; static uint8_t *TR;

static uint32_t mulraw(uint32_t a, uint32_t b) { uint32_t r = 0; while (b) { if (b & 1) r ^= a; b >>= 1; a <<= 1; if (a & QQ) a ^= MOD; } return r; }
static inline uint32_t mul(uint32_t a, uint32_t b) { if (!a || !b) return 0; uint32_t s = LOGT[a] + LOGT[b]; if (s >= NN) s -= NN; return EXPT[s]; }
static inline uint32_t inv(uint32_t a) { return EXPT[(NN - LOGT[a]) % NN]; }
static inline uint32_t dv(uint32_t a, uint32_t b) { return mul(a, inv(b)); }
static uint32_t pw(uint32_t a, uint64_t e) { uint32_t r = 1; while (e) { if (e & 1) r = mul(r, a); a = mul(a, a); e >>= 1; } return r; }

/* P = X^3 + c2 X^2 + c1 X + c0 (monique) : vrai si P a une racine dans GF(2^s) */
static int cubic_has_root(uint32_t c2, uint32_t c1, uint32_t c0) {
    /* r = X mod P, puis s carres ; P sans racine <=> pgcd(X^(2^s)-X, P) = 1.
       Pour un cube : racine <=> X^(2^s) != X mod P n'est pas suffisant ; on
       calcule le pgcd explicitement. */
    uint32_t r0 = 0, r1 = 1, r2 = 0;      /* X */
    for (int i = 0; i < S; i++) {
        /* (r0 + r1 X + r2 X^2)^2 = r0^2 + r1^2 X^2 + r2^2 X^4 */
        uint32_t a0 = mul(r0, r0), a2 = mul(r1, r1), a4 = mul(r2, r2), a3 = 0, a1 = 0;
        /* X^4 = X * X^3 = X (c2 X^2 + c1 X + c0) = c2 X^3 + c1 X^2 + c0 X */
        a3 ^= mul(a4, c2); a2 ^= mul(a4, c1); a1 ^= mul(a4, c0);
        /* X^3 = c2 X^2 + c1 X + c0 */
        a2 ^= mul(a3, c2); a1 ^= mul(a3, c1); a0 ^= mul(a3, c0);
        r0 = a0; r1 = a1; r2 = a2;
    }
    /* g = X^(2^s) - X mod P = r0 + (r1+1) X + r2 X^2 ; pgcd(P, g) */
    uint32_t g0 = r0, g1 = r1 ^ 1, g2 = r2;
    if (!g0 && !g1 && !g2) return 1;          /* P scinde totalement */
    /* pgcd de P (deg 3) et g (deg <= 2) : Euclide sur des polynomes de degre <= 3 */
    uint32_t A[4] = {c0, c1, c2, 1}, B[4] = {g0, g1, g2, 0};
    int da = 3, db = 2; while (db >= 0 && !B[db]) db--;
    while (db >= 0) {
        /* A <- A mod B */
        while (da >= db) {
            uint32_t f = dv(A[da], B[db]); int sh = da - db;
            for (int i = 0; i <= db; i++) A[i + sh] ^= mul(f, B[i]);
            while (da >= 0 && !A[da]) da--;
            if (da < 0) break;
        }
        uint32_t T4[4]; memcpy(T4, A, sizeof T4); memcpy(A, B, sizeof T4); memcpy(B, T4, sizeof T4);
        int t = da; da = db; db = t;
    }
    return da >= 1;   /* pgcd de degre >= 1 <=> racine */
}
/* triplet (l, m, n) distincts : (l+m)X^3 + m X^2 + m X + (m+n) a-t-il une racine ? */
static int trip_bad(uint32_t l, uint32_t m, uint32_t n) {
    uint32_t lead = l ^ m, il = inv(lead);
    return cubic_has_root(mul(m, il), mul(m, il), mul(m ^ n, il));
}
static int pair_ok(uint32_t l, uint32_t m) { return TR[dv(l, m)] && TR[dv(m, l)]; }
static int cmp5(const void *a, const void *b) { return memcmp(a, b, 20) < 0 ? -1 : memcmp(a, b, 20) > 0; }
static int cmpu(const void *a, const void *b) { uint32_t x = *(const uint32_t *)a, y = *(const uint32_t *)b; return (x > y) - (x < y); }

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: %s s module\n", argv[0]); return 2; }
    S = atoi(argv[1]); MOD = strtoul(argv[2], 0, 10); QQ = 1u << S; NN = QQ - 1;
    EXPT = malloc(4 * QQ); LOGT = malloc(4 * QQ); TR = malloc(QQ);
    uint32_t pf[32]; int npf = 0; { uint32_t n = NN; for (uint32_t d = 2; d * d <= n; d++) if (n % d == 0) { pf[npf++] = d; while (n % d == 0) n /= d; } if (n > 1) pf[npf++] = n; }
    uint32_t g = 0;
    for (uint32_t c = 2; c < QQ && !g; c++) {
        uint32_t r = 1, b = c; uint64_t e = NN; while (e) { if (e & 1) r = mulraw(r, b); b = mulraw(b, b); e >>= 1; }
        if (r != 1) continue; int ok = 1;
        for (int i = 0; i < npf && ok; i++) { r = 1; b = c; e = NN / pf[i]; while (e) { if (e & 1) r = mulraw(r, b); b = mulraw(b, b); e >>= 1; } if (r == 1) ok = 0; }
        if (ok) g = c;
    }
    if (!g) { printf("module non irreductible\n"); return 1; }
    uint32_t a = 1; for (uint32_t i = 0; i < NN; i++) { EXPT[i] = a; LOGT[a] = i; a = mulraw(a, g); }
    for (uint32_t x = 0; x < QQ; x++) { uint32_t t = 0, y = x; for (int i = 0; i < S; i++) { t ^= y; y = mulraw(y, y); } if (t > 1) { printf("trace hors F2\n"); return 1; } TR[x] = t; }
    if (TR[1] != 0) { printf("s impair : hors du cadre\n"); return 1; }
    if (argc >= 4 && !strcmp(argv[3], "selftest")) {   /* test du critere de racine contre l'evaluation directe */
        srand(12345); long long nt = 0, nerr = 0, nroot = 0;
        for (int rep = 0; rep < 20000; rep++) {
            uint32_t l = 1 + rand() % NN, m = 1 + rand() % NN, n = 1 + rand() % NN;
            if (l == m || m == n || l == n) continue;
            int direct = 0;
            for (uint32_t x = 0; x < QQ && !direct; x++) {
                uint32_t x3 = mul(x, mul(x, x));
                if ((mul(l ^ m, x3) ^ mul(m, mul(x, x)) ^ mul(m, x) ^ m ^ n) == 0) direct = 1;
            }
            nt++; nroot += direct; if (direct != trip_bad(l, m, n)) nerr++;
        }
        printf("selftest s=%d : %lld cubiques, %lld avec racine, %lld desaccord(s)\n", S, nt, nroot, nerr);
        return nerr != 0;
    }
    uint32_t *Aset = malloc(4 * QQ); int na = 0;
    for (uint32_t x = 2; x < QQ; x++) if (TR[x] && TR[inv(x)]) Aset[na++] = x;
    uint64_t E3 = NN / 3;
    long long count = 0, nclass = 0; uint32_t (*found)[5] = malloc(sizeof(uint32_t[5]) * 4000000);
    #pragma omp parallel for schedule(dynamic, 1)
    for (int i2 = 0; i2 < na; i2++) {
        uint32_t l2 = Aset[i2];
        for (int i3 = i2 + 1; i3 < na; i3++) {
            uint32_t l3 = Aset[i3];
            if (!pair_ok(l2, l3) || trip_bad(1, l2, l3)) continue;
            for (int i4 = i3 + 1; i4 < na; i4++) {
                uint32_t l4 = Aset[i4];
                if (!pair_ok(l2, l4) || !pair_ok(l3, l4)) continue;
                uint32_t s = 1 ^ inv(l2) ^ inv(l3) ^ inv(l4);
                if (!s) continue;
                uint32_t l5 = inv(s);
                if (l5 <= l4) continue;                  /* l5 maximal : chaque ensemble une fois */
                if (!TR[l5] || !TR[inv(l5)] || !pair_ok(l2, l5) || !pair_ok(l3, l5) || !pair_ok(l4, l5)) continue;
                uint32_t L[5] = {1, l2, l3, l4, l5}; int bad = 0;
                for (int x = 0; x < 5 && !bad; x++) for (int y = x + 1; y < 5 && !bad; y++) for (int z = y + 1; z < 5 && !bad; z++)
                    if (trip_bad(L[x], L[y], L[z])) bad = 1;
                if (bad) continue;
                uint32_t cls[3] = {0, 0, 0};
                for (int x = 0; x < 5; x++) for (int y = x + 1; y < 5; y++) { uint32_t c = pw(L[x] ^ L[y], E3); if (c == 1) cls[0] = 1; else if (!cls[1] || cls[1] == c) cls[1] = c; else cls[2] = c; }
                if (!(cls[0] && cls[1] && cls[2])) continue;
                #pragma omp critical
                { memcpy(found[count], L, sizeof L); count++; }
            }
        }
    }
    /* forme canonique de chaque graine : plus petit 5-uplet trie de l'orbite sous
       Lambda -> Lambda/mu (mu dans Lambda) et Frobenius ; classes = formes distinctes */
    uint32_t (*canon)[5] = malloc(sizeof(uint32_t[5]) * (count + 1));
    for (long long i = 0; i < count; i++) {
        uint32_t best[5]; int have = 0;
        for (int m = 0; m < 5; m++) for (int f = 0; f < S; f++) {
            uint32_t L[5]; for (int x = 0; x < 5; x++) { uint32_t v = dv(found[i][x], found[i][m]); for (int k = 0; k < f; k++) v = mul(v, v); L[x] = v; }
            qsort(L, 5, 4, cmpu);
            if (!have || memcmp(L, best, sizeof L) < 0) { memcpy(best, L, sizeof L); have = 1; }
        }
        memcpy(canon[i], best, sizeof best);
    }
    qsort(canon, count, sizeof(uint32_t[5]), cmp5);
    for (long long i = 0; i < count; i++) if (i == 0 || memcmp(canon[i], canon[i - 1], 20)) {
        nclass++;
        if (nclass <= 50) printf("classe %lld : Lambda = {%u,%u,%u,%u,%u}\n", nclass, canon[i][0], canon[i][1], canon[i][2], canon[i][3], canon[i][4]);
    }
    if (argc >= 4) {   /* graine a rechercher, ex. 1,36402,29318,41058,42575 */
        uint32_t G5[5]; int n = 0; for (char *t = strtok(argv[3], ","); t && n < 5; t = strtok(0, ",")) G5[n++] = strtoul(t, 0, 10);
        qsort(G5, 5, 4, cmpu); int hit = 0;
        for (long long i = 0; i < count; i++) { uint32_t L[5]; memcpy(L, found[i], 20); qsort(L, 5, 4, cmpu); if (!memcmp(L, G5, 20)) hit = 1; }
        printf("graine donnee %s dans le recensement\n", hit ? "PRESENTE" : "ABSENTE");
    }
    printf("s=%d module=%u : |A|=%d ; graines (ensembles contenant 1) = %lld ; classes (echelle x Frobenius) = %lld\n", S, MOD, na, count, nclass);
    return 0;
}
