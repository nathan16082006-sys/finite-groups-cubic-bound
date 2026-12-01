# Nouveaux résultats de la phase 5B (Claude)

*30 novembre 2026. Notations de PREUVE_RECONSTITUEE.md. Niveaux : [PREUVE] démontré ici ;
[CALCUL] certifié par machine (scripts et journaux cités) ; [CONJ] conjecture ou heuristique.
Aucun de ces résultats ne conditionne le théorème principal (GPT), qui est validé
indépendamment.*

---

## 1. Graines de degré 14 : seconde famille infinie [PREUVE + CALCUL]

**Proposition S14.** Soit K = GF(2^14) = F₂[θ]/(θ¹⁴ + θ⁵ + θ³ + θ + 1) (module 16427), entiers
codés en base θ. Les ensembles

  Λ_A = {1, 4865, 5100, 6331, 13751},   Λ_B = {1, 786, 7486, 7490, 16076}

vérifient (D), (T), (I), (V). Donc, pour tout d premier à 6, le groupe d'ordre 2^{42d} du lemme 6
possède un LMPFS central de cardinal 5(2^{14d} − 1) :

  **N(5(2^{14d} − 1)) ≥ 2^{42d}, pgcd(d, 6) = 1.**

*Preuve.* Lemme 5 de la reconstitution, appliqué aux deux graines. Hypothèses certifiées par trois
implémentations indépendantes : GAP (`verifiers/verify_gap.g`, journaux
`logs/verify_gap_t14_seedA.log`, `..._seedB.log` : (D), (T), 125 triplets ordonnés, 60 cubiques
irréductibles, 3 classes, groupe pc d'ordre 2^42, carrés des 16 383 classes), force brute par la
seule définition (`verifiers/brute2d.c`, `logs/brute2d.log` : 3 354 992 655 paires, cap
complet), PARI (`verifiers/run_ext.gp`, `logs/run_ext.log` : hypothèses vérifiées directement dans
GF(2^70) et GF(2^98), échecs attendus pour d = 2, 3). Les listes de points produites par GAP et par
le programme C sont identiques octet pour octet. ∎

Premier terme : k = 81 915, |G| = 2^42 (contre k = 327 675, |G| = 2^48 pour la graine GPT). Les
deux familles réunies couvrent t ∈ 14·D₆ ∪ 16·D₆ (D₆ = entiers premiers à 6).

**Proposition M (minimalité, [CALCUL]).** Il n'existe aucune graine de cardinal 5 en degré
s ∈ {6, 8, 10, 12} ; en degré 14 il y en a exactement 140 contenant 1, formant 2 classes sous
Λ ↦ Λ/μ (μ ∈ Λ) et Frobenius (Λ_A, Λ_B). Recensement exhaustif `verifiers/seed_census.c`
(critère de racine auto-testé contre l'évaluation directe sur 80 000 cubiques,
`logs/seed_census_selftest.log`). Pour s ≤ 4 il n'existe pas 5 éléments satisfaisant (T)
(|A| < 4). En degré 16 : **6 640 graines contenant 1, 86 classes**, dont celle de GPT (retrouvée
par le même recensement, `logs/seed_census.log`, 36 min CPU). Comme (D) force |Λ| impair et que |Λ| = 3 est exclu, **14 est le plus
petit degré où le mécanisme de GPT fonctionne**, et les familles « |Λ| = 5 » ne commencent pas
avant 2^42.

Heuristique de comptage [CONJ] : nombre attendu de graines contenant 1 ≈
(q³/24)·2^{−15}·3^{−10}·0,95 (15 conditions de trace indépendantes une fois (D) imposée, 10
cubiques, condition (V)) : ≈ 1,4 pour s = 12 (observé 0 ; les graines arrivent par orbites
d'environ 5s éléments, soit ≈ 0,02 classe attendue), ≈ 90 pour s = 14 (observé 140), ≈ 5 800
pour s = 16 (observé 6 640). L'accord est bon. La croissance en 2^{3s} suggère des graines pour **tout s pair ≥ 14** (conjecture
C-graine), ce qui donnerait k = 5(2^t − 1) pour tout t pair ≥ 14 ; une preuve demanderait un
argument de type Lang–Weil/Chebotarev sur la variété à 3 paramètres (λ₂, λ₃, λ₄), non fait ici.
Conformément à la consigne, aucune recherche n'a été lancée au-delà de s = 16.

## 2. Critère de Berlekamp pour les cubiques du critère [PREUVE + CALCUL]

Pour λ ≠ μ dans F*, posons w = λμ/(λ+μ) (ainsi 1/w = 1/λ + 1/μ) et, pour c ≠ w,
θ_{λμ}(c) = w³/((λ+μ)(c+w)²).

**Proposition B.** (t pair.) Soit c ∈ F ∖ {λ, μ}. Le polynôme
P(X) = (λ+μ)X³ + μX² + μX + (μ + c) (dont les racines sont les a ∉ {0,1} avec
λa³ + μ(1+a)³ = c) vérifie :
(a) si c = w, P a une racine double dans F, donc w ∈ V_{λ,μ} ;
(b) si c ≠ w, P a exactement une racine dans F ⟺ Tr(θ_{λμ}(c)) = 1 ; sinon il en a 0 ou 3.

*Preuve.* Avec α = μ/(λ+μ), γ = (μ+c)/(λ+μ), P/(λ+μ) = X³ + αX² + αX + γ ; X = Y + α donne
Y³ + b'Y + c' avec b' = α² + α = λμ/(λ+μ)² ≠ 0 et c' = α² + γ = (c + w)/(λ+μ). (a) c' = 0 :
Y(Y² + b') a la racine double √b'. (b) Y = √b'·Z donne Z³ + Z + e, e = c'/b'^{3/2} ≠ 0. Par le
critère classique (Berlekamp–Rumsey–Solomon 1967 ; Williams 1975), Z³ + Z + e a exactement une
racine dans GF(2^t) ssi Tr(1/e) ≠ Tr(1) = 0. Or Tr(1/e) = Tr(1/e²) = Tr(b'³/c'²) et
b'³/c'² = (λμ)³/((λ+μ)⁴(c+w)²) = θ_{λμ}(c). ∎

Contrôle machine : 5 000 cubiques aléatoires de GF(2^16) et GF(2^80) (`verifiers/verify_pari.gp`).
**Conséquence** : l'obstruction de longueur 3 de GPT est exactement le lieu discriminant
(c = w = racine double) ; elle est donc intrinsèque.

## 3. Rigidité : tout mécanisme de couverture « trace-linéaire » est (D) [PREUVE]

Les conditions de couverture d'un c ∉ Λ qui s'expriment par une trace sont : diagonales,
« Tr(c/λ) = 0 ⟹ c ∈ V_{λ,λ} » ; hors diagonale, « Tr(θ_π(c)) = 1 ⟹ c ∈ V_π » (prop. B,
π = {λ, μ}). Appelons **certificat trace-linéaire** pour Λ dans F un triplet (I, J, e), I ⊂ Λ,
J ⊂ {paires de Λ}, e ∈ F₂, tel que e ≢ |I| (mod 2) et

  Σ_{λ∈I} Tr(c/λ) + Σ_{π∈J} Tr(θ_π(c)) = e  pour tout c ∈ F ∖ E,  E = Λ ∪ {w_π : π ∈ J}.

Un tel certificat prouve (H) : si tous les Tr(c/λ), λ ∈ I, valent 1, la somme sur J vaut 1, donc
un θ_π a une trace 1 et la prop. B fournit une racine (et c = w_π ∈ V_π directement).
(D) avec |Λ| impair est le certificat (Λ, ∅, 0).

**Théorème R.** Soient t pair, Λ ⊂ GF(2^t)*, |Λ| = L, et 2^t ≥ 16(L² + 1)². Si (I, J, e) est un
certificat trace-linéaire, alors Σ_{λ∈I} 1/λ = 0, |I| est impair, e = 0, et la partie J est inerte
(Σ_{π∈J} Tr θ_π ≡ 0 hors de E). Si de plus C(Λ) est un cap, I = Λ : **(D) est vraie et |Λ| est
impair ≥ 5**.

*Preuve.* Soit κ_π = (w_π³/(λ+μ))^{1/2} (le Frobenius est bijectif). Comme Tr(z²) = Tr(z),
Tr θ_π(c) = Tr(κ_π/(c + w_π)), donc la somme vaut Tr h(c) avec
h(X) = A·X + Σ_w K_w/(X + w), A = Σ_I 1/λ, K_w = Σ_{π∈J, w_π = w} κ_π.
Supposons h ≠ 0. Tous ses pôles (∞ si A ≠ 0, les w avec K_w ≠ 0) sont simples, en nombre
r ≤ 1 + |J| ≤ L². Un pôle d'ordre impair empêche h d'être de la forme g² + g + const (les pôles de
g² + g sont d'ordre pair), donc la courbe d'Artin–Schreier y² + y = h(x) est absolument
irréductible de genre r − 1 (Stichtenoth, Algebraic Function Fields and Codes, prop. 3.7.8) et la
borne de Weil donne |Σ_{c non pôle} (−1)^{Tr h(c)}| ≤ (2r − 2)·2^{t/2}. Mais Tr h(c) = e sur
F ∖ E, d'où |Σ| ≥ 2^t − 2|E| − r ≥ 2^t − 3L² (|E| ≤ L(L+1)/2 ≤ L²). Avec √q ≥ 4(L² + 1) :
q ≥ 4(L²+1)√q > 2L²√q + 3L², contradiction. Donc h = 0 : A = 0, tous les K_w sont nuls, Tr h ≡ 0,
e = 0 et |I| ≢ e est impair. Le cas cap découle du corollaire 4'. ∎

**Lecture.** Les conditions « une racine » hors diagonale ne peuvent jamais servir dans une
couverture garantie par traces : leurs pôles simples aux points w_π les rendent indépendantes de
tout le reste (au sens d'Artin–Schreier). Toute amélioration de |Λ| = 5 (donc du coefficient
1/125) dans le cadre cyclotomique à orbites complètes doit exploiter le cas « trois racines »
(Frobenius trivial) ou des caractères non additifs (cubiques), ce qui relève de Chebotarev et
n'offre aucune identité exacte connue.

## 4. Non-prolongement sans (D) [CALCUL ; CONJ pour l'énoncé général]

Pour les caps cyclotomiques complets de la phase 3A sans relation (D) — t = 8 (|Λ| = 3), t = 10
(|Λ| = 3 et 4), t = 12 (|Λ| = 4), t = 14 (|Λ| = 4) — on exhibe dans GF(2^{5t}) un c explicite tel
que (1, c) n'est ni dans C(Λ) ni somme de deux de ses points : c ∉ Λ, Tr(c/λ) = 1 ∀λ et
λa³ + μ(1+a)³ = c sans solution pour tout couple ordonné λ ≠ μ (`verifiers/run_ext.gp`,
`logs/run_ext.log`, polynômes de c imprimés). **La complétude dans le corps de base ne se prolonge
pas** en degré 5, contrairement aux trois graines (D).

[CONJ] Pour Λ ⊂ K fixé sans (D) (inverses F₂-libres), la proportion des c non couverts dans
GF(2^{sd}) tend vers 2^{−L}·Prob(L(L−1)/2 cubiques irréductibles) > 0 (Chebotarev pour les
corps de fonctions, si le revêtement composé a le groupe de Galois produit attendu — les
résolvantes quadratiques ont des pôles distincts w_π, ce qui rend l'indépendance plausible). Le
théorème R en est la partie « linéaire » démontrée.

## 5. Piste « carré 3-pour-1 » pour le coefficient [PREUVE de la réduction ; CALCUL exploratoire]

**Proposition T.** Sur G' = F³, (x, u, z)(y, v, w) = (x + y, u + v + xy², z + w + xy⁸) est un groupe
d'ordre q³, de centre contenant A = {0}×F², avec (x, u, z)² = (0, x³, x⁹). Si S ⊂ F² ∖ {0} est un
cap complet contenant {(y, y³) : y ∈ F*³}, alors {0} × S est un LMPFS de G'.
*Preuve.* β(x, y) = (xy², xy⁸) est F₂-bilinéaire et β(x, x) = (x³, x⁹) ; on conclut comme au
lemme 6 (y = x³ parcourt les cubes non nuls). ∎

Pour t pair, F*³ est d'indice 3 : le cap n'a plus à contenir que le tiers de Q₁. Pour S réunion de
« sous-orbites » {(x, λx³) : χ(x) = i} (χ = classe modulo les cubes), de |Ω| sous-orbites, on
obtient |G'|/k³ → 27/|Ω|³ ; la famille GPT correspond à |Ω| = 15 (1/125), le comptage impose
|Ω| ≥ 5 (27/125 serait la limite de cette piste). Expérience gloutonne (`verifiers/suborbit_greedy.c`,
`logs/suborbit_greedy.log`, re-vérifiée par force brute) : meilleur |Ω| = 9 à t = 8 et 11 à t = 10,
**pas mieux que les orbites complètes** (|Λ| = 3, soit 9 unités). Le lemme de couverture perd sa
linéarité (il faut contrôler le caractère cubique des racines de a² + a = e), et aucun mécanisme
exact n'est connu. Piste ouverte, non concluante.

**Borne de cadre (remarque).** Pour toute construction « cap central » (A ≅ W, G/A ≅ V, carrés
dans S), le comptage d'un cap complet (|S|(|S|+1)/2 ≥ |W| − 1) donne
|G|/|S|³ ≤ (|V|/|S|)(1/2 + o(1)) : dépasser 1/125 exige |V| ≳ |S|/62, et la famille GPT a
|V|/|S| ≈ 1/5. Les marges d'amélioration sont donc du côté d'un cap plus petit (|S|/|V| < 5),
pas du côté du groupe.
