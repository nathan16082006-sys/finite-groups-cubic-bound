# Reconstitution intégrale de la démonstration (audit Claude, phase 5B)

*Programme groupes finis, 30 novembre 2026. Reconstitution faite sans supposer la validité du
dossier GPT : chaque énoncé est redémontré ici, avec mes propres notations quand elles diffèrent.
Convention C1 : S est sans produit si aucun a, b, c ∈ S (non nécessairement distincts) ne vérifie
ab = c ; LMPFS = sans produit et maximal pour l'inclusion. N(k) = sup des ordres des groupes finis
possédant un LMPFS de cardinal k.*

Notations. t pair, q = 2^t, F = GF(q), Tr = Tr_{F/F₂}. Comme t est pair, Tr(1) = t·1 = 0 et
3 | q − 1. Pour Λ ⊂ F* fini :
Q_λ = {(x, λx³) : x ∈ F*}, C(Λ) = ⋃_{λ∈Λ} Q_λ ⊂ F² ≅ F₂^{2t}, et pour λ, μ ∈ F*,
V_{λ,μ} = {λa³ + μ(1+a)³ : a ∈ F ∖ {0,1}}.

---

## 1. Caps et complétude (lemme 0)

Un *cap* de F₂^n est une partie C ⊂ F₂^n ∖ {0} sans trois points distincts de somme nulle ; il
est *complet* s'il n'est contenu dans aucun cap strictement plus grand.

**Lemme 0.** (a) C ⊂ F₂^n ∖ {0} est un cap ⟺ aucun point de C n'est somme de deux points
distincts de C ⟺ C ∩ (C + C) = ∅ (où C + C inclut les sommes p + p = 0).
(b) Un cap C est complet ⟺ tout vecteur non nul hors de C est somme de deux points (distincts)
de C.

*Preuve.* (a) p + p' = p'' avec p ≠ p' force p'' ∉ {p, p'} (sinon l'autre serait nul) ; les
sommes p + p valent 0 ∉ C. (b) Ajouter v ∉ C ∪ {0} ne crée un triplet de somme nulle que s'il
contient v, i.e. v = p + p' avec p ≠ p' dans C. ∎

## 2. Critère cyclotomique et symétrie (lemmes 1–2)

**Lemme 1 (sommes de deux points).** Soient p = (x, λx³), p' = (y, μy³) dans C(Λ), p ≠ p'.
(i) Si x = y, alors λ ≠ μ et p + p' = (0, (λ+μ)x³).
(ii) Si x ≠ y, posons u = x + y ≠ 0 et a = x/u ∉ {0,1} (alors y/u = 1 + a) :
p + p' = (u, u³·(λa³ + μ(1+a)³)).
Réciproquement tout (u, u³c) avec c ∈ V_{λ,μ} est une telle somme.

*Preuve.* Calcul direct ; a ≠ 0 car x ≠ 0, a ≠ 1 car y ≠ 0. ∎

**Lemme 2 (critère).** (a) C(Λ) est un cap ⟺ Λ ∩ V_{λ,μ} = ∅ pour tous λ, μ ∈ Λ (couples
ordonnés, λ = μ permis). (b) Un cap C(Λ) est complet ⟺ (H) Λ ∪ ⋃_{λ,μ∈Λ} V_{λ,μ} = F et
(V) {(λ+μ)x³ : λ ≠ μ ∈ Λ, x ∈ F*} = F*.

*Preuve.* Par le lemme 1, une somme de deux points distincts a une première coordonnée nulle
(cas (i)) ou non nulle (cas (ii)) ; C(Λ) ne contient aucun point de première coordonnée nulle. Un
point (u, u³c), u ≠ 0, est dans C(Λ) ssi c ∈ Λ, et est une somme ssi c ∈ ⋃ V_{λ,μ}. On applique le
lemme 0. ∎

**Lemme 3 (symétrie).** Pour λ, μ, ν ∈ F*, la relation R(λ, μ, ν) : « ν ∈ V_{λ,μ} » équivaut à
l'existence de x, y, z ∈ F* avec x + y + z = 0 et λx³ + μy³ + νz³ = 0. Elle est donc invariante
par toute permutation de (λ, μ, ν).

*Preuve.* Si ν = λa³ + μ(1+a)³, a ∉ {0,1}, prendre (x, y, z) = (a, 1+a, 1). Réciproquement, de
x + y + z = 0 avec x, y, z non nuls on tire z = x + y ≠ 0, puis a = x/z ∉ {0,1}, 1 + a = y/z et
λa³ + μ(1+a)³ = ν après division par z³. La condition finale est symétrique dans les couples
(λ, x), (μ, y), (ν, z). ∎

Conséquences pour le cap (t pair) :
* λ = μ = ν : λ(a³ + (1+a)³) = λ(1 + a + a²) = λ ⟺ a² + a = 0 ⟺ a ∈ {0,1} : jamais.
* deux égaux : par symétrie on peut supposer λ = μ ≠ ν ; R ⟺ a² + a = 1 + ν/λ a une solution
  hors {0,1} ⟺ Tr(1 + ν/λ) = 0 et ν ≠ λ ⟺ Tr(ν/λ) = 0. Le multi-ensemble {λ, λ, ν} est distinct
  de {ν, ν, λ} : le cap exige donc **Tr(ν/λ) = 1 pour tout couple ordonné λ ≠ ν** — c'est (T).
  (On utilise : a ↦ a² + a est F₂-linéaire de noyau {0,1}, d'image de cardinal q/2 contenue dans
  ker Tr par Tr(a²) = Tr(a) ; Tr ≠ 0 car c'est un polynôme de degré q/2 < q ; donc
  image = ker Tr.)
* tous distincts : R(λ, μ, ν) ⟺ P_{λμν}(X) = (λ+μ)X³ + μX² + μX + (μ+ν) a une racine hors
  {0,1} ; or P(0) = μ + ν ≠ 0 et P(1) = λ + ν ≠ 0, donc ⟺ P a une racine dans F. Par le
  lemme 3, il suffit de tester un ordre par triplet non ordonné.

**Classes de cubes.** F* étant cyclique d'ordre q − 1 ≡ 0 (mod 3), les cubes forment un
sous-groupe d'indice 3 ; {(λ+μ)x³ : x ∈ F*} est la classe de λ + μ. (V) ⟺ les λ + μ (λ ≠ μ)
rencontrent les trois classes.

## 3. Lemme de couverture par dépendance réciproque (lemme 4)

**Lemme 4.** Si |Λ| est impair et Σ_{λ∈Λ} 1/λ = 0 (D), alors pour tout c ∈ F ∖ Λ il existe
λ ∈ Λ avec c ∈ V_{λ,λ}. En particulier (H) est vraie.

*Preuve.* c ∈ V_{λ,λ} ⟺ Tr(c/λ) = 0 et c ≠ λ (calcul ci-dessus, Tr(1) = 0). Si Tr(c/λ) = 1 pour
tout λ, alors |Λ| ≡ Σ_λ Tr(c/λ) = Tr(c·Σ 1/λ) = Tr(0) = 0 (mod 2), contradiction. ∎

**Corollaire 4' (structure).** Si C(Λ) est un cap (t pair), toute partie I ⊂ Λ non vide avec
Σ_{λ∈I} 1/λ = 0 vérifie I = Λ et |Λ| impair.
*Preuve.* Pour μ ∈ Λ : 0 = Tr(μ Σ_I 1/λ) = Σ_I Tr(μ/λ) = |I| − [μ ∈ I] (mod 2) par (T). Si |I|
est pair, aucun μ n'est dans I ; s'il est impair, tous y sont. ∎

**Obstruction de longueur 3.** Si λ, μ, ν ∈ F* distincts vérifient 1/λ + 1/μ + 1/ν = 0, alors
ν = λμ/(λ+μ) et a = μ/(λ+μ) ∉ {0,1} donne λa³ + μ(1+a)³ = λμ(λ² + μ²)/(λ+μ)³ = ν : le
triplet est interdit dans tout cap, en toute caractéristique 2 et tout degré. Avec |Λ| = 1
(1/λ ≠ 0) et |Λ| = 3 exclus, **|Λ| = 5 est le minimum pour le mécanisme (D)**. (Remarque
nouvelle : ν = λμ/(λ+μ) est exactement la valeur de c pour laquelle P_{λμc} a une racine
double — voir NOUVEAUX_RESULTATS.md, prop. B.)

## 4. Lemme de prolongement (lemme 5)

**Lemme 5.** Soient s pair, K = GF(2^s), Λ ⊂ K*, |Λ| impair, vérifiant (D), (T) dans K,
(I) P_{λμν} irréductible sur K pour tout triplet de coefficients distincts, (V) dans K. Pour tout
d ≥ 1 avec pgcd(d, 6) = 1, C(Λ) est un cap complet de F² où F = GF(2^{sd}) ⊃ K.

*Preuve.* sd est pair. (T) dans F : pour z ∈ K, Tr_F(z) = Tr_K(Tr_{F/K}(z)) = Tr_K(dz) =
d·Tr_K(z) = Tr_K(z) (d impair). Cas des triplets distincts : une racine a ∈ F de P (irréductible
de degré 3 sur K) engendrerait K(a) ⊂ F de degré 3 sur K, d'où 3 | d : exclu. Le cap suit du §2.
(H) : (D) reste vraie dans F et le lemme 4 s'applique. (V) : soit Q = 2^s ≡ 1 (mod 3). Pour
z ∈ K*, z^{(Q^d−1)/3} = (z^{(Q−1)/3})^{1+Q+⋯+Q^{d−1}} et 1 + Q + ⋯ + Q^{d−1} ≡ d (mod 3) ; comme
3 ∤ d, ω ↦ ω^d permute les racines cubiques de l'unité (qui sont dans K), donc trois classes
distinctes dans K restent trois classes distinctes dans F. ∎

Exactitude de pgcd(d, 6) = 1 pour un témoin donné : si d est pair, Tr_F(μ/λ) = d·Tr_K(μ/λ) = 0
et (T) échoue ; si 3 | d, chaque P irréductible se scinde dans F (et tous les éléments de K*
deviennent des cubes). Vérifié par machine pour les trois graines (d = 2, 3).

## 5. Passage au groupe (lemme 6)

**Lemme 6.** Sur G = F × F × F, (x, u, z)·(y, v, w) = (x + y, u + v + x∧y, z + w + xy²), où ∧ est
le « et » coordonnée par coordonnée dans une base F₂ fixée. Alors :
(a) G est un groupe d'ordre q³ ; (b) A = {0} × F² est central, élémentaire abélien ;
G/A ≅ (F, +) ; (c) (x, u, z)² = (0, x, x³), d'où exposant 4 ; (d) [G, G] ⊂ {0}×{0}×F (égalité vérifiée par
GAP pour t = 14 et 16), la classe est exactement 2 et Z(G) = A ; (e) si 1 ∈ Λ et C(Λ) est un cap complet, S = {0} × C(Λ) est un
LMPFS central de G, de cardinal |Λ|(q − 1).

*Preuve.* β(x, y) = (x∧y, xy²) est F₂-bilinéaire (le Frobenius est additif), d'où
l'associativité de la loi (x, α)(y, γ) = (x + y, α + γ + β(x, y)) ; neutre 0 ; inverse
(x, α + β(x, x)) ; β(0, ·) = β(·, 0) = 0 donne (b) ; β(x, x) = (x, x³) donne (c). Le commutateur
de (x, ·) et (y, ·) vaut (0, β(x,y) + β(y,x)) = (0, 0, xy(x + y)) (∧ est symétrique) : il est
non nul pour x = 1, y ∉ {0,1} ; (x, ·) est central ⟺ xy(x+y) = 0 ∀y ⟺ x = 0, d'où Z(G) = A.
(e) Produits dans A = sommes : S est sans produit car C(Λ) est un cap (s·s = 0 ∉ S). Pour g ∉ S :
g = 1 donne 1·1 = 1 ; g ∈ A ∖ (S ∪ {1}) est un produit s₁s₂ par complétude ; g ∉ A a une
première coordonnée x ≠ 0 et g·g = (0, x, x³) ∈ S car 1 ∈ Λ (convention C1 indispensable). ∎

## 6. Conclusion asymptotique

**Théorème (GPT, validé).** Pour toute graine (s, Λ) au sens du lemme 5 avec 1 ∈ Λ, |Λ| = 5,
et tout d premier à 6 : N(5(2^{sd} − 1)) ≥ 2^{3sd}.

Graines certifiées : s = 16, Λ = {1, 36402, 29318, 41058, 42575} (module 65581, GPT) ;
**s = 14**, Λ = {1, 4865, 5100, 6331, 13751} et Λ = {1, 786, 7486, 7490, 16076} (module 16427 =
X¹⁴+X⁵+X³+X+1, trouvées et certifiées dans cet audit). Le long de k = 5(q − 1),
N(k)/k³ ≥ q³/(125(q−1)³) > 1/125. Donc

  **limsup_{k→∞} N(k)/k³ ≥ 1/125** et **sup_k N(k)/k² = ∞**.

Avec le majorant N(k) ≤ 9k³ + 2k + 1 (phases 4A/5A, certifié Lean), on obtient
1/125 ≤ limsup N(k)/k³ ≤ 9 (et ≤ 27/8 avec le raffinement non formalisé) :
**log N(k)/log k a 3 pour limite supérieure**, l'exposant 3 est optimal. Rien n'est affirmé
pour liminf ni pour les k hors des suites 5(2^{14d} − 1), 5(2^{16d} − 1).
