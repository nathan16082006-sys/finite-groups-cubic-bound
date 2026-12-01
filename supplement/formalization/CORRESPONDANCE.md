# Correspondance manuscrit ↔ Lean

Référence : `provenance/phase5B_audit_claude/PREUVE_RECONSTITUEE.md` (reconstitution de la phase
5B, identique au fichier reçu). Préfixe des noms Lean : `Asymp.` (sauf mention).

## Conventions

| Manuscrit | Lean | Remarque |
|---|---|---|
| Sans produit (C1, facteurs égaux permis) | `Phase4A.ProductFree` | définition de phase 4A, reprise à l'identique |
| LMPFS (maximal pour l'inclusion) | `Phase4A.LocallyMaximal` | idem ; critère `Phase4A.maximality_criterion` |
| Cap (pas de zéro, pas de 3 points distincts de somme nulle) | `IsCap` | équivalent à `SumFree` en exposant 2 |
| Cap complet | `IsCompleteCap` | équivalent à `SumFree ∧ Covers` |
| `C(Λ) = {(x, λx³)}` | `capSet Λ` | `card_capSet : |C(Λ)| = |Λ|(q−1)` |
| `V_{λ,μ}` ; relation symétrique | `InV`, `Rel` | |
| `Tr_{F/F₂}` | `tr n` (`Σ_{k<n} z^(2^k)`) | définition élémentaire ; pas de recours à `Algebra.trace` |
| `N(k)` | `N k` | sup des ordres des groupes de `Type` (univers 0) ; `0` si aucun |

## Lemmes

| Manuscrit | Lean | Fichier | Statut |
|---|---|---|---|
| Lemme 0 (a) | `isCap_iff_sumFree` | `Cap.lean` | formalisé (⟺) |
| Lemme 0 (b) | `isCompleteCap_iff`, `isCompleteCap_of_sumFree_covers` | `Cap.lean` | formalisé (⟺) |
| Lemme 1 (sommes de deux points) | intégré aux preuves de `sumFree_capSet_iff` et `capSet_complete` | `Criterion.lean` | formalisé (sous forme utilisée) |
| Lemme 2, partie cap | `sumFree_capSet_iff`, `sumFree_capSet_iff_inV` | `Criterion.lean` | formalisé (⟺) |
| Lemme 2, partie complétude | `capSet_complete` (sens ⇐ : (H) via lemme 4, et (V)) | `Criterion.lean` | sens utile formalisé ; réciproque non formalisée (inutile) |
| Lemme 3 (symétrie) | `rel_iff_inV`, `Rel.swap12`, `Rel.swap23`, `Rel.swap13` | `Criterion.lean` | formalisé |
| Cas `λ = μ = ν` | `not_rel_self` | `Criterion.lean` | formalisé |
| Cas « deux égaux » ⟹ condition (T) | `tr_of_rel_two` | `Criterion.lean` | formalisé |
| Cas « tous distincts » ⟹ racine de `P_{λμν}` | `rel_iff_inV` + hypothèse (I) dans `capSet_complete` | `Criterion.lean` | formalisé |
| Trace : additivité, `Tr(z²)=Tr(z)`, valeurs `{0,1}`, `Tr(a²+a)=0`, `Tr(1)=0` (n pair) | `tr_add`, `tr_sum`, `tr_sq`, `tr_eq_zero_or_one`, `tr_artin`, `tr_one_of_even` | `Trace.lean` | formalisé |
| `a² + a = b` résoluble ⟺ `Tr b = 0` | `tr_artin` (⟹), `artin_schreier` (⟸, par comptage et borne sur les racines) | `Trace.lean` | formalisé |
| Lemme 4 (couverture par (D)) | `exists_tr_zero_of_D`, `exists_diag_of_D` | `Criterion.lean` | formalisé |
| Corollaire 4' (structure en circuit) | — | — | non formalisé (n'intervient pas dans le théorème) |
| Obstruction de longueur 3 | — | — | non formalisée (n'intervient pas) |
| Lemme 5 : (T) dans l'extension | `tr_mul_of_pow`, `tr_map_odd` | `Trace.lean` | formalisé |
| Lemme 5 : pas de racine des cubiques | `no_root_ext` (degré du polynôme minimal divise `[F:K]`, premier à 6) | `Extension.lean` | formalisé |
| Lemme 5 : (H) dans l'extension | (D) transportée par `φ` + `exists_diag_of_D` | `Extension.lean` | formalisé |
| Lemme 5 : trois classes de cubes | `not_cube_of_pow_ne`, `no_root_ext` appliqué à `bX³ − a`, `cover_by_three_classes` | `Extension.lean` | formalisé, **preuve différente** (voir ci-dessous) |
| Lemme 5 (énoncé) | `extension_complete` avec la structure d'hypothèses `Seed` | `Extension.lean` | formalisé |
| Lemme 6 (a) groupe d'ordre `q³` | `CExt.instGroup`, `CExt.card`, `explicit_mul`, `explicit_locallyMaximal` (ordre `|F|³`) | `CentralExt.lean`, `ExplicitGroup.lean` | formalisé |
| Lemme 6 (b) `A` central | `CExt.ι_comm`, `CExt.ι_mul` | `CentralExt.lean` | formalisé |
| Lemme 6 (c) carrés `(0, x, x³)` | `CExt.sq_eq`, `explicit_sq` | | formalisé |
| Lemme 6 (d) classe 2, `Z(G) = A` | `CExt.mul_comm_eq` (formule du commutateur) | `CentralExt.lean` | partiel (inutile pour le théorème) |
| Lemme 6 (e) LMPFS central de cardinal `|Λ|(q−1)` | `CExt.locallyMaximal_of_cap`, `explicit_locallyMaximal`, `lmpfs_of_seed` | | formalisé |
| Théorème (familles) | `family_seed14A`, `family_seed14B`, `family_seed16`, `family_of_cert` | `Main.lean` | formalisé |
| Conclusion asymptotique | `lmpfs_cube_ratio`, `lmpfs_not_quadratic`, `exponent_three_optimal`, `exponent_three`, `N_family14`, `N_family16`, `limsup_N_ge`, `limsup_N_le`, `N_not_quadratic` | `Main.lean` | formalisé |
| Majorant `N(k) ≤ 9k³ + 2k + 1` (phase 4A) | `Phase4A.universal_cubic` → `upper_bound`, `N_le` | `Phase4A/Theory.lean`, `Main.lean` | repris |

## Écart de preuve signalé : classes de cubes

Le manuscrit montre que trois classes distinctes de `K*/K*³` restent distinctes dans `F*/F*³` en
calculant `z^((Q^d−1)/3) = (z^((Q−1)/3))^{1+Q+⋯+Q^{d−1}}` et `1 + Q + ⋯ + Q^{d−1} ≡ d (mod 3)`.
La formalisation procède autrement, avec un seul outil commun à (I) :

1. `σ_i^M ≠ σ_j^M` (`M = (2^s−1)/3`) ⟹ `σ_i/σ_j` n'est pas un cube dans `K` (`not_cube_of_pow_ne`) ;
2. le polynôme `σ_j X³ − σ_i` sans racine dans `K` n'en a pas dans `F` (`no_root_ext`, `[F:K]`
   premier à 6) ;
3. quatre translatés deux à deux disjoints de `F*³`, chacun de cardinal `≥ (q−1)/3`, ne tiennent
   pas dans `F*` : tout `w ∈ F*` est dans la classe d'un `σ_i` (`cover_by_three_classes`).

Les deux preuves sont correctes ; la seconde évite l'arithmétique des sommes géométriques.

## Hypothèses explicites d'une graine (`Seed K s Λ`)

`|K| = 2^s`, `s` pair, `s > 0`, `0 ∉ Λ`, `|Λ|` impair, (D) `Σ 1/λ = 0`, (T) `tr s (ν/λ) = 1`
pour `λ ≠ ν`, (I) aucune racine `a ∈ K` de `λa³ + μ(1+a)³ = ν` pour `λ, μ, ν` deux à deux
distincts (les 60 triplets ordonnés), (V) trois sommes `λ_i + μ_i` de valeurs `σ^((2^s−1)/3)` deux à
deux distinctes. Le lemme de prolongement `extension_complete` est un théorème **sous ces
hypothèses**, indépendant des graines concrètes ; `SeedCert.sound` les produit à partir d'un
certificat vérifié par le noyau.
