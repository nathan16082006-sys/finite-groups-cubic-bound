# Certification Lean 4 — phase 6

## Versions épinglées

| Élément | Valeur |
|---|---|
| Lean | 4.19.0, commit `6caaee842e94` (`lean-toolchain`) |
| Mathlib | `c44e0c8ee63ca166450922a373c7409c5d26b00b` (`lakefile.toml`, `lake-manifest.json`) |
| Dépendances transitives | identiques au manifeste de phase 4A (comparaison dans la session : `MANIFEST_SAME`) |
| lean4checker | tag `v4.19.0`, commit `e11f65c651edd58d68ba260015d2bfde5102cd7f` (compilé hors du projet) |

Les sources de phase 4A (`Phase4A/*.lean`, `Phase4A.lean`) sont copiées **sans modification** ;
elles recompilent avec les mêmes dépendances axiomatiques que dans les journaux de phase 4A.

## Règles respectées

* aucun `sorry`, `admit`, `native_decide`, `axiom` dans `Asymp/` ni `Phase4A/`
  (recherche textuelle ; et `#print axioms` ne montre ni `sorryAx` ni `Lean.ofReduceBool`) ;
* les calculs finis sont vérifiés par `decide +kernel` : la proposition booléenne est réduite par le
  **noyau** (arithmétique `Nat` à grands entiers intégrée au noyau), sans axiome supplémentaire ;
* aucune vérification exhaustive de paires : les certificats sont algébriques (voir ci-dessous).

## Axiomes

`Asymp/AxiomCheck.lean` imprime les dépendances de 43 déclarations (journal : `../logs/build.log`).
Toutes sont incluses dans `[propext, Classical.choice, Quot.sound]` ; la structure de groupe
abstraite n'utilise que `[propext, Quot.sound]`.

## Rejeu indépendant (lean4checker)

lean4checker recharge chaque module compilé et soumet toutes ses déclarations à un noyau neuf,
y compris les preuves `decide +kernel` des certificats (d'où les 30–42 s des graines).

```bash
lake env /chemin/vers/lean4checker/.lake/build/bin/lean4checker Asymp.Seeds.Seed16
```

Résultat (`../logs/lean4checker.log`) : code de sortie 0 pour les 21 modules
(`Phase4A.*`, `Asymp.*`, données et graines). Le premier passage sur le module racine `Asymp`
(qui ne déclare rien) a été tué par le manque de mémoire du conteneur après 20 rejeux successifs ;
relancé seul, il passe (87 s).

Vérificateur de types *réellement distinct* (nanoda, Rust) : **non effectué**. Voir `../REPRISE.md`,
point O1.

## Le vérificateur de graines et sa justification formelle

| Composant | Calcul (sur `ℕ`) | Théorème de correction |
|---|---|---|
| codage `enc n = Σ bit_i(n) X^i` | — | `coeff_enc`, `enc_injective`, `enc_surjective`, `enc_of_monic` |
| addition | `a ^^^ b` | `enc_xor`, `elt_xor` |
| produit sans retenue | `clmul` | `enc_clmul` (+ borne `clmul_lt`) |
| réduction modulo `P` | `pmod` | `dvd_enc_pmod`, `pmod_lt`, `pmod_eq_zero_of_dvd` |
| irréductibilité de `P` | `trialDiv` (tous les unitaires de degré `1..s/2`) | `irreducible_of_trialDiv` (via `Monic.irreducible_iff_lt_natDegree_lt`) |
| multiplication dans `K = F₂[X]/(P)` | `mul` | `elt_mul`, `mul_lt`, `elt_injective` |
| trace | `trace` | `elt_trace` |
| puissance (caractère cubique) | `pow` | `elt_pow` |
| Frobenius dans `K[X]/(P̃)` | `frobStep`, `frobIter` | `ev_frobStep`, `ev_frobIter` |
| absence de racine d'une cubique | `CubicCert.check` | `cubic_sound` (Frobenius `a^(2^s) = a` + identité de Bézout) |
| graine complète | `SeedCert.checkModulus/D/T/I/V` | `SeedCert.sound : … → Seed K s Λ` |

Le générateur `../scripts/gen_certs.py` n'est **pas** dans la base de confiance : il ne fait que
proposer les données (inverses, coefficients de Bézout, résultats intermédiaires), que le noyau
revérifie. Contrôles négatifs (certificats corrompus rejetés) : `../logs/negative_controls.log`.

## Frontière de confiance

Font foi : le noyau de Lean 4.19.0 (avec son extension `Nat`), les définitions de Mathlib utilisées
dans les énoncés (`Group`, `Fintype.card`, `Finset`, `AdjoinRoot`, `GaloisField`, `Filter.limsup`,
`Real.rpow`) et les définitions `Phase4A.ProductFree`, `Phase4A.LocallyMaximal`. Les énoncés
imprimés par Lean sont dans `../logs/statements.log`. `N` est défini sur les groupes de l'univers
`Type` (tout groupe fini y a une copie isomorphe ; ce fait n'est pas formalisé ici).

## Reproduction

```bash
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update && lake exe cache get && lake build
```
