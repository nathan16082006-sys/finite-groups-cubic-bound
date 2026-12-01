# Release-specific correspondence with Lean (1 December 2026)

Source of truth: `supplement/formalization/lean/Asymp/Main.lean`, `Asymp/AxiomCheck.lean`, `logs/statements.log`, and the imported definitions in `Phase4A/Theory.lean`. Paths relative to the supplement when distributed alone. Prefix `Asymp.` unless otherwise specified. The Phase 6 historical correspondence is also included. No new Lean execution in this editorial session.

| Manuscript | Declaration(s) | Scope |
|---|---|---|
| Introduction: C1 product-free, local maximality | `Phase4A.ProductFree`, `Phase4A.LocallyMaximal` | Finset; nonempty, all ordered pairs including equal factors, every product-free superset equals S. |
| §2 cap and cardinality | `isCap_iff_sumFree`, `isCompleteCap_iff`, `card_capSet`, `sumFree_capSet_iff_inV`, `rel_iff_inV` | Cap equivalences, normalisation and symmetry. The full converse from completeness to horizontal and vertical coverage is not separately formalised. |
| Lemma 3.1 | `exists_tr_zero_of_D`, `exists_diag_of_D`, `artin_schreier` | Even positive degree, odd Λ, 0 not in Λ, reciprocal sum zero; c outside Λ has same-orbit coverage. |
| Theorem 3.2 | `Seed`, `extension_complete`, `no_root_ext`, `tr_map_odd`, `cover_by_three_classes` | Field embedding supplied, cardinalities, coprime d; derives SumFree and Covers. Cube classes via root exclusion and coset counting rather than geometric series. |
| Proposition 4.1 | `GF2.irreducible_of_trialDiv`, `GF2.cubic_sound`, `GF2.SeedCert.sound`, `Seeds.seed14A`, `Seeds.seed14B`, `Seeds.seed16` | All three seeds; all 60 ordered distinct triples per seed, rather than ten unordered triples. Moduli 16427 and 65581. Kernel reductions check Boolean certificates. |
| Proposition 5.1 | `CExt.instGroup`, `CExt.card`, `CExt.ι_comm`, `CExt.sq_eq`, `CExt.locallyMaximal_of_cap`, `explicit_mul`, `explicit_sq`, `explicit_locallyMaximal`, `exists_group_of_cap` | Group law, finite order, central embedding and square law, LMPFS and cardinality. Centrality follows for the explicit lift, not a conjunct of exported existential statements. Exact class two, exponent four and full centre not separately certified. |
| Theorem 1.1 | `family_seed14A`, `family_seed14B`, `family_seed16` | ∀ d : ℕ, Nat.Coprime d 6 → ∃ (G : Type) (_ : Group G) (_ : Fintype G) (S : Finset G), Fintype.card G = 2^(3*s*d) ∧ S.card = 5*(2^(s*d)-1) ∧ Phase4A.LocallyMaximal S; s=14,14,16. d=0 excluded by coprimality. No explicit class/exponent/centrality conjunct. |
| §6, definition of N | `orders`, `N`, `orders_bdd`, `le_N`, `N_le` | Natural supremum (zero for empty set); groups in Type, universe zero. Transport from arbitrary universes and cyclic example of nonemptiness not separate formal theorems. |
| §6 lower bounds | `N_family14`, `N_family16`, `lmpfs_cube_ratio` | Lower bounds for each permitted d, arbitrarily large k with k³ < 125 |G|. |
| Corollary 1.2 / §6 upper bound | `Phase4A.universal_cubic`, `upper_bound`, `N_le`, `limsup_N_le` | N(k) ≤ 9k³+2k+1; upper limsup constant 9, not 27/8. |
| Corollary 1.2 lower limsup / exponent | `limsup_N_ge`, `exponent_three_optimal`, `exponent_three`, `N_not_quadratic` | Lower limsup 1/125; every real e<3 and real C has a counterexample to |G|≤C |S|^e; 12|S|³ upper bound; unbounded quadratic ratio. Log-ratio and inverse-exponent restatements are written consequences, not separate declarations. |
| §7 code proposition and three-parameter obstruction | — | Written proofs, no Lean certification. |
| Census, Theorem R, weighted 27/8 coefficient | — | Secondary results/Part I only, not formalised or required for main theorem. |

## Trust boundary

Lean 4.19.0, Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. `AxiomCheck.lean` prints 43 dependency lists, subsets of `propext`, `Classical.choice`, `Quot.sound`. Build and clean-directory reproduction successful in recorded Phase 6 logs. `lean4checker` (v4.19.0) is a separate executable replaying with the **Lean kernel**, not a distinct kernel implementation. Root module exit 137 in first run, exit 0 isolated. Nanoda attempted but not completed; no independent kernel check claimed. Negative controls use `#eval`, not proof evidence. The Python generator is untrusted; certificates are checked by `decide +kernel`. Current session compared files and logs, not rebuilt Lean.

No claim for all k, no liminf result, no optimality claim for 1/125, no priority claim, no human specialist review. The Part I written weighted theorem remains separate.
