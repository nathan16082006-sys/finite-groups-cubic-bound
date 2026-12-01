# Dependency map

The main lower construction is independent of every Part I result.

```mermaid
graph TD
  A[Binary cap and cyclotomic criterion II-01] --> B[Reciprocal coverage II-02]
  A --> C[Extension theorem II-03]
  B --> C
  D[Three finite seeds II-04: D T I V] --> E[Complete cap containing Q1]
  C --> E
  E --> F[Group lift II-05]
  F --> G[Main infinite family II-06]
  G --> H[Subsequence limsup II-07]
  H --> I[Sharp exponent II-08]
  J[Part I cubic upper bound I-10] --> I
  E --> K[Code II-09]
```

Each finite certificate supplies only D, T, I, V and the irreducibility of the modulus. The horizontal coverage at the seed is also directly checked, but is **redundant** for the general proof. The polynomial gcd test requires only the ten unordered distinct triples, justified by the symmetric three-variable formulation. Degree divisibility (2 and 3) is used for different constraints: parity of absolute trace; absence of roots of cubics; preservation of cube classes. The group proof uses the cap and the inclusion Q1, not the method of finding the cap. No use of C-cyc for all t, any probabilistic heuristic, GAP enumeration, or the weighted 27/8 upper bound.

The original two GPT implementations share the degree-16 seed, polynomial encoding, reduction criterion and standard finite-field facts; they differ in multiplication and root tests. The additional GPT coordination checker covers all three seeds using the reduced criterion. Claude's GAP and PARI programs check the conditions independently, including ordered triples and extension examples; Claude's C brute-force verifier checks complete caps by definition without the reduction. GAP additionally verifies a group presentation and square map. The original audit reconstructed the general proof independently of the GPT code. These historical computations are not Lean certificates. Phase 6 adds a separate kernel-checked certificate path: GF2Poly/GF2Field → SeedCert.sound → three Seeds → extension_complete → lmpfs_of_seed → family theorems. Main imports Phase4A.Theory for the upper bound only; the mathematical lower construction does not use it. See LEAN_CORRESPONDENCE.md.

The five-parameter census II-S1 and trace-linear rigidity II-S2 are separate optional results with no arrows into II-06, II-07, II-08 or II-09. The census is reported evidence, not a new replay. The corrected Weil argument is in `supplement/secondary_results/THEOREM_R_CORRECTED.md`; the original audit is historical evidence. The two families of seeds independently suffice for their respective degrees.
