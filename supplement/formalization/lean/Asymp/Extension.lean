import Asymp.Criterion
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.ComputeDegree

/-!
# Priority 2 — the extension lemma (Lemma 5)

Let `K ⊆ F` be finite fields of characteristic 2 (an injective ring morphism `φ : K →+* F`),
`|K| = 2^s` with `s` even and `|F| = 2^(s d)` with `gcd(d, 6) = 1`.  A *seed* is a set
`Λ ⊆ K*` satisfying, in `K`,

* (D) `|Λ|` odd and `Σ_{λ∈Λ} 1/λ = 0`;
* (T) `Tr_K(ν/λ) = 1` for all `λ ≠ ν` in `Λ`;
* (I) for pairwise distinct `λ, μ, ν ∈ Λ` the cubic `λa³ + μ(1+a)³ = ν` has no root `a ∈ K`;
* (V) three sums `σ_i = λ_i + μ_i` (`λ_i ≠ μ_i ∈ Λ`) with pairwise distinct `σ_i^((2^s-1)/3)`.

`extension_complete`: `C(φ(Λ))` is a sum-free covering set (= complete cap) of `F × F`.

Ingredients proven here:
* `no_root_ext` : a polynomial of degree ≤ 3 over `K` without root in `K` has no root in `F`
  (minimal polynomial degree divides `d`, which is prime to 6);
* `tr` in the extension: `Tr_F(φ z) = φ(Tr_K z)` (`d` odd), `Tr_F(1) = 0`;
* cube classes: three elements of `K*` in distinct cube classes of `K` stay in distinct cube
  classes of `F` (by `no_root_ext` applied to `X³ - z`), and then every `w ∈ F*` lies in one of
  them (counting with disjoint translates of the group of cubes).
-/

set_option linter.unusedSectionVars false

namespace Asymp

open Finset Polynomial

/-! ### Roots of small-degree polynomials in an extension of degree prime to 6 -/

section NoRoot

variable {K F : Type*} [Field K] [Field F] [Fintype K] [Fintype F] [Algebra K F]

lemma finrank_eq_of_card {d : ℕ} (h : Fintype.card F = Fintype.card K ^ d) :
    Module.finrank K F = d := by
  have h1 := Module.card_eq_pow_finrank (K := K) (V := F)
  rw [h] at h1
  have h2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  exact (Nat.pow_right_injective h2 h1).symm

/-- A polynomial of degree `≤ 3` over `K` with no root in `K` has no root in `F` when
`[F : K]` is prime to 6. -/
theorem no_root_ext {d : ℕ} (h : Fintype.card F = Fintype.card K ^ d) (hd2 : ¬ 2 ∣ d)
    (hd3 : ¬ 3 ∣ d) {P : K[X]} (hP : P ≠ 0) (hdeg : P.natDegree ≤ 3)
    (hK : ∀ b : K, P.eval b ≠ 0) (a : F) : aeval a P ≠ 0 := by
  intro ha
  have hint : IsIntegral K a := IsIntegral.of_finite K a
  have hdvd : minpoly K a ∣ P := minpoly.dvd K a ha
  have hle : (minpoly K a).natDegree ≤ 3 := (natDegree_le_of_dvd hdvd hP).trans hdeg
  have hpos : 0 < (minpoly K a).natDegree := minpoly.natDegree_pos hint
  have hdiv : (minpoly K a).natDegree ∣ d := by
    rw [← finrank_eq_of_card h]; exact minpoly.degree_dvd hint
  have hone : (minpoly K a).natDegree = 1 := by
    interval_cases hk : (minpoly K a).natDegree
    · rfl
    · exact absurd hdiv hd2
    · exact absurd hdiv hd3
  obtain ⟨b, hb⟩ := minpoly.natDegree_eq_one_iff.1 hone
  apply hK b
  apply (algebraMap K F).injective
  have := aeval_algebraMap_apply_eq_algebraMap_eval (A := F) b P
  rw [hb, ha] at this
  rw [map_zero]; exact this.symm

end NoRoot

/-! ### Cube classes -/

section Cubes

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The set of nonzero cubes. -/
def cubes (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset F :=
  (univ.filter fun x : F => x ≠ 0).image fun x => x ^ 3

lemma mem_cubes {y : F} : y ∈ cubes F ↔ ∃ x : F, x ≠ 0 ∧ x ^ 3 = y := by
  simp [cubes]

lemma card_cubes : Fintype.card F - 1 ≤ 3 * (cubes F).card := by
  have h := card_le_mul_card_image (f := fun x : F => x ^ 3) (univ.filter fun x : F => x ≠ 0) 3 ?_
  · rw [filter_ne' univ (0 : F), card_erase_of_mem (mem_univ _), card_univ] at h
    rw [cubes, filter_ne' univ (0 : F)]
    exact h
  · intro c _
    calc (filter (fun a => a ^ 3 = c) (filter (fun x => x ≠ 0) univ)).card
        ≤ (nthRoots 3 c).toFinset.card := by
          apply card_le_card
          intro a ha
          simp only [mem_filter, mem_univ, true_and] at ha
          rw [Multiset.mem_toFinset, mem_nthRoots (by norm_num)]
          exact ha.2
      _ ≤ Multiset.card (nthRoots 3 c) := Multiset.toFinset_card_le _
      _ ≤ 3 := card_nthRoots 3 c

/-- The translate `a · (F*)³`. -/
def coset (a : F) : Finset F := (cubes F).image (a * ·)

lemma card_coset {a : F} (ha : a ≠ 0) : (coset a).card = (cubes F).card :=
  card_image_of_injective _ (mul_right_injective₀ ha)

lemma coset_subset {a : F} (ha : a ≠ 0) : coset a ⊆ univ.erase 0 := by
  intro y hy
  obtain ⟨c, hc, rfl⟩ := mem_image.1 hy
  obtain ⟨x, hx, rfl⟩ := mem_cubes.1 hc
  exact mem_erase.2 ⟨mul_ne_zero ha (pow_ne_zero _ hx), mem_univ _⟩

/-- Two translates are disjoint unless the ratio is a cube. -/
lemma disjoint_coset {a b : F}
    (hab : ∀ x : F, a ≠ b * x ^ 3) : Disjoint (coset a) (coset b) := by
  rw [Finset.disjoint_left]
  intro y hya hyb
  obtain ⟨c, hc, rfl⟩ := mem_image.1 hya
  obtain ⟨c', hc', he⟩ := mem_image.1 hyb
  obtain ⟨x, hx, rfl⟩ := mem_cubes.1 hc
  obtain ⟨x', -, rfl⟩ := mem_cubes.1 hc'
  apply hab (x' / x)
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero _ hx)]
  exact he.symm

/-- If `σ₁, σ₂, σ₃ ∈ F*` lie in pairwise distinct cube classes, every `w ∈ F*` lies in one of
them. -/
theorem cover_by_three_classes {σ₁ σ₂ σ₃ : F} (h1 : σ₁ ≠ 0) (h2 : σ₂ ≠ 0) (h3 : σ₃ ≠ 0)
    (h12 : ∀ x : F, σ₁ ≠ σ₂ * x ^ 3) (h13 : ∀ x : F, σ₁ ≠ σ₃ * x ^ 3)
    (h23 : ∀ x : F, σ₂ ≠ σ₃ * x ^ 3) {w : F} (hw : w ≠ 0) :
    ∃ σ ∈ ({σ₁, σ₂, σ₃} : Finset F), ∃ x : F, x ≠ 0 ∧ w = σ * x ^ 3 := by
  by_contra hno
  push_neg at hno
  have hw' : ∀ σ ∈ ({σ₁, σ₂, σ₃} : Finset F), σ ≠ 0 → ∀ x : F, w ≠ σ * x ^ 3 := by
    intro σ hσ hσ0 x hx
    by_cases hx0 : x = 0
    · subst hx0; simp at hx; exact hw hx
    · exact hno σ hσ x hx0 hx
  have d1 := disjoint_coset (hw' σ₁ (by simp) h1)
  have d2 := disjoint_coset (hw' σ₂ (by simp) h2)
  have d3 := disjoint_coset (hw' σ₃ (by simp) h3)
  have d12 := disjoint_coset h12
  have d13 := disjoint_coset h13
  have d23 := disjoint_coset h23
  have hsub : coset w ∪ coset σ₁ ∪ coset σ₂ ∪ coset σ₃ ⊆ univ.erase 0 :=
    union_subset (union_subset (union_subset (coset_subset hw) (coset_subset h1))
      (coset_subset h2)) (coset_subset h3)
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint, card_union_of_disjoint, card_union_of_disjoint,
    card_coset hw, card_coset h1, card_coset h2, card_coset h3,
    card_erase_of_mem (mem_univ _), card_univ] at hcard
  · have := card_cubes (F := F)
    have hpos : 0 < (cubes F).card := card_pos.2 ⟨1, mem_cubes.2 ⟨1, one_ne_zero, one_pow 3⟩⟩
    omega
  · exact d1
  · exact disjoint_union_left.2 ⟨d2, d12⟩
  · exact disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨d3, d13⟩, d23⟩

end Cubes

/-! ### Lemma 5 -/

section Extension

variable {K F : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
  [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

/-- Hypotheses on a seed `Λ ⊆ K`, `|K| = 2^s` (stated entirely inside `K`). -/
structure Seed (K : Type*) [Field K] [Fintype K] [DecidableEq K] [CharP K 2] (s : ℕ)
    (Λ : Finset K) : Prop where
  card : Fintype.card K = 2 ^ s
  even : Even s
  pos : 0 < s
  zero_not_mem : (0 : K) ∉ Λ
  odd : Odd Λ.card
  /-- (D) reciprocal dependence -/
  D : ∑ l ∈ Λ, l⁻¹ = 0
  /-- (T) trace condition -/
  T : ∀ l ∈ Λ, ∀ v ∈ Λ, l ≠ v → tr s (v / l) = 1
  /-- (I) no root in `K` of the cubics of three distinct coefficients -/
  I : ∀ l ∈ Λ, ∀ m ∈ Λ, ∀ v ∈ Λ, l ≠ m → m ≠ v → l ≠ v →
    ∀ a : K, l * a ^ 3 + m * (1 + a) ^ 3 ≠ v
  /-- (V) three pair sums in pairwise distinct cube classes (cubic-character form) -/
  V : ∃ l₁ ∈ Λ, ∃ m₁ ∈ Λ, ∃ l₂ ∈ Λ, ∃ m₂ ∈ Λ, ∃ l₃ ∈ Λ, ∃ m₃ ∈ Λ,
    l₁ ≠ m₁ ∧ l₂ ≠ m₂ ∧ l₃ ≠ m₃ ∧
    (l₁ + m₁) ^ ((2 ^ s - 1) / 3) ≠ (l₂ + m₂) ^ ((2 ^ s - 1) / 3) ∧
    (l₁ + m₁) ^ ((2 ^ s - 1) / 3) ≠ (l₃ + m₃) ^ ((2 ^ s - 1) / 3) ∧
    (l₂ + m₂) ^ ((2 ^ s - 1) / 3) ≠ (l₃ + m₃) ^ ((2 ^ s - 1) / 3)

lemma three_dvd_pow_sub_one {s : ℕ} (hs : Even s) : 3 ∣ 2 ^ s - 1 := by
  obtain ⟨k, rfl⟩ := hs
  have : 2 ^ (k + k) = 4 ^ k := by rw [← two_mul, pow_mul]; norm_num
  rw [this]
  simpa using nat_sub_dvd_pow_sub_pow 4 1 k

/-- Distinct values of the cubic character give non-cube ratios. -/
lemma not_cube_of_pow_ne {s : ℕ} (hq : Fintype.card K = 2 ^ s) (hs : Even s) {a b : K}
    (ha : a ≠ 0) (h : a ^ ((2 ^ s - 1) / 3) ≠ b ^ ((2 ^ s - 1) / 3)) :
    ∀ x : K, a ≠ b * x ^ 3 := by
  intro x hx
  apply h
  by_cases hx0 : x = 0
  · subst hx0
    simp at hx; exact absurd hx ha
  rw [hx, mul_pow, ← pow_mul, Nat.mul_div_cancel' (three_dvd_pow_sub_one hs), ← hq,
    FiniteField.pow_card_sub_one_eq_one x hx0, mul_one]

/-- **Lemma 5 (extension).** -/
theorem extension_complete (φ : K →+* F) {s d : ℕ} {Λ : Finset K} (hseed : Seed K s Λ)
    (hF : Fintype.card F = 2 ^ (s * d)) (hd : Nat.Coprime d 6) :
    SumFree (capSet (Λ.image φ)) ∧ Covers (capSet (Λ.image φ)) := by
  letI : Algebra K F := φ.toAlgebra
  have halg : ∀ z : K, algebraMap K F z = φ z := fun _ => rfl
  have hd2 : ¬ 2 ∣ d := fun h => by
    have := Nat.Coprime.coprime_dvd_right (by norm_num : 2 ∣ 6) hd
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two] at this
    exact this h
  have hd3 : ¬ 3 ∣ d := fun h => by
    have := Nat.Coprime.coprime_dvd_right (by norm_num : 3 ∣ 6) hd
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_three] at this
    exact this h
  have hdodd : Odd d := Nat.odd_iff.2 (by omega)
  have hcardKF : Fintype.card F = Fintype.card K ^ d := by
    rw [hF, hseed.card, pow_mul]
  have hinj : Function.Injective φ := φ.injective
  have hd0 : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h | h
    · subst h; exact absurd (dvd_zero 2) hd2
    · exact h
  have hn0 : 0 < s * d := Nat.mul_pos hseed.pos hd0
  have hneven : Even (s * d) := hseed.even.mul_right d
  have hK := hseed.card
  -- generic no-root transfer for polynomials of degree ≤ 3
  have transfer : ∀ P : K[X], P.natDegree ≤ 3 → (∀ b : K, P.eval b ≠ 0) →
      ∀ a : F, aeval a P ≠ 0 := by
    intro P hdeg hK' a
    have hP : P ≠ 0 := fun e => hK' 0 (by rw [e, eval_zero])
    exact no_root_ext hcardKF hd2 hd3 hP hdeg hK' a
  refine capSet_complete hF hneven hn0 ?_ ?_ ?_ ?_ ?_ ?_
  · -- 0 ∉ φ(Λ)
    intro h0
    obtain ⟨l, hl, hl0⟩ := mem_image.1 h0
    exact hseed.zero_not_mem (hinj (hl0.trans (map_zero φ).symm) ▸ hl)
  · -- (T) in F
    intro l' hl' v' hv' hne
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hl'
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hv'
    have hlv : l ≠ v := fun e => hne (e ▸ rfl)
    rw [← map_div₀, tr_map_odd φ hdodd (frob_fix hK _), hseed.T l hl v hv hlv, map_one]
  · -- (I) in F
    intro l' hl' m' hm' v' hv' hlm hmv hlv a
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hl'
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hm'
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hv'
    have hI := hseed.I l hl m hm v hv (fun e => hlm (e ▸ rfl)) (fun e => hmv (e ▸ rfl))
      (fun e => hlv (e ▸ rfl))
    let P : K[X] := C l * X ^ 3 + C m * (1 + X) ^ 3 - C v
    have hdeg : P.natDegree ≤ 3 := by
      simp only [P]; compute_degree!
    have hev : ∀ b : K, P.eval b ≠ 0 := by
      intro b hb
      simp only [P, eval_sub, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_one] at hb
      exact hI b (sub_eq_zero.1 hb)
    intro he
    apply transfer P hdeg hev a
    simp only [P, map_sub, map_add, map_mul, aeval_C, map_pow, aeval_X, map_one, halg]
    rw [he, sub_self]
  · -- (D): |φ Λ| odd
    rw [card_image_of_injective _ hinj]; exact hseed.odd
  · -- (D): Σ 1/λ = 0
    rw [sum_image (fun x _ y _ h => hinj h)]
    simp_rw [← map_inv₀]
    rw [← map_sum, hseed.D, map_zero]
  · -- (V) in F
    obtain ⟨l₁, hl₁, m₁, hm₁, l₂, hl₂, m₂, hm₂, l₃, hl₃, m₃, hm₃, hn1, hn2, hn3, p12, p13, p23⟩ :=
      hseed.V
    have hs0 : ∀ {l m : K}, l ≠ m → l + m ≠ 0 := fun h e => h (char2_eq_of_add_eq_zero e)
    -- non-cube ratios in K, transferred to F
    have ncF : ∀ {a b : K}, b ≠ 0 → (∀ x : K, a ≠ b * x ^ 3) → ∀ x : F, φ a ≠ φ b * x ^ 3 := by
      intro a b hb hnc x hx
      let P : K[X] := C b * X ^ 3 - C a
      have hdeg : P.natDegree ≤ 3 := by simp only [P]; compute_degree!
      have hev : ∀ y : K, P.eval y ≠ 0 := by
        intro y hy
        simp only [P, eval_sub, eval_mul, eval_C, eval_pow, eval_X] at hy
        exact hnc y (sub_eq_zero.1 hy).symm
      apply transfer P hdeg hev x
      simp only [P, map_sub, map_mul, aeval_C, map_pow, aeval_X, halg]
      rw [hx, sub_self]
    intro w hw
    have hφ0 : ∀ {z : K}, z ≠ 0 → φ z ≠ 0 := fun h e => h (hinj (e.trans (map_zero φ).symm))
    obtain ⟨σ, hσ, x, hx, rfl⟩ := cover_by_three_classes (hφ0 (hs0 hn1)) (hφ0 (hs0 hn2))
      (hφ0 (hs0 hn3))
      (ncF (hs0 hn2) (not_cube_of_pow_ne hK hseed.even (hs0 hn1) p12))
      (ncF (hs0 hn3) (not_cube_of_pow_ne hK hseed.even (hs0 hn1) p13))
      (ncF (hs0 hn3) (not_cube_of_pow_ne hK hseed.even (hs0 hn2) p23)) hw
    simp only [mem_insert, mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl
    · exact ⟨φ l₁, mem_image_of_mem φ hl₁, φ m₁, mem_image_of_mem φ hm₁,
        fun e => hn1 (hinj e), x, hx, by rw [map_add]⟩
    · exact ⟨φ l₂, mem_image_of_mem φ hl₂, φ m₂, mem_image_of_mem φ hm₂,
        fun e => hn2 (hinj e), x, hx, by rw [map_add]⟩
    · exact ⟨φ l₃, mem_image_of_mem φ hl₃, φ m₃, mem_image_of_mem φ hm₃,
        fun e => hn3 (hinj e), x, hx, by rw [map_add]⟩

end Extension

end Asymp
