import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Priority 2 — the absolute trace in characteristic 2

For a commutative ring `R` of characteristic 2 and `n : ℕ` we set

  `tr n z = z + z² + z⁴ + ⋯ + z^(2^(n-1))`.

When `R = F` is a finite field with `|F| = 2^n`, this is the absolute trace `Tr_{F/F₂}`
(seen inside `F`).  Proven here, with no appeal to the general theory of traces:

* additivity, `tr (z²) = tr z`, `tr z ∈ {0, 1}`;
* `tr (a² + a) = 0`, and conversely (Artin–Schreier, by counting) `tr b = 0 → ∃ a, a² + a = b`;
* `tr n 1 = n`, hence `tr n 1 = 0` for `n` even;
* tower formula: if `z^(2^s) = z` then `tr (s*d) z = d • tr s z`, hence, through any ring
  homomorphism `φ`, `tr (s*d) (φ z) = φ (tr s z)` for odd `d`.
-/

set_option linter.unusedSectionVars false

namespace Asymp

open Finset Polynomial

/-- Absolute trace (of exponent `n`). -/
def tr {R : Type*} [CommRing R] (n : ℕ) (z : R) : R := ∑ k ∈ range n, z ^ (2 ^ k)

/-- Characteristic 2: `a + b = 0 → a = b`. -/
lemma char2_eq_of_add_eq_zero {R : Type*} [Ring R] [CharP R 2] {a b : R} (h : a + b = 0) :
    a = b := by
  rw [CharTwo.add_eq_iff_eq_add, zero_add] at h; exact h

section Ring

variable {R : Type*} [CommRing R] [CharP R 2]


lemma frob_add (a b : R) (k : ℕ) : (a + b) ^ (2 ^ k) = a ^ (2 ^ k) + b ^ (2 ^ k) :=
  add_pow_char_pow a b 2 k

lemma tr_add (n : ℕ) (a b : R) : tr n (a + b) = tr n a + tr n b := by
  simp only [tr, frob_add, sum_add_distrib]

@[simp] lemma tr_zero (n : ℕ) : tr n (0 : R) = 0 := by
  simp [tr]

/-- The trace as an additive homomorphism. -/
def trHom (n : ℕ) : R →+ R where
  toFun := tr n
  map_zero' := tr_zero n
  map_add' := tr_add n

lemma tr_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → R) :
    tr n (∑ i ∈ s, f i) = ∑ i ∈ s, tr n (f i) :=
  map_sum (trHom (R := R) n) f s

lemma tr_one (n : ℕ) : tr n (1 : R) = n := by
  simp [tr]

lemma tr_one_of_even {n : ℕ} (hn : Even n) : tr n (1 : R) = 0 := by
  rw [tr_one]
  obtain ⟨m, rfl⟩ := hn
  push_cast
  rw [← two_mul, CharTwo.two_eq_zero, zero_mul]

/-- `tr (z²) = tr z` when `z^(2^n) = z`. -/
lemma tr_sq {n : ℕ} {z : R} (hz : z ^ (2 ^ n) = z) : tr n (z ^ 2) = tr n z := by
  have h1 : tr n (z ^ 2) + z = ∑ k ∈ range (n + 1), z ^ (2 ^ k) := by
    rw [sum_range_succ', tr]
    congr 1
    · refine sum_congr rfl fun k _ => ?_
      rw [← pow_mul, pow_succ, mul_comm]
    · simp
  have h2 : ∑ k ∈ range (n + 1), z ^ (2 ^ k) = tr n z + z := by
    rw [sum_range_succ, hz, tr]
  exact add_right_cancel (h1.trans h2)

lemma tr_sq_self {n : ℕ} {z : R} (hz : z ^ (2 ^ n) = z) : tr n z ^ 2 = tr n z := by
  have : tr n z ^ 2 = tr n (z ^ 2) := by
    rw [tr, tr, sum_pow_char]
    refine sum_congr rfl fun k _ => ?_
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [this, tr_sq hz]

/-- `tr (a² + a) = 0`. -/
lemma tr_artin {n : ℕ} {a : R} (ha : a ^ (2 ^ n) = a) : tr n (a ^ 2 + a) = 0 := by
  rw [tr_add, tr_sq ha, CharTwo.add_self_eq_zero]

/-- Tower formula. -/
lemma tr_mul_of_pow {s : ℕ} {z : R} (hz : z ^ (2 ^ s) = z) (d : ℕ) :
    tr (s * d) z = d • tr s z := by
  have hpow : ∀ d : ℕ, z ^ (2 ^ (s * d)) = z := by
    intro d
    induction d with
    | zero => simp
    | succ d ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hz]
  induction d with
  | zero => simp [tr]
  | succ d ih =>
    rw [Nat.mul_succ, tr, sum_range_add, ← tr, ih, succ_nsmul]
    congr 1
    refine sum_congr rfl fun k _ => ?_
    rw [pow_add, pow_mul, hpow d]

lemma nsmul_odd {d : ℕ} (hd : Odd d) (y : R) : d • y = y := by
  obtain ⟨m, rfl⟩ := hd
  rw [add_nsmul, mul_nsmul, two_nsmul, CharTwo.add_self_eq_zero, nsmul_zero, zero_add, one_nsmul]

lemma tr_map {S : Type*} [CommRing S] [CharP S 2] (φ : R →+* S) (n : ℕ) (z : R) :
    tr n (φ z) = φ (tr n z) := by
  simp [tr, map_sum, map_pow]

/-- Trace of an element of a subfield, for an odd degree `d`. -/
lemma tr_map_odd {S : Type*} [CommRing S] [CharP S 2] (φ : R →+* S) {s d : ℕ} (hd : Odd d)
    {z : R} (hz : z ^ (2 ^ s) = z) : tr (s * d) (φ z) = φ (tr s z) := by
  rw [tr_map, tr_mul_of_pow hz, nsmul_odd hd]

end Ring

section Field

variable {F : Type*} [Field F] [CharP F 2]

lemma eq_zero_or_one_of_sq {x : F} (h : x ^ 2 = x) : x = 0 ∨ x = 1 := by
  have : x * (x - 1) = 0 := by rw [mul_sub, mul_one, ← sq, h, sub_self]
  rcases mul_eq_zero.1 this with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.1 h1)

lemma tr_eq_zero_or_one {n : ℕ} {z : F} (hz : z ^ (2 ^ n) = z) : tr n z = 0 ∨ tr n z = 1 :=
  eq_zero_or_one_of_sq (tr_sq_self hz)

lemma frob_fix [Fintype F] {n : ℕ} (hq : Fintype.card F = 2 ^ n) (z : F) : z ^ (2 ^ n) = z := by
  rw [← hq]; exact FiniteField.pow_card z

/-- The trace polynomial `T = Σ_{k<n} X^(2^k)`. -/
noncomputable def trPoly (n : ℕ) : F[X] := ∑ k ∈ range n, X ^ (2 ^ k)

lemma eval_trPoly (n : ℕ) (z : F) : (trPoly n).eval z = tr n z := by
  simp [trPoly, tr, eval_finset_sum]

lemma trPoly_natDegree_le {n : ℕ} (hn : 0 < n) : (trPoly (F := F) n).natDegree ≤ 2 ^ (n - 1) := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  rw [natDegree_X_pow]
  exact Nat.pow_le_pow_right (by norm_num) (by rw [mem_range] at hk; omega)

lemma trPoly_ne_zero {n : ℕ} (hn : 0 < n) : trPoly (F := F) n ≠ 0 := by
  intro h
  have hc := congrArg (fun p => p.coeff (2 ^ (n - 1))) h
  simp only [trPoly, finset_sum_coeff, coeff_X_pow, coeff_zero] at hc
  rw [sum_eq_single (n - 1)] at hc
  · simp at hc
  · intro k hk hne
    have : 2 ^ (n - 1) ≠ 2 ^ k := fun e => hne (Nat.pow_right_injective le_rfl e).symm
    simp [this]
  · intro h'; exact absurd (mem_range.2 (by omega)) h'

/-- At most `2^(n-1)` elements have trace `0`. -/
lemma card_ker_tr_le [Fintype F] [DecidableEq F] {n : ℕ} (hn : 0 < n) :
    (univ.filter fun z : F => tr n z = 0).card ≤ 2 ^ (n - 1) := by
  refine le_trans ?_ (trPoly_natDegree_le (F := F) hn)
  apply card_le_degree_of_subset_roots
  intro z hz
  have hz' : z ∈ univ.filter fun z : F => tr n z = 0 := Finset.mem_def.2 hz
  rw [Finset.mem_filter] at hz'
  rw [mem_roots (trPoly_ne_zero hn), IsRoot, eval_trPoly]
  exact hz'.2

/-- **Artin–Schreier.** In a finite field with `2^n` elements (`n ≥ 1`), every element of
trace zero is of the form `a² + a`. -/
theorem artin_schreier [Fintype F] [DecidableEq F] {n : ℕ} (hq : Fintype.card F = 2 ^ n)
    (hn : 0 < n) {b : F} (hb : tr n b = 0) : ∃ a, a ^ 2 + a = b := by
  let f : F → F := fun a => a ^ 2 + a
  let K := univ.filter fun z : F => tr n z = 0
  have himg : univ.image f ⊆ K := by
    intro y hy
    obtain ⟨a, -, rfl⟩ := mem_image.1 hy
    simp only [K, mem_filter, mem_univ, true_and]
    exact tr_artin (frob_fix hq a)
  have hfib : ∀ y ∈ univ.image f, (univ.filter fun a => f a = y).card ≤ 2 := by
    intro y hy
    obtain ⟨a₀, -, rfl⟩ := mem_image.1 hy
    have hsub : (univ.filter fun a => f a = f a₀) ⊆ {a₀, a₀ + 1} := by
      intro a ha
      simp only [mem_filter, mem_univ, true_and, f] at ha
      have h0 : (a + a₀) * (a + a₀ + 1) = 0 := by
        have e : (a + a₀) * (a + a₀ + 1) = (a ^ 2 + a) + (a₀ ^ 2 + a₀) + 2 * (a * a₀) := by ring
        rw [e, ha, CharTwo.two_eq_zero (R := F), zero_mul, add_zero, CharTwo.add_self_eq_zero]
      rcases mul_eq_zero.1 h0 with h | h
      · simp [char2_eq_of_add_eq_zero h]
      · have : a = a₀ + 1 :=
          char2_eq_of_add_eq_zero (show a + (a₀ + 1) = 0 by rw [← add_assoc]; exact h)
        simp [this]
    exact (card_le_card hsub).trans (card_insert_le _ _)
  have h1 : Fintype.card F ≤ 2 * (univ.image f).card := card_le_mul_card_image univ 2 hfib
  have h2 : K.card ≤ 2 ^ (n - 1) := card_ker_tr_le hn
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  have heq : univ.image f = K := by
    apply eq_of_subset_of_card_le himg
    omega
  have hbK : b ∈ K := by simp [K, hb]
  rw [← heq] at hbK
  obtain ⟨a, -, ha⟩ := mem_image.1 hbK
  exact ⟨a, ha⟩

end Field

end Asymp
