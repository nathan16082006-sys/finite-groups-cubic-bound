import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FinCases

/-!
# Priority 3 — a verified checker for polynomial arithmetic over `F₂`

Polynomials over `F₂` are encoded by natural numbers (bit `i` = coefficient of `X^i`):

  `enc n = Σ_i bit_i(n) X^i ∈ (ZMod 2)[X]`.

Computations are performed on `ℕ` with `xor` and shifts (structural recursion only, so that the
Lean kernel evaluates them with its built-in big-number arithmetic), and each computation comes
with a soundness theorem relating it to Mathlib's `Polynomial (ZMod 2)`:

* `enc_xor`       : `enc (a ^^^ b) = enc a + enc b`;
* `enc_shiftLeft` : `enc (a <<< k) = X^k * enc a`;
* `enc_clmul`     : carry-less product `clmul f a b` encodes `enc a * enc b` (if `b < 2^f`);
* `dvd_enc_pmod`  : `enc p ∣ enc c + enc (pmod p e k c)` (reduction modulo `p`);
* `pmod_lt`       : the remainder has degree `< e` (if `p` has degree `e`, `c < 2^(e+k)`);
* `irreducible_of_check` : **trial division** up to degree `s/2` certifies irreducibility.

No `native_decide`: the certificates are checked with `decide +kernel`, i.e. by the kernel.
-/

set_option linter.unusedSectionVars false

namespace Asymp.GF2

open Polynomial

/-! ### Encoding -/

/-- Bit encoding of polynomials over `F₂`. -/
noncomputable def enc (n : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range n, if n.testBit i then X ^ i else 0

lemma testBit_eq_false_of_ge {n i : ℕ} (h : n ≤ i) : n.testBit i = false := by
  apply Nat.testBit_lt_two_pow
  calc n ≤ i := h
    _ < 2 ^ i := Nat.lt_two_pow_self

lemma coeff_enc (n i : ℕ) : (enc n).coeff i = if n.testBit i then 1 else 0 := by
  simp only [enc, finset_sum_coeff]
  by_cases hi : i < n
  · rw [Finset.sum_eq_single i]
    · split_ifs <;> simp
    · intro j _ hji
      split_ifs <;> simp [coeff_X_pow, Ne.symm hji]
    · intro h; exact absurd (Finset.mem_range.2 hi) h
  · rw [testBit_eq_false_of_ge (not_lt.1 hi)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Finset.sum_eq_zero fun j hj => ?_
    have : j ≠ i := fun e => hi (e ▸ Finset.mem_range.1 hj)
    split_ifs <;> simp [coeff_X_pow, Ne.symm this]

lemma bit_val (b : Bool) : ((if b then 1 else 0 : ZMod 2)) = (if b then 1 else 0) := rfl

@[simp] lemma enc_zero : enc 0 = 0 := by simp [enc]

@[simp] lemma enc_one : enc 1 = 1 := by
  ext i
  rw [coeff_enc, coeff_one]
  rcases i with _ | i
  · simp
  · simp [Nat.testBit_succ]

lemma enc_injective : Function.Injective enc := by
  intro a b h
  apply Nat.eq_of_testBit_eq
  intro i
  have := congrArg (fun p => p.coeff i) h
  simp only [coeff_enc] at this
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

lemma enc_eq_zero_iff {n : ℕ} : enc n = 0 ↔ n = 0 :=
  ⟨fun h => enc_injective (h.trans enc_zero.symm), fun h => h ▸ enc_zero⟩

lemma enc_xor (a b : ℕ) : enc (a ^^^ b) = enc a + enc b := by
  ext i
  simp only [coeff_add, coeff_enc, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> decide

lemma enc_shiftLeft (a k : ℕ) : enc (a <<< k) = X ^ k * enc a := by
  ext i
  rw [coeff_X_pow_mul', coeff_enc, Nat.testBit_shiftLeft]
  by_cases h : k ≤ i
  · simp [h, coeff_enc]
  · simp [h]

/-- Binary decomposition. -/
lemma enc_bit (b : ℕ) : enc b = (if b % 2 = 1 then 1 else 0) + X * enc (b / 2) := by
  ext i
  rcases i with _ | i
  · simp [coeff_enc, Nat.testBit_zero]
    split_ifs <;> simp
  · rw [coeff_add, coeff_X_mul, coeff_enc, coeff_enc, Nat.testBit_succ]
    split_ifs <;> simp [coeff_one]

/-! ### Degree and size -/

lemma coeff_enc_eq_zero {n m i : ℕ} (hn : n < 2 ^ m) (hi : m ≤ i) : (enc n).coeff i = 0 := by
  rw [coeff_enc, Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by norm_num) hi))]
  rfl

lemma natDegree_enc_lt {n m : ℕ} (hn : n < 2 ^ m) (hm : 0 < m) : (enc n).natDegree < m := by
  have : (enc n).natDegree ≤ m - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    exact coeff_enc_eq_zero hn (by omega)
  omega

lemma natDegree_enc_eq {p s : ℕ} (hbit : p.testBit s = true) (hlt : p < 2 ^ (s + 1)) :
    (enc p).natDegree = s := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    exact coeff_enc_eq_zero hlt hN
  · rw [coeff_enc, hbit]; simp

lemma monic_enc {p s : ℕ} (hbit : p.testBit s = true) (hlt : p < 2 ^ (s + 1)) :
    (enc p).Monic := by
  rw [Monic, leadingCoeff, natDegree_enc_eq hbit hlt, coeff_enc, hbit]; rfl

/-- Every polynomial over `F₂` is an `enc n`. -/
lemma enc_surjective (g : (ZMod 2)[X]) : ∃ n, enc n = g := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, rfl⟩ := hp
    obtain ⟨b, rfl⟩ := hq
    exact ⟨a ^^^ b, enc_xor a b⟩
  | monomial i c =>
    fin_cases c
    · exact ⟨0, by simp⟩
    · refine ⟨1 <<< i, ?_⟩
      rw [enc_shiftLeft, enc_one, mul_one, ← monomial_one_right_eq_X_pow]
      rfl

/-- A monic polynomial of degree `e` is `enc n` with `2^e ≤ n < 2^(e+1)`. -/
lemma enc_of_monic {g : (ZMod 2)[X]} (hg : g.Monic) :
    ∃ n, enc n = g ∧ 2 ^ g.natDegree ≤ n ∧ n < 2 ^ (g.natDegree + 1) := by
  obtain ⟨n, rfl⟩ := enc_surjective g
  refine ⟨n, rfl, ?_, ?_⟩
  · apply Nat.testBit_implies_ge
    have h := hg.coeff_natDegree
    rw [coeff_enc] at h
    by_contra hb
    simp [hb] at h
  · apply Nat.lt_pow_two_of_testBit
    intro i hi
    have := coeff_eq_zero_of_natDegree_lt (p := enc n) (n := i) (by omega)
    rw [coeff_enc] at this
    by_contra hb
    simp [hb] at this

/-! ### Carry-less multiplication -/

/-- Carry-less product; `f` = number of bits of `b` processed. -/
def clmul : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, a, b => (if b % 2 = 1 then a else 0) ^^^ clmul f (a <<< 1) (b / 2)

lemma enc_clmul (f a b : ℕ) (hb : b < 2 ^ f) : enc (clmul f a b) = enc a * enc b := by
  induction f generalizing a b with
  | zero =>
    have : b = 0 := by simpa using hb
    subst this; simp [clmul]
  | succ f ih =>
    have hb2 : b / 2 < 2 ^ f := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at hb; exact hb
    rw [clmul, enc_xor, ih _ _ hb2, enc_shiftLeft, enc_bit b]
    split_ifs <;> simp [pow_one] <;> ring

lemma clmul_lt (f a b m : ℕ) (ha : a < 2 ^ m) : clmul f a b < 2 ^ (f + m) := by
  induction f generalizing a b m with
  | zero => simp [clmul]
  | succ f ih =>
    rw [clmul]
    apply Nat.xor_lt_two_pow
    · split_ifs
      · exact lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))
      · exact Nat.two_pow_pos _
    · have h1 : a <<< 1 < 2 ^ (m + 1) := by
        rw [Nat.shiftLeft_eq, pow_succ]; omega
      have := ih (a <<< 1) (b / 2) (m + 1) h1
      rwa [show f + (m + 1) = f + 1 + m by omega] at this

/-! ### Reduction modulo `p` -/

/-- Reduction modulo `p` (of degree `e`): fuel `k` clears the bits `e+k-1, …, e`. -/
def pmod (p e : ℕ) : ℕ → ℕ → ℕ
  | 0, c => c
  | k + 1, c => pmod p e k (if c.testBit (e + k) then c ^^^ (p <<< k) else c)

/-- Soundness of the reduction: `enc p ∣ enc c + enc (pmod p e k c)`. -/
lemma dvd_enc_pmod (p e k c : ℕ) : enc p ∣ enc c + enc (pmod p e k c) := by
  induction k generalizing c with
  | zero =>
    simp only [pmod]
    rw [← enc_xor, Nat.xor_self, enc_zero]; exact dvd_zero _
  | succ k ih =>
    simp only [pmod]
    set c' := if c.testBit (e + k) then c ^^^ (p <<< k) else c
    have h1 : enc p ∣ enc c + enc c' := by
      simp only [c']
      split_ifs
      · rw [enc_xor, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, enc_shiftLeft]
        exact dvd_mul_left _ _
      · rw [CharTwo.add_self_eq_zero]; exact dvd_zero _
    have := dvd_add h1 (ih c')
    rwa [add_assoc, ← add_assoc (enc c'), CharTwo.add_self_eq_zero, zero_add] at this

lemma pmod_lt {p e : ℕ} (hbit : p.testBit e = true) (hlt : p < 2 ^ (e + 1)) (k c : ℕ)
    (hc : c < 2 ^ (e + k)) : pmod p e k c < 2 ^ e := by
  induction k generalizing c with
  | zero => simpa [pmod] using hc
  | succ k ih =>
    simp only [pmod]
    apply ih
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    have hci : ∀ j, e + k + 1 ≤ j → c.testBit j = false := fun j hj =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hpi : ∀ j, e + 1 ≤ j → p.testBit j = false := fun j hj =>
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) hj))
    split_ifs with hb
    · rw [Nat.testBit_xor, Nat.testBit_shiftLeft]
      rcases Nat.eq_or_lt_of_le hi with h | h
      · subst h
        simp [hb, show e + k - k = e by omega, hbit]
      · rw [hci i (by omega), hpi (i - k) (by omega)]; simp
    · rcases Nat.eq_or_lt_of_le hi with h | h
      · subst h; simpa using hb
      · exact hci i (by omega)

/-- If `enc p` divides `enc c`, then the remainder is `0`. -/
lemma pmod_eq_zero_of_dvd {p e : ℕ} (hbit : p.testBit e = true) (hlt : p < 2 ^ (e + 1))
    (he : 0 < e) {k c : ℕ} (hc : c < 2 ^ (e + k)) (hdvd : enc p ∣ enc c) : pmod p e k c = 0 := by
  have h2 : enc p ∣ enc (pmod p e k c) := (dvd_add_right hdvd).1 (dvd_enc_pmod p e k c)
  have h3 : (enc (pmod p e k c)).natDegree < (enc p).natDegree := by
    rw [natDegree_enc_eq hbit hlt]; exact natDegree_enc_lt (pmod_lt hbit hlt k c hc) he
  exact enc_eq_zero_iff.1 (eq_zero_of_dvd_of_natDegree_lt h2 h3)

/-! ### Irreducibility by trial division -/

/-- Trial division: no polynomial of degree `e ∈ [1, s/2]` divides `enc P`
(`2^e + j`, `j < 2^e`, runs over all monic polynomials of degree `e`). -/
def trialDiv (P s : ℕ) : Bool :=
  (List.range (s / 2)).all fun e' =>
    (List.range (2 ^ (e' + 1))).all fun j =>
      pmod (2 ^ (e' + 1) + j) (e' + 1) (s - e') P != 0

lemma testBit_of_monic {n : ℕ} (hg : (enc n).Monic) : n.testBit (enc n).natDegree = true := by
  have h := hg.coeff_natDegree
  rw [coeff_enc] at h
  by_contra hb
  simp [hb] at h

/-- **Soundness of the irreducibility test.** -/
theorem irreducible_of_trialDiv {P s : ℕ} (hbit : P.testBit s = true) (hlt : P < 2 ^ (s + 1))
    (hs : 0 < s) (h : trialDiv P s = true) : Irreducible (enc P) := by
  have hm := monic_enc hbit hlt
  have hdeg := natDegree_enc_eq hbit hlt
  have h1 : enc P ≠ 1 := by
    intro e; rw [e, natDegree_one] at hdeg; omega
  rw [hm.irreducible_iff_lt_natDegree_lt h1]
  intro q hq hqdeg hdvd
  rw [Finset.mem_Ioc, hdeg] at hqdeg
  obtain ⟨n, rfl, hn1, hn2⟩ := enc_of_monic hq
  set e := (enc n).natDegree with he
  have hnbit : n.testBit e = true := testBit_of_monic hq
  simp only [trialDiv, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at h
  have hj : n - 2 ^ e < 2 ^ e := by rw [pow_succ] at hn2; omega
  have := h (e - 1) (by omega) (n - 2 ^ e) (by rw [show e - 1 + 1 = e by omega]; exact hj)
  rw [show e - 1 + 1 = e by omega, show 2 ^ e + (n - 2 ^ e) = n by omega] at this
  apply this
  apply pmod_eq_zero_of_dvd hnbit hn2 hqdeg.1 _ hdvd
  rw [show e + (s - (e - 1)) = s + 1 by omega]; exact hlt

end Asymp.GF2
