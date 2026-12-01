import Asymp.GF2Poly
import Asymp.Trace
import Asymp.Extension
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.PowerBasis

/-!
# Priority 3 — verified arithmetic in `K = F₂[X]/(P)` and seed certificates

For a modulus `P` (an `ℕ` encoding a polynomial of degree `s`) we work in
`K = AdjoinRoot (enc P)`; `elt P n` is the class of `enc n`.  The computable operations
(`mul`, `trace`, `pow`, `frobIter`) act on codes `< 2^s` and are proven sound:

* `elt_xor`, `elt_mul`  : addition and multiplication;
* `elt_trace`           : `elt (trace z) = tr s (elt z)`;
* `elt_pow`             : `elt (pow a e) = (elt a)^e`;
* `cubic_sound`         : a *Frobenius–Bézout certificate* proves that
  `λa³ + μ(1+a)³ = ν` has no root `a ∈ K` (computation of `X^(2^s) mod P̃` in `K[X]/(P̃)` and a
  Bézout identity `U P̃ + V (X^(2^s) - X) = 1`);
* `seed_sound`          : a `SeedCert` whose boolean check succeeds yields `Seed K s Λ`.

The kernel evaluates the checks (`decide +kernel`); intermediate results are forced with
`force` so that the kernel never builds deep unevaluated terms.
-/

set_option linter.unusedSectionVars false

namespace Asymp.GF2

open Polynomial Finset

/-- Kernel-friendly forcing of a natural number. -/
def force (n : ℕ) (k : ℕ → ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

@[simp] lemma force_eq (n : ℕ) (k : ℕ → ℕ × ℕ × ℕ) : force n k = k n := by
  cases n <;> rfl

/-- Same, with a natural-number continuation. -/
def forceN (n : ℕ) (k : ℕ → ℕ) : ℕ :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

@[simp] lemma forceN_eq (n : ℕ) (k : ℕ → ℕ) : forceN n k = k n := by
  cases n <;> rfl

/-! ### Computable operations -/

section Ops

variable (s P : ℕ)

/-- Multiplication in `F₂[X]/(P)` on codes. -/
def mul (a b : ℕ) : ℕ := pmod P s s (clmul s a b)

/-- `Σ_{k<f} z^(2^k)`, accumulated in `acc`. -/
def trAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | f + 1, z, acc => forceN (mul s P z z) fun z2 => forceN (acc ^^^ z) fun acc' =>
      trAux f z2 acc'

/-- Absolute trace of a code. -/
def trace (z : ℕ) : ℕ := trAux s P s z 0

/-- Square-and-multiply, `f` = number of bits of the exponent. -/
def powAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | f + 1, a, e => forceN (mul s P a a) fun a2 => forceN (powAux f a2 (e / 2)) fun r =>
      if e % 2 = 1 then mul s P r a else r

/-- `a^e` (for `e < 2^s`). -/
def pow (a e : ℕ) : ℕ := powAux s P s a e

/-- One Frobenius step in `K[X]/(P̃)` on `r₀ + r₁X + r₂X²`, where `X⁴ ≡ e₂X² + e₁X + e₀`. -/
def frobStep (e0 e1 e2 r0 r1 r2 : ℕ) : ℕ × ℕ × ℕ :=
  (mul s P r0 r0 ^^^ mul s P (mul s P r2 r2) e0, mul s P (mul s P r2 r2) e1,
    mul s P r1 r1 ^^^ mul s P (mul s P r2 r2) e2)

/-- `f` Frobenius steps. -/
def frobIter (e0 e1 e2 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, r0, r1, r2 => (r0, r1, r2)
  | f + 1, r0, r1, r2 =>
    let t := frobStep s P e0 e1 e2 r0 r1 r2
    force t.1 fun x0 => force t.2.1 fun x1 => force t.2.2 fun x2 => frobIter e0 e1 e2 f x0 x1 x2

end Ops

/-! ### Bounds -/

section Bounds

variable {s P : ℕ} (hbit : P.testBit s = true) (hlt : P < 2 ^ (s + 1))
include hbit hlt

lemma mul_lt {a : ℕ} (b : ℕ) (ha : a < 2 ^ s) : mul s P a b < 2 ^ s :=
  pmod_lt hbit hlt s _ (by have := clmul_lt s a b s ha; rwa [Nat.add_comm] at this)

lemma xor_lt {a b : ℕ} (ha : a < 2 ^ s) (hb : b < 2 ^ s) : a ^^^ b < 2 ^ s :=
  Nat.xor_lt_two_pow ha hb

end Bounds

/-! ### The field `K` and the evaluation map -/

section Field

variable {P : ℕ}

/-- The class of `enc n` in `F₂[X]/(enc P)`. -/
noncomputable def elt (P n : ℕ) : AdjoinRoot (enc P) := AdjoinRoot.mk (enc P) (enc n)

lemma elt_xor (a b : ℕ) : elt P (a ^^^ b) = elt P a + elt P b := by
  simp [elt, enc_xor]

@[simp] lemma elt_zero : elt P 0 = 0 := by simp [elt]
@[simp] lemma elt_one : elt P 1 = 1 := by simp [elt]

lemma elt_pmod (e k c : ℕ) : elt P (pmod P e k c) = elt P c := by
  unfold elt
  rw [AdjoinRoot.mk_eq_mk, CharTwo.sub_eq_add, add_comm]
  exact dvd_enc_pmod P e k c

variable {s : ℕ}

lemma elt_mul {a b : ℕ} (hb : b < 2 ^ s) : elt P (mul s P a b) = elt P a * elt P b := by
  rw [mul, elt_pmod]
  simp [elt, enc_clmul s a b hb]

lemma elt_injective (hbit : P.testBit s = true) (hlt : P < 2 ^ (s + 1)) (hs : 0 < s)
    {a b : ℕ} (ha : a < 2 ^ s) (hb : b < 2 ^ s) (h : elt P a = elt P b) : a = b := by
  unfold elt at h
  rw [AdjoinRoot.mk_eq_mk, CharTwo.sub_eq_add, ← enc_xor] at h
  have hdeg : (enc (a ^^^ b)).natDegree < (enc P).natDegree := by
    rw [natDegree_enc_eq hbit hlt]; exact natDegree_enc_lt (Nat.xor_lt_two_pow ha hb) hs
  have := enc_eq_zero_iff.1 (eq_zero_of_dvd_of_natDegree_lt h hdeg)
  exact Nat.eq_of_testBit_eq fun i => by
    have := congrArg (fun n => n.testBit i) this
    simp only [Nat.testBit_xor, Nat.zero_testBit] at this
    cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all

end Field

/-! ### Finite-field instances on `K` -/

section Instances

variable {P : ℕ} [Fact (Irreducible (enc P))]

/-- Finite-field structure on `K = F₂[X]/(enc P)`. -/
noncomputable instance instFintypeK : Fintype (AdjoinRoot (enc P)) := by
  haveI : Module.Finite (ZMod 2) (AdjoinRoot (enc P)) :=
    (AdjoinRoot.powerBasis (Fact.out : Irreducible (enc P)).ne_zero).finite
  haveI : Finite (AdjoinRoot (enc P)) := Module.finite_of_finite (ZMod 2)
  exact Fintype.ofFinite _

noncomputable instance instDecEqK : DecidableEq (AdjoinRoot (enc P)) := Classical.decEq _

instance instCharPK : CharP (AdjoinRoot (enc P)) 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (AdjoinRoot (enc P))).injective 2

end Instances

/-! ### Soundness of trace, power and Frobenius iteration -/

section Sound

variable {s P : ℕ} (hbit : P.testBit s = true) (hlt : P < 2 ^ (s + 1))
  [Fact (Irreducible (enc P))]
include hbit hlt

lemma elt_trAux (f : ℕ) {z acc : ℕ} (hz : z < 2 ^ s) :
    elt P (trAux s P f z acc) = elt P acc + ∑ k ∈ range f, elt P z ^ (2 ^ k) := by
  induction f generalizing z acc with
  | zero => simp [trAux]
  | succ f ih =>
    simp only [trAux, forceN_eq]
    rw [ih (mul_lt hbit hlt z hz), elt_xor, elt_mul hz, sum_range_succ', add_assoc]
    congr 1
    rw [add_comm]
    congr 1
    · refine sum_congr rfl fun k _ => ?_
      rw [← sq, ← pow_mul, pow_succ, mul_comm 2]
    · simp

lemma elt_trace {z : ℕ} (hz : z < 2 ^ s) : elt P (trace s P z) = tr s (elt P z) := by
  rw [trace, elt_trAux hbit hlt s hz, elt_zero, zero_add, tr]

lemma powAux_lt (hs : 0 < s) (f : ℕ) {a e : ℕ} (ha : a < 2 ^ s) : powAux s P f a e < 2 ^ s := by
  induction f generalizing a e with
  | zero => simp only [powAux]; exact Nat.one_lt_two_pow (by omega)
  | succ f ih =>
    simp only [powAux, forceN_eq]
    split_ifs
    · exact mul_lt hbit hlt _ (ih (mul_lt hbit hlt a ha))
    · exact ih (mul_lt hbit hlt a ha)

lemma elt_powAux (f : ℕ) {a e : ℕ} (ha : a < 2 ^ s) (he : e < 2 ^ f) :
    elt P (powAux s P f a e) = elt P a ^ e := by
  induction f generalizing a e with
  | zero =>
    have : e = 0 := by simpa using he
    subst this; simp [powAux]
  | succ f ih =>
    simp only [powAux, forceN_eq]
    have he2 : e / 2 < 2 ^ f := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]; rw [pow_succ] at he; exact he
    have ha2 := mul_lt hbit hlt a ha
    have key : elt P (powAux s P f (mul s P a a) (e / 2)) = elt P a ^ (2 * (e / 2)) := by
      rw [ih ha2 he2, elt_mul ha, pow_mul, sq]
    have hdecomp : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
    split_ifs with hodd
    · rw [elt_mul ha, key]
      conv_rhs => rw [hdecomp, hodd]
      rw [pow_succ]
    · rw [key]
      conv_rhs => rw [hdecomp]
      have : e % 2 = 0 := by omega
      rw [this, add_zero]

lemma elt_pow {a e : ℕ} (ha : a < 2 ^ s) (he : e < 2 ^ s) :
    elt P (pow s P a e) = elt P a ^ e :=
  elt_powAux hbit hlt s ha he

/-- Evaluation of `r₀ + r₁X + r₂X²` at `a`. -/
noncomputable def ev (a : AdjoinRoot (enc P)) (r : ℕ × ℕ × ℕ) : AdjoinRoot (enc P) :=
  elt P r.1 + elt P r.2.1 * a + elt P r.2.2 * a ^ 2

omit hbit hlt in
lemma char2_sq_add (x y : AdjoinRoot (enc P)) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := CharTwo.add_sq x y

lemma ev_frobStep {a : AdjoinRoot (enc P)} {e0 e1 e2 : ℕ} (h0 : e0 < 2 ^ s) (h1 : e1 < 2 ^ s)
    (h2 : e2 < 2 ^ s) (ha4 : a ^ 4 = elt P e2 * a ^ 2 + elt P e1 * a + elt P e0)
    {r0 r1 r2 : ℕ} (hr0 : r0 < 2 ^ s) (hr1 : r1 < 2 ^ s) (hr2 : r2 < 2 ^ s) :
    ev a (frobStep s P e0 e1 e2 r0 r1 r2) = ev a (r0, r1, r2) ^ 2 := by
  simp only [ev, frobStep, elt_xor, elt_mul hr0, elt_mul h0, elt_mul h1, elt_mul h2, elt_mul hr1,
    elt_mul hr2]
  rw [char2_sq_add, char2_sq_add, mul_pow, mul_pow, ← pow_mul, show 2 * 2 = 4 by rfl, ha4]
  ring

lemma frobStep_lt {e0 e1 e2 r0 r1 r2 : ℕ} (hr0 : r0 < 2 ^ s) (hr1 : r1 < 2 ^ s)
    (hr2 : r2 < 2 ^ s) :
    (frobStep s P e0 e1 e2 r0 r1 r2).1 < 2 ^ s ∧ (frobStep s P e0 e1 e2 r0 r1 r2).2.1 < 2 ^ s ∧
      (frobStep s P e0 e1 e2 r0 r1 r2).2.2 < 2 ^ s := by
  refine ⟨xor_lt hbit hlt (mul_lt hbit hlt _ hr0) (mul_lt hbit hlt _ (mul_lt hbit hlt _ hr2)),
    mul_lt hbit hlt _ (mul_lt hbit hlt _ hr2),
    xor_lt hbit hlt (mul_lt hbit hlt _ hr1) (mul_lt hbit hlt _ (mul_lt hbit hlt _ hr2))⟩

lemma ev_frobIter {a : AdjoinRoot (enc P)} {e0 e1 e2 : ℕ} (h0 : e0 < 2 ^ s) (h1 : e1 < 2 ^ s)
    (h2 : e2 < 2 ^ s) (ha4 : a ^ 4 = elt P e2 * a ^ 2 + elt P e1 * a + elt P e0) (f : ℕ)
    {r0 r1 r2 : ℕ} (hr0 : r0 < 2 ^ s) (hr1 : r1 < 2 ^ s) (hr2 : r2 < 2 ^ s) :
    ev a (frobIter s P e0 e1 e2 f r0 r1 r2) = ev a (r0, r1, r2) ^ (2 ^ f) := by
  induction f generalizing r0 r1 r2 with
  | zero => simp [frobIter]
  | succ f ih =>
    simp only [frobIter, force_eq]
    obtain ⟨b0, b1, b2⟩ := frobStep_lt hbit hlt (e0 := e0) (e1 := e1) (e2 := e2) hr0 hr1 hr2
    rw [ih b0 b1 b2]
    have : (frobStep s P e0 e1 e2 r0 r1 r2) = ((frobStep s P e0 e1 e2 r0 r1 r2).1,
        (frobStep s P e0 e1 e2 r0 r1 r2).2.1, (frobStep s P e0 e1 e2 r0 r1 r2).2.2) := rfl
    rw [← this, ev_frobStep hbit hlt h0 h1 h2 ha4 hr0 hr1 hr2, ← pow_mul, pow_succ, mul_comm]

end Sound

/-! ### The cubic certificate -/

/-- Generic Bézout contradiction: if `U P̃ + V Q = 1` coefficientwise and `a` is a common root
of `P̃ = X³ + m₂X² + m₁X + m₀` and `Q = q₂X² + q₁X + q₀`, then `1 = 0`. -/
lemma bezout_contra {R : Type*} [CommRing R] [Nontrivial R] {m0 m1 m2 q0 q1 q2 u0 u1 v0 v1 v2 a : R}
    (c0 : u0 * m0 + v0 * q0 = 1) (c1 : u0 * m1 + u1 * m0 + v0 * q1 + v1 * q0 = 0)
    (c2 : u0 * m2 + u1 * m1 + v0 * q2 + v1 * q1 + v2 * q0 = 0)
    (c3 : u0 + u1 * m2 + v1 * q2 + v2 * q1 = 0) (c4 : u1 + v2 * q2 = 0)
    (hP : a ^ 3 + m2 * a ^ 2 + m1 * a + m0 = 0) (hQ : q2 * a ^ 2 + q1 * a + q0 = 0) : False := by
  have : (u0 + u1 * a) * (a ^ 3 + m2 * a ^ 2 + m1 * a + m0) +
      (v0 + v1 * a + v2 * a ^ 2) * (q2 * a ^ 2 + q1 * a + q0) = 1 := by
    linear_combination c0 + a * c1 + a ^ 2 * c2 + a ^ 3 * c3 + a ^ 4 * c4
  rw [hP, hQ, mul_zero, mul_zero, add_zero] at this
  exact zero_ne_one this

/-- Data of a cubic certificate for the triple `(l, m, v)` (all codes):
`c = (l+m)⁻¹`, `m2 = m c`, `m0 = (m+v) c` (so that the cubic is `X³ + m2X² + m2X + m0`),
`e2 = m2² + m2`, `e1 = m2² + m0`, `e0 = m2 m0` (`X⁴ ≡ e2X² + e1X + e0`),
`(t0,t1,t2) = X^(2^s) mod P̃`, and Bézout coefficients `U = u0 + u1X`, `V = v0 + v1X + v2X²`
with `U P̃ + V (X^(2^s) - X) = 1`. -/
structure CubicCert where
  l : ℕ
  m : ℕ
  v : ℕ
  c : ℕ
  m0 : ℕ
  m2 : ℕ
  e0 : ℕ
  e1 : ℕ
  e2 : ℕ
  t0 : ℕ
  t1 : ℕ
  t2 : ℕ
  u0 : ℕ
  u1 : ℕ
  v0 : ℕ
  v1 : ℕ
  v2 : ℕ
deriving Repr

/-- Boolean check of a cubic certificate. -/
def CubicCert.check (s P : ℕ) (k : CubicCert) : Bool :=
  let B := 2 ^ s
  let mul := mul s P
  (k.l < B && k.m < B && k.v < B && k.c < B && k.m0 < B && k.m2 < B && k.e0 < B && k.e1 < B &&
    k.e2 < B && k.t0 < B && k.t1 < B && k.t2 < B && k.u0 < B && k.u1 < B && k.v0 < B &&
    k.v1 < B && k.v2 < B) &&
  (mul k.c (k.l ^^^ k.m) == 1 && k.m2 == mul k.m k.c && k.m0 == mul (k.m ^^^ k.v) k.c &&
    k.e2 == (mul k.m2 k.m2 ^^^ k.m2) && k.e1 == (mul k.m2 k.m2 ^^^ k.m0) &&
    k.e0 == mul k.m2 k.m0) &&
  (frobIter s P k.e0 k.e1 k.e2 s 0 1 0 == (k.t0, k.t1, k.t2)) &&
  -- Bézout, with q0 = t0, q1 = t1 + 1, q2 = t2, m1 = m2
  ((mul k.u0 k.m0 ^^^ mul k.v0 k.t0) == 1 &&
    (mul k.u0 k.m2 ^^^ mul k.u1 k.m0 ^^^ mul k.v0 (k.t1 ^^^ 1) ^^^ mul k.v1 k.t0) == 0 &&
    (mul k.u0 k.m2 ^^^ mul k.u1 k.m2 ^^^ mul k.v0 k.t2 ^^^ mul k.v1 (k.t1 ^^^ 1) ^^^
      mul k.v2 k.t0) == 0 &&
    (k.u0 ^^^ mul k.u1 k.m2 ^^^ mul k.v1 k.t2 ^^^ mul k.v2 (k.t1 ^^^ 1)) == 0 &&
    (k.u1 ^^^ mul k.v2 k.t2) == 0)

section Cubic

variable {s P : ℕ} (hbit : P.testBit s = true) (hlt : P < 2 ^ (s + 1)) (hs : 0 < s)
  [Fact (Irreducible (enc P))]

include hbit hlt in
lemma card_K : Fintype.card (AdjoinRoot (enc P)) = 2 ^ s := by
  have hne : enc P ≠ 0 := (Fact.out : Irreducible (enc P)).ne_zero
  have h1 := Module.card_eq_pow_finrank (K := ZMod 2) (V := AdjoinRoot (enc P))
  rw [(AdjoinRoot.powerBasis hne).finrank, AdjoinRoot.powerBasis_dim, natDegree_enc_eq hbit hlt,
    ZMod.card] at h1
  rw [← h1]

include hbit hlt hs in
/-- **Soundness of the cubic certificate.** -/
theorem cubic_sound {k : CubicCert} (h : k.check s P = true) (a : AdjoinRoot (enc P)) :
    elt P k.l * a ^ 3 + elt P k.m * (1 + a) ^ 3 ≠ elt P k.v := by
  simp only [CubicCert.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨bl, bm⟩, bv⟩, bc⟩, bm0⟩, bm2⟩, be0⟩, be1⟩, be2⟩, bt0⟩, bt1⟩, bt2⟩,
    bu0⟩, bu1⟩, bv0⟩, bv1⟩, bv2⟩, ⟨⟨⟨⟨⟨hc, hm2⟩, hm0⟩, he2⟩, he1⟩, he0⟩⟩, hfrob⟩,
    ⟨⟨⟨⟨z0, z1⟩, z2⟩, z3⟩, z4⟩⟩ := h
  intro heq
  have h2 : (2 : AdjoinRoot (enc P)) = 0 := CharTwo.two_eq_zero
  have b1 : (1 : ℕ) < 2 ^ s := Nat.one_lt_two_pow (by omega)
  have bq1 : k.t1 ^^^ 1 < 2 ^ s := Nat.xor_lt_two_pow bt1 b1
  -- field elements
  set L := elt P k.l
  set M := elt P k.m
  set V := elt P k.v
  set C := elt P k.c
  set M2 := elt P k.m2
  set M0 := elt P k.m0
  -- translate the certificate equations
  have hC : C * (L + M) = 1 := by
    rw [← elt_xor, ← elt_mul (Nat.xor_lt_two_pow bl bm), hc, elt_one]
  have hM2 : M2 = M * C := by simp only [M2]; rw [hm2, elt_mul bc]
  have hM0 : M0 = (M + V) * C := by simp only [M0]; rw [hm0, elt_mul bc, elt_xor]
  have hE2 : elt P k.e2 = M2 * M2 + M2 := by rw [he2, elt_xor, elt_mul bm2]
  have hE1 : elt P k.e1 = M2 * M2 + M0 := by rw [he1, elt_xor, elt_mul bm2]
  have hE0 : elt P k.e0 = M2 * M0 := by rw [he0, elt_mul bm0]
  -- the cubic relation a³ = m2 a² + m2 a + m0
  have ha3 : a ^ 3 + M2 * a ^ 2 + M2 * a + M0 = 0 := by
    rw [hM2, hM0]
    linear_combination C * heq - a ^ 3 * hC + (-(C * M * a ^ 2) - C * M * a + C * V) * h2
  have ha4 : a ^ 4 = elt P k.e2 * a ^ 2 + elt P k.e1 * a + elt P k.e0 := by
    rw [hE2, hE1, hE0]
    linear_combination (a + M2) * ha3 +
      (-(M2 * a ^ 3) - (M2 + M2 * M2) * a ^ 2 - (M2 * M2 + M0) * a - M2 * M0) * h2
  -- Frobenius: ev (X^(2^s)) = a^(2^s) = a
  have hev := ev_frobIter hbit hlt be0 be1 be2 ha4 s (Nat.two_pow_pos s) b1
    (Nat.two_pow_pos s)
  rw [hfrob] at hev
  have hev0 : ev a ((0 : ℕ), (1 : ℕ), (0 : ℕ)) = a := by simp [ev]
  rw [hev0, ← card_K hbit hlt, FiniteField.pow_card] at hev
  have hQ : elt P k.t2 * a ^ 2 + (elt P k.t1 + 1) * a + elt P k.t0 = 0 := by
    simp only [ev] at hev
    linear_combination hev + a * h2
  -- Bézout
  refine bezout_contra (m1 := M2) (u0 := elt P k.u0) (u1 := elt P k.u1) (v0 := elt P k.v0)
    (v1 := elt P k.v1) (v2 := elt P k.v2) ?_ ?_ ?_ ?_ ?_ ha3 hQ
  · have := congrArg (elt P) z0
    simp only [elt_xor, elt_zero, elt_one, elt_mul bm0, elt_mul bm2, elt_mul bt0, elt_mul bt2,
      elt_mul bq1] at this
    linear_combination this
  · have := congrArg (elt P) z1
    simp only [elt_xor, elt_zero, elt_one, elt_mul bm0, elt_mul bm2, elt_mul bt0, elt_mul bt2,
      elt_mul bq1] at this
    linear_combination this
  · have := congrArg (elt P) z2
    simp only [elt_xor, elt_zero, elt_one, elt_mul bm0, elt_mul bm2, elt_mul bt0, elt_mul bt2,
      elt_mul bq1] at this
    linear_combination this
  · have := congrArg (elt P) z3
    simp only [elt_xor, elt_zero, elt_one, elt_mul bm0, elt_mul bm2, elt_mul bt0, elt_mul bt2,
      elt_mul bq1] at this
    linear_combination this
  · have := congrArg (elt P) z4
    simp only [elt_xor, elt_zero, elt_one, elt_mul bm0, elt_mul bm2, elt_mul bt0, elt_mul bt2,
      elt_mul bq1] at this
    linear_combination this

end Cubic

/-! ### Seed certificates -/

/-- XOR of a list of codes (= sum of the corresponding field elements). -/
def xorList : List ℕ → ℕ
  | [] => 0
  | a :: l => a ^^^ xorList l

lemma elt_xorList {P : ℕ} (l : List ℕ) : elt P (xorList l) = (l.map (elt P)).sum := by
  induction l with
  | nil => simp [xorList]
  | cons a l ih => simp [xorList, elt_xor, ih]

lemma xorList_lt {s : ℕ} (l : List ℕ) (h : ∀ x ∈ l, x < 2 ^ s) : xorList l < 2 ^ s := by
  induction l with
  | nil => simp [xorList]
  | cons a l ih =>
    simp only [xorList]
    exact Nat.xor_lt_two_pow (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

/-- A seed certificate: modulus `P` of degree `s`, the pairs `(λ, λ⁻¹)` (codes), one cubic
certificate per ordered triple of distinct coefficients, and three pairs for condition (V). -/
structure SeedCert where
  s : ℕ
  P : ℕ
  pairs : List (ℕ × ℕ)
  cubics : List CubicCert
  V : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ)

namespace SeedCert

/-- The codes of `Λ`. -/
def codes (c : SeedCert) : List ℕ := c.pairs.map Prod.fst

/-- Modulus part of the check (degree, size, trial division). -/
def checkModulus (c : SeedCert) : Bool :=
  c.P.testBit c.s && decide (c.P < 2 ^ (c.s + 1)) && decide (0 < c.s) && decide (c.s % 2 = 0) &&
    trialDiv c.P c.s

/-- Inverses, distinctness, parity and (D). -/
def checkD (c : SeedCert) : Bool :=
  c.pairs.all (fun p => decide (0 < p.1) && decide (p.1 < 2 ^ c.s) && decide (p.2 < 2 ^ c.s) &&
      mul c.s c.P p.1 p.2 == 1) &&
    decide c.codes.Nodup && c.codes.length % 2 == 1 && xorList (c.pairs.map Prod.snd) == 0

/-- (T): `Tr(ν/λ) = 1` for `λ ≠ ν`. -/
def checkT (c : SeedCert) : Bool :=
  c.pairs.all fun p => c.pairs.all fun q =>
    p.1 == q.1 || trace c.s c.P (mul c.s c.P q.1 p.2) == 1

/-- (I): one valid cubic certificate per ordered triple of distinct coefficients. -/
def checkI (c : SeedCert) : Bool :=
  c.codes.all fun l => c.codes.all fun m => c.codes.all fun v =>
    l == m || m == v || l == v ||
      c.cubics.any fun k => k.l == l && k.m == m && k.v == v && k.check c.s c.P

/-- (V): three pair sums with pairwise distinct cubic characters. -/
def checkV (c : SeedCert) : Bool :=
  let M := (2 ^ c.s - 1) / 3
  let w1 := pow c.s c.P (c.V.1.1 ^^^ c.V.1.2) M
  let w2 := pow c.s c.P (c.V.2.1.1 ^^^ c.V.2.1.2) M
  let w3 := pow c.s c.P (c.V.2.2.1 ^^^ c.V.2.2.2) M
  ([c.V.1.1, c.V.1.2, c.V.2.1.1, c.V.2.1.2, c.V.2.2.1, c.V.2.2.2].all fun x => x ∈ c.codes) &&
    c.V.1.1 != c.V.1.2 && c.V.2.1.1 != c.V.2.1.2 && c.V.2.2.1 != c.V.2.2.2 &&
    w1 != w2 && w1 != w3 && w2 != w3

/-- `Λ` as a set of field elements. -/
noncomputable def Λ (c : SeedCert) : Finset (AdjoinRoot (enc c.P)) :=
  haveI := Classical.decEq (AdjoinRoot (enc c.P))
  (c.codes.map (elt c.P)).toFinset

lemma irreducible_of_checkModulus {c : SeedCert} (h : c.checkModulus = true) :
    Irreducible (enc c.P) := by
  simp only [checkModulus, Bool.and_eq_true, decide_eq_true_eq] at h
  exact irreducible_of_trialDiv h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.2

variable (c : SeedCert) [Fact (Irreducible (enc c.P))]

lemma mem_Λ {x : AdjoinRoot (enc c.P)} : x ∈ c.Λ ↔ ∃ p ∈ c.pairs, x = elt c.P p.1 := by
  simp only [Λ, codes, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨l, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩; exact ⟨p.1, ⟨p, hp, rfl⟩, rfl⟩

/-- **Soundness of seed certificates.** -/
theorem sound (hM : c.checkModulus = true) (hD : c.checkD = true) (hT : c.checkT = true)
    (hI : c.checkI = true) (hV : c.checkV = true) : Seed (AdjoinRoot (enc c.P)) c.s c.Λ := by
  simp only [checkModulus, Bool.and_eq_true, decide_eq_true_eq] at hM
  obtain ⟨⟨⟨⟨hbit, hlt⟩, hs⟩, hev⟩, -⟩ := hM
  simp only [checkD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hD
  obtain ⟨⟨⟨hpairs, hnodup⟩, hodd⟩, hxor⟩ := hD
  have hinj : ∀ {a b : ℕ}, a < 2 ^ c.s → b < 2 ^ c.s → elt c.P a = elt c.P b → a = b :=
    fun ha hb h => elt_injective hbit hlt hs ha hb h
  have hpair : ∀ p ∈ c.pairs, 0 < p.1 ∧ p.1 < 2 ^ c.s ∧ p.2 < 2 ^ c.s ∧
      elt c.P p.1 * elt c.P p.2 = 1 := by
    intro p hp
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hpairs p hp
    exact ⟨h0, h1, h2, by rw [← elt_mul h2, h3, elt_one]⟩
  have hcodes : ∀ l ∈ c.codes, 0 < l ∧ l < 2 ^ c.s := by
    intro l hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
    exact ⟨(hpair p hp).1, (hpair p hp).2.1⟩
  have hmapnodup : (c.codes.map (elt c.P)).Nodup :=
    hnodup.map_on fun x hx y hy h => hinj (hcodes x hx).2 (hcodes y hy).2 h
  refine ⟨card_K hbit hlt, Nat.even_iff.2 hev, hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 0 ∉ Λ
    intro h0
    obtain ⟨p, hp, he⟩ := (c.mem_Λ).1 h0
    have := hinj (Nat.two_pow_pos c.s) (hpair p hp).2.1 (by rw [elt_zero, he])
    have := (hpair p hp).1; omega
  · -- odd cardinality
    rw [Λ, List.toFinset_card_of_nodup hmapnodup, List.length_map]
    exact Nat.odd_iff.2 hodd
  · -- (D)
    rw [Λ, List.sum_toFinset _ hmapnodup, List.map_map]
    have : c.codes.map ((fun x => x⁻¹) ∘ elt c.P) = (c.pairs.map Prod.snd).map (elt c.P) := by
      rw [codes, List.map_map, List.map_map]
      apply List.map_congr_left
      intro p hp
      simp only [Function.comp_apply]
      exact inv_eq_of_mul_eq_one_right (hpair p hp).2.2.2
    rw [this, ← elt_xorList, hxor, elt_zero]
  · -- (T)
    intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := (c.mem_Λ).1 hx
    obtain ⟨q, hq, rfl⟩ := (c.mem_Λ).1 hy
    simp only [checkT, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hT
    rcases hT p hp q hq with h | h
    · exact absurd (by rw [h]) hxy
    · have hz := mul_lt hbit hlt (a := q.1) p.2 (hpair q hq).2.1
      rw [← elt_one (P := c.P), ← h, elt_trace hbit hlt hz, elt_mul (hpair p hp).2.2.1,
        div_eq_mul_inv, inv_eq_of_mul_eq_one_right (hpair p hp).2.2.2]
  · -- (I)
    intro x hx y hy z hz hxy hyz hxz a
    obtain ⟨p, hp, rfl⟩ := (c.mem_Λ).1 hx
    obtain ⟨q, hq, rfl⟩ := (c.mem_Λ).1 hy
    obtain ⟨r, hr, rfl⟩ := (c.mem_Λ).1 hz
    simp only [checkI, List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
      Bool.and_eq_true] at hI
    have hp' : p.1 ∈ c.codes := List.mem_map_of_mem hp
    have hq' : q.1 ∈ c.codes := List.mem_map_of_mem hq
    have hr' : r.1 ∈ c.codes := List.mem_map_of_mem hr
    rcases hI p.1 hp' q.1 hq' r.1 hr' with ((h | h) | h) | ⟨k, -, ⟨⟨hkl, hkm⟩, hkv⟩, hk⟩
    · exact absurd (by rw [h]) hxy
    · exact absurd (by rw [h]) hyz
    · exact absurd (by rw [h]) hxz
    · have := cubic_sound hbit hlt hs hk a
      rwa [hkl, hkm, hkv] at this
  · -- (V)
    simp only [checkV, Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.mem_nil_iff,
      or_false, decide_eq_true_eq, bne_iff_ne, ne_eq, forall_eq_or_imp, forall_eq] at hV
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2, h3, h4, h5, h6⟩, n1⟩, n2⟩, n3⟩, d12⟩, d13⟩, d23⟩ := hV
    have hM : (2 ^ c.s - 1) / 3 < 2 ^ c.s := by
      have := Nat.two_pow_pos c.s; omega
    have mem : ∀ {l}, l ∈ c.codes → elt c.P l ∈ c.Λ := fun hl => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
      exact (c.mem_Λ).2 ⟨p, hp, rfl⟩
    have ne : ∀ {l m}, l ∈ c.codes → m ∈ c.codes → l ≠ m → elt c.P l ≠ elt c.P m :=
      fun hl hm h e => h (hinj (hcodes _ hl).2 (hcodes _ hm).2 e)
    have hw : ∀ {l m}, l ∈ c.codes → m ∈ c.codes →
        elt c.P (pow c.s c.P (l ^^^ m) ((2 ^ c.s - 1) / 3)) =
          (elt c.P l + elt c.P m) ^ ((2 ^ c.s - 1) / 3) := fun hl hm => by
      rw [elt_pow hbit hlt (Nat.xor_lt_two_pow (hcodes _ hl).2 (hcodes _ hm).2) hM, elt_xor]
    have hwlt : ∀ {l m}, l ∈ c.codes → m ∈ c.codes →
        pow c.s c.P (l ^^^ m) ((2 ^ c.s - 1) / 3) < 2 ^ c.s := fun hl hm =>
      powAux_lt hbit hlt hs _ (Nat.xor_lt_two_pow (hcodes _ hl).2 (hcodes _ hm).2)
    refine ⟨_, mem h1, _, mem h2, _, mem h3, _, mem h4, _, mem h5, _, mem h6,
      ne h1 h2 n1, ne h3 h4 n2, ne h5 h6 n3, ?_, ?_, ?_⟩
    · rw [← hw h1 h2, ← hw h3 h4]; exact fun e => d12 (hinj (hwlt h1 h2) (hwlt h3 h4) e)
    · rw [← hw h1 h2, ← hw h5 h6]; exact fun e => d13 (hinj (hwlt h1 h2) (hwlt h5 h6) e)
    · rw [← hw h3 h4, ← hw h5 h6]; exact fun e => d23 (hinj (hwlt h3 h4) (hwlt h5 h6) e)

end SeedCert

end Asymp.GF2
