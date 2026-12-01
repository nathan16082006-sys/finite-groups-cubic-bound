import Asymp.Cap
import Asymp.Trace

/-!
# Priority 2 — the cyclotomic cap criterion and coverage by reciprocal dependence

`F` is a finite field of characteristic 2 with `|F| = 2^n`, `n` even.  For `Λ ⊆ F*` put

  `C(Λ) = {(x, λ x³) : λ ∈ Λ, x ≠ 0} ⊆ F × F`.

* `sumFree_capSet_iff` (Lemmas 1–2, cap part): `C(Λ)` is sum-free iff no triple
  `(λ, μ, ν) ∈ Λ³` satisfies the symmetric relation `Rel λ μ ν`:
  `∃ x y z ≠ 0, x + y + z = 0 ∧ λx³ + μy³ + νz³ = 0`.
* `rel_iff_inV` (Lemma 3): `Rel λ μ ν ⟺ ν ∈ V_{λ,μ} = {λa³ + μ(1+a)³ : a ∉ {0,1}}`, and `Rel` is
  invariant under permutations.
* `not_rel_self`, `tr_of_rel_two` : the cases "three equal" and "two equal" (trace condition).
* `exists_diag_of_D` (Lemma 4): if `|Λ|` is odd and `Σ 1/λ = 0`, every `c ∉ Λ` lies in some
  diagonal `V_{λ,λ}`.
* `capSet_complete` : from the conditions (T), (I), (D), (V) *in `F`* the set `C(Λ)` is
  sum-free and covering.
-/

set_option linter.unusedSectionVars false

namespace Asymp

open Finset

variable {F : Type*} [Field F] [CharP F 2]

/-! ### The set `C(Λ)` -/

section CapSet

variable [Fintype F] [DecidableEq F]

/-- `C(Λ) = {(x, λ x³) : λ ∈ Λ, x ≠ 0}`. -/
def capSet (Λ : Finset F) : Finset (F × F) :=
  (Λ ×ˢ (univ.filter fun x : F => x ≠ 0)).image fun p => (p.2, p.1 * p.2 ^ 3)

lemma mem_capSet {Λ : Finset F} {v : F × F} :
    v ∈ capSet Λ ↔ ∃ l ∈ Λ, ∃ x : F, x ≠ 0 ∧ v = (x, l * x ^ 3) := by
  simp only [capSet, mem_image, mem_product, mem_filter, mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨l, x, ⟨hl, hx⟩, rfl⟩; exact ⟨l, hl, x, hx, rfl⟩
  · rintro ⟨l, hl, x, hx, rfl⟩; exact ⟨l, x, ⟨hl, hx⟩, rfl⟩

lemma mk_mem_capSet {Λ : Finset F} {l x : F} (hl : l ∈ Λ) (hx : x ≠ 0) :
    (x, l * x ^ 3) ∈ capSet Λ := mem_capSet.2 ⟨l, hl, x, hx, rfl⟩

/-- `|C(Λ)| = |Λ| (q - 1)`. -/
lemma card_capSet {Λ : Finset F} :
    (capSet Λ).card = Λ.card * (Fintype.card F - 1) := by
  rw [capSet, card_image_of_injOn, card_product]
  · congr 1
    rw [filter_ne' univ (0 : F), card_erase_of_mem (mem_univ _), card_univ]
  · rintro ⟨l, x⟩ hp ⟨l', x'⟩ hp' h
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, mem_coe,
      Set.mem_setOf_eq] at hp hp'
    simp only [Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, h2⟩ := h
    refine ⟨?_, rfl⟩
    have hx3 : x ^ 3 ≠ 0 := pow_ne_zero _ hp.2
    exact mul_right_cancel₀ hx3 h2

/-- If `1 ∈ Λ`, `C(Λ)` contains the graph of `x ↦ x³`. -/
lemma graph_mem_capSet {Λ : Finset F} (h1 : (1 : F) ∈ Λ) {x : F} (hx : x ≠ 0) :
    (x, x ^ 3) ∈ capSet Λ := by
  simpa using mk_mem_capSet h1 hx

end CapSet

/-! ### The symmetric relation (Lemma 3) -/

/-- `Rel λ μ ν`: there are nonzero `x, y, z` with `x + y + z = 0` and `λx³ + μy³ + νz³ = 0`. -/
def Rel (l m n : F) : Prop :=
  ∃ x y z : F, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ x + y + z = 0 ∧ l * x ^ 3 + m * y ^ 3 + n * z ^ 3 = 0

/-- `ν ∈ V_{λ,μ}`. -/
def InV (l m n : F) : Prop :=
  ∃ a : F, a ≠ 0 ∧ a ≠ 1 ∧ l * a ^ 3 + m * (1 + a) ^ 3 = n

lemma Rel.swap12 {l m n : F} : Rel l m n → Rel m l n := by
  rintro ⟨x, y, z, hx, hy, hz, hs, he⟩
  exact ⟨y, x, z, hy, hx, hz, by rw [← hs]; ring, by rw [← he]; ring⟩

lemma Rel.swap23 {l m n : F} : Rel l m n → Rel l n m := by
  rintro ⟨x, y, z, hx, hy, hz, hs, he⟩
  exact ⟨x, z, y, hx, hz, hy, by rw [← hs]; ring, by rw [← he]; ring⟩

lemma Rel.swap13 {l m n : F} (h : Rel l m n) : Rel n m l :=
  h.swap12.swap23.swap12

private lemma z_eq {x y z : F} (h : x + y + z = 0) : z = x + y :=
  (char2_eq_of_add_eq_zero (by rw [add_comm]; exact h : z + (x + y) = 0))

/-- Lemma 3: `Rel λ μ ν ⟺ ν ∈ V_{λ,μ}`. -/
theorem rel_iff_inV (l m n : F) : Rel l m n ↔ InV l m n := by
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, hs, he⟩
    have hz' := z_eq hs
    refine ⟨x / z, div_ne_zero hx hz, fun h => hy ?_, ?_⟩
    · have hxz : x = z := (div_eq_one_iff_eq hz).1 h
      linear_combination hs - hxz - z * h2
    · have h1a : 1 + x / z = y / z := by
        rw [eq_div_iff hz, add_mul, div_mul_cancel₀ _ hz, one_mul]
        linear_combination hz' + x * h2
      rw [h1a, div_pow, div_pow, mul_div_assoc', mul_div_assoc', div_add_div_same,
        div_eq_iff (pow_ne_zero 3 hz)]
      linear_combination he - n * z ^ 3 * h2
  · rintro ⟨a, ha0, ha1, he⟩
    refine ⟨a, 1 + a, 1, ha0, fun h => ha1 (char2_eq_of_add_eq_zero h).symm, one_ne_zero, ?_, ?_⟩
    · linear_combination (a + 1) * h2
    · linear_combination he + n * h2

/-! ### Lemma 2 (cap part) -/

section Criterion

variable [Fintype F] [DecidableEq F]

/-- **Cap criterion** (Lemmas 1–2): `C(Λ)` is sum-free iff no triple of coefficients satisfies
`Rel`, i.e. iff `Λ ∩ V_{λ,μ} = ∅` for all `λ, μ ∈ Λ`. -/
theorem sumFree_capSet_iff (Λ : Finset F) :
    SumFree (capSet Λ) ↔ ∀ l ∈ Λ, ∀ m ∈ Λ, ∀ n ∈ Λ, ¬ Rel l m n := by
  constructor
  · rintro h l hl m hm n hn ⟨x, y, z, hx, hy, hz, hs, he⟩
    apply h _ (mk_mem_capSet hl hx) _ (mk_mem_capSet hm hy)
    have hz' := z_eq hs
    convert mk_mem_capSet hn hz using 1
    have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
    ext
    · simp only [Prod.fst_add]; exact hz'.symm
    · simp only [Prod.snd_add]; linear_combination he - n * z ^ 3 * h2
  · intro h p hp p' hp' hpp
    obtain ⟨l, hl, x, hx, rfl⟩ := mem_capSet.1 hp
    obtain ⟨m, hm, y, hy, rfl⟩ := mem_capSet.1 hp'
    obtain ⟨n, hn, z, hz, hzz⟩ := mem_capSet.1 hpp
    simp only [Prod.mk_add_mk, Prod.mk.injEq] at hzz
    refine h l hl m hm n hn ⟨x, y, z, hx, hy, hz, ?_, ?_⟩
    · rw [hzz.1, CharTwo.add_self_eq_zero]
    · rw [hzz.2, CharTwo.add_self_eq_zero]

theorem sumFree_capSet_iff_inV (Λ : Finset F) :
    SumFree (capSet Λ) ↔ ∀ l ∈ Λ, ∀ m ∈ Λ, ∀ n ∈ Λ, ¬ InV l m n := by
  simp only [sumFree_capSet_iff, rel_iff_inV]

end Criterion

/-! ### The three cases -/

/-- Three equal coefficients never satisfy `Rel`. -/
lemma not_rel_self {l : F} (hl : l ≠ 0) : ¬ Rel l l l := by
  rintro ⟨x, y, z, hx, hy, hz, hs, he⟩
  have hz' := z_eq hs
  subst hz'
  have : l * x ^ 3 + l * y ^ 3 + l * (x + y) ^ 3 = l * (x * y * (x + y)) := by
    linear_combination (l * (x ^ 3 + y ^ 3 + x * y * (x + y))) * (CharTwo.two_eq_zero (R := F))
  rw [this] at he
  exact mul_ne_zero hl (mul_ne_zero (mul_ne_zero hx hy) hz) he

/-- Two equal coefficients: `Rel λ λ ν` forces `tr n (ν/λ) = tr n 1`. -/
lemma tr_of_rel_two [Fintype F] {n : ℕ} (hq : Fintype.card F = 2 ^ n) {l v : F} (hl : l ≠ 0)
    (h : Rel l l v) : tr n (v / l) = tr n 1 := by
  obtain ⟨a, -, -, he⟩ := (rel_iff_inV l l v).1 h
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  have hv : v / l = a ^ 3 + (1 + a) ^ 3 := by
    rw [← he, ← mul_add, mul_div_cancel_left₀ _ hl]
  have key : a ^ 2 + a = v / l + 1 := by
    rw [hv]; linear_combination (-(a ^ 3 + a ^ 2 + a + 1)) * h2
  have := tr_artin (frob_fix hq a)
  rw [key, tr_add] at this
  exact char2_eq_of_add_eq_zero this

/-! ### Lemma 4: coverage by reciprocal dependence -/

lemma odd_cast_eq_one {k : ℕ} (hk : Odd k) : (k : F) = 1 := by
  obtain ⟨m, rfl⟩ := hk
  push_cast
  linear_combination (m : F) * (CharTwo.two_eq_zero (R := F))

/-- **Lemma 4.** If `|Λ|` is odd, `0 ∉ Λ` and `Σ_{λ∈Λ} 1/λ = 0`, then for every `c` there is
`λ ∈ Λ` with `tr n (c/λ) = 0`. -/
theorem exists_tr_zero_of_D [Fintype F] {n : ℕ} (hq : Fintype.card F = 2 ^ n) {Λ : Finset F}
    (hodd : Odd Λ.card) (hD : ∑ l ∈ Λ, l⁻¹ = 0) (c : F) : ∃ l ∈ Λ, tr n (c / l) = 0 := by
  by_contra hno
  push_neg at hno
  have hone : ∀ l ∈ Λ, tr n (c / l) = 1 := fun l hl =>
    (tr_eq_zero_or_one (frob_fix hq _)).resolve_left (hno l hl)
  have hsum : ∑ l ∈ Λ, tr n (c / l) = tr n (c * ∑ l ∈ Λ, l⁻¹) := by
    rw [mul_sum, tr_sum]; simp [div_eq_mul_inv]
  rw [hD, mul_zero, tr_zero, sum_congr rfl hone, sum_const, nsmul_eq_mul, mul_one,
    odd_cast_eq_one hodd] at hsum
  exact one_ne_zero hsum

/-- Lemma 4, diagonal form: every `c ∉ Λ` lies in some `V_{λ,λ}`. -/
theorem exists_diag_of_D [Fintype F] [DecidableEq F] {n : ℕ} (hq : Fintype.card F = 2 ^ n)
    (hn : Even n) (hn0 : 0 < n) {Λ : Finset F} (h0 : (0 : F) ∉ Λ) (hodd : Odd Λ.card)
    (hD : ∑ l ∈ Λ, l⁻¹ = 0) {c : F} (hc : c ∉ Λ) : ∃ l ∈ Λ, InV l l c := by
  obtain ⟨l, hl, htr⟩ := exists_tr_zero_of_D hq hodd hD c
  have hl0 : l ≠ 0 := fun e => h0 (e ▸ hl)
  obtain ⟨a, ha⟩ := artin_schreier hq hn0 (b := c / l + 1)
    (by rw [tr_add, htr, tr_one_of_even hn, add_zero])
  have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
  refine ⟨l, hl, a, fun e => hc ?_, fun e => hc ?_, ?_⟩
  · subst e
    have : c / l = 1 := by linear_combination -ha - h2
    rw [(div_eq_one_iff_eq hl0).1 this]; exact hl
  · subst e
    have : c / l = 1 := by linear_combination -ha
    rw [(div_eq_one_iff_eq hl0).1 this]; exact hl
  · have hcl : l * (c / l) = c := by field_simp
    linear_combination (-l) * ha - hcl + (l * a ^ 3 + 2 * l * a ^ 2 + 2 * l * a - c) * h2

/-! ### Assembly: complete cap from the conditions in `F` -/

/-- **Complete cap from (T), (I), (D), (V) in `F`.** -/
theorem capSet_complete [Fintype F] [DecidableEq F] {n : ℕ} (hq : Fintype.card F = 2 ^ n)
    (hn : Even n) (hn0 : 0 < n) {Λ : Finset F} (h0 : (0 : F) ∉ Λ)
    (hT : ∀ l ∈ Λ, ∀ v ∈ Λ, l ≠ v → tr n (v / l) = 1)
    (hI : ∀ l ∈ Λ, ∀ m ∈ Λ, ∀ v ∈ Λ, l ≠ m → m ≠ v → l ≠ v →
      ∀ a : F, l * a ^ 3 + m * (1 + a) ^ 3 ≠ v)
    (hodd : Odd Λ.card) (hD : ∑ l ∈ Λ, l⁻¹ = 0)
    (hV : ∀ w : F, w ≠ 0 → ∃ l ∈ Λ, ∃ m ∈ Λ, l ≠ m ∧ ∃ x : F, x ≠ 0 ∧ w = (l + m) * x ^ 3) :
    SumFree (capSet Λ) ∧ Covers (capSet Λ) := by
  constructor
  · rw [sumFree_capSet_iff]
    intro l hl m hm v hv hr
    have hl0 : l ≠ 0 := fun e => h0 (e ▸ hl)
    have hm0 : m ≠ 0 := fun e => h0 (e ▸ hm)
    have htwo : ∀ {p r : F}, p ∈ Λ → r ∈ Λ → p ≠ r → ¬ Rel p p r := by
      intro p r hp hr hpr hrel
      have hp0 : p ≠ 0 := fun e => h0 (e ▸ hp)
      have := tr_of_rel_two hq hp0 hrel
      rw [hT p hp r hr hpr, tr_one_of_even hn] at this
      exact one_ne_zero this
    by_cases hlm : l = m
    · subst hlm
      by_cases hlv : l = v
      · subst hlv; exact not_rel_self hl0 hr
      · exact htwo hl hv hlv hr
    · by_cases hmv : m = v
      · subst hmv; exact htwo hm hl (Ne.symm hlm) hr.swap13.swap12
      · by_cases hlv : l = v
        · subst hlv; exact htwo hl hm hlm hr.swap23
        · obtain ⟨a, -, -, he⟩ := (rel_iff_inV l m v).1 hr
          exact hI l hl m hm v hv hlm hmv hlv a he
  · intro w hw0 hwC
    obtain ⟨u, t⟩ := w
    by_cases hu : u = 0
    · subst hu
      have ht : t ≠ 0 := fun e => hw0 (by rw [e]; rfl)
      obtain ⟨l, hl, m, hm, -, x, hx, rfl⟩ := hV t ht
      refine ⟨_, mk_mem_capSet hl hx, _, mk_mem_capSet hm hx, ?_⟩
      simp only [Prod.mk_add_mk, CharTwo.add_self_eq_zero, add_mul]
    · set c := t / u ^ 3 with hcdef
      have hu3 : u ^ 3 ≠ 0 := pow_ne_zero _ hu
      have ht : t = c * u ^ 3 := by rw [hcdef, div_mul_cancel₀ _ hu3]
      have hc : c ∉ Λ := fun hcΛ => hwC (by rw [ht]; exact mk_mem_capSet hcΛ hu)
      obtain ⟨l, hl, a, ha0, ha1, he⟩ := exists_diag_of_D hq hn hn0 h0 hodd hD hc
      have ha1' : 1 + a ≠ 0 := fun e => ha1 (char2_eq_of_add_eq_zero e).symm
      refine ⟨_, mk_mem_capSet hl (mul_ne_zero ha0 hu), _,
        mk_mem_capSet hl (mul_ne_zero ha1' hu), ?_⟩
      simp only [Prod.mk_add_mk, Prod.mk.injEq]
      have h2 : (2 : F) = 0 := CharTwo.two_eq_zero
      constructor
      · linear_combination (a * u) * h2
      · rw [ht, ← he]; ring

end Asymp
