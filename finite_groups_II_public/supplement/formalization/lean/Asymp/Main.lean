import Asymp.ExplicitGroup
import Asymp.Seeds.Seed14A
import Asymp.Seeds.Seed14B
import Asymp.Seeds.Seed16
import Phase4A.Theory
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Order.LiminfLimsup

/-!
# Priority 4 — the infinite family, the asymptotic consequence, `N(k)`

Three layers, kept separate as requested:

1. **Existence of the family** (`family_seed14A`, `family_seed14B`, `family_seed16`): for every
   `d` prime to 6 there is a finite group of order `2^(3td)` (`t = 14, 14, 16`) with a locally
   maximal product-free set of size `5 (2^(td) - 1)`.
2. **Asymptotic consequence, without `N`** (`lmpfs_cube_ratio`, `exponent_three_optimal`,
   `exponent_three`): groups with LMPFS of size `k ≥ M` and `k³ < 125 |G|` exist for every `M`;
   combined with the phase 4A bound `|G| ≤ 9k³ + 2k + 1`, the exponent 3 is optimal.
3. **Formalisation of `N(k)`** (`N`, `N_le`, `le_N`, `N_family14`, `N_family16`, `limsup_N`):
   `N(k)` = largest order of a finite group (in `Type`) with an LMPFS of size `k` (or 0);
   `1/125 ≤ limsup N(k)/k³ ≤ 9`.  Nothing is claimed about `liminf`.

The theorem does not depend on any seed census nor on Theorem R.
-/

set_option linter.unusedSectionVars false

namespace Asymp

open Finset Polynomial Asymp.GF2 Filter

/-! ### Generic assembly: seed ⟹ LMPFS of size `|Λ| (|F| - 1)` in a group of order `|F|³` -/

/-- From a seed and an embedding `K → F` of degree `d` prime to 6. -/
theorem lmpfs_of_seed {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]
    (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (φ : K →+* F)
    {s d : ℕ} {Λ : Finset K} (hseed : Seed K s Λ) (h1 : (1 : K) ∈ Λ)
    (hF : Fintype.card F = 2 ^ (s * d)) (hd : Nat.Coprime d 6) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (S : Finset G),
      Fintype.card G = 2 ^ (3 * (s * d)) ∧ S.card = Λ.card * (2 ^ (s * d) - 1) ∧
        Phase4A.LocallyMaximal S := by
  obtain ⟨hsf, hcov⟩ := extension_complete φ hseed hF hd
  have h1' : (1 : F) ∈ Λ.image φ := mem_image.2 ⟨1, h1, map_one φ⟩
  obtain ⟨G, hG, hfin, S, hcard, hS, hlm⟩ :=
    exists_group_of_cap F hsf hcov fun x hx => graph_mem_capSet h1' hx
  refine ⟨G, hG, hfin, S, ?_, ?_, hlm⟩
  · rw [hcard, hF, ← pow_mul, mul_comm]
  · rw [hS, card_capSet, card_image_of_injective _ φ.injective, hF]

/-! ### Embedding `F₂[X]/(P)` into `GF(2^n)` for `s ∣ n` -/

section Embed

variable {P s : ℕ} [Fact (Irreducible (enc P))]

noncomputable instance (n : ℕ) : Fintype (GaloisField 2 n) := Fintype.ofFinite _
noncomputable instance (n : ℕ) : DecidableEq (GaloisField 2 n) := Classical.decEq _

lemma card_galoisField {n : ℕ} (hn : n ≠ 0) : Fintype.card (GaloisField 2 n) = 2 ^ n := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 n hn]

/-- A root of `enc P` in `GF(2^n)` (`s ∣ n`, `n ≠ 0`), hence an embedding. -/
theorem exists_embed (hbit : P.testBit s = true) (hlt : P < 2 ^ (s + 1)) {n : ℕ} (hsn : s ∣ n)
    (hn : n ≠ 0) : Nonempty (AdjoinRoot (enc P) →+* GaloisField 2 n) := by
  have hq : AdjoinRoot.root (enc P) ^ 2 ^ s = AdjoinRoot.root (enc P) := by
    rw [← card_K (P := P) hbit hlt]; exact FiniteField.pow_card _
  have hpow : ∀ j : ℕ, AdjoinRoot.root (enc P) ^ 2 ^ (s * j) = AdjoinRoot.root (enc P) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hq]
  obtain ⟨m, rfl⟩ := hsn
  set f : (ZMod 2)[X] := X ^ 2 ^ (s * m) - X
  have hθ := hpow m
  have hdvd : enc P ∣ f := by
    rw [← AdjoinRoot.mk_eq_zero]
    simp only [f, map_sub, map_pow, AdjoinRoot.mk_X, hθ, sub_self]
  have hf0 : f ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero (ZMod 2) hn (by norm_num)
  have hsplit : Splits (algebraMap (ZMod 2) (GaloisField 2 (s * m))) f :=
    IsSplittingField.splits (GaloisField 2 (s * m)) f
  have hP : Splits (algebraMap (ZMod 2) (GaloisField 2 (s * m))) (enc P) :=
    splits_of_splits_of_dvd _ hf0 hsplit hdvd
  have hdeg : degree (enc P) ≠ 0 := by
    rw [degree_eq_natDegree (Fact.out : Irreducible (enc P)).ne_zero, natDegree_enc_eq hbit hlt]
    intro h
    have hs : s = 0 := by exact_mod_cast h
    subst hs; simp at hn
  obtain ⟨y, hy⟩ := exists_root_of_splits _ hP hdeg
  exact ⟨AdjoinRoot.lift (algebraMap (ZMod 2) (GaloisField 2 (s * m))) y hy⟩

end Embed

/-! ### Layer 1 — the infinite families -/

section Family

open Asymp.Seeds

/-- Generic family theorem for a kernel-checked seed certificate with `1 ∈ Λ`. -/
theorem family_of_cert (c : SeedCert) [Fact (Irreducible (enc c.P))]
    (hM : c.checkModulus = true) (hseed : Seed (AdjoinRoot (enc c.P)) c.s c.Λ)
    (h1 : (1 : AdjoinRoot (enc c.P)) ∈ c.Λ) (d : ℕ) (hd : Nat.Coprime d 6) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (S : Finset G),
      Fintype.card G = 2 ^ (3 * (c.s * d)) ∧ S.card = c.Λ.card * (2 ^ (c.s * d) - 1) ∧
        Phase4A.LocallyMaximal S := by
  simp only [SeedCert.checkModulus, Bool.and_eq_true, decide_eq_true_eq] at hM
  obtain ⟨⟨⟨⟨hbit, hlt⟩, hs⟩, -⟩, -⟩ := hM
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have hn : c.s * d ≠ 0 := Nat.mul_ne_zero (by omega) hd0
  obtain ⟨φ⟩ := exists_embed (P := c.P) (s := c.s) hbit hlt (dvd_mul_right c.s d) hn
  exact lmpfs_of_seed (GaloisField 2 (c.s * d)) φ hseed h1 (card_galoisField hn) hd

lemma one_mem_Λ (c : SeedCert) [Fact (Irreducible (enc c.P))] (h : 1 ∈ c.codes) : (1 : AdjoinRoot (enc c.P)) ∈ c.Λ := by
  rw [SeedCert.mem_Λ]
  obtain ⟨p, hp, hp1⟩ := List.mem_map.1 h
  exact ⟨p, hp, by rw [hp1, elt_one]⟩

lemma card_Λ (c : SeedCert) [Fact (Irreducible (enc c.P))] (hM : c.checkModulus = true) (hD : c.checkD = true) :
    c.Λ.card = c.codes.length := by
  simp only [SeedCert.checkModulus, Bool.and_eq_true, decide_eq_true_eq] at hM
  obtain ⟨⟨⟨⟨hbit, hlt⟩, hs⟩, -⟩, -⟩ := hM
  simp only [SeedCert.checkD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at hD
  obtain ⟨⟨⟨hpairs, hnodup⟩, -⟩, -⟩ := hD
  have hcodes : ∀ l ∈ c.codes, l < 2 ^ c.s := by
    intro l hl
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
    exact (hpairs p hp).1.1.2
  have hmapnodup : (c.codes.map (elt c.P)).Nodup :=
    hnodup.map_on fun x hx y hy h => elt_injective hbit hlt hs (hcodes x hx) (hcodes y hy) h
  rw [SeedCert.Λ, List.toFinset_card_of_nodup hmapnodup, List.length_map]

/-- **Family A (degree-14 seed {1, 4865, 5100, 6331, 13751}).** -/
theorem family_seed14A (d : ℕ) (hd : Nat.Coprime d 6) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (S : Finset G),
      Fintype.card G = 2 ^ (42 * d) ∧ S.card = 5 * (2 ^ (14 * d) - 1) ∧
        Phase4A.LocallyMaximal S := by
  have := family_of_cert seed14ACert seed14A_modulus seed14A
    (one_mem_Λ _ (by decide)) d hd
  rwa [card_Λ _ seed14A_modulus seed14A_D, show seed14ACert.s = 14 from rfl,
    show seed14ACert.codes.length = 5 from rfl, ← mul_assoc] at this

/-- **Family B (degree-14 seed {1, 786, 7486, 7490, 16076}).** -/
theorem family_seed14B (d : ℕ) (hd : Nat.Coprime d 6) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (S : Finset G),
      Fintype.card G = 2 ^ (42 * d) ∧ S.card = 5 * (2 ^ (14 * d) - 1) ∧
        Phase4A.LocallyMaximal S := by
  have := family_of_cert seed14BCert seed14B_modulus seed14B
    (one_mem_Λ _ (by decide)) d hd
  rwa [card_Λ _ seed14B_modulus seed14B_D, show seed14BCert.s = 14 from rfl,
    show seed14BCert.codes.length = 5 from rfl, ← mul_assoc] at this

/-- **Family C (degree-16 seed {1, 36402, 29318, 41058, 42575}, the original witness).** -/
theorem family_seed16 (d : ℕ) (hd : Nat.Coprime d 6) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (S : Finset G),
      Fintype.card G = 2 ^ (48 * d) ∧ S.card = 5 * (2 ^ (16 * d) - 1) ∧
        Phase4A.LocallyMaximal S := by
  have := family_of_cert seed16Cert seed16_modulus seed16
    (one_mem_Λ _ (by decide)) d hd
  rwa [card_Λ _ seed16_modulus seed16_D, show seed16Cert.s = 16 from rfl,
    show seed16Cert.codes.length = 5 from rfl, ← mul_assoc] at this

end Family

/-! ### Layer 2 — asymptotic consequences (no `N`) -/

section Asymptotic

/-- The phase 4A upper bound, in the form `|G| ≤ 9k³ + 2k + 1`. -/
theorem upper_bound (G : Type*) [Group G] [Fintype G] (S : Finset G)
    (h : Phase4A.LocallyMaximal S) : Fintype.card G ≤ 9 * S.card ^ 3 + 2 * S.card + 1 := by
  classical
  have := Phase4A.universal_cubic h
  have hk : 1 ≤ S.card := card_pos.2 h.1
  have e : (3 * S.card + 1) * (3 * S.card * S.card - S.card + 1) =
      9 * S.card ^ 3 + 2 * S.card + 1 := by
    obtain ⟨j, hj⟩ : ∃ j, S.card = j + 1 := ⟨S.card - 1, by omega⟩
    rw [hj]
    have : 3 * (j + 1) * (j + 1) - (j + 1) + 1 = 3 * j * j + 5 * j + 3 := by ring_nf; omega
    rw [this]; ring
  omega

lemma coprime_six_mul_add_one (m : ℕ) : Nat.Coprime (6 * m + 1) 6 := by
  simp [Nat.coprime_comm, Nat.Coprime, Nat.gcd_comm]

/-- Along the family, `k³ < 125 |G|`, for arbitrarily large `k`. -/
theorem lmpfs_cube_ratio (M : ℕ) :
    ∃ k ≥ M, ∃ (G : Type) (_ : Group G) (_ : Fintype G) (S : Finset G),
      S.card = k ∧ Phase4A.LocallyMaximal S ∧ k ^ 3 < 125 * Fintype.card G := by
  obtain ⟨G, hG, hfin, S, hcard, hS, hlm⟩ := family_seed16 (6 * M + 1) (coprime_six_mul_add_one M)
  have hG3 : Fintype.card G = (2 ^ (16 * (6 * M + 1))) ^ 3 := by
    rw [hcard, ← pow_mul]; congr 1; ring
  have hlow : 16 * (6 * M + 1) < 2 ^ (16 * (6 * M + 1)) := Nat.lt_two_pow_self
  generalize 2 ^ (16 * (6 * M + 1)) = q at hG3 hS hlow
  refine ⟨S.card, ?_, G, hG, hfin, S, rfl, hlm, ?_⟩
  · rw [hS]; omega
  · rw [hS, hG3]
    have : q - 1 < q := by omega
    have h3 : (q - 1) ^ 3 < q ^ 3 := Nat.pow_lt_pow_left this (by norm_num)
    calc (5 * (q - 1)) ^ 3 = 125 * (q - 1) ^ 3 := by ring
      _ < 125 * q ^ 3 := by omega

/-- `sup N(k)/k² = ∞`: for every `C` there is an LMPFS with `C |S|² < |G|`. -/
theorem lmpfs_not_quadratic (C : ℕ) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (S : Finset G),
      Phase4A.LocallyMaximal S ∧ C * S.card ^ 2 < Fintype.card G := by
  obtain ⟨G, hG, hfin, S, hcard, hS, hlm⟩ := family_seed16 (6 * C + 1) (coprime_six_mul_add_one C)
  have hG3 : Fintype.card G = (2 ^ (16 * (6 * C + 1))) ^ 3 := by
    rw [hcard, ← pow_mul]; congr 1; ring
  have hlow : 16 * (6 * C + 1) < 2 ^ (16 * (6 * C + 1)) := Nat.lt_two_pow_self
  generalize 2 ^ (16 * (6 * C + 1)) = q at hG3 hS hlow
  have hqC : 25 * C < q := by omega
  refine ⟨G, hG, hfin, S, hlm, ?_⟩
  rw [hS, hG3]
  have h1 : (q - 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (Nat.sub_le q 1) 2
  have hq0 : 0 < q := by omega
  have hq2 : 0 < q ^ 2 := pow_pos hq0 2
  calc C * (5 * (q - 1)) ^ 2 = 25 * C * (q - 1) ^ 2 := by ring
    _ ≤ 25 * C * q ^ 2 := Nat.mul_le_mul_left _ h1
    _ < q * q ^ 2 := Nat.mul_lt_mul_of_pos_right hqC hq2
    _ = q ^ 3 := by ring

/-- **The exponent 3 cannot be lowered.** -/
theorem exponent_three_optimal (e : ℝ) (he : e < 3) (C : ℝ) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (S : Finset G),
      Phase4A.LocallyMaximal S ∧ C * (S.card : ℝ) ^ e < Fintype.card G := by
  have hpos : 0 < 3 - e := by linarith
  set C' := max C 0
  have hev : ∀ᶠ k : ℕ in atTop, 125 * C' ≤ (k : ℝ) ^ (3 - e) :=
    ((tendsto_rpow_atTop hpos).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop _
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  obtain ⟨k, hk, G, hG, hfin, S, hS, hlm, hcube⟩ := lmpfs_cube_ratio (M + 1)
  refine ⟨G, hG, hfin, S, hlm, ?_⟩
  rw [hS]
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h1 : 125 * C' ≤ (k : ℝ) ^ (3 - e) := hM k (by omega)
  have hcube' : (k : ℝ) ^ (3 : ℝ) < 125 * Fintype.card G := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact_mod_cast hcube
  have hsplit : (k : ℝ) ^ (3 : ℝ) = (k : ℝ) ^ e * (k : ℝ) ^ (3 - e) := by
    rw [← Real.rpow_add hk0]; ring_nf
  have hke : 0 < (k : ℝ) ^ e := Real.rpow_pos_of_pos hk0 e
  calc C * (k : ℝ) ^ e ≤ C' * (k : ℝ) ^ e := by
        apply mul_le_mul_of_nonneg_right (le_max_left _ _) hke.le
    _ = (125 * C') * (k : ℝ) ^ e / 125 := by ring
    _ ≤ (k : ℝ) ^ (3 - e) * (k : ℝ) ^ e / 125 := by gcongr
    _ = (k : ℝ) ^ (3 : ℝ) / 125 := by rw [hsplit]; ring
    _ < Fintype.card G := by linarith

/-- **Optimality of the exponent 3** (combination with phase 4A): a cubic bound holds for all
LMPFS, and no bound `C |S|^e` with `e < 3` does. -/
theorem exponent_three :
    (∀ (G : Type) [Group G] [Fintype G] (S : Finset G), Phase4A.LocallyMaximal S →
        (Fintype.card G : ℝ) ≤ 12 * (S.card : ℝ) ^ 3) ∧
      ∀ e : ℝ, e < 3 → ¬ ∃ C : ℝ, ∀ (G : Type) [Group G] [Fintype G] (S : Finset G),
        Phase4A.LocallyMaximal S → (Fintype.card G : ℝ) ≤ C * (S.card : ℝ) ^ e := by
  refine ⟨fun G _ _ S h => ?_, fun e he ⟨C, hC⟩ => ?_⟩
  · have hb := upper_bound G S h
    have hk : 1 ≤ S.card := card_pos.2 h.1
    have : 9 * S.card ^ 3 + 2 * S.card + 1 ≤ 12 * S.card ^ 3 := by
      have : S.card ≤ S.card ^ 3 := by
        calc S.card = S.card ^ 1 := (pow_one _).symm
          _ ≤ S.card ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
      have : 1 ≤ S.card ^ 3 := Nat.one_le_pow _ _ hk
      omega
    exact_mod_cast hb.trans this
  · obtain ⟨G, hG, hfin, S, hlm, hlt⟩ := exponent_three_optimal e he C
    exact absurd (hC G S hlm) (not_le.2 hlt)

end Asymptotic

/-! ### Layer 3 — the function `N(k)` -/

section NFunction

/-- The set of orders of finite groups (in `Type`) having an LMPFS of size `k`. -/
def orders (k : ℕ) : Set ℕ :=
  {n | ∃ (G : Type) (_ : Group G) (_ : Fintype G) (S : Finset G),
    Fintype.card G = n ∧ S.card = k ∧ Phase4A.LocallyMaximal S}

/-- `N(k)`: the largest order of a finite group with an LMPFS of size `k` (`0` if none). -/
noncomputable def N (k : ℕ) : ℕ := sSup (orders k)

lemma orders_bdd (k : ℕ) : BddAbove (orders k) :=
  ⟨9 * k ^ 3 + 2 * k + 1, by
    rintro n ⟨G, hG, hfin, S, rfl, rfl, h⟩
    exact upper_bound G S h⟩

/-- Upper bound (phase 4A). -/
theorem N_le (k : ℕ) : N k ≤ 9 * k ^ 3 + 2 * k + 1 := by
  rcases (orders k).eq_empty_or_nonempty with h | h
  · rw [N, h, csSup_empty]; exact Nat.zero_le _
  · exact csSup_le h fun n ⟨G, hG, hfin, S, hn, hk, hS⟩ => hn ▸ hk ▸ upper_bound G S hS

theorem le_N {k : ℕ} (G : Type) [Group G] [Fintype G] (S : Finset G) (hk : S.card = k)
    (h : Phase4A.LocallyMaximal S) : Fintype.card G ≤ N k :=
  le_csSup (orders_bdd k) ⟨G, inferInstance, inferInstance, S, rfl, hk, h⟩

/-- **`N(5(2^(14d) - 1)) ≥ 2^(42d)` for `gcd(d, 6) = 1`.** -/
theorem N_family14 (d : ℕ) (hd : Nat.Coprime d 6) : 2 ^ (42 * d) ≤ N (5 * (2 ^ (14 * d) - 1)) := by
  obtain ⟨G, hG, hfin, S, hcard, hS, hlm⟩ := family_seed14A d hd
  exact hcard ▸ le_N G S hS hlm

/-- **`N(5(2^(16d) - 1)) ≥ 2^(48d)` for `gcd(d, 6) = 1`.** -/
theorem N_family16 (d : ℕ) (hd : Nat.Coprime d 6) : 2 ^ (48 * d) ≤ N (5 * (2 ^ (16 * d) - 1)) := by
  obtain ⟨G, hG, hfin, S, hcard, hS, hlm⟩ := family_seed16 d hd
  exact hcard ▸ le_N G S hS hlm

lemma N_div_cube_le (k : ℕ) (hk : 1 ≤ k) : (N k : ℝ) / (k : ℝ) ^ 3 ≤ 12 := by
  have hk' : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
  rw [div_le_iff₀ hk']
  have h1 := N_le k
  have : 9 * k ^ 3 + 2 * k + 1 ≤ 12 * k ^ 3 := by
    have : k ≤ k ^ 3 := by
      calc k = k ^ 1 := (pow_one _).symm
        _ ≤ k ^ 3 := Nat.pow_le_pow_right hk (by norm_num)
    have : 1 ≤ k ^ 3 := Nat.one_le_pow _ _ hk
    omega
  exact_mod_cast h1.trans this

/-- **`limsup_{k→∞} N(k)/k³ ≥ 1/125`.** -/
theorem limsup_N_ge : (1 / 125 : ℝ) ≤ limsup (fun k : ℕ => (N k : ℝ) / (k : ℝ) ^ 3) atTop := by
  apply le_limsup_of_frequently_le
  · rw [frequently_atTop]
    intro M
    obtain ⟨k, hk, G, hG, hfin, S, hS, hlm, hcube⟩ := lmpfs_cube_ratio (M + 1)
    refine ⟨k, by omega, ?_⟩
    have hk0 : (0 : ℝ) < (k : ℝ) ^ 3 := by
      have : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      positivity
    rw [le_div_iff₀ hk0]
    have hN : (Fintype.card G : ℝ) ≤ N k := by exact_mod_cast le_N G S hS hlm
    have : ((k ^ 3 : ℕ) : ℝ) < 125 * (Fintype.card G : ℝ) := by exact_mod_cast hcube
    push_cast at this
    linarith
  · exact isBoundedUnder_of_eventually_le (a := 12)
      (eventually_atTop.2 ⟨1, fun k hk => N_div_cube_le k hk⟩)

/-- **`limsup_{k→∞} N(k)/k³ ≤ 9`** (phase 4A bound). -/
theorem limsup_N_le : limsup (fun k : ℕ => (N k : ℝ) / (k : ℝ) ^ 3) atTop ≤ 9 := by
  apply le_of_forall_pos_le_add
  intro ε hε
  apply limsup_le_of_le
  · exact isCoboundedUnder_le_of_le atTop (x := 0) fun k => by positivity
  · obtain ⟨K, hK⟩ : ∃ K : ℕ, 3 / ε < K := exists_nat_gt (3 / ε)
    rw [eventually_atTop]
    refine ⟨K + 1, fun k hk => ?_⟩
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have hk0 : (0 : ℝ) < k := by linarith
    have hk3 : (0 : ℝ) < (k : ℝ) ^ 3 := by positivity
    rw [div_le_iff₀ hk3]
    have h1 : (N k : ℝ) ≤ 9 * (k : ℝ) ^ 3 + 2 * k + 1 := by exact_mod_cast N_le k
    have hKk : (K : ℝ) < k := by exact_mod_cast (show K < k by omega)
    have h3 : 3 < ε * k := by
      have := (div_lt_iff₀ hε).1 (hK.trans hKk); linarith
    have h2 : 2 * (k : ℝ) + 1 ≤ 3 * k * k := by nlinarith
    have : 3 * (k : ℝ) * k ≤ ε * (k : ℝ) ^ 3 := by
      have : 3 * (k : ℝ) * k ≤ ε * k * (k * k) := by nlinarith
      nlinarith
    nlinarith

/-- `N(k)/k²` is unbounded. -/
theorem N_not_quadratic : ¬ BddAbove (Set.range fun k : ℕ => (N k : ℝ) / (k : ℝ) ^ 2) := by
  rintro ⟨B, hB⟩
  obtain ⟨C, hC⟩ := exists_nat_gt B
  obtain ⟨G, hG, hfin, S, hlm, hlt⟩ := lmpfs_not_quadratic C
  have hk : 1 ≤ S.card := card_pos.2 hlm.1
  have hk0 : (0 : ℝ) < (S.card : ℝ) ^ 2 := by
    have : (0 : ℝ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
    positivity
  have hmem := hB ⟨S.card, rfl⟩
  simp only at hmem
  rw [div_le_iff₀ hk0] at hmem
  have hN : (Fintype.card G : ℝ) ≤ N S.card := by exact_mod_cast le_N G S rfl hlm
  have : ((C * S.card ^ 2 : ℕ) : ℝ) < Fintype.card G := by exact_mod_cast hlt
  push_cast at this
  nlinarith

end NFunction

end Asymp
