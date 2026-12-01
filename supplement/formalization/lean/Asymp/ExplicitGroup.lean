import Asymp.CentralExt
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.FieldTheory.Finite.Basic

/-!
# Priority 1 — the explicit group of order `q³`

`F` is a finite field of characteristic 2 with an `F₂`-basis `b`.  On `G = F × (F × F)`:

  `(x, (u, z)) · (y, (v, w)) = (x + y, (u + v + x ∧ y, z + w + x y²))`

where `x ∧ y` is the coordinatewise product ("and") of the `b`-coordinates.  This is the
group of Lemma 6 of the reconstructed proof.  Squares are `(x, (u, z))² = (0, (x, x³))`.

Main result (`explicit_locallyMaximal`): for every sum-free, covering `C ⊆ F × F` containing the
graph `{(x, x³) : x ≠ 0}`, the set `{0} × C` is a locally maximal product-free set of `G`, with
`|{0} × C| = |C|` and `|G| = |F|³`.
-/

namespace Asymp

open Finset

section Char2

variable {F : Type*} [Field F] [CharP F 2]

lemma sq_add_char2 (y z : F) : (y + z) ^ 2 = y ^ 2 + z ^ 2 := CharTwo.add_sq y z

lemma char2_add_self (x : F) : x + x = 0 := CharTwo.add_self_eq_zero x

lemma prod_add_self (p : F × F) : p + p = 0 := by
  ext <;> simp [char2_add_self]

end Char2

section Basis

variable {F : Type*} [Field F] [Algebra (ZMod 2) F] {ι : Type*} [Fintype ι]
  (b : Basis ι (ZMod 2) F)

/-- Coordinatewise product ("and") of the `b`-coordinates. -/
noncomputable def andB (x y : F) : F := ∑ i, (b.repr x i * b.repr y i) • b i

lemma andB_add_left (x y z : F) : andB b (x + y) z = andB b x z + andB b y z := by
  simp only [andB, map_add, Finsupp.add_apply, add_mul, add_smul, Finset.sum_add_distrib]

lemma andB_add_right (x y z : F) : andB b x (y + z) = andB b x y + andB b x z := by
  simp only [andB, map_add, Finsupp.add_apply, mul_add, add_smul, Finset.sum_add_distrib]

lemma zmod2_mul_self (r : ZMod 2) : r * r = r := by
  fin_cases r <;> rfl

/-- `x ∧ x = x`. -/
lemma andB_self (x : F) : andB b x x = x := by
  simp only [andB, zmod2_mul_self]
  exact b.sum_repr x

variable [CharP F 2]


/-- The biadditive map `β(x, y) = (x ∧ y, x y²)`. -/
noncomputable def betaE : F →+ F →+ F × F :=
  bilin (fun x y => (andB b x y, x * y ^ 2))
    (fun x y z => by ext <;> simp [andB_add_left, add_mul])
    (fun x y z => by ext <;> simp [andB_add_right, sq_add_char2, mul_add])

@[simp] lemma betaE_apply (x y : F) : betaE b x y = (andB b x y, x * y ^ 2) := rfl

/-- The explicit group of the construction. -/
abbrev ExplicitGroup := CExt (betaE b)

/-- Explicit multiplication law. -/
lemma explicit_mul (g h : ExplicitGroup b) :
    g * h = ⟨g.x + h.x, (g.a.1 + h.a.1 + andB b g.x h.x, g.a.2 + h.a.2 + g.x * h.x ^ 2)⟩ := by
  ext <;> rfl

/-- Squares: `(x, (u, z))² = (0, (x, x³))`. -/
lemma explicit_sq (g : ExplicitGroup b) : g * g = CExt.ι (betaE b) (g.x, g.x ^ 3) := by
  rw [CExt.sq_eq char2_add_self prod_add_self, betaE_apply, andB_self]
  congr 2; ring

variable [DecidableEq F]

/-- **Priority 1, explicit form.** -/
theorem explicit_locallyMaximal [Fintype F] {C : Finset (F × F)} (hsf : SumFree C)
    (hcov : Covers C) (hgraph : ∀ x : F, x ≠ 0 → (x, x ^ 3) ∈ C) :
    Phase4A.LocallyMaximal (CExt.lift (β := betaE b) C) ∧
      (CExt.lift (β := betaE b) C).card = C.card ∧
      Fintype.card (ExplicitGroup b) = Fintype.card F ^ 3 := by
  refine ⟨?_, CExt.card_lift C, ?_⟩
  · refine CExt.locallyMaximal_of_cap char2_add_self prod_add_self
      ⟨_, hgraph 1 one_ne_zero⟩ hsf hcov fun x hx => ?_
    rw [betaE_apply, andB_self]
    have : x * x ^ 2 = x ^ 3 := by ring
    rw [this]; exact hgraph x hx
  · rw [CExt.card, Fintype.card_prod]; ring

end Basis

/-- **Priority 1, existence form**: from a complete cap containing the graph of `x ↦ x³` in
`F × F` (`F` a finite field of characteristic 2) one gets a group of order `|F|³` with a
locally maximal product-free set of size `|C|`. -/
theorem exists_group_of_cap (F : Type) [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {C : Finset (F × F)} (hsf : SumFree C) (hcov : Covers C)
    (hgraph : ∀ x : F, x ≠ 0 → (x, x ^ 3) ∈ C) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (S : Finset G),
      Fintype.card G = Fintype.card F ^ 3 ∧ S.card = C.card ∧ Phase4A.LocallyMaximal S := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Algebra (ZMod 2) F := ZMod.algebra F 2
  haveI : Module.Finite (ZMod 2) F := Module.Finite.of_finite
  haveI : Module.Free (ZMod 2) F := Module.Free.of_divisionRing (ZMod 2) F
  let b := Module.finBasis (ZMod 2) F
  obtain ⟨h1, h2, h3⟩ := explicit_locallyMaximal b hsf hcov hgraph
  exact ⟨ExplicitGroup b, inferInstance, inferInstance, _, h3, h2, h1⟩

end Asymp
