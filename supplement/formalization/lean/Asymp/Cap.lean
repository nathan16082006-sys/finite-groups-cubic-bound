import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.CharP.Two

/-!
# Caps and complete caps in elementary abelian 2-groups (Lemma 0)

Working definitions used throughout the development:

* `SumFree C` : no `a + b` (with `a, b ∈ C`, equal summands allowed) lies in `C`;
* `Covers C`  : every nonzero vector outside `C` is a sum of two elements of `C`.

Lemma 0 of the reconstructed proof: in a group of exponent 2, `SumFree` is equivalent to the
classical definition of a cap (no zero vector, no three distinct points with zero sum), and for
a cap, `Covers` is equivalent to completeness (maximality among caps).
-/

namespace Asymp

open Finset

variable {A : Type*}

/-- Sum-free form of the cap condition (`C ∩ (C + C) = ∅`, sums `a + a` included). -/
def SumFree [Add A] (C : Finset A) : Prop :=
  ∀ a ∈ C, ∀ b ∈ C, a + b ∉ C

/-- Covering form of completeness. -/
def Covers [AddZeroClass A] (C : Finset A) : Prop :=
  ∀ v : A, v ≠ 0 → v ∉ C → ∃ a ∈ C, ∃ b ∈ C, a + b = v

/-- Classical definition of a cap of `F₂ⁿ`: no zero vector, no three distinct points of sum `0`. -/
def IsCap [AddZeroClass A] (C : Finset A) : Prop :=
  (0 : A) ∉ C ∧ ∀ a ∈ C, ∀ b ∈ C, ∀ c ∈ C, a ≠ b → a ≠ c → b ≠ c → a + b + c ≠ 0

/-- Classical definition of a complete cap: a cap contained in no strictly larger cap. -/
def IsCompleteCap [AddZeroClass A] [DecidableEq A] (C : Finset A) : Prop :=
  IsCap C ∧ ∀ v : A, v ∉ C → ¬ IsCap (insert v C)

section Exponent2

variable [AddCommGroup A] (h2 : ∀ a : A, a + a = 0)
include h2

lemma add_add_cancel_left' (a b : A) : a + (a + b) = b := by rw [← add_assoc, h2, zero_add]
lemma add_add_cancel_right' (a b : A) : a + b + b = a := by rw [add_assoc, h2, add_zero]
lemma eq_of_add_eq_zero' {a b : A} (h : a + b = 0) : a = b := by
  have := add_add_cancel_right' h2 a b; rw [h, zero_add] at this; exact this.symm
lemma eq_zero_of_add_eq_left' {a b : A} (h : a + b = a) : b = 0 := by
  have := add_add_cancel_left' h2 a b; rw [h, h2] at this; exact this.symm
lemma eq_zero_of_add_eq_right' {a b : A} (h : a + b = b) : a = 0 := by
  have := add_add_cancel_right' h2 a b; rw [h, h2] at this; exact this.symm

/-- Lemma 0 (a): in exponent 2, cap ⟺ sum-free. -/
theorem isCap_iff_sumFree (C : Finset A) : IsCap C ↔ SumFree C := by
  constructor
  · rintro ⟨h0, h3⟩ a ha b hb hab
    by_cases e : a = b
    · subst e; rw [h2] at hab; exact h0 hab
    · have hac : a ≠ a + b := fun h =>
        h0 (eq_zero_of_add_eq_left' h2 h.symm ▸ hb)
      have hbc : b ≠ a + b := fun h =>
        h0 (eq_zero_of_add_eq_right' h2 h.symm ▸ ha)
      refine h3 a ha b hb (a + b) hab e hac hbc ?_
      rw [add_comm (a + b) (a + b)]; exact h2 _
  · intro h
    refine ⟨fun h0 => h 0 h0 0 h0 (by simpa using h0), ?_⟩
    intro a ha b hb c hc _ _ _ habc
    exact h a ha b hb (eq_of_add_eq_zero' h2 habc ▸ hc)

/-- Lemma 0 (b): a cap is complete iff every nonzero vector outside it is a sum of two
distinct points of the cap. -/
theorem isCompleteCap_iff [DecidableEq A] (C : Finset A) (hC : IsCap C) :
    IsCompleteCap C ↔ ∀ v : A, v ≠ 0 → v ∉ C → ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ a + b = v := by
  have hsf := (isCap_iff_sumFree h2 C).1 hC
  constructor
  · rintro ⟨-, hmax⟩ v hv0 hvC
    have hnot := hmax v hvC
    rw [isCap_iff_sumFree h2] at hnot
    by_contra hno
    push_neg at hno
    apply hnot
    intro a ha b hb hab
    rw [mem_insert] at ha hb hab
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rw [h2] at hab
      rcases hab with h | h
      · exact hv0 h.symm
      · exact hC.1 h
    · rcases hab with h | h
      · exact hC.1 (eq_zero_of_add_eq_left' h2 h ▸ hb)
      · by_cases e : b = a + b
        · exact hv0 (eq_zero_of_add_eq_right' h2 e.symm)
        · exact hno b hb (a + b) h e (by rw [add_comm a b]; exact add_add_cancel_left' h2 b a)
    · rcases hab with h | h
      · exact hC.1 (eq_zero_of_add_eq_right' h2 h ▸ ha)
      · by_cases e : a = a + b
        · exact hv0 (eq_zero_of_add_eq_left' h2 e.symm)
        · exact hno a ha (a + b) h e (add_add_cancel_left' h2 a b)
    · rcases hab with h | h
      · exact hno a ha b hb (fun e => by subst e; rw [h2] at h; exact hv0 h.symm) h
      · exact hsf a ha b hb h
  · intro hcov
    refine ⟨hC, fun v hvC hcap => ?_⟩
    have hsf' := (isCap_iff_sumFree h2 _).1 hcap
    by_cases hv0 : v = 0
    · subst hv0; exact hcap.1 (mem_insert_self _ _)
    obtain ⟨a, ha, b, hb, -, hab⟩ := hcov v hv0 hvC
    exact hsf' a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) (hab ▸ mem_insert_self _ _)

/-- A sum-free set that covers is a complete cap in the classical sense. -/
theorem isCompleteCap_of_sumFree_covers [DecidableEq A] (C : Finset A) (hsf : SumFree C)
    (hcov : Covers C) : IsCompleteCap C := by
  have hC : IsCap C := (isCap_iff_sumFree h2 C).2 hsf
  refine (isCompleteCap_iff h2 C hC).2 fun v hv0 hvC => ?_
  obtain ⟨a, ha, b, hb, hab⟩ := hcov v hv0 hvC
  refine ⟨a, ha, b, hb, fun e => ?_, hab⟩
  subst e; rw [h2] at hab; exact hv0 hab.symm

end Exponent2

end Asymp
