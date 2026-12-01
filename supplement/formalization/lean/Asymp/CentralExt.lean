import Phase4A.Theory
import Asymp.Cap
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Hom.Instances

/-!
# Priority 1 — central extensions given by a biadditive map; LMPFS from complete caps

For abelian groups `V`, `A` and a biadditive map `β : V →+ V →+ A`, the set `V × A` with

  `(x, a) · (y, b) = (x + y, a + b + β x y)`

is a group (`CExt β`).  When `V` and `A` have exponent 2, every square lies in the central
subgroup `{0} × A`: `(x, a)² = (0, β x x)`.  Main theorem (`locallyMaximal_of_cap`): if
`C ⊆ A` is sum-free, covers `A ∖ (C ∪ {0})` and contains `β x x` for all `x ≠ 0`, then
`S = {0} × C` is a locally maximal product-free set of `CExt β` (definitions of phase 4A).

Everything here is checked: associativity, inverses, squares, centrality, product-freeness,
local maximality and the order `|V|·|A|`.
-/

namespace Asymp

open Finset

/-- Biadditive map from a function additive in each variable. -/
def bilin {V A : Type*} [AddCommGroup V] [AddCommGroup A] (f : V → V → A)
    (h1 : ∀ x y z, f (x + y) z = f x z + f y z) (h2 : ∀ x y z, f x (y + z) = f x y + f x z) :
    V →+ V →+ A :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (f x) (h2 x)) (fun x y => by
    ext z; simp [h1])

@[simp] lemma bilin_apply {V A : Type*} [AddCommGroup V] [AddCommGroup A] (f : V → V → A) (h1 h2)
    (x y : V) : bilin f h1 h2 x y = f x y := rfl

variable {V A : Type*} [AddCommGroup V] [AddCommGroup A]

/-- The group `V × A` with law `(x,a)(y,b) = (x+y, a+b+β x y)`. -/
@[ext] structure CExt (β : V →+ V →+ A) where
  /-- first coordinate (in `V`) -/
  x : V
  /-- second coordinate (in `A`) -/
  a : A

namespace CExt

variable (β : V →+ V →+ A)

instance : Mul (CExt β) := ⟨fun g h => ⟨g.x + h.x, g.a + h.a + β g.x h.x⟩⟩
instance : One (CExt β) := ⟨⟨0, 0⟩⟩
instance : Inv (CExt β) := ⟨fun g => ⟨-g.x, -g.a + β g.x g.x⟩⟩

variable {β}

@[simp] lemma mul_x (g h : CExt β) : (g * h).x = g.x + h.x := rfl
@[simp] lemma mul_a (g h : CExt β) : (g * h).a = g.a + h.a + β g.x h.x := rfl
@[simp] lemma one_x : (1 : CExt β).x = 0 := rfl
@[simp] lemma one_a : (1 : CExt β).a = 0 := rfl
@[simp] lemma inv_x (g : CExt β) : g⁻¹.x = -g.x := rfl
@[simp] lemma inv_a (g : CExt β) : g⁻¹.a = -g.a + β g.x g.x := rfl

variable (β)

/-- Associativity follows from biadditivity of `β`; inverses are `(x,a)⁻¹ = (-x, -a + β x x)`. -/
instance instGroup : Group (CExt β) where
  mul_assoc g h k := by
    ext
    · simp [add_assoc]
    · simp only [mul_a, mul_x, map_add, AddMonoidHom.add_apply]; abel
  one_mul g := by ext <;> simp
  mul_one g := by ext <;> simp
  inv_mul_cancel g := by
    ext
    · simp
    · simp only [mul_a, inv_a, inv_x, one_a, map_neg, AddMonoidHom.neg_apply]; abel

/-- The underlying bijection with `V × A`. -/
def equivProd : CExt β ≃ V × A where
  toFun g := (g.x, g.a)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [DecidableEq V] [DecidableEq A] : DecidableEq (CExt β) :=
  (equivProd β).decidableEq

instance [Fintype V] [Fintype A] : Fintype (CExt β) :=
  Fintype.ofEquiv (V × A) (equivProd β).symm

/-- Order of the group: `|V| · |A|`. -/
theorem card [Fintype V] [Fintype A] :
    Fintype.card (CExt β) = Fintype.card V * Fintype.card A := by
  rw [Fintype.card_congr (equivProd β), Fintype.card_prod]

/-- Inclusion of `A` as the subgroup `{0} × A`. -/
def ι (a : A) : CExt β := ⟨0, a⟩

variable {β}

@[simp] lemma ι_x (a : A) : (ι β a).x = 0 := rfl
@[simp] lemma ι_a (a : A) : (ι β a).a = a := rfl

lemma ι_injective : Function.Injective (ι β) := fun a b h => by
  simpa [ι] using congrArg CExt.a h

/-- `ι` is a homomorphism: products in `{0} × A` are sums. -/
@[simp] lemma ι_mul (a b : A) : ι β a * ι β b = ι β (a + b) := by
  ext <;> simp [ι]

@[simp] lemma ι_zero : ι β (0 : A) = 1 := rfl

/-- `{0} × A` is central. -/
lemma ι_comm (a : A) (g : CExt β) : ι β a * g = g * ι β a := by
  ext <;> simp [ι, add_comm]

/-- Commutator formula: `g h = h g · (0, β x y - β y x)`. -/
lemma mul_comm_eq (g h : CExt β) :
    g * h = h * g * ι β (β g.x h.x - β h.x g.x) := by
  ext
  · simp [add_comm]
  · simp only [mul_a, mul_x, ι_a, ι_x, map_zero, AddMonoidHom.zero_apply, map_add,
      AddMonoidHom.add_apply]
    abel

/-- Squares in exponent 2: `(x, a)² = (0, β x x)`. -/
lemma sq_eq (hV : ∀ v : V, v + v = 0) (hA : ∀ a : A, a + a = 0) (g : CExt β) :
    g * g = ι β (β g.x g.x) := by
  ext
  · simp [hV]
  · simp [hA]

/-- Embedding `A ↪ CExt β`. -/
def ιEmb : A ↪ CExt β := ⟨ι β, ι_injective⟩

/-- The lift `S = {0} × C` of a subset `C ⊆ A`. -/
def lift (C : Finset A) : Finset (CExt β) := C.map ιEmb

lemma mem_lift {C : Finset A} {g : CExt β} : g ∈ lift C ↔ g.x = 0 ∧ g.a ∈ C := by
  constructor
  · intro h
    obtain ⟨c, hc, rfl⟩ := Finset.mem_map.1 h
    exact ⟨rfl, hc⟩
  · rintro ⟨hx, ha⟩
    refine Finset.mem_map.2 ⟨g.a, ha, ?_⟩
    ext
    · exact hx.symm
    · rfl

@[simp] lemma ι_mem_lift {C : Finset A} {a : A} : ι β a ∈ lift C ↔ a ∈ C := by
  simp [mem_lift]

@[simp] lemma card_lift (C : Finset A) : (lift (β := β) C).card = C.card := Finset.card_map _

variable [DecidableEq V] [DecidableEq A]

/-- **Priority 1, abstract theorem.** If `V`, `A` have exponent 2 and `C ⊆ A` is sum-free,
covers every nonzero vector outside `C`, and contains `β x x` for every `x ≠ 0`, then
`S = {0} × C` is a locally maximal product-free set of `CExt β` (phase 4A definitions). -/
theorem locallyMaximal_of_cap (hV : ∀ v : V, v + v = 0) (hA : ∀ a : A, a + a = 0)
    {C : Finset A} (hne : C.Nonempty) (hsf : SumFree C) (hcov : Covers C)
    (hsq : ∀ x : V, x ≠ 0 → β x x ∈ C) :
    Phase4A.LocallyMaximal (lift (β := β) C) := by
  have hpf : Phase4A.ProductFree (lift (β := β) C) := by
    intro s hs t ht hst
    rw [mem_lift] at hs ht
    have hs' : s = ι β s.a := by ext; exact hs.1; rfl
    have ht' : t = ι β t.a := by ext; exact ht.1; rfl
    rw [hs', ht', ι_mul, ι_mem_lift] at hst
    exact hsf _ hs.2 _ ht.2 hst
  have hSne : (lift (β := β) C).Nonempty := hne.map
  refine (Phase4A.maximality_criterion hSne hpf).2 fun g => ?_
  by_cases hx : g.x = 0
  · have hg : g = ι β g.a := by ext; exact hx; rfl
    by_cases ha : g.a ∈ C
    · left
      simp only [Phase4A.T, Finset.mem_union]
      exact Or.inl (Or.inl (Or.inl (mem_lift.2 ⟨hx, ha⟩)))
    · by_cases h0 : g.a = 0
      · left
        rw [hg, h0, ι_zero]
        exact Phase4A.one_mem_T hSne
      · obtain ⟨a, haC, b, hbC, hab⟩ := hcov g.a h0 ha
        left
        simp only [Phase4A.T, Finset.mem_union, Phase4A.mem_binaryImage]
        refine Or.inl (Or.inl (Or.inr ⟨ι β a, ι_mem_lift.2 haC, ι β b, ι_mem_lift.2 hbC, ?_⟩))
        rw [ι_mul, hab, ← hg]
  · right
    rw [sq_eq hV hA, ι_mem_lift]
    exact hsq _ hx

end CExt

end Asymp
