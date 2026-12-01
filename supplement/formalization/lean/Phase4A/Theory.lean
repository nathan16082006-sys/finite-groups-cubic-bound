import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

namespace Phase4A

open Finset

variable {G : Type*} [Group G] [DecidableEq G]

def ProductFree (S : Finset G) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, a * b ∉ S

def LocallyMaximal (S : Finset G) : Prop :=
  S.Nonempty ∧ ProductFree S ∧ ∀ V : Finset G, S ⊆ V → ProductFree V → V = S

def binaryImage (f : G → G → G) (S : Finset G) : Finset G :=
  (S ×ˢ S).image fun p => f p.1 p.2

omit [Group G] in
@[simp] theorem mem_binaryImage {f : G → G → G} {S : Finset G} {z : G} :
    z ∈ binaryImage f S ↔ ∃ a ∈ S, ∃ b ∈ S, f a b = z := by
  simp [binaryImage, Finset.mem_image, Prod.exists, Finset.mem_product, and_assoc]

def T (S : Finset G) : Finset G :=
  S ∪ binaryImage (· * ·) S ∪ binaryImage (fun a b => a * b⁻¹) S ∪
    binaryImage (fun a b => a⁻¹ * b) S

omit [DecidableEq G] in
theorem one_not_mem {S : Finset G} (h : ProductFree S) : (1 : G) ∉ S := by
  intro h1
  exact h 1 h1 1 h1 (by simpa using h1)

theorem one_mem_T {S : Finset G} (h : S.Nonempty) : (1 : G) ∈ T S := by
  obtain ⟨s, hs⟩ := h
  simp only [T, Finset.mem_union, mem_binaryImage]
  exact Or.inl (Or.inr ⟨s, hs, s, hs, mul_inv_cancel s⟩)

theorem extend_iff {S : Finset G} {x : G} (hS : S.Nonempty) (hpf : ProductFree S)
    (hx : x ∉ S) : ProductFree (insert x S) ↔ x ∉ T S ∧ x * x ∉ S := by
  constructor
  · intro h
    refine ⟨?_, fun hsq => h x (mem_insert_self _ _) x (mem_insert_self _ _) (mem_insert_of_mem hsq)⟩
    simp only [T, mem_union, mem_binaryImage]
    rintro (((hs | ⟨a, ha, b, hb, hab⟩) | ⟨a, ha, b, hb, hab⟩) | ⟨a, ha, b, hb, hab⟩)
    · exact hx hs
    · exact h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) (by rw [hab]; exact mem_insert_self _ _)
    · exact h x (mem_insert_self _ _) b (mem_insert_of_mem hb)
        (by rw [← hab, mul_assoc, inv_mul_cancel, mul_one]; exact mem_insert_of_mem ha)
    · exact h a (mem_insert_of_mem ha) x (mem_insert_self _ _)
        (by rw [← hab, ← mul_assoc, mul_inv_cancel, one_mul]; exact mem_insert_of_mem hb)
  · rintro ⟨ht, hsq⟩ a ha b hb hc
    simp only [T, mem_union, mem_binaryImage] at ht
    simp only [mem_insert] at ha hb hc
    rcases ha with ea | ha <;> rcases hb with eb | hb <;> rcases hc with hc | hc
    all_goals
      try subst a
      try subst b
    · have h1 : x = 1 := mul_left_cancel (hc.trans (mul_one x).symm)
      exact ht (by simpa only [h1, T, mem_union, mem_binaryImage] using one_mem_T hS)
    · exact hsq hc
    · have h1 : b = 1 := mul_left_cancel (hc.trans (mul_one x).symm)
      exact one_not_mem hpf (h1 ▸ hb)
    · exact ht (Or.inl (Or.inr ⟨x*b, hc, b, hb, by group⟩))
    · have h1 : a = 1 := mul_right_cancel (hc.trans (one_mul x).symm)
      exact one_not_mem hpf (h1 ▸ ha)
    · exact ht (Or.inr ⟨a, ha, a*x, hc, by group⟩)
    · exact ht (Or.inl (Or.inl (Or.inr ⟨a, ha, b, hb, hc⟩)))
    · exact hpf a ha b hb hc

theorem maximality_criterion {S : Finset G} (hS : S.Nonempty) (hpf : ProductFree S) :
    LocallyMaximal S ↔ ∀ x : G, x ∈ T S ∨ x * x ∈ S := by
  constructor
  · rintro ⟨_, _, hm⟩ x
    by_contra! hn
    have hx : x ∉ S := fun hs => hn.1 (by simp [T, hs])
    have h := hm (insert x S) (subset_insert _ _) ((extend_iff hS hpf hx).2 hn)
    exact hx (h ▸ mem_insert_self _ _)
  · intro h
    refine ⟨hS, hpf, fun V hSV hpV => Subset.antisymm ?_ hSV⟩
    intro x hxV
    by_contra hx
    have hp : ProductFree (insert x S) :=
      fun a ha b hb hc => hpV a (insert_subset hxV hSV ha) b (insert_subset hxV hSV hb)
        (insert_subset hxV hSV hc)
    rcases h x with ht | hs
    · exact ((extend_iff hS hpf hx).1 hp).1 ht
    · exact ((extend_iff hS hpf hx).1 hp).2 hs

section Finite

variable [Fintype G]

def centralizer (g : G) : Finset G :=
  univ.filter (fun y => g * y = y * g)

theorem centralizer_bound {S : Finset G} (h : LocallyMaximal S) {g : G}
    (hg : g*g ∈ S) : (centralizer g).card ≤ 2 * (T S).card := by
  let C := centralizer g
  let A := C.filter (fun y => y*y ∈ S)
  let B := C.filter (fun y => y*y ∉ S)
  have hdiff : C \ A = B := by
    ext y
    simp only [A, B, mem_filter, mem_sdiff]
    tauto
  have hAB : B.card + A.card = C.card := by
    rw [← hdiff]
    exact Finset.card_sdiff_add_card_eq_card (filter_subset _ _)
  have hab : A.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn (fun y => g*y)
    · intro y hy
      have hy' : g*y = y*g ∧ y*y ∈ S := by simpa [A, C, centralizer] using hy
      have hsq : g*y*(g*y) = (g*g)*(y*y) :=
        (show Commute y g from hy'.1.symm).mul_mul_mul_comm g y
      have hc : g*(g*y) = (g*y)*g := by rw [mul_assoc, hy'.1]
      simpa [B, C, centralizer, hc, hsq] using h.2.1 (g*g) hg (y*y) hy'.2
    · intro x _ y _ e
      exact mul_left_cancel e
  have hb : B.card ≤ (T S).card := by
    apply Finset.card_le_card
    intro y hy
    have hy' : y*y ∉ S := (mem_filter.mp hy).2
    exact ((maximality_criterion h.1 h.2.1).1 h y).resolve_right hy'
  change C.card ≤ _
  omega

omit [DecidableEq G] [Fintype G] in
theorem collision_iff (x t : G) : x*x = (x*t)*(x*t) ↔ t*x*t = x := by
  constructor
  · intro h
    apply mul_left_cancel (a := x)
    calc
      x * (t*x*t) = (x*t)*(x*t) := by group
      _ = x*x := h.symm
  · intro h
    calc
      x*x = x*(t*x*t) := congrArg (x * ·) h.symm
      _ = (x*t)*(x*t) := by group

def collisionFiber (X : Finset G) (t : G) : Finset G :=
  X.filter (fun x => x*t ∈ X ∧ x*x = (x*t)*(x*t))

theorem collision_fiber_bound (X : Finset G) (t : G) :
    (collisionFiber X t).card ≤ (centralizer t).card := by
  by_cases hd : (collisionFiber X t).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hd
    have h₀ := (collision_iff x₀ t).1 (mem_filter.mp hx₀).2.2
    have h₀' : x₀*t = t⁻¹*x₀ := by
      calc
        x₀*t = t⁻¹*(t*x₀*t) := by group
        _ = _ := by rw [h₀]
    have hinv : t⁻¹*x₀⁻¹ = x₀⁻¹*t := by
      simpa only [mul_inv_rev, inv_inv] using congrArg Inv.inv h₀'
    apply Finset.card_le_card_of_injOn (fun x => x*x₀⁻¹)
    · intro x hx
      have h := (collision_iff x t).1 (mem_filter.mp hx).2.2
      have ht : t*(x*x₀⁻¹) = (x*x₀⁻¹)*t := by
        calc
          t*(x*x₀⁻¹) = (t*x*t)*(t⁻¹*x₀⁻¹) := by group
          _ = (x*x₀⁻¹)*t := by rw [h, hinv, mul_assoc]
      simp [centralizer, ht]
    · intro x _ y _ e
      exact mul_right_cancel e
  · simp [Finset.not_nonempty_iff_eq_empty.mp hd]

def collisionPairs (X : Finset G) : Finset (G × G) :=
  (X ×ˢ X).filter (fun p => p.1*p.1 = p.2*p.2)

theorem collision_count_by_parameter (X : Finset G) :
    (collisionPairs X).card = ∑ t : G, (collisionFiber X t).card := by
  calc
    (collisionPairs X).card =
        ∑ t : G, ((collisionPairs X).filter fun p => p.1⁻¹*p.2 = t).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      apply Finset.card_bij' (fun p _ => p.1) (fun x _ => (x, x*t))
      · rintro ⟨x,y⟩ hp
        simp only [collisionPairs, mem_filter, mem_product] at hp
        have e : x*t = y := by rw [← hp.2, ← mul_assoc, mul_inv_cancel, one_mul]
        simpa [collisionFiber, e] using And.intro hp.1.1.1 (And.intro hp.1.1.2 hp.1.2)
      · intro x hx
        simpa [collisionFiber, collisionPairs, and_assoc] using hx
      · rintro ⟨x,y⟩ hp
        have e : x⁻¹*y = t := (mem_filter.mp hp).2
        simp [← e]
      · intros
        rfl

def squareFiber (X : Finset G) (s : G) : Finset G :=
  X.filter (fun x => x*x = s)

omit [Fintype G] in
theorem collision_count_by_square {S X : Finset G} (hX : ∀ x ∈ X, x*x ∈ S) :
    (collisionPairs X).card = ∑ s ∈ S, (squareFiber X s).card ^ 2 := by
  calc
    (collisionPairs X).card =
        ∑ s ∈ S, ((collisionPairs X).filter fun p => p.1*p.1 = s).card :=
      Finset.card_eq_sum_card_fiberwise
        (fun p hp => hX p.1 (mem_product.mp (mem_filter.mp hp).1).1)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      have e : (collisionPairs X).filter (fun p => p.1*p.1 = s) =
          squareFiber X s ×ˢ squareFiber X s := by
        ext p
        simp only [collisionPairs, squareFiber, mem_filter, mem_product]
        constructor
        · rintro ⟨⟨⟨hx,hy⟩,hxy⟩,hs⟩
          exact ⟨⟨hx,hs⟩, hy, hxy.symm.trans hs⟩
        · rintro ⟨⟨hx,hs⟩,hy,ht⟩
          exact ⟨⟨⟨hx,hy⟩,hs.trans ht.symm⟩,hs⟩
      rw [e, card_product, pow_two]

omit [Fintype G] in
theorem collision_lower {S X : Finset G} (hX : ∀ x ∈ X, x*x ∈ S) :
    X.card ^ 2 ≤ S.card * (collisionPairs X).card := by
  have hsum : X.card = ∑ s ∈ S, (squareFiber X s).card :=
    Finset.card_eq_sum_card_fiberwise hX
  rw [collision_count_by_square hX, hsum]
  -- Use the natural-number instance of Cauchy–Schwarz.
  simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℕ))
    (fun s => (squareFiber X s).card)

theorem bound_of_boundary {S V : Finset G} {d : ℕ}
    (hroot : ∀ x ∉ V, x*x ∈ S) (hcent : ∀ t ∉ V, (centralizer t).card ≤ d) :
    Fintype.card G ≤ V.card + S.card * (V.card + d) := by
  let X := (univ : Finset G) \ V
  have hX : ∀ x ∈ X, x*x ∈ S := by
    intro x hx
    exact hroot x (mem_sdiff.mp hx).2
  have hn : X.card + V.card = Fintype.card G := by
    simpa [X] using card_sdiff_add_card_eq_card (subset_univ V)
  have hpair : (collisionPairs X).card ≤ (V.card + d) * X.card := by
    rw [collision_count_by_parameter]
    calc
      (∑ t : G, (collisionFiber X t).card) ≤
          ∑ t : G, if t ∈ V then X.card else d := by
        apply sum_le_sum
        intro t _
        by_cases ht : t ∈ V
        · simpa [ht] using card_le_card (filter_subset
            (fun x => x*t ∈ X ∧ x*x = (x*t)*(x*t)) X)
        · simp only [if_neg ht]
          exact (collision_fiber_bound X t).trans (hcent t ht)
      _ = _ := by
        rw [sum_ite]
        have hV : (univ.filter fun x => x ∈ V) = V := by ext; simp
        have hX' : (univ.filter fun x => x ∉ V) = X := by ext; simp [X]
        rw [hV, hX']
        simp [sum_const, nsmul_eq_mul]
        ring
  have hsmall : X.card ≤ S.card * (V.card + d) := by
    by_cases hm : X.card = 0
    · simp [hm]
    · have hmul := (collision_lower hX).trans (Nat.mul_le_mul_left S.card hpair)
      have hmul' : X.card * X.card ≤ (S.card * (V.card + d)) * X.card := by
        simpa only [pow_two, Nat.mul_assoc] using hmul
      exact Nat.le_of_mul_le_mul_right hmul' (Nat.pos_of_ne_zero hm)
  omega

theorem cubic_bound_T {S : Finset G} (h : LocallyMaximal S) :
    Fintype.card G ≤ (3 * S.card + 1) * (T S).card := by
  have hroot : ∀ x ∉ T S, x*x ∈ S := fun x hx =>
    ((maximality_criterion h.1 h.2.1).1 h x).resolve_left hx
  calc
    Fintype.card G ≤ (T S).card + S.card * ((T S).card + 2 * (T S).card) :=
      bound_of_boundary hroot (fun t ht => centralizer_bound h (hroot t ht))
    _ = _ := by ring

omit [Fintype G] in
theorem t_card_bound (S : Finset G) : (T S).card ≤ 3 * S.card * S.card - S.card + 1 := by
  classical
  let D := (S ×ˢ S).filter (fun p => p.1 = p.2)
  let O := (S ×ˢ S) \ D
  let P := binaryImage (· * ·) S
  let Q := O.image (fun p => p.1 * p.2⁻¹)
  let R := O.image (fun p => p.1⁻¹ * p.2)
  have hD : D = S.image (fun x => (x,x)) := by
    ext p
    rcases p with ⟨x,y⟩
    simp only [D, mem_filter, mem_product, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx,_⟩,rfl⟩
      exact ⟨x,hx,rfl,rfl⟩
    · rintro ⟨z,hz,rfl,rfl⟩
      exact ⟨⟨hz,hz⟩,rfl⟩
  have hO : O.card + S.card = S.card * S.card := by
    have he := card_sdiff_add_card_eq_card (filter_subset (fun p : G × G => p.1 = p.2) (S ×ˢ S))
    change O.card + D.card = (S ×ˢ S).card at he
    rw [hD, card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e), card_product] at he
    exact he
  have hsub : T S ⊆ S ∪ P ∪ Q ∪ R ∪ ({1} : Finset G) := by
    intro x hx
    simp only [T, mem_union, mem_binaryImage] at hx
    simp only [mem_union, mem_singleton]
    rcases hx with (((hs | hp) | ⟨a,ha,b,hb,rfl⟩) | ⟨a,ha,b,hb,rfl⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl hs)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_binaryImage.mpr hp))))
    · by_cases e : a = b
      · exact Or.inr (by simp [e])
      · exact Or.inl (Or.inl (Or.inr (mem_image.mpr ⟨(a,b), by simp [O,D,ha,hb,e], rfl⟩)))
    · by_cases e : a = b
      · exact Or.inr (by simp [e])
      · exact Or.inl (Or.inr (mem_image.mpr ⟨(a,b), by simp [O,D,ha,hb,e], rfl⟩))
  have hP : P.card ≤ S.card * S.card := by
    simpa [P, binaryImage, card_product] using
      (card_image_le (s := S ×ˢ S) (f := fun p => p.1 * p.2))
  have hQ : Q.card ≤ O.card := card_image_le
  have hR : R.card ≤ O.card := card_image_le
  have ht := card_le_card hsub
  have h1 := card_union_le S P
  have h2 := card_union_le (S ∪ P) Q
  have h3 := card_union_le (S ∪ P ∪ Q) R
  have h4 := card_union_le (S ∪ P ∪ Q ∪ R) ({1} : Finset G)
  rw [card_singleton] at h4
  have hm : 3 * S.card * S.card = 3 * (S.card*S.card) := by ring
  rw [hm]
  omega

/-- The character-free universal cubic bound, for ordinary finite groups. -/
theorem universal_cubic {S : Finset G} (h : LocallyMaximal S) :
    Fintype.card G ≤ (3 * S.card + 1) * (3 * S.card * S.card - S.card + 1) :=
  (cubic_bound_T h).trans (Nat.mul_le_mul_left _ (t_card_bound S))

end Finite

end Phase4A

#print axioms Phase4A.maximality_criterion
#print axioms Phase4A.centralizer_bound
#print axioms Phase4A.collision_iff
#print axioms Phase4A.collision_count_by_parameter
#print axioms Phase4A.collision_count_by_square
#print axioms Phase4A.universal_cubic
