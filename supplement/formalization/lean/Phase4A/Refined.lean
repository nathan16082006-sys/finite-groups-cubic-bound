import Phase4A.Theory
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Subgroup.Centralizer

namespace Phase4A

open Finset

variable {G : Type*} [Group G] [DecidableEq G]

def J (S : Finset G) : Finset G := S.filter fun x => x⁻¹ ∈ S

def U (S : Finset G) : Finset G := T S ∪ (T S).image Inv.inv

theorem square_mem_J {S : Finset G} (h : LocallyMaximal S) {x : G} (hx : x ∉ U S) :
    x*x ∈ J S := by
  have hr z (hz : z ∉ T S) : z*z ∈ S :=
    ((maximality_criterion h.1 h.2.1).1 h z).resolve_left hz
  have hxT : x ∉ T S := fun e => hx (mem_union_left _ e)
  have hiT : x⁻¹ ∉ T S := fun e => hx (mem_union_right _ (mem_image.mpr ⟨x⁻¹,e,inv_inv x⟩))
  exact mem_filter.mpr ⟨hr x hxT, by simpa only [mul_inv_rev] using hr x⁻¹ hiT⟩

theorem u_card_bound (S : Finset G) :
    (U S).card ≤ (T S).card + (S \ J S).card + (S \ J S).card * (S \ J S).card := by
  let B := S \ J S
  let C := B.image Inv.inv
  have hsub : U S ⊆ T S ∪ C ∪ binaryImage (· * ·) C := by
    intro x hx
    rcases mem_union.mp hx with ht | hi
    · exact mem_union_left _ (mem_union_left _ ht)
    rcases mem_image.mp hi with ⟨y,hy,rfl⟩
    simp only [T, mem_union, mem_binaryImage] at hy
    have inC (s : G) (hs : s ∈ S) (hn : s⁻¹ ∉ S) : s⁻¹ ∈ C :=
      mem_image.mpr ⟨s, mem_sdiff.mpr ⟨hs, fun h => hn (mem_filter.mp h).2⟩, rfl⟩
    have inT (z : G) (hz : z ∈ T S) : z ∈ T S ∪ C ∪ binaryImage (· * ·) C :=
      mem_union_left _ (mem_union_left _ hz)
    rcases hy with (((hs | ⟨a,ha,b,hb,rfl⟩) | ⟨a,ha,b,hb,rfl⟩) | ⟨a,ha,b,hb,rfl⟩)
    · by_cases h : y⁻¹ ∈ S
      · apply inT
        simp [T, h]
      · exact mem_union_left _ (mem_union_right _ (inC y hs h))
    · rw [mul_inv_rev]
      by_cases hbi : b⁻¹ ∈ S
      · apply inT
        simp only [T, mem_union, mem_binaryImage]
        exact Or.inl (Or.inr ⟨b⁻¹,hbi,a,ha,rfl⟩)
      by_cases hai : a⁻¹ ∈ S
      · apply inT
        simp only [T, mem_union, mem_binaryImage]
        exact Or.inr ⟨b,hb,a⁻¹,hai,rfl⟩
      · exact mem_union_right _ (mem_binaryImage.mpr
          ⟨b⁻¹,inC b hb hbi,a⁻¹,inC a ha hai,rfl⟩)
    · apply inT
      simp only [T, mem_union, mem_binaryImage, mul_inv_rev, inv_inv]
      exact Or.inl (Or.inr ⟨b,hb,a,ha,rfl⟩)
    · apply inT
      simp only [T, mem_union, mem_binaryImage, mul_inv_rev, inv_inv]
      exact Or.inr ⟨b,hb,a,ha,rfl⟩
  have hC : C.card ≤ B.card := card_image_le
  have hP : (binaryImage (· * ·) C).card ≤ C.card * C.card := by
    unfold binaryImage
    exact card_image_le.trans (le_of_eq (card_product C C))
  have hP' := hP.trans (Nat.mul_le_mul hC hC)
  have h1 := card_le_card hsub
  have h2 := card_union_le (T S ∪ C) (binaryImage (· * ·) C)
  have h3 := card_union_le (T S) C
  change (U S).card ≤ (T S).card + B.card + B.card * B.card
  omega

omit [Group G] in
private theorem diagonal_card (S B : Finset G) (hB : B ⊆ S) :
    ((S ×ˢ B).filter (fun p => p.1 ≠ p.2)).card + B.card = S.card * B.card := by
  let D := B.image (fun x => (x,x))
  have hD : D ⊆ S ×ˢ B := by
    intro p hp
    rcases mem_image.mp hp with ⟨x,hx,rfl⟩
    exact mem_product.mpr ⟨hB hx,hx⟩
  have he : (S ×ˢ B) \ D = (S ×ˢ B).filter (fun p => p.1 ≠ p.2) := by
    ext p
    rcases p with ⟨x,y⟩
    simp only [D, mem_sdiff, mem_filter, mem_product, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx,hy⟩,hn⟩
      exact ⟨⟨hx,hy⟩,fun e => hn ⟨y,hy,e.symm,rfl⟩⟩
    · rintro ⟨h,hn⟩
      exact ⟨h,fun ⟨_,_,e₁,e₂⟩ => hn (e₁.symm.trans e₂)⟩
  have hc := card_sdiff_add_card_eq_card hD
  rw [he, card_product] at hc
  have hd : D.card = B.card :=
    card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)
  simpa only [hd] using hc

theorem t_card_refined (S : Finset G) (hJ : (J S).Nonempty) :
    (T S).card ≤ S.card + (S.card * S.card - (J S).card + 1) +
      2 * (S.card * (S \ J S).card - (S \ J S).card) := by
  let D := (J S).image (fun x => (x,x⁻¹))
  let O := (S ×ˢ S) \ D
  let P := binaryImage (· * ·) S
  let B := S \ J S
  let A := (S ×ˢ B).filter (fun p => p.1 ≠ p.2)
  let Q := A.image (fun p => p.1 * p.2⁻¹)
  let R := A.image (fun p => p.2⁻¹ * p.1)
  have hO : O.card + (J S).card = S.card * S.card := by
    have hD : D ⊆ S ×ˢ S := by
      intro p hp
      rcases mem_image.mp hp with ⟨x,hx,rfl⟩
      exact mem_product.mpr (mem_filter.mp hx)
    have hdi : D.card = (J S).card :=
      card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)
    simpa only [O, hdi, card_product] using card_sdiff_add_card_eq_card hD
  have hP : P.card ≤ O.card + 1 := by
    have hsub : P ⊆ O.image (fun p => p.1*p.2) ∪ ({1} : Finset G) := by
      intro x hx
      rcases mem_binaryImage.mp hx with ⟨a,ha,b,hb,rfl⟩
      by_cases hD : (a,b) ∈ D
      · rcases mem_image.mp hD with ⟨y,_,e⟩
        have e₁ : y = a := congrArg Prod.fst e
        have e₂ : y⁻¹ = b := congrArg Prod.snd e
        rw [← e₁, ← e₂]
        simp
      · exact mem_union_left _ (mem_image.mpr
          ⟨(a,b), mem_sdiff.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hD⟩, rfl⟩)
    have h₁ := card_le_card hsub
    have h₂ := card_union_le (O.image (fun p => p.1*p.2)) ({1} : Finset G)
    have h₃ : (O.image (fun p => p.1*p.2)).card ≤ O.card := card_image_le
    simp only [card_singleton] at h₂
    omega
  have hone : (1 : G) ∈ P := by
    obtain ⟨a,ha⟩ := hJ
    have h := mem_filter.mp ha
    exact mem_binaryImage.mpr ⟨a,h.1,a⁻¹,h.2,mul_inv_cancel a⟩
  have hsub : T S ⊆ S ∪ P ∪ Q ∪ R := by
    intro x hx
    simp only [T, mem_union, mem_binaryImage] at hx
    simp only [mem_union]
    rcases hx with (((hs | hp) | ⟨a,ha,b,hb,rfl⟩) | ⟨a,ha,b,hb,rfl⟩)
    · exact Or.inl (Or.inl (Or.inl hs))
    · exact Or.inl (Or.inl (Or.inr (mem_binaryImage.mpr hp)))
    · by_cases h : b⁻¹ ∈ S
      · exact Or.inl (Or.inl (Or.inr (mem_binaryImage.mpr ⟨a,ha,b⁻¹,h,rfl⟩)))
      by_cases e : a = b
      · exact Or.inl (Or.inl (Or.inr (by simpa [e] using hone)))
      · have hbB : b ∈ B := mem_sdiff.mpr ⟨hb,fun hz => h (mem_filter.mp hz).2⟩
        exact Or.inl (Or.inr (mem_image.mpr ⟨(a,b), by simp [A,ha,hbB,e], rfl⟩))
    · by_cases h : a⁻¹ ∈ S
      · exact Or.inl (Or.inl (Or.inr (mem_binaryImage.mpr ⟨a⁻¹,h,b,hb,rfl⟩)))
      by_cases e : b = a
      · exact Or.inl (Or.inl (Or.inr (by simpa [e] using hone)))
      · have haB : a ∈ B := mem_sdiff.mpr ⟨ha,fun hz => h (mem_filter.mp hz).2⟩
        exact Or.inr (mem_image.mpr ⟨(b,a), by simp [A,hb,haB,e], rfl⟩)
  have hA : A.card + B.card = S.card * B.card := diagonal_card S B sdiff_subset
  have hQ : Q.card ≤ A.card := card_image_le
  have hR : R.card ≤ A.card := card_image_le
  have h1 := card_le_card hsub
  have h2 := card_union_le S P
  have h3 := card_union_le (S ∪ P) Q
  have h4 := card_union_le (S ∪ P ∪ Q) R
  change (T S).card ≤ _ + _ + 2 * (S.card * B.card - B.card)
  omega

section Finite

variable [Fintype G]

theorem centralizer_dvd (g : G) : (centralizer g).card ∣ Fintype.card G := by
  let H := Subgroup.centralizer ({g} : Set G)
  have h := Subgroup.card_subgroup_dvd_card H
  have he : Nat.card H = (centralizer g).card := by
    have hH : ∀ x : G, x ∈ centralizer g ↔ x ∈ (H : Set G) := by
      intro x
      simp [H, Subgroup.mem_centralizer_iff, centralizer]
    letI : Fintype H := Fintype.ofFinset (centralizer g) hH
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_ofFinset (centralizer g) hH
  rwa [he, Nat.card_eq_fintype_card] at h

/-- Any common upper bound on the eligible divisors can be used. -/
theorem refined_bound {S : Finset G} (h : LocallyMaximal S) {t d : ℕ}
    (ht : (T S).card ≤ t) (hd : ∀ a, a ∣ Fintype.card G → a ≤ 2*t → a ≤ d) :
    Fintype.card G ≤
      ((J S).card + 1) * (t + (S \ J S).card + (S \ J S).card * (S \ J S).card) +
      (J S).card * d := by
  have he : Fintype.card G ≤ (U S).card + (J S).card * ((U S).card + d) :=
    bound_of_boundary (fun _ hx => square_mem_J h hx)
      (fun g hg => hd _ (centralizer_dvd g)
        ((centralizer_bound h (mem_filter.mp (square_mem_J h hg)).1).trans
          (Nat.mul_le_mul_left _ ht)))
  have hu := (u_card_bound S).trans
    (Nat.add_le_add_right (Nat.add_le_add_right ht _) _)
  calc
    Fintype.card G ≤ _ := he
    _ ≤ (t + (S \ J S).card + (S \ J S).card * (S \ J S).card) +
        (J S).card * ((t + (S \ J S).card + (S \ J S).card * (S \ J S).card) + d) :=
      Nat.add_le_add hu (Nat.mul_le_mul_left _ (Nat.add_le_add_right hu d))
    _ = _ := by ring

def divisorCap (n t : ℕ) : ℕ :=
  ((range (2*t+1)).filter (fun a => a ∣ n)).sup id

theorem refined_divisor_bound {S : Finset G} (h : LocallyMaximal S) {t : ℕ}
    (ht : (T S).card ≤ t) :
    Fintype.card G ≤
      ((J S).card + 1) * (t + (S \ J S).card + (S \ J S).card * (S \ J S).card) +
      (J S).card * divisorCap (Fintype.card G) t := by
  apply refined_bound h ht
  intro a ha hat
  exact Finset.le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr (by omega), ha⟩)

theorem odd_order_bound {S : Finset G} (h : LocallyMaximal S) (ho : Odd (Fintype.card G)) :
    Fintype.card G ≤ (T S).card + S.card := by
  let R := univ.filter (fun x => x*x ∈ S)
  have hc : (Nat.card G).Coprime 2 := by
    rw [Nat.card_eq_fintype_card]
    exact ho.coprime_two_right
  have hi : Function.Injective (fun x : G => x*x) := by
    intro x y hxy
    apply (powCoprime hc).injective
    change x^2 = y^2
    simpa only [pow_two] using hxy
  have hR : R.card ≤ S.card :=
    card_le_card_of_injOn (fun x => x*x) (fun _ hx => (mem_filter.mp hx).2) hi.injOn
  have he : T S ∪ R = univ := by
    ext x
    simp only [mem_univ, iff_true, mem_union, R, mem_filter, true_and]
    exact (maximality_criterion h.1 h.2.1).1 h x
  have hU := card_union_le (T S) R
  rw [he, card_univ] at hU
  omega

end Finite

end Phase4A

#print axioms Phase4A.square_mem_J
#print axioms Phase4A.u_card_bound
#print axioms Phase4A.t_card_refined
#print axioms Phase4A.centralizer_dvd
#print axioms Phase4A.refined_bound
#print axioms Phase4A.refined_divisor_bound
#print axioms Phase4A.odd_order_bound
