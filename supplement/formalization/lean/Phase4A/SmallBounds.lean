import Phase4A.Refined

namespace Phase4A

open Finset

def tMax (k j : ℕ) : ℕ :=
  if j = 0 then 3*k*k-k+1
  else k + (k*k-j+1) + 2*(k*(k-j)-(k-j))

def uMax (k j : ℕ) : ℕ := tMax k j + (k-j) + (k-j)*(k-j)

def initialBound (k j : ℕ) : ℕ := (j+1)*uMax k j + j*(2*tMax k j)

def admissible (k j n : ℕ) : Prop :=
  n ≤ initialBound k j ∧
  (n % 2 = 1 → n ≤ tMax k j + k) ∧
  n ≤ (j+1)*uMax k j + j*divisorCap n (tMax k j)

instance (k j n : ℕ) : Decidable (admissible k j n) := by unfold admissible; infer_instance

variable {G : Type*} [Group G] [DecidableEq G] [Fintype G]

theorem admissible_of_maximal {S : Finset G} (h : LocallyMaximal S) :
    admissible S.card (J S).card (Fintype.card G) := by
  have hb : (S \ J S).card = S.card - (J S).card := card_sdiff (filter_subset _ _)
  have ht : (T S).card ≤ tMax S.card (J S).card := by
    by_cases hj : (J S).card = 0
    · simpa only [tMax, if_pos hj] using t_card_bound S
    · simpa only [tMax, if_neg hj, hb] using
        t_card_refined S (card_pos.mp (Nat.pos_of_ne_zero hj))
  have hd (n t : ℕ) : divisorCap n t ≤ 2*t := by
    apply Finset.sup_le
    intro a ha
    exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ha).1)
  have hdiv : Fintype.card G ≤ ( (J S).card + 1) * uMax S.card (J S).card +
      (J S).card * divisorCap (Fintype.card G) (tMax S.card (J S).card) := by
    simpa only [uMax, hb] using refined_divisor_bound h ht
  refine ⟨hdiv.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (hd _ _)) _), ?_, hdiv⟩
  intro hn
  have ho : Odd (Fintype.card G) := Nat.odd_iff.mpr hn
  exact (odd_order_bound h ho).trans (Nat.add_le_add_right ht _)

private theorem bound_of_finite_test (k cap target : ℕ)
    (hcap : ∀ j : Fin (k+1), initialBound k j ≤ cap)
    (hcheck : ∀ j : Fin (k+1), ∀ e : Fin (cap-target),
      ¬ admissible k j (target + 1 + e.val))
    {S : Finset G} (h : LocallyMaximal S) (hk : S.card = k) :
    Fintype.card G ≤ target := by
  have hj : (J S).card ≤ k := hk ▸ card_le_card (filter_subset _ _)
  let j : Fin (k+1) := ⟨(J S).card, Nat.lt_succ_of_le hj⟩
  have hadm : admissible k j (Fintype.card G) := hk ▸ admissible_of_maximal h
  have hn : Fintype.card G ≤ cap := hadm.1.trans (hcap j)
  by_contra hnt
  let e : Fin (cap-target) := ⟨Fintype.card G - (target+1), by omega⟩
  have he : target + 1 + e.val = Fintype.card G := by dsimp [e]; omega
  apply hcheck j e
  rwa [he]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem refined_at_four {S : Finset G} (h : LocallyMaximal S) (hk : S.card = 4) :
    Fintype.card G ≤ 240 :=
  bound_of_finite_test 4 248 240 (by decide) (by decide) h hk

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem refined_at_five {S : Finset G} (h : LocallyMaximal S) (hk : S.card = 5) :
    Fintype.card G ≤ 440 :=
  bound_of_finite_test 5 465 440 (by decide) (by decide) h hk

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
theorem refined_at_six {S : Finset G} (h : LocallyMaximal S) (hk : S.card = 6) :
    Fintype.card G ≤ 768 :=
  bound_of_finite_test 6 797 768 (by decide) (by decide) h hk

end Phase4A

#print axioms Phase4A.refined_at_four
#print axioms Phase4A.refined_at_five
#print axioms Phase4A.refined_at_six
