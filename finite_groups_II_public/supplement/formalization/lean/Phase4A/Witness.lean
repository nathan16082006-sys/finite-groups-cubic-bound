import Phase4A.Theory
import Mathlib.Data.Fintype.Prod

namespace Phase4A.Order256

abbrev F := BitVec 4

-- One multiplication by X modulo X^4 + X + 1.
def step (a : F) : F := (a <<< 1) ^^^ (if a.getLsbD 3 then 3 else 0)

def fieldMul (a b : F) : F :=
  (if b.getLsbD 0 then a else 0) ^^^
  (if b.getLsbD 1 then step a else 0) ^^^
  (if b.getLsbD 2 then step (step a) else 0) ^^^
  (if b.getLsbD 3 then step (step (step a)) else 0)

def beta (a b : F) : F := fieldMul a (fieldMul b b)

-- The finite checks use the structural decidable quantifier on Fin 16.
-- The group associativity proof below uses these two bilinearity identities.
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem beta_xor_left (a b c : F) :
    beta (a ^^^ b) c = beta a c ^^^ beta b c := by
  have h : ∀ x y z : Fin 16,
      beta (BitVec.ofFin x ^^^ BitVec.ofFin y) (BitVec.ofFin z) =
        beta (BitVec.ofFin x) (BitVec.ofFin z) ^^^ beta (BitVec.ofFin y) (BitVec.ofFin z) := by
    decide
  exact h a.toFin b.toFin c.toFin

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem beta_xor_right (a b c : F) :
    beta a (b ^^^ c) = beta a b ^^^ beta a c := by
  have h : ∀ x y z : Fin 16,
      beta (BitVec.ofFin x) (BitVec.ofFin y ^^^ BitVec.ofFin z) =
        beta (BitVec.ofFin x) (BitVec.ofFin y) ^^^ beta (BitVec.ofFin x) (BitVec.ofFin z) := by
    decide
  exact h a.toFin b.toFin c.toFin

@[simp] theorem beta_zero_left (a : F) : beta 0#4 a = 0#4 := by
  have h := beta_xor_left 0 0 a
  simpa using h

@[simp] theorem beta_zero_right (a : F) : beta a 0#4 = 0#4 := by
  have h := beta_xor_right a 0 0
  simpa using h

private theorem xor_left_comm (a b c : F) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]

def G := F × F

instance : Fintype F := Fintype.ofEquiv (Fin 16)
  ⟨@BitVec.ofFin 4, @BitVec.toFin 4, fun _ => rfl, fun _ => rfl⟩
instance : Fintype G := inferInstanceAs (Fintype (F × F))
instance : DecidableEq G := inferInstanceAs (DecidableEq (F × F))

def mul (p q : G) : G := (p.1 ^^^ q.1, (p.2 ^^^ q.2) ^^^ beta p.1 q.1)

def unit : G := (0#4,0#4)

def inv (p : G) : G := (p.1, p.2 ^^^ beta p.1 p.1)

instance : Group G where
  mul := mul
  one := unit
  inv := inv
  mul_assoc := by
    rintro ⟨a,r⟩ ⟨b,s⟩ ⟨c,t⟩
    change mul (mul (a,r) (b,s)) (c,t) = mul (a,r) (mul (b,s) (c,t))
    apply Prod.ext
    · exact BitVec.xor_assoc a b c
    · simp only [mul, beta_xor_left, beta_xor_right,
        BitVec.xor_assoc, BitVec.xor_comm, xor_left_comm]
  one_mul := by
    rintro ⟨a,r⟩
    change mul unit (a,r) = (a,r)
    simp only [unit, mul, BitVec.zero_xor,
      beta_zero_left, BitVec.xor_zero]
  mul_one := by
    rintro ⟨a,r⟩
    change mul (a,r) unit = (a,r)
    simp only [unit, mul, BitVec.xor_zero, beta_zero_right]
  inv_mul_cancel := by
    rintro ⟨a,r⟩
    change mul (inv (a,r)) (a,r) = unit
    apply Prod.ext
    · exact BitVec.xor_self
    · change (((r ^^^ beta a a) ^^^ r) ^^^ beta a a) = 0#4
      rw [BitVec.xor_assoc r (beta a a) r, BitVec.xor_comm (beta a a) r,
        ← BitVec.xor_assoc r r (beta a a), BitVec.xor_self, BitVec.zero_xor, BitVec.xor_self]

def cap (a : F) : Prop := a = 1 ∨ a = 8 ∨ a = 10 ∨ a = 12 ∨ a = 15

instance (a : F) : Decidable (cap a) := by unfold cap; infer_instance

def S : Finset G := {(0,1), (0,8), (0,10), (0,12), (0,15)}

theorem mem_S (a b : F) : ((a,b) : G) ∈ S ↔ a = 0 ∧ cap b := by
  simp only [S, cap, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  tauto

theorem cap_pf (a b : F) : cap a → cap b → ¬ cap (a ^^^ b) := by
  have h : ∀ x y : Fin 16, cap (BitVec.ofFin x) → cap (BitVec.ofFin y) →
      ¬ cap (BitVec.ofFin x ^^^ BitVec.ofFin y) := by decide
  exact h a.toFin b.toFin

theorem cap_cubes (a : F) : a ≠ 0 → cap (beta a a) := by
  have h : ∀ x : Fin 16, BitVec.ofFin x ≠ (0 : F) →
      cap (beta (BitVec.ofFin x) (BitVec.ofFin x)) := by decide
  exact h a.toFin

theorem cap_cover (a : F) : cap a ∨ ∃ b c : F, cap b ∧ cap c ∧ b ^^^ c = a := by
  have h : ∀ x : Fin 16, cap (BitVec.ofFin x) ∨ ∃ y z : Fin 16,
      cap (BitVec.ofFin y) ∧ cap (BitVec.ofFin z) ∧
        BitVec.ofFin (w := 4) y ^^^ BitVec.ofFin (w := 4) z = BitVec.ofFin (w := 4) x := by decide
  rcases h a.toFin with ha | ⟨y,z,hy,hz,e⟩
  · exact Or.inl ha
  · exact Or.inr ⟨BitVec.ofFin y, BitVec.ofFin z, hy, hz, e⟩

theorem product_free : ProductFree S := by
  rintro ⟨a,r⟩ ha ⟨b,s⟩ hb hc
  obtain ⟨rfl,hr⟩ := (mem_S a r).1 ha
  obtain ⟨rfl,hs⟩ := (mem_S b s).1 hb
  have he : (mul (0#4,r) (0#4,s)) = (0#4, r ^^^ s) := by
    simp only [mul, beta_zero_left, BitVec.zero_xor, BitVec.xor_zero]
  change mul (0#4,r) (0#4,s) ∈ S at hc
  rw [he] at hc
  exact cap_pf r s hr hs ((mem_S _ _).1 hc).2

theorem locally_maximal : LocallyMaximal S := by
  have hS : S.Nonempty := ⟨(0,1), (mem_S _ _).2 ⟨rfl, Or.inl rfl⟩⟩
  apply (maximality_criterion hS product_free).2
  rintro ⟨a,b⟩
  by_cases ha : a = 0
  · subst a
    left
    simp only [T, Finset.mem_union, mem_binaryImage]
    rcases cap_cover b with hb | ⟨r,s,hr,hs,he⟩
    · exact Or.inl (Or.inl (Or.inl ((mem_S _ _).2 ⟨rfl,hb⟩)))
    · refine Or.inl (Or.inl (Or.inr ⟨(0,r), (mem_S _ _).2 ⟨rfl,hr⟩,
        (0,s), (mem_S _ _).2 ⟨rfl,hs⟩, ?_⟩))
      change mul (0#4,r) (0#4,s) = (0#4,b)
      simpa only [mul, beta_zero_left, BitVec.zero_xor,
        BitVec.xor_zero] using congrArg (fun z : F => ((0#4,z) : G)) he
  · right
    change mul (a,b) (a,b) ∈ S
    have he : mul (a,b) (a,b) = (0#4, beta a a) := by
      simp only [mul, BitVec.xor_self, BitVec.zero_xor]
    rw [he]
    exact (mem_S _ _).2 ⟨rfl, cap_cubes a ha⟩

theorem order : Fintype.card G = 256 := by
  change Fintype.card (F × F) = 256
  rw [Fintype.card_prod]
  have h : Fintype.card F = 16 := by decide
  rw [h]

theorem size : S.card = 5 := by decide

theorem exists_order256 :
    ∃ (H : Type) (group : Group H) (finite : Fintype H) (A : Finset H),
      @Fintype.card H finite = 256 ∧ A.card = 5 ∧ @LocallyMaximal H group A :=
  ⟨G, inferInstance, inferInstance, S, order, size, locally_maximal⟩

end Phase4A.Order256

#print axioms Phase4A.Order256.beta_xor_left
#print axioms Phase4A.Order256.beta_xor_right
#print axioms Phase4A.Order256.exists_order256
