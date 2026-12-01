import Asymp.Seeds.Seed14BData

/-!
# Seed `seed14B`: kernel-checked certificate

Each boolean check is evaluated by the Lean kernel (`decide +kernel`, no `native_decide`);
`SeedCert.sound` (proved in `Asymp.GF2Field`) turns them into the hypotheses `Seed` of the
extension lemma.
-/

namespace Asymp.Seeds

open Asymp.GF2

theorem seed14B_modulus : seed14BCert.checkModulus = true := by decide +kernel

instance seed14B_irreducible : Fact (Irreducible (enc seed14BCert.P)) :=
  ⟨SeedCert.irreducible_of_checkModulus seed14B_modulus⟩

theorem seed14B_D : seed14BCert.checkD = true := by decide +kernel
theorem seed14B_T : seed14BCert.checkT = true := by decide +kernel
theorem seed14B_I : seed14BCert.checkI = true := by decide +kernel
theorem seed14B_V : seed14BCert.checkV = true := by decide +kernel

/-- **The seed `14B` satisfies (D), (T), (I), (V) in `K = F₂[X]/(P)`.** -/
theorem seed14B : Seed (AdjoinRoot (enc seed14BCert.P)) seed14BCert.s seed14BCert.Λ :=
  seed14BCert.sound seed14B_modulus seed14B_D seed14B_T seed14B_I seed14B_V

end Asymp.Seeds
