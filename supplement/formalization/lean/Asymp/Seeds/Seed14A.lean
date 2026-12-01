import Asymp.Seeds.Seed14AData

/-!
# Seed `seed14A`: kernel-checked certificate

Each boolean check is evaluated by the Lean kernel (`decide +kernel`, no `native_decide`);
`SeedCert.sound` (proved in `Asymp.GF2Field`) turns them into the hypotheses `Seed` of the
extension lemma.
-/

namespace Asymp.Seeds

open Asymp.GF2

theorem seed14A_modulus : seed14ACert.checkModulus = true := by decide +kernel

instance seed14A_irreducible : Fact (Irreducible (enc seed14ACert.P)) :=
  ⟨SeedCert.irreducible_of_checkModulus seed14A_modulus⟩

theorem seed14A_D : seed14ACert.checkD = true := by decide +kernel
theorem seed14A_T : seed14ACert.checkT = true := by decide +kernel
theorem seed14A_I : seed14ACert.checkI = true := by decide +kernel
theorem seed14A_V : seed14ACert.checkV = true := by decide +kernel

/-- **The seed `14A` satisfies (D), (T), (I), (V) in `K = F₂[X]/(P)`.** -/
theorem seed14A : Seed (AdjoinRoot (enc seed14ACert.P)) seed14ACert.s seed14ACert.Λ :=
  seed14ACert.sound seed14A_modulus seed14A_D seed14A_T seed14A_I seed14A_V

end Asymp.Seeds
