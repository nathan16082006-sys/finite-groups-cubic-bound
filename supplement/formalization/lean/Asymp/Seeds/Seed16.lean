import Asymp.Seeds.Seed16Data

/-!
# Seed `seed16`: kernel-checked certificate

Each boolean check is evaluated by the Lean kernel (`decide +kernel`, no `native_decide`);
`SeedCert.sound` (proved in `Asymp.GF2Field`) turns them into the hypotheses `Seed` of the
extension lemma.
-/

namespace Asymp.Seeds

open Asymp.GF2

theorem seed16_modulus : seed16Cert.checkModulus = true := by decide +kernel

instance seed16_irreducible : Fact (Irreducible (enc seed16Cert.P)) :=
  ⟨SeedCert.irreducible_of_checkModulus seed16_modulus⟩

theorem seed16_D : seed16Cert.checkD = true := by decide +kernel
theorem seed16_T : seed16Cert.checkT = true := by decide +kernel
theorem seed16_I : seed16Cert.checkI = true := by decide +kernel
theorem seed16_V : seed16Cert.checkV = true := by decide +kernel

/-- **The seed `16` satisfies (D), (T), (I), (V) in `K = F₂[X]/(P)`.** -/
theorem seed16 : Seed (AdjoinRoot (enc seed16Cert.P)) seed16Cert.s seed16Cert.Λ :=
  seed16Cert.sound seed16_modulus seed16_D seed16_T seed16_I seed16_V

end Asymp.Seeds
