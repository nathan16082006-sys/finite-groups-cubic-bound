import Asymp.Main
/-! Negative controls (evaluated with `#eval`, sanity checks only — not part of the proofs).
Every line must print `false` except the reference lines marked `(ref)`, which print `true`. -/
open Asymp.GF2 Asymp.Seeds

-- (ref) genuine certificates
#eval ("ref 14A", seed14ACert.checkModulus && seed14ACert.checkD && seed14ACert.checkT && seed14ACert.checkV)
-- 1. reducible modulus (X¹⁴+X⁵+X³+X = X·(…)) is rejected by trial division
#eval ("reducible modulus", trialDiv 16426 14)
-- 2. a wrong inverse is rejected
#eval ("wrong inverse", ({ seed14ACert with pairs := [(1, 1), (4865, 13744), (5100, 590), (6331, 13597), (13751, 739)] } : SeedCert).checkD)
-- 3. a 3-element set (reciprocal dependence impossible) and a 4-element set fail (D)
#eval ("|Λ| = 4", ({ seed14ACert with pairs := [(1, 1), (4865, 13745), (5100, 590), (6331, 13597)] } : SeedCert).checkD)
-- 4. corrupting one Bézout coefficient of one cubic certificate breaks it
def k0 : CubicCert := (seed14ACert.cubics.head?).getD ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
#eval ("cubic cert (ref)", k0.check 14 16427)
#eval ("cubic cert, u0+1", ({ k0 with u0 := k0.u0 ^^^ 1 } : CubicCert).check 14 16427)
#eval ("cubic cert, t2 xor 4", ({ k0 with t2 := k0.t2 ^^^ 4 } : CubicCert).check 14 16427)
-- 5. a cubic WITH a root cannot be certified: λ = μ' chosen so that a = 2 is a root
--    (ν := λ·2³ + μ·3³ computed in K); the honest certificate fields cannot satisfy the check
def mulK := mul 14 16427
def nu : ℕ := mulK 1 (mulK 2 (mulK 2 2)) ^^^ mulK 4865 (mulK 3 (mulK 3 3))
#eval ("cubic with root a = X, certificate reused", ({ k0 with v := nu } : CubicCert).check 14 16427)
-- 6. (T) fails if one coefficient is replaced (Tr(ν/λ) = 0 for some pair)
#eval ("(T) after replacing 13751 by 13750", ({ seed14ACert with pairs := [(1, 1), (4865, 13745), (5100, 590), (6331, 13597), (13750, 0)] } : SeedCert).checkT)
-- 7. (V) fails when the three pairs share a cubic class
#eval ("(V) same class", ({ seed14ACert with V := ((1, 6331), (1, 6331), (1, 6331)) } : SeedCert).checkV)
