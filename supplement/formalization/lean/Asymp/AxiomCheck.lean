import Asymp.Main

/-!
# Axiom audit

Every printed dependency list must be a subset of `[propext, Classical.choice, Quot.sound]`
(no `sorryAx`, no `Lean.ofReduceBool` — i.e. no `native_decide` —, no user axiom).
-/

-- Priority 1
#print axioms Asymp.CExt.instGroup
#print axioms Asymp.CExt.sq_eq
#print axioms Asymp.CExt.ι_comm
#print axioms Asymp.CExt.locallyMaximal_of_cap
#print axioms Asymp.explicit_sq
#print axioms Asymp.explicit_locallyMaximal
#print axioms Asymp.exists_group_of_cap
#print axioms Asymp.isCap_iff_sumFree
#print axioms Asymp.isCompleteCap_iff
-- Priority 2
#print axioms Asymp.artin_schreier
#print axioms Asymp.tr_map_odd
#print axioms Asymp.rel_iff_inV
#print axioms Asymp.sumFree_capSet_iff
#print axioms Asymp.sumFree_capSet_iff_inV
#print axioms Asymp.exists_tr_zero_of_D
#print axioms Asymp.exists_diag_of_D
#print axioms Asymp.capSet_complete
#print axioms Asymp.no_root_ext
#print axioms Asymp.cover_by_three_classes
#print axioms Asymp.extension_complete
-- Priority 3
#print axioms Asymp.GF2.irreducible_of_trialDiv
#print axioms Asymp.GF2.cubic_sound
#print axioms Asymp.GF2.SeedCert.sound
#print axioms Asymp.Seeds.seed14A
#print axioms Asymp.Seeds.seed14B
#print axioms Asymp.Seeds.seed16
-- Priority 4
#print axioms Asymp.lmpfs_of_seed
#print axioms Asymp.exists_embed
#print axioms Asymp.family_seed14A
#print axioms Asymp.family_seed14B
#print axioms Asymp.family_seed16
#print axioms Asymp.upper_bound
#print axioms Asymp.lmpfs_cube_ratio
#print axioms Asymp.lmpfs_not_quadratic
#print axioms Asymp.exponent_three_optimal
#print axioms Asymp.exponent_three
#print axioms Asymp.N_le
#print axioms Asymp.le_N
#print axioms Asymp.N_family14
#print axioms Asymp.N_family16
#print axioms Asymp.limsup_N_ge
#print axioms Asymp.limsup_N_le
#print axioms Asymp.N_not_quadratic
