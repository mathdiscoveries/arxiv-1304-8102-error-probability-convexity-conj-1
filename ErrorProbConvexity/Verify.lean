/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ErrorProbConvexity

/-!
# Axiom Verification for `ErrorProbConvexity`

Prints the axiom footprint of 138 explicitly listed public theorems and lemmas in
`ErrorProbConvexity`. Every declaration must depend only on the three standard
Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

-- ErrorProbConvexity/GaussianTools.lean
#print axioms ErrorProbConvexity.normSq_nonneg
#print axioms ErrorProbConvexity.normSq_eq_zero_iff
#print axioms ErrorProbConvexity.distSq_nonneg
#print axioms ErrorProbConvexity.distSq_symm
#print axioms ErrorProbConvexity.distSq_eq_zero_iff
#print axioms ErrorProbConvexity.distSq_pos_of_ne
#print axioms ErrorProbConvexity.distSq_expand
#print axioms ErrorProbConvexity.dot_comm
#print axioms ErrorProbConvexity.dot_add_left
#print axioms ErrorProbConvexity.dot_sub_left
#print axioms ErrorProbConvexity.dot_smul_left
#print axioms ErrorProbConvexity.normSq_add
#print axioms ErrorProbConvexity.normSq_sub
#print axioms ErrorProbConvexity.distSq_scaleAdd_sub_self
#print axioms ErrorProbConvexity.distSq_scaleAdd_lt_iff
#print axioms ErrorProbConvexity.distSq_scaleAdd_le_iff
#print axioms ErrorProbConvexity.distSq_scaleAdd_pair_diff
#print axioms ErrorProbConvexity.convexOn_snr_rescaling_iff
#print axioms ErrorProbConvexity.serOf_antitoneOn_Ioi
#print axioms ErrorProbConvexity.antitoneOn_of_convexOn_bddAbove
#print axioms ErrorProbConvexity.gaussTail_nonneg
#print axioms ErrorProbConvexity.gaussTail_le_one
#print axioms ErrorProbConvexity.gaussTail_antitone
#print axioms ErrorProbConvexity.gaussianReal_Ioi_eq_Ici
#print axioms ErrorProbConvexity.gaussianReal_Iio_eq_Iic
#print axioms ErrorProbConvexity.gaussTail_eq_Ioi
#print axioms ErrorProbConvexity.gaussianReal_Iic_neg_eq_Ici
#print axioms ErrorProbConvexity.gaussianReal_Iic_eq_one_sub_Ici
#print axioms ErrorProbConvexity.gaussTail_eq_integral
#print axioms ErrorProbConvexity.gaussTail_le_exp
#print axioms ErrorProbConvexity.gaussTail_le_mills
#print axioms ErrorProbConvexity.gaussTail_ge_interval
#print axioms ErrorProbConvexity.gaussTail_ge_mills
#print axioms ErrorProbConvexity.measurable_dot
#print axioms ErrorProbConvexity.measurable_normSq
#print axioms ErrorProbConvexity.measurable_distSq_right
#print axioms ErrorProbConvexity.measurable_scaleAdd
#print axioms ErrorProbConvexity.stdGauss_map_dot
#print axioms ErrorProbConvexity.stdGauss_dot_ge
#print axioms ErrorProbConvexity.stdGauss_dot_gt
#print axioms ErrorProbConvexity.stdGauss_dot_le
#print axioms ErrorProbConvexity.stdGauss_abs_dot_gt
#print axioms ErrorProbConvexity.stdGauss_hyperplane_null
#print axioms ErrorProbConvexity.mlVoronoi_measurableSet
#print axioms ErrorProbConvexity.mlVoronoi_disjoint
#print axioms ErrorProbConvexity.mlVoronoi_ties_null
#print axioms ErrorProbConvexity.pep_nonneg
#print axioms ErrorProbConvexity.pep_le_one
#print axioms ErrorProbConvexity.serOf_nonneg
#print axioms ErrorProbConvexity.serOf_le_one
#print axioms ErrorProbConvexity.serOf_eq_one_sub_pep_self
#print axioms ErrorProbConvexity.sum_pep_eq_one
#print axioms ErrorProbConvexity.serOf_eq_sum_pep
#print axioms ErrorProbConvexity.serOf_le_sum_gaussTail
#print axioms ErrorProbConvexity.integral_exp_mul_sq_gaussianReal
#print axioms ErrorProbConvexity.integrable_exp_mul_sq_gaussianReal
#print axioms ErrorProbConvexity.lintegral_exp_mul_sq_gaussianReal
#print axioms ErrorProbConvexity.integral_exp_mul_normSq_stdGauss
#print axioms ErrorProbConvexity.one_le_one_sub_mul_exp
#print axioms ErrorProbConvexity.stdGauss_normSq_tail
#print axioms ErrorProbConvexity.householderToUnit_apply_e0
#print axioms ErrorProbConvexity.stdGauss_spherical_cap_bound
#print axioms ErrorProbConvexity.stdGauss_all_le_eq
#print axioms ErrorProbConvexity.stdGauss_all_lt_eq
#print axioms ErrorProbConvexity.stdGauss_all_le_le_exp
#print axioms ErrorProbConvexity.stdGauss_all_lt_le_exp
#print axioms ErrorProbConvexity.stdGauss_exists_gt_le
-- ErrorProbConvexity/SphericalCode.lean
#print axioms ErrorProbConvexity.normSq_normToSphere
#print axioms ErrorProbConvexity.measurable_normToSphere
#print axioms ErrorProbConvexity.stdGauss_normSq_eq_zero_null
#print axioms ErrorProbConvexity.measurableSet_goodNoise_uncurry
#print axioms ErrorProbConvexity.stdGauss_not_goodNoise_le
#print axioms ErrorProbConvexity.capTau_bounds
#print axioms ErrorProbConvexity.goodNoise_competitor_implies_cap
#print axioms ErrorProbConvexity.lintegral_codeLaw_split
#print axioms ErrorProbConvexity.lintegral_competitor_le
#print axioms ErrorProbConvexity.exp_ge_sq_div_four
#print axioms ErrorProbConvexity.spherical_error_budget
#print axioms ErrorProbConvexity.spherical_capacity_code_exists
-- ErrorProbConvexity/ProductDecoding.lean
#print axioms ErrorProbConvexity.concatVec_left
#print axioms ErrorProbConvexity.concatVec_right
#print axioms ErrorProbConvexity.concatVec_injective
#print axioms ErrorProbConvexity.normSq_concatVec
#print axioms ErrorProbConvexity.distSq_concatVec
#print axioms ErrorProbConvexity.scaleAdd_concatVec
#print axioms ErrorProbConvexity.prodCode_codeword_pair
#print axioms ErrorProbConvexity.mlVoronoi_prodCode_iff
#print axioms ErrorProbConvexity.measurePreserving_concatVec
#print axioms ErrorProbConvexity.pep_prodCode
#print axioms ErrorProbConvexity.serOf_prodCode
#print axioms ErrorProbConvexity.avgSER_prodCode_bounds
#print axioms ErrorProbConvexity.pep_reindexCode
#print axioms ErrorProbConvexity.serOf_reindexCode
#print axioms ErrorProbConvexity.avgSER_reindexCode
#print axioms ErrorProbConvexity.hammingDist_prodLabel
#print axioms ErrorProbConvexity.hammingDist_self
#print axioms ErrorProbConvexity.hammingDist_le
#print axioms ErrorProbConvexity.two_mul_sum_hammingDist
#print axioms ErrorProbConvexity.avgBER_prodCodePow
#print axioms ErrorProbConvexity.avgBER_le_maxSER
#print axioms ErrorProbConvexity.avgBER_nonneg
-- ErrorProbConvexity/Construction1.lean
#print axioms ErrorProbConvexity.lt_sq_succ_of_lt
#print axioms ErrorProbConvexity.uParam_sq
#print axioms ErrorProbConvexity.uParam_pos
#print axioms ErrorProbConvexity.exp_neg_sq_uParam_div_two
#print axioms ErrorProbConvexity.gaussTail_mul_uParam_le
#print axioms ErrorProbConvexity.tendsto_sub_one_mul_gaussTail_uParam
#print axioms ErrorProbConvexity.aux1_energy_ok
#print axioms ErrorProbConvexity.normSq_auxWord1
#print axioms ErrorProbConvexity.auxWord1_injective
#print axioms ErrorProbConvexity.distSq_auxWord1_AA
#print axioms ErrorProbConvexity.distSq_auxWord1_BB
#print axioms ErrorProbConvexity.distSq_auxWord1_AB
#print axioms ErrorProbConvexity.finProdFinEquiv_zero_val
#print axioms ErrorProbConvexity.distSq_auxWord1_AA_lt_iff
#print axioms ErrorProbConvexity.pGroupA_nonneg
#print axioms ErrorProbConvexity.pGroupA_le_one
#print axioms ErrorProbConvexity.stdGauss_swap_measure
#print axioms ErrorProbConvexity.aOnly_err_eq_pGroupA
#print axioms ErrorProbConvexity.aOnly_win_prob_eq
#print axioms ErrorProbConvexity.crossGroup_beats_A_le
#print axioms ErrorProbConvexity.serOf_auxCode1_B_le
#print axioms ErrorProbConvexity.avgSER_auxCode1_bounds
#print axioms ErrorProbConvexity.avgBER_auxCode1Pow_bounds
#print axioms ErrorProbConvexity.pGroupA_three_tendsto
#print axioms ErrorProbConvexity.pGroupA_five_tendsto
#print axioms ErrorProbConvexity.refutation_avg_ser_and_ber_convexity
-- ErrorProbConvexity/Construction2.lean
#print axioms ErrorProbConvexity.aux2_energy_ok
#print axioms ErrorProbConvexity.normSq_auxWord2
#print axioms ErrorProbConvexity.auxWord2_injective
#print axioms ErrorProbConvexity.distSq_auxWord2_01
#print axioms ErrorProbConvexity.distSq_auxWord2_pole_b
#print axioms ErrorProbConvexity.distSq_auxWord2_bb
#print axioms ErrorProbConvexity.serOf_auxCode2_le
#print axioms ErrorProbConvexity.auxCode2_voronoi_1_iff
#print axioms ErrorProbConvexity.abs_delta_auxCode2_le
#print axioms ErrorProbConvexity.one_sub_mul_le_pow
#print axioms ErrorProbConvexity.refutation_max_error_pep_convexity
