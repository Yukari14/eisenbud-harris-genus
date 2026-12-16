import Castelnuovo.GNumSetup
import Castelnuovo.GNumDrop
import Castelnuovo.GNumObsG
import Castelnuovo.GNumObs
import Castelnuovo.GNumLowDeg
import Castelnuovo.GNumLow3
import Castelnuovo.GNumHigh

/-! Axiom audit for the numerical layer of the genus manuscript. -/

#print axioms Castelnuovo.GNum.piOf_formula
#print axioms Castelnuovo.GNum.piLastOf_formula
#print axioms Castelnuovo.GNum.wB_eq
#print axioms Castelnuovo.GNum.wR_eq
#print axioms Castelnuovo.GNum.wB_nonneg
#print axioms Castelnuovo.GNum.setup_weights_a
#print axioms Castelnuovo.GNum.wR_nonneg
#print axioms Castelnuovo.GNum.setup_weights_b
#print axioms Castelnuovo.GNum.wR_one
#print axioms Castelnuovo.GNum.pi0_eq_castB
#print axioms Castelnuovo.GNum.cast_iter
#print axioms Castelnuovo.GNum.castSum_eq
#print axioms Castelnuovo.GNum.castbound
#print axioms Castelnuovo.GNum.complete_a
#print axioms Castelnuovo.GNum.complete_b_i
#print axioms Castelnuovo.GNum.complete_b_ii
#print axioms Castelnuovo.GNum.iii_term_lt
#print axioms Castelnuovo.GNum.iii_term_top
#print axioms Castelnuovo.GNum.complete_b_iii
#print axioms Castelnuovo.GNum.complete_b
#print axioms Castelnuovo.GNum.full_after
#print axioms Castelnuovo.GNum.contra_lt
#print axioms Castelnuovo.GNum.contra_top
#print axioms Castelnuovo.GNum.drop_lt
#print axioms Castelnuovo.GNum.drop_top
#print axioms Castelnuovo.GNum.setup_drop
#print axioms Castelnuovo.GNum.i0_spec
#print axioms Castelnuovo.GNum.i0_nonneg
#print axioms Castelnuovo.GNum.obsG_c_max
#print axioms Castelnuovo.GNum.dvd_iff_eps
#print axioms Castelnuovo.GNum.obsG_c_formula
#print axioms Castelnuovo.GNum.fq_tie
#print axioms Castelnuovo.GNum.obsB_mono_r
#print axioms Castelnuovo.GNum.obsB_succ_z
#print axioms Castelnuovo.GNum.obsB_mono_r'
#print axioms Castelnuovo.GNum.obsB_succ_z'
#print axioms Castelnuovo.GNum.piLastOf_eq_obsB
#print axioms Castelnuovo.GNum.obsG_a
#print axioms Castelnuovo.GNum.obsG_b
#print axioms Castelnuovo.GNum.obs_betastar
#print axioms Castelnuovo.GNum.kappa_cases
#print axioms Castelnuovo.GNum.abs_le_two_kappa
#print axioms Castelnuovo.GNum.obs_reduce_num
#print axioms Castelnuovo.GNum.obs_first_h2
#print axioms Castelnuovo.GNum.obs_first
#print axioms Castelnuovo.GNum.obs_pd
#print axioms Castelnuovo.GNum.obs_lambda
#print axioms Castelnuovo.GNum.obs_ey
#print axioms Castelnuovo.GNum.obs_irreg
#print axioms Castelnuovo.GNum.pi0_four
#print axioms Castelnuovo.GNum.pi0_mono
#print axioms Castelnuovo.GNum.obs_Tpos
#print axioms Castelnuovo.GNum.obs_Tpos_contra
#print axioms Castelnuovo.GNum.obs_prime
#print axioms Castelnuovo.GNum.obs_ineq
#print axioms Castelnuovo.GNum.obs_shape_c2
#print axioms Castelnuovo.GNum.obs_shape_bound
#print axioms Castelnuovo.GNum.obs_shape_exc
#print axioms Castelnuovo.GNum.obs_shape_c1
#print axioms Castelnuovo.GNum.obs_shape_pm1
#print axioms Castelnuovo.GNum.obs_shape_final
#print axioms Castelnuovo.GNum.intro_single
#print axioms Castelnuovo.GNum.sum_Icc_prefix
#print axioms Castelnuovo.GNum.sum_Icc_two
#print axioms Castelnuovo.GNum.sum_Icc_three
#print axioms Castelnuovo.GNum.sum_Icc_five
#print axioms Castelnuovo.GNum.lowdeg_G_small
#print axioms Castelnuovo.GNum.lowdeg_G_mid
#print axioms Castelnuovo.GNum.lowdeg_G_ge
#print axioms Castelnuovo.GNum.lowdeg_rhs_anti
#print axioms Castelnuovo.GNum.lowdeg_main
#print axioms Castelnuovo.GNum.lowdeg_particular
#print axioms Castelnuovo.GNum.low_two_steps
#print axioms Castelnuovo.GNum.low_three_ranges
#print axioms Castelnuovo.GNum.low_w_table
#print axioms Castelnuovo.GNum.low_wlow
#print axioms Castelnuovo.GNum.low_123
#print axioms Castelnuovo.GNum.low_count
#print axioms Castelnuovo.GNum.low_three_degree
#print axioms Castelnuovo.GNum.pi0_two_terms
#print axioms Castelnuovo.GNum.pi0_small
#print axioms Castelnuovo.GNum.cor_lift_aux
#print axioms Castelnuovo.GNum.cor_lift_drop_num
#print axioms Castelnuovo.GNum.high_weights_last
#print axioms Castelnuovo.GNum.high_block_lt
#print axioms Castelnuovo.GNum.high_block_top
#print axioms Castelnuovo.GNum.high_ordinary_end
#print axioms Castelnuovo.GNum.high_last_end
#print axioms Castelnuovo.GNum.sum_shift_le
#print axioms Castelnuovo.GNum.high_ordinary
#print axioms Castelnuovo.GNum.wR_mid
#print axioms Castelnuovo.GNum.sum_Icc_six
#print axioms Castelnuovo.GNum.high_last
