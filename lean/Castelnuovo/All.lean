import Castelnuovo.Separation
import Castelnuovo.GenusBound
import Castelnuovo.Numerics
import Castelnuovo.Reduction
import Castelnuovo.UniformPosition
import Castelnuovo.LastIndex
import Castelnuovo.Derivative
import Castelnuovo.Pencil
import Castelnuovo.TwoStep
import Castelnuovo.OrderSet
import Castelnuovo.Veronese
import Castelnuovo.LowPi
import Castelnuovo.PlaceBridge
import Castelnuovo.TerminalSmall
import Castelnuovo.PcSecond
import Castelnuovo.TangentDim
import Castelnuovo.Thresholds
import Castelnuovo.TerminalLemma
import Castelnuovo.PointEnd
import Castelnuovo.EnlargeMain
import Castelnuovo.LocalPole
import Castelnuovo.ResidueBound
import Castelnuovo.Symmetric
import Castelnuovo.PencilChoice
import Castelnuovo.PtsA
import Castelnuovo.LocalAlg
import Castelnuovo.LocalModel
import Castelnuovo.ConstantField
import Castelnuovo.LocalInt
import Castelnuovo.LocalField
import Castelnuovo.LocalK
import Castelnuovo.ConstK
import Castelnuovo.LocalE
import Castelnuovo.LocalOne
import Castelnuovo.LocalSmooth
import Castelnuovo.LocalFinal
import Castelnuovo.UPT
import Castelnuovo.PtsB
import Castelnuovo.ConstGalois
import Castelnuovo.EnlargeSym
import Castelnuovo.GenericPencil
import Castelnuovo.PtsBFull
import Castelnuovo.PtsEnd
import Castelnuovo.LargeNumerics
import Castelnuovo.IncDegree
import Castelnuovo.VeronesePull
import Castelnuovo.DefectBound
import Castelnuovo.ThmBPoints
import Castelnuovo.InvGeneric
import Castelnuovo.ThmAPoints
import Castelnuovo.ThmA
import Castelnuovo.PtsCMain
import Castelnuovo.ThmBFull

/-! Root file: imports every module and prints the axioms of the main theorems. -/

#print axioms Castelnuovo.castelnuovo_bound
#print axioms Castelnuovo.genus_le_pi
#print axioms Castelnuovo.piFormula_eq_sum
#print axioms Castelnuovo.sq_inf_pencil
#print axioms Castelnuovo.excess_descent
#print axioms Castelnuovo.codim_bound
#print axioms Castelnuovo.pencil_closure
#print axioms Castelnuovo.two_step
#print axioms Castelnuovo.finrank_mul_ge
#print axioms Castelnuovo.genus_le_pi_of_large_excess
#print axioms Castelnuovo.piLastFormula_eq_sum
#print axioms Castelnuovo.genus_le_piLast
#print axioms Castelnuovo.RationalOrder.ncard_orders
#print axioms Castelnuovo.RationalOrder.finrank_mul_ge
#print axioms Castelnuovo.ver_numeric
#print axioms Castelnuovo.ver_of_genus
#print axioms Castelnuovo.piOf_antitone
#print axioms Castelnuovo.finrank_mul_ge_of_place
#print axioms Castelnuovo.terminal_small
#print axioms Castelnuovo.pc_restrict
#print axioms Castelnuovo.exists_low_annihilator
#print axioms Castelnuovo.pc_second
#print axioms Castelnuovo.up_inj
#print axioms Castelnuovo.h2_eq_h2_proj_add_tang
#print axioms Castelnuovo.finrank_tang_le_two
#print axioms Castelnuovo.h2_projSet_le
#print axioms Castelnuovo.thresholds_compare
#print axioms Castelnuovo.exists_short_support
#print axioms Castelnuovo.exists_common_support
#print axioms Castelnuovo.defect_bound
#print axioms Castelnuovo.terminal
#print axioms Castelnuovo.point_end
#print axioms Castelnuovo.ProjDim.exists_common_zero
#print axioms Castelnuovo.ProjDim.exists_bilin_zero
#print axioms Castelnuovo.Enlarge.exists_lift
#print axioms Castelnuovo.Enlarge.mix
#print axioms Castelnuovo.Enlarge.enlarge
#print axioms Castelnuovo.LocalPole.finrank_le_of_integral
#print axioms Castelnuovo.ResidueBound.finrank_quotient_le
#print axioms Castelnuovo.Sym.finrank_code
#print axioms Castelnuovo.Sym.separates_code
#print axioms Castelnuovo.Sym.finrank_mul_ge_of_symmetric
#print axioms Castelnuovo.Sym.adjoin_simple_eq_top
#print axioms Castelnuovo.Sym.exists_pencil
#print axioms Castelnuovo.PtsA.recover
#print axioms Castelnuovo.PtsA.pts_A
#print axioms Castelnuovo.LocalAlg.chi_surjective
#print axioms Castelnuovo.LocalAlg.finite_opAlg
#print axioms Castelnuovo.LocalAlg.exists_annihilator_eq
#print axioms Castelnuovo.LocalAlg.algebraMap_mem_minimal_iff
#print axioms Castelnuovo.LocalAlg.liftData_of_localModel
#print axioms Castelnuovo.LocalAlg.pts_A'
#print axioms Castelnuovo.ConstField.isPretransitive_of_index_lt
#print axioms Castelnuovo.ConstField.irreducible_map_minpoly
#print axioms Castelnuovo.LocalAlg.charpoly_eval_theta
#print axioms Castelnuovo.LocalAlg.integral_infinity
#print axioms Castelnuovo.LocalAlg.isFunctionField_K
#print axioms Castelnuovo.LocalAlg.finrank_K_le_D
#print axioms Castelnuovo.LocalAlg.fK_mem_poles
#print axioms Castelnuovo.LocalAlg.finrank_mul_le_dim
#print axioms Castelnuovo.LocalAlg.constField_eq_and_le
#print axioms Castelnuovo.ConstK.eq_zero_of_sum_mul_eq_zero
#print axioms Castelnuovo.ConstK.finrank_algebraicClosure_le
#print axioms Castelnuovo.LocalAlg.exists_local_gen
#print axioms Castelnuovo.LocalAlg.exists_Phi
#print axioms Castelnuovo.LocalSmooth.inLoc_of_mem_rr
#print axioms Castelnuovo.LocalSmooth.inLoc_of_mem_valuationSubring
#print axioms Castelnuovo.LocalAlg.localModel_of_incBound
#print axioms Castelnuovo.LocalAlg.localModelHyp_of_incBound
#print axioms Castelnuovo.LocalAlg.pts_A_of_inc
#print axioms Castelnuovo.UPT.mix_gen
#print axioms Castelnuovo.UPT.incBound_of_uniformSections
#print axioms Castelnuovo.UPT.mixBound_of_uniformSections
#print axioms Castelnuovo.UPT.incBound_descent
#print axioms Castelnuovo.UPT.mixBound_descent
#print axioms Castelnuovo.UPT.incBound_of_upt
#print axioms Castelnuovo.UPT.mixBound_of_upt
#print axioms Castelnuovo.UPT.pts_A_of_upt
#print axioms Castelnuovo.PtsB.curveThrough_half
#print axioms Castelnuovo.PtsB.pts_B_veronese
#print axioms Castelnuovo.ConstGalois.exists_eq_of_fixed
#print axioms Castelnuovo.GenericPencil.exists_pencil_dichotomy
#print axioms Castelnuovo.EnlargeSym.curveThrough_enlarge
#print axioms Castelnuovo.PtsBFull.curveThrough_of_map_mulLeft
#print axioms Castelnuovo.PtsBFull.pts_B
#print axioms Castelnuovo.PtsEnd.finrank_pow_ge_of_mix
#print axioms Castelnuovo.PtsEnd.two_mul_lt_core
#print axioms Castelnuovo.PtsEnd.pts_end
#print axioms Castelnuovo.LargeNum.twoBranches_sum
#print axioms Castelnuovo.LargeNum.quartic_lt
#print axioms Castelnuovo.LargeNum.excess_sum_b
#print axioms Castelnuovo.LargeNum.excess_sum_c
#print axioms Castelnuovo.LargeNum.excess_sum_d
#print axioms Castelnuovo.LargeNum.firstDrop_lt
#print axioms Castelnuovo.LargeNum.firstDrop_top
#print axioms Castelnuovo.LargeNum.castB_le
#print axioms Castelnuovo.LargeNum.thmA_Bcond
#print axioms Castelnuovo.LargeNum.thmA_veronese
#print axioms Castelnuovo.LargeNum.ptsC_simplified
#print axioms Castelnuovo.LargeNum.thmB_range_i
#print axioms Castelnuovo.LargeNum.thmB_range_ii_A
#print axioms Castelnuovo.LargeNum.thmB_range_ii_small
#print axioms Castelnuovo.LargeNum.thmB_range_ii_large
#print axioms Castelnuovo.LargeNum.eqBounds_lt
#print axioms Castelnuovo.LargeNum.eqBounds_top
#print axioms Castelnuovo.LargeNum.thmC_ii_contra
#print axioms Castelnuovo.LargeNum.thmC_i_row1
#print axioms Castelnuovo.LargeNum.thmC_i_row2
#print axioms Castelnuovo.LargeNum.twice_window
#print axioms Castelnuovo.LargeNum.twice_birational
#print axioms Castelnuovo.LargeNum.twice_ruling_two
#print axioms Castelnuovo.LargeNum.twice_s_two
#print axioms Castelnuovo.LargeNum.twice_s_three
#print axioms Castelnuovo.LargeNum.twice_s_four
#print axioms Castelnuovo.LargeNum.twice_compare
#print axioms Castelnuovo.LargeNum.shift_lt
#print axioms Castelnuovo.LargeNum.shift_top
#print axioms Castelnuovo.LargeNum.completeC_test
#print axioms Castelnuovo.LargeNum.completeC_full
#print axioms Castelnuovo.LargeNum.secondSeries_count
#print axioms Castelnuovo.LargeNum.residue_setup
#print axioms Castelnuovo.LargeNum.composite_count
#print axioms Castelnuovo.IncDegree.finrank_pow_eq
#print axioms Castelnuovo.IncDegree.exists_poles_eq
#print axioms Castelnuovo.IncDegree.curveThrough_le_increment
#print axioms Castelnuovo.VeronesePull.curveThrough_of_sq
#print axioms Castelnuovo.DefectBound.defect_le_core
#print axioms Castelnuovo.DefectBound.curveThrough_of_pi
#print axioms Castelnuovo.ThmBPoints.genineq_of_symmetric
#print axioms Castelnuovo.ThmBPoints.thmB_points_A
#print axioms Castelnuovo.Inverse.quadratic_inverse
#print axioms Castelnuovo.ThmAPoints.twoBranches_points
#print axioms Castelnuovo.ThmAPoints.sum_Icc_defects
#print axioms Castelnuovo.ThmAPoints.thmA_points
#print axioms Castelnuovo.Inverse.residueCriterion
#print axioms Castelnuovo.Inverse.finrank_mul_ge_of_not_birational
#print axioms Castelnuovo.ThmA.thmA
#print axioms Castelnuovo.PtsC.pts_C
#print axioms Castelnuovo.PtsC.pts_C'
#print axioms Castelnuovo.PtsC.pts_C_zero
#print axioms Castelnuovo.ThmBFull.thmB_points
