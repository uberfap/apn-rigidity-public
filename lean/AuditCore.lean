import ApnRigidity.SixthCompletion
import ApnRigidity.SixthKernel
import ApnRigidity.FourthMoment
import ApnRigidity.SixthParameters
import ApnRigidity.SixthMomentBridge
import ApnRigidity.SixthDouble
import ApnRigidity.SplitCorrection
import ApnRigidity.SixthMoment
import ApnRigidity.SplitDensity
import ApnRigidity.MomentConvolution
import ApnRigidity.SixthSigns
import ApnRigidity.HorizontalCount
import ApnRigidity.SplitMultiplier
import ApnRigidity.ActualSection81
import ApnRigidity.OrdinaryFirst
import ApnRigidity.OriginCount
import ApnRigidity.MellinExistence
import ApnRigidity.Section81Assembly
import ApnRigidity.RefinementExistence
import ApnRigidity.OrdinaryConstant
import ApnRigidity.QuinticMellinAssembly
import ApnRigidity.FourierMellinInversion
import ApnRigidity.KernelFourier
import ApnRigidity.MellinDistribution
import ApnRigidity.KloostermanMoments
import ApnRigidity.FourthJoint
import ApnRigidity.QuinticEulerRoots
import ApnRigidity.QuinticEulerTrace
import ApnRigidity.FourthJacobi
import ApnRigidity.EulerRecurrence
import ApnRigidity.EulerLogValues
import ApnRigidity.TraceZeroDiscrepancy
import ApnRigidity.WeightedOrdinary
import ApnRigidity.WeightedAxis
import ApnRigidity.EulerDegreeSum
import ApnRigidity.EulerDivisors
import ApnRigidity.QuinticEulerOrbit
import ApnRigidity.FixedFieldTransport
import ApnRigidity.TraceZeroExact
import ApnRigidity.NormCharacter
import ApnRigidity.MobiusCompletion
import ApnRigidity.FinalCorrelation
import ApnRigidity.OutputThird
import ApnRigidity.CorrelationOffDiagonal
import ApnRigidity.RefinementFourier
import ApnRigidity.MellinEulerAlgebra
import ApnRigidity.SelfDualFourier
import ApnRigidity.EulerPolynomialWeight
import ApnRigidity.OutputTriple
import ApnRigidity.TraceZeroAverage
import ApnRigidity.QuinticDistribution
import ApnRigidity.TraceZeroFirstMoment
import ApnRigidity.OutputMoments
import ApnRigidity.QuinticGaussSign
import ApnRigidity.CorrelationDiagonal
import ApnRigidity.QuinticPolar
import ApnRigidity.WalshMask
import ApnRigidity.QuinticGauss
import ApnRigidity.CorrelationExpansion
import ApnRigidity.GoldMoment
import ApnRigidity.AxisMoment
import ApnRigidity.AxisInputs
import ApnRigidity.QuinticMasks
import ApnRigidity.OrdinaryMaskFormula
import ApnRigidity.OriginalD
import ApnRigidity.WalshMoments
import ApnRigidity.QuinticDegree
import ApnRigidity.PeriodFive
import ApnRigidity.KernelMellin
import ApnRigidity.PowerFibres
import ApnRigidity.QuinticTraceNorm
import ApnRigidity.SignedEvaluation
import ApnRigidity.GaussSign
import ApnRigidity.ExponentArithmetic
import ApnRigidity.SignedGoldBridge
import ApnRigidity.ASFourier
import ApnRigidity.Normalization

#print axioms ApnRigidity.square_add_charTwo
#print axioms ApnRigidity.add_self_charTwo
#print axioms ApnRigidity.doubling_factorization
#print axioms ApnRigidity.doubling_coordinate
#print axioms ApnRigidity.doubling_line_product
#print axioms ApnRigidity.doubling_inverse_quadratic
#print axioms ApnRigidity.gold_translate_cleared
#print axioms ApnRigidity.gold_translate_phase
#print axioms ApnRigidity.gold_sum_translation
#print axioms ApnRigidity.correlation_value_of_completions
#print axioms ApnRigidity.axis_trace_of_correlation
#print axioms ApnRigidity.origin_axis_of_trace
#print axioms ApnRigidity.doubling_image_curve
#print axioms ApnRigidity.doubling_second_coordinate
#print axioms ApnRigidity.eq_of_square_eq_charTwo
#print axioms ApnRigidity.add_one_ne_zero_charTwo
#print axioms ApnRigidity.quadratic_root_iff
#print axioms ApnRigidity.mem_quadraticRoots
#print axioms ApnRigidity.quadraticRoots_eq_pair
#print axioms ApnRigidity.quadraticRoots_card
#print axioms ApnRigidity.quadratic_as_iff
#print axioms ApnRigidity.quadraticRoots_card_of_as
#print axioms ApnRigidity.inverse_coordinate_polynomial
#print axioms ApnRigidity.inverse_slope_equation
#print axioms ApnRigidity.inverse_source_equation
#print axioms ApnRigidity.ordinary_inverse_fibre
#print axioms ApnRigidity.exceptional_inverse_coordinate
#print axioms ApnRigidity.exceptional_image_coordinate
#print axioms ApnRigidity.inverse_coordinate_exclusions
#print axioms ApnRigidity.exceptional_inverse_fibre
#print axioms ApnRigidity.character_line_transfer
#print axioms ApnRigidity.doubling_character_transfer
#print axioms ApnRigidity.binary_character_values
#print axioms ApnRigidity.artinSchreier_iff_character_one
#print axioms ApnRigidity.quadratic_card_character
#print axioms ApnRigidity.mem_doublingFibre
#print axioms ApnRigidity.ordinary_fibre_card
#print axioms ApnRigidity.exceptional_fibre_card
#print axioms ApnRigidity.ordinary_splitting_parameters
#print axioms ApnRigidity.inverse_splitting_square
#print axioms ApnRigidity.ordinary_fibre_multiplicity
#print axioms ApnRigidity.exceptional_splitting_phase
#print axioms ApnRigidity.exceptional_fibre_multiplicity
#print axioms ApnRigidity.mem_doublingSource
#print axioms ApnRigidity.mem_doublingTarget
#print axioms ApnRigidity.tangentSlope_equation
#print axioms ApnRigidity.doublingMap_relation
#print axioms ApnRigidity.doublingMap_target
#print axioms ApnRigidity.doublingRelation_iff_source_map
#print axioms ApnRigidity.doubling_fibre_filter
#print axioms ApnRigidity.square_surjective_charTwo
#print axioms ApnRigidity.doubling_fibre_multiplicity
#print axioms ApnRigidity.doublingMap_weight
#print axioms ApnRigidity.complete_doubling_transfer
#print axioms ApnRigidity.mem_kernelDomain
#print axioms ApnRigidity.mem_kernelRestricted
#print axioms ApnRigidity.kernel_curve_equation
#print axioms ApnRigidity.kernelF_restrict
#print axioms ApnRigidity.kernel_coordinate_sum
#print axioms ApnRigidity.kernelF_weighted_transfer
#print axioms ApnRigidity.cubic_sum_product
#print axioms ApnRigidity.cubic_quadratic_power
#print axioms ApnRigidity.cubic_inverse_denominator
#print axioms ApnRigidity.cube_to_cubic
#print axioms ApnRigidity.cubic_to_cube
#print axioms ApnRigidity.cubic_root_lift_unique
#print axioms ApnRigidity.two_cubic_roots_force_resolvent
#print axioms ApnRigidity.mem_cubicRoots
#print axioms ApnRigidity.mem_cubeRoots
#print axioms ApnRigidity.cube_lift_quadratic
#print axioms ApnRigidity.split_cubic_root_card
#print axioms ApnRigidity.nonsplit_cubic_card_le_one
#print axioms ApnRigidity.cubeRoots_card_three
#print axioms ApnRigidity.cubicRoots_zero_card
#print axioms ApnRigidity.resolvent_zero_set
#print axioms ApnRigidity.sum_resolvent_weights
#print axioms ApnRigidity.sum_cubic_root_cards
#print axioms ApnRigidity.sum_cube_root_cards_nonzero
#print axioms ApnRigidity.cubic_filter_le
#print axioms ApnRigidity.cubic_filter_count
#print axioms ApnRigidity.nonsplit_cubic_card_one
#print axioms ApnRigidity.multiplicative_sum_zero
#print axioms ApnRigidity.character_value_cube
#print axioms ApnRigidity.cubic_character_square_sum_zero
#print axioms ApnRigidity.cubeCharacterCount_cast
#print axioms ApnRigidity.cubeRoots_zero_set
#print axioms ApnRigidity.cube_count_le_characterCount
#print axioms ApnRigidity.sum_cube_root_cards_all
#print axioms ApnRigidity.cube_root_character_count
#print axioms ApnRigidity.resolvent_character_pair
#print axioms ApnRigidity.resolvent_character_square_sum
#print axioms ApnRigidity.cubic_character_filter
#print axioms ApnRigidity.kernelF_cubic_filter
#print axioms ApnRigidity.add_ne_zero_of_ne_charTwo
#print axioms ApnRigidity.cubic_parameter_excluded
#print axioms ApnRigidity.rationalQ_iff
#print axioms ApnRigidity.rational_root_reindex
#print axioms ApnRigidity.rationalWeight_sum
#print axioms ApnRigidity.kernelF_rational_sum
#print axioms ApnRigidity.rationalLambda_ne_zero
#print axioms ApnRigidity.rationalQ_division
#print axioms ApnRigidity.rationalQ_scaled
#print axioms ApnRigidity.inverseRationalT_add
#print axioms ApnRigidity.inverseRationalT_ne
#print axioms ApnRigidity.reciprocal_substitution_left
#print axioms ApnRigidity.reciprocal_substitution_right
#print axioms ApnRigidity.rational_reciprocal_sum
#print axioms ApnRigidity.rationalQ_reciprocal_scaled
#print axioms ApnRigidity.rationalQ_reciprocal_polynomial
#print axioms ApnRigidity.additive_character_as_one
#print axioms ApnRigidity.additive_character_one
#print axioms ApnRigidity.rationalQ_reciprocal_weight
#print axioms ApnRigidity.zPolynomial_factor
#print axioms ApnRigidity.artinSchreier_translate_A
#print axioms ApnRigidity.artinSchreier_sum
#print axioms ApnRigidity.zPolynomial_sum
#print axioms ApnRigidity.kernelF_polynomial_reduction
#print axioms ApnRigidity.cubic_character_one
#print axioms ApnRigidity.gaussSum_square_character
#print axioms ApnRigidity.artinSchreier_character_gauss
#print axioms ApnRigidity.as_one_card
#print axioms ApnRigidity.as_restricted_sum
#print axioms ApnRigidity.sum_remove_zero_one
#print axioms ApnRigidity.quadraticA_character_sum
#print axioms ApnRigidity.polynomialP_zero
#print axioms ApnRigidity.polynomialP_one_factor
#print axioms ApnRigidity.polynomialP_one
#print axioms ApnRigidity.exceptional_as_equation
#print axioms ApnRigidity.exceptionalPair_left
#print axioms ApnRigidity.exceptionalB_product
#print axioms ApnRigidity.exceptionalPair_mem
#print axioms ApnRigidity.exceptionalPair_right
#print axioms ApnRigidity.exceptionalPair_weight
#print axioms ApnRigidity.kernelF_one_parametrization
#print axioms ApnRigidity.kernelF_one
#print axioms ApnRigidity.quadraticA_cube_sum
#print axioms ApnRigidity.quadraticA_zero_cube
#print axioms ApnRigidity.quadraticA_zero_card
#print axioms ApnRigidity.polynomialP_completed_fibre
#print axioms ApnRigidity.polynomialP_completed_xz
#print axioms ApnRigidity.polynomial_incidence_translate
#print axioms ApnRigidity.completed_incidence_sum
#print axioms ApnRigidity.polynomialP_complete
#print axioms ApnRigidity.additive_sum_zero_scaled
#print axioms ApnRigidity.weighted_resolvent_reindex
#print axioms ApnRigidity.gold_resolvent_sum
#print axioms ApnRigidity.reciprocal_involution
#print axioms ApnRigidity.gold_twisted_normalized
#print axioms ApnRigidity.gold_twisted_kloosterman
#print axioms ApnRigidity.ordinary_ratio_sum
#print axioms ApnRigidity.scaled_ordinary_ratio_sum
#print axioms ApnRigidity.ordinaryU_inner
#print axioms ApnRigidity.ordinary_zero_parameter
#print axioms ApnRigidity.ordinaryU_weight
#print axioms ApnRigidity.ordinaryU_value
#print axioms ApnRigidity.cubic_character_div
#print axioms ApnRigidity.ratioInvolution_sq
#print axioms ApnRigidity.ratio_character_sum
#print axioms ApnRigidity.signed_ratio_sum
#print axioms ApnRigidity.completedF_zero
#print axioms ApnRigidity.completedF_one
#print axioms ApnRigidity.weighted_polynomial_completion
#print axioms ApnRigidity.completedF_incidence
#print axioms ApnRigidity.completed_correlation_assembly
#print axioms ApnRigidity.gaussSum_scaled
#print axioms ApnRigidity.gaussSum_scaled_square
#print axioms ApnRigidity.additive_sum_nonzero_scaled
#print axioms ApnRigidity.gaussSum_square_card
#print axioms ApnRigidity.gold_zero_linear
#print axioms ApnRigidity.fourth_surjective_charTwo
#print axioms ApnRigidity.fourth_injective_charTwo
#print axioms ApnRigidity.additive_fourth
#print axioms ApnRigidity.cubic_character_fourth
#print axioms ApnRigidity.fourth_scaled_sum
#print axioms ApnRigidity.completedH_inner
#print axioms ApnRigidity.completedH_reindex
#print axioms ApnRigidity.completedH_value
#print axioms ApnRigidity.completedV_weights
#print axioms ApnRigidity.completedV_value
#print axioms ApnRigidity.signedSlice_one
#print axioms ApnRigidity.signed_phase_div
#print axioms ApnRigidity.signed_y_translate
#print axioms ApnRigidity.signedSlice_reduced
#print axioms ApnRigidity.signedU_phase_sum
#print axioms ApnRigidity.V_inner_one
#print axioms ApnRigidity.V_inner_other
#print axioms ApnRigidity.completedVRaw_eq
#print axioms ApnRigidity.signed_square_phase
#print axioms ApnRigidity.signed_ratio_square
#print axioms ApnRigidity.signedGold_prefactor
#print axioms ApnRigidity.signedGold_inner
#print axioms ApnRigidity.signedPhase_gold_sum
#print axioms ApnRigidity.as_fourier_phase
#print axioms ApnRigidity.as_character_fourier
#print axioms ApnRigidity.punctured_translate_sum
#print axioms ApnRigidity.nonzero_sum_boundary
#print axioms ApnRigidity.signedGold_boundary
#print axioms ApnRigidity.signed_boundary_weight
#print axioms ApnRigidity.signed_boundary_value
#print axioms ApnRigidity.signedGoldA_eq_raw
#print axioms ApnRigidity.signedU_value
#print axioms ApnRigidity.completed_correlation_value
#print axioms ApnRigidity.cubic_character_pair_indicator
#print axioms ApnRigidity.gaussCubeWeight_cast
#print axioms ApnRigidity.gaussSum_integer_congruence
#print axioms ApnRigidity.negTwo_pow_mod_three
#print axioms ApnRigidity.gaussSum_sign
#print axioms ApnRigidity.dobbertinExponent_expansion
#print axioms ApnRigidity.dobbertinExponent_factor
#print axioms ApnRigidity.four_pow_three_dvd
#print axioms ApnRigidity.four_pow_even
#print axioms ApnRigidity.dobbertinExponent_gcd
#print axioms ApnRigidity.finite_group_gcd_power
#print axioms ApnRigidity.field_pow_gcd_one
#print axioms ApnRigidity.field_gcd_power_exists
#print axioms ApnRigidity.field_power_kernel_eq
#print axioms ApnRigidity.field_power_image_eq
#print axioms ApnRigidity.power_fibre_card_kernel
#print axioms ApnRigidity.field_power_fibre_card_eq
#print axioms ApnRigidity.dobbertinExponent_ne_zero
#print axioms ApnRigidity.dobbertin_cube_fibre_card
#print axioms ApnRigidity.charTwo_pow_twoPower_add
#print axioms ApnRigidity.fourPower_add
#print axioms ApnRigidity.quintic_conjugate_add
#print axioms ApnRigidity.fixed_pow_iterate
#print axioms ApnRigidity.quinticT_add
#print axioms ApnRigidity.quinticT_fixed_scalar
#print axioms ApnRigidity.quinticT_scale
#print axioms ApnRigidity.quinticN_mul
#print axioms ApnRigidity.quinticN_fixed_scalar
#print axioms ApnRigidity.quinticN_scale
#print axioms ApnRigidity.quinticN_ne_zero
#print axioms ApnRigidity.quinticT_zero
#print axioms ApnRigidity.quinticN_zero
#print axioms ApnRigidity.quinticE2_scale
#print axioms ApnRigidity.quinticE2_translate
#print axioms ApnRigidity.quinticT_fixed
#print axioms ApnRigidity.quinticN_fixed
#print axioms ApnRigidity.quinticE2_fixed
#print axioms ApnRigidity.kernelJ_complete
#print axioms ApnRigidity.kernelJ_one
#print axioms ApnRigidity.kernelJ_mellin
#print axioms ApnRigidity.completedF_inverse
#print axioms ApnRigidity.square_nonzero_sum
#print axioms ApnRigidity.reciprocal_nonzero_sum
#print axioms ApnRigidity.nonzero_sum_complete
#print axioms ApnRigidity.kernelF_all_nonzero
#print axioms ApnRigidity.groupedD_completed
#print axioms ApnRigidity.groupedD_value
#print axioms ApnRigidity.mem_DDomain
#print axioms ApnRigidity.DParam_square
#print axioms ApnRigidity.DFrequency_nonzero
#print axioms ApnRigidity.DParam_nonzero
#print axioms ApnRigidity.kernelDomain_fibre
#print axioms ApnRigidity.D_weight_eq
#print axioms ApnRigidity.rawD_grouped
#print axioms ApnRigidity.rawD_value
#print axioms ApnRigidity.additive_sum_diagonal
#print axioms ApnRigidity.cube_sum_expansion
#print axioms ApnRigidity.axisWalsh_first
#print axioms ApnRigidity.axisWalsh_third
#print axioms ApnRigidity.dobbertin_mul
#print axioms ApnRigidity.axisDelta_square
#print axioms ApnRigidity.axisTrace_square_character
#print axioms ApnRigidity.quinticFrobenius_iterate
#print axioms ApnRigidity.quinticFrobenius_period
#print axioms ApnRigidity.quinticFrobenius_minimalPeriod
#print axioms ApnRigidity.quintic_conjugates_injective
#print axioms ApnRigidity.quintic_trace_zero_nonfixed
#print axioms ApnRigidity.quintic_trace_zero_not_cubic
#print axioms ApnRigidity.mem_orbitFive
#print axioms ApnRigidity.self_mem_orbitFive
#print axioms ApnRigidity.orbitFive_subset
#print axioms ApnRigidity.orbitFive_eq_of_mem
#print axioms ApnRigidity.orbitFive_card
#print axioms ApnRigidity.periodFive_card_dvd
#print axioms ApnRigidity.dobbertin_power_sum
#print axioms ApnRigidity.axisDelta_zero_one
#print axioms ApnRigidity.axisTriple_normalize
#print axioms ApnRigidity.axisTriple_slice
#print axioms ApnRigidity.axisTriple_value
#print axioms ApnRigidity.axisWalsh_discrepancy
#print axioms ApnRigidity.dobbertinCubeFibres_of_card
#print axioms ApnRigidity.dobbertin_zero_of_parameter
#print axioms ApnRigidity.axisDelta_eq_zero_of_APN
#print axioms ApnRigidity.axisWalsh_discrepancy_of_APN
#print axioms ApnRigidity.quintic_gaussSign
#print axioms ApnRigidity.gaussSum_quintic_sign
#print axioms ApnRigidity.fieldSquareRoot_sq
#print axioms ApnRigidity.fieldSquareRoot_ne_zero
#print axioms ApnRigidity.fieldSquareRoot_fixed
#print axioms ApnRigidity.fixed_div_power
#print axioms ApnRigidity.fixed_nat_power
#print axioms ApnRigidity.quinticMaskY_trace
#print axioms ApnRigidity.quinticMaskY_norm
#print axioms ApnRigidity.quinticMaskY_trace_ne_zero
#print axioms ApnRigidity.quinticMaskY_inverse_trace
#print axioms ApnRigidity.quinticMaskY_inverse_norm
#print axioms ApnRigidity.quinticMaskY_inverse_trace_ne_zero
#print axioms ApnRigidity.quinticMaskY_left
#print axioms ApnRigidity.quinticMaskY_right
#print axioms ApnRigidity.quinticT_one
#print axioms ApnRigidity.quinticN_one
#print axioms ApnRigidity.quinticMaskZ_trace
#print axioms ApnRigidity.quinticMaskZ_inverse_trace
#print axioms ApnRigidity.quinticMaskZ_left
#print axioms ApnRigidity.quinticMaskZ_right
#print axioms ApnRigidity.ordinaryMask_one
#print axioms ApnRigidity.quinticN_div
#print axioms ApnRigidity.ordinaryMaskU_formula
#print axioms ApnRigidity.ordinaryMaskU_ne_zero
#print axioms ApnRigidity.ordinaryMaskU_fixed
#print axioms ApnRigidity.ordinaryMaskZ_formula
#print axioms ApnRigidity.ordinaryMask_character
#print axioms ApnRigidity.ordinaryMask_e2
#print axioms ApnRigidity.ordinaryMask_phase
#print axioms ApnRigidity.ordinaryMask_kl_parameter
#print axioms ApnRigidity.ordinaryMask_transport_formula
#print axioms ApnRigidity.character_four_eq
#print axioms ApnRigidity.kernelJ_translate
#print axioms ApnRigidity.kernelJ_zero
#print axioms ApnRigidity.J_expansion
#print axioms ApnRigidity.phiKernel_add_p
#print axioms ApnRigidity.phiKernel_mul_p
#print axioms ApnRigidity.reciprocal_scaled_nonzero_sum
#print axioms ApnRigidity.finalCorrelation_scaled
#print axioms ApnRigidity.punctured_gauss
#print axioms ApnRigidity.expandedC_eq
#print axioms ApnRigidity.gold_polar_phase
#print axioms ApnRigidity.goldRadical_zero_iff
#print axioms ApnRigidity.gold_polar_sum
#print axioms ApnRigidity.goldW_cube_radical
#print axioms ApnRigidity.goldRadical_card
#print axioms ApnRigidity.goldW_cube_character
#print axioms ApnRigidity.expandedC_split
#print axioms ApnRigidity.diagonal_v_weight
#print axioms ApnRigidity.scaled_square_jacobi
#print axioms ApnRigidity.diagonalC_slice
#print axioms ApnRigidity.p_character_square
#print axioms ApnRigidity.diagonalC_value
#print axioms ApnRigidity.quinticT_square
#print axioms ApnRigidity.quintic_newton_three
#print axioms ApnRigidity.quinticE3_trace_zero
#print axioms ApnRigidity.quinticE2_polar
#print axioms ApnRigidity.quinticRadical_trace_zero
#print axioms ApnRigidity.quinticRadical_ne_zero
#print axioms ApnRigidity.additive_quintic_trace
#print axioms ApnRigidity.quintic_trace_pairing_witness
#print axioms ApnRigidity.quinticQuadratic_polar
#print axioms ApnRigidity.axisWalsh_to_output
#print axioms ApnRigidity.outputWalsh_zero
#print axioms ApnRigidity.dobbertin_sum_character_filter
#print axioms ApnRigidity.inverse_dobbertin_sum_filter
#print axioms ApnRigidity.axisWalsh_zero_discrepancy
#print axioms ApnRigidity.axisWalsh_discrepancy_mask_filter
#print axioms ApnRigidity.mem_traceZeroDomain
#print axioms ApnRigidity.mem_quinticFixedDomain
#print axioms ApnRigidity.traceZero_add_mem
#print axioms ApnRigidity.quintic_trace_card_product
#print axioms ApnRigidity.traceZero_card_of_fixed_card
#print axioms ApnRigidity.traceZero_translate_sum
#print axioms ApnRigidity.traceZero_pairing_sum
#print axioms ApnRigidity.quinticQuadratic_square
#print axioms ApnRigidity.quinticQuadratic_zero
#print axioms ApnRigidity.quinticRadical_zero
#print axioms ApnRigidity.quinticGauss_square
#print axioms ApnRigidity.dobbertin_ne_zero_of_parameter
#print axioms ApnRigidity.dobbertin_character_one
#print axioms ApnRigidity.outputWalsh_first
#print axioms ApnRigidity.outputWalsh_twisted_first
#print axioms ApnRigidity.outputWalsh_square_mask
#print axioms ApnRigidity.outputWalsh_twists_equal
#print axioms ApnRigidity.axisTrace_output_discrepancy
#print axioms ApnRigidity.quinticFixedDomain_card
#print axioms ApnRigidity.quinticT_frobenius
#print axioms ApnRigidity.quinticE2_frobenius
#print axioms ApnRigidity.additive_fourPower
#print axioms ApnRigidity.quinticQuadratic_frobenius
#print axioms ApnRigidity.fourPower_square_mod_five
#print axioms ApnRigidity.quinticGauss_integer_congruence
#print axioms ApnRigidity.quinticGauss_value
#print axioms ApnRigidity.pKernel_ne_zero
#print axioms ApnRigidity.phiKernel_ne_zero
#print axioms ApnRigidity.offPhase_fibre
#print axioms ApnRigidity.offPhase_reindex
#print axioms ApnRigidity.off_u_fourier
#print axioms ApnRigidity.offV_factor
#print axioms ApnRigidity.offV_weight
#print axioms ApnRigidity.offDiagonalC_reduced
#print axioms ApnRigidity.refinement_square
#print axioms ApnRigidity.refinement_inverse
#print axioms ApnRigidity.refinementC_translate
#print axioms ApnRigidity.refinementC_zero_square
#print axioms ApnRigidity.refinementC_square
#print axioms ApnRigidity.refinement_parseval
#print axioms ApnRigidity.refinement_off_diagonal
#print axioms ApnRigidity.multiplicative_scale_nonzero_sum
#print axioms ApnRigidity.mellin_ordinaryKl
#print axioms ApnRigidity.ordinaryKl_nonzero_sum
#print axioms ApnRigidity.eulerPower_three
#print axioms ApnRigidity.eulerPower_five
#print axioms ApnRigidity.eulerPower_five_intensity
#print axioms ApnRigidity.eulerPower_five_cancel
#print axioms ApnRigidity.inverseCharacter_scaled_gauss
#print axioms ApnRigidity.inverseCharacter_gauss_product
#print axioms ApnRigidity.refinementC_add_frequency
#print axioms ApnRigidity.refinementA_self_dual
#print axioms ApnRigidity.refinementIntensity_identity
#print axioms ApnRigidity.refinement_fifth_off_diagonal
#print axioms ApnRigidity.eulerCoeff1_mul
#print axioms ApnRigidity.eulerCoeff2_mul
#print axioms ApnRigidity.eulerCoeff1_of_degree
#print axioms ApnRigidity.eulerCoeff2_of_degree
#print axioms ApnRigidity.eulerCoeff2_degree_one
#print axioms ApnRigidity.eulerPolynomialWeight_mul
#print axioms ApnRigidity.monicCoeffPoly_coeff_lt
#print axioms ApnRigidity.monicCoeffPoly_coeff_top
#print axioms ApnRigidity.monicCoeffPoly_coeff_gt
#print axioms ApnRigidity.monicCoeffPoly_natDegree
#print axioms ApnRigidity.monicCoeffPoly_monic
#print axioms ApnRigidity.monicCoeffPoly_injective
#print axioms ApnRigidity.monicCoeffPoly_recover
#print axioms ApnRigidity.outputTripleCount_nonzero
#print axioms ApnRigidity.outputTripleCount_zero
#print axioms ApnRigidity.outputTriple_fourier
#print axioms ApnRigidity.mem_traceZeroNonzero
#print axioms ApnRigidity.mem_fixedNonzero
#print axioms ApnRigidity.quinticE3_scale
#print axioms ApnRigidity.traceZeroNonzero_scale_sum
#print axioms ApnRigidity.fixed_scale_sum
#print axioms ApnRigidity.traceZeroWalsh_scale
#print axioms ApnRigidity.fixed_reciprocal_square_sum
#print axioms ApnRigidity.traceZeroWalsh_average
#print axioms ApnRigidity.quinticGauss_symmetric
#print axioms ApnRigidity.quinticFixed_translate_sum
#print axioms ApnRigidity.quinticFixed_character_sum
#print axioms ApnRigidity.quinticFixed_double_character_sum
#print axioms ApnRigidity.quinticCoeffCount_fourier
#print axioms ApnRigidity.quinticCoeffCount_value
#print axioms ApnRigidity.traceZero_symmetric_nonzero_sum
#print axioms ApnRigidity.traceZeroScaledWalsh_sum
#print axioms ApnRigidity.traceZeroWalsh_weighted_first
#print axioms ApnRigidity.punctured_mobius_sum
#print axioms ApnRigidity.off_mobius_arg
#print axioms ApnRigidity.mobiusArg_zero
#print axioms ApnRigidity.mobiusArg_one
#print axioms ApnRigidity.offReducedC_mobius
#print axioms ApnRigidity.mobiusComplete_nonzero
#print axioms ApnRigidity.mobiusComplete_zero
#print axioms ApnRigidity.mobiusTotal_value
#print axioms ApnRigidity.finalCorrelation_eq_rawD
#print axioms ApnRigidity.finalCorrelation_value
#print axioms ApnRigidity.correlationGoal_of_gaussSign
#print axioms ApnRigidity.correlationGoal_of_character_laws
#print axioms ApnRigidity.outputTriple_weight_sum
#print axioms ApnRigidity.outputZeroLinear_third
#print axioms ApnRigidity.outputWalsh_third
#print axioms ApnRigidity.outputWalsh_untwisted_discrepancy
#print axioms ApnRigidity.axisTraceGoal_iff_twisted_third

#print axioms ApnRigidity.eulerDegreeSum_one
#print axioms ApnRigidity.eulerDegreeSum_two
#print axioms ApnRigidity.eulerDegreeSum_high
#print axioms ApnRigidity.eulerDegreeSum_zero
#print axioms ApnRigidity.eulerDegreeSum_truncated
#print axioms ApnRigidity.mem_monicDegreeSet
#print axioms ApnRigidity.mem_monicBoundedSet
#print axioms ApnRigidity.mem_monicIrredSet
#print axioms ApnRigidity.eulerDegreeSum_monic
#print axioms ApnRigidity.monic_divisor_sum
#print axioms ApnRigidity.monic_divisor_sum_empty
#print axioms ApnRigidity.eulerPolynomialWeight_pow
#print axioms ApnRigidity.monic_irred_pow_dvd_iff
#print axioms ApnRigidity.monic_factor_degree_sum
#print axioms ApnRigidity.multiset_degree_count_sum
#print axioms ApnRigidity.monic_factor_mem_irredSet
#print axioms ApnRigidity.monic_factor_count_degree
#print axioms ApnRigidity.quinticOrbitPoly_monic
#print axioms ApnRigidity.quinticOrbitPoly_degree
#print axioms ApnRigidity.eulerCoeff1_linear
#print axioms ApnRigidity.eulerCoeff2_linear
#print axioms ApnRigidity.quinticOrbitPoly_constant
#print axioms ApnRigidity.quinticOrbitPoly_first
#print axioms ApnRigidity.quinticOrbitPoly_second
#print axioms ApnRigidity.quinticFrobHom_apply
#print axioms ApnRigidity.quinticFrobHom_comp_base
#print axioms ApnRigidity.quinticOrbitPoly_map_fixed
#print axioms ApnRigidity.quinticOrbitPoly_coeff_fixed
#print axioms ApnRigidity.quinticOrbitPoly_root
#print axioms ApnRigidity.quintic_base_root_degree_ge
#print axioms ApnRigidity.quinticOrbitPoly_descends
#print axioms ApnRigidity.quinticOrbitPoly_irreducible
#print axioms ApnRigidity.quinticFixedDomain_image
#print axioms ApnRigidity.fixedNonzero_image
#print axioms ApnRigidity.quinticFixed_sum_transport
#print axioms ApnRigidity.fixedNonzero_sum_transport
#print axioms ApnRigidity.fixedGoldZero_transport
#print axioms ApnRigidity.quintic_restriction_nontrivial
#print axioms ApnRigidity.traceZeroWalsh_weighted_base
#print axioms ApnRigidity.gold_zero_weighted_first
#print axioms ApnRigidity.gold_zero_unweighted_first
#print axioms ApnRigidity.traceZeroWalsh_cubic_first
#print axioms ApnRigidity.traceZeroWalsh_untwisted_first
#print axioms ApnRigidity.cubic_character_nat_power
#print axioms ApnRigidity.cubic_character_fourPower
#print axioms ApnRigidity.quinticNorm_character
#print axioms ApnRigidity.quinticNorm_character_cube_iff
#print axioms ApnRigidity.quintic_character_restriction_nontrivial
#print axioms ApnRigidity.traceZeroWalsh_square_twist
#print axioms ApnRigidity.traceZeroWalsh_actual_twist

#print axioms ApnRigidity.splitCubicJacobi
#print axioms ApnRigidity.monic_factor_count_bound
#print axioms ApnRigidity.monic_factor_power_count
#print axioms ApnRigidity.monic_factor_count_degree_bound
#print axioms ApnRigidity.monic_marked_divisor_weight
#print axioms ApnRigidity.monic_marked_divisor_sum
#print axioms ApnRigidity.monic_weight_recurrence
#print axioms ApnRigidity.monicLogCoeff_zero
#print axioms ApnRigidity.euler_log_recurrence
#print axioms ApnRigidity.euler_log_first_five
#print axioms ApnRigidity.euler_log_five
#print axioms ApnRigidity.traceZeroWalsh_cube
#print axioms ApnRigidity.traceZeroWalsh_discrepancy_point
#print axioms ApnRigidity.traceZeroWalsh_twisted_discrepancy
#print axioms ApnRigidity.ordinaryMask_reindex
#print axioms ApnRigidity.ordinaryWeightedH_eq
#print axioms ApnRigidity.outputMask_partition
#print axioms ApnRigidity.normalizedOutput_discrepancy_scale
#print axioms ApnRigidity.normalizedOutput_twisted_split
#print axioms ApnRigidity.axisTraceGoal_iff_ordinaryWeightedH

#print axioms ApnRigidity.ordinaryKl_additiveFourier
#print axioms ApnRigidity.additive_fourier_cube
#print axioms ApnRigidity.reciprocalPhase_triple
#print axioms ApnRigidity.ordinaryKl_cube_sum
#print axioms ApnRigidity.ordinaryKl_zero_value
#print axioms ApnRigidity.ordinaryKl_discrepancy_nonzero_sum
#print axioms ApnRigidity.splitCubicJacobi_square
#print axioms ApnRigidity.punctured_character_sum
#print axioms ApnRigidity.punctured_jacobi_sum
#print axioms ApnRigidity.splitCubicJacobi_monic
#print axioms ApnRigidity.fourthJoint_expand
#print axioms ApnRigidity.fourthJoint_value
#print axioms ApnRigidity.monic_irred_dvd_finite_field_poly
#print axioms ApnRigidity.quintic_irred_has_root
#print axioms ApnRigidity.irred_dvd_of_common_root
#print axioms ApnRigidity.quinticBasePoly_spec
#print axioms ApnRigidity.quinticBasePoly_root
#print axioms ApnRigidity.quinticBasePoly_nonfixed_irred
#print axioms ApnRigidity.quintic_irred_root_nonfixed
#print axioms ApnRigidity.quinticBasePoly_eq_iff_root
#print axioms ApnRigidity.quintic_irred_root_card
#print axioms ApnRigidity.mem_quinticIrredSet
#print axioms ApnRigidity.monicLogCoeff_five_split
#print axioms ApnRigidity.monicLinear_sum
#print axioms ApnRigidity.quinticBasePoly_fixed
#print axioms ApnRigidity.quinticBasePoly_nonfixed_sum
#print axioms ApnRigidity.quinticBasePoly_sum_logCoeff
#print axioms ApnRigidity.quinticBasePoly_weight
#print axioms ApnRigidity.quinticEuler_trace_five

#print axioms ApnRigidity.inverseCharacter_div
#print axioms ApnRigidity.coefficientTrace_pair
#print axioms ApnRigidity.mellin_inversion_sum
#print axioms ApnRigidity.normTraceWeighted_mellin
#print axioms ApnRigidity.normTraceWeighted_fourier_mellin
#print axioms ApnRigidity.quadratic_resolvent_parameter_sum
#print axioms ApnRigidity.quadratic_zero_linear_card
#print axioms ApnRigidity.kernelJ_as_phase
#print axioms ApnRigidity.kernelJ_as_fiber
#print axioms ApnRigidity.kernelJ_phi_phase
#print axioms ApnRigidity.ordinaryKl_square
#print axioms ApnRigidity.punctured_translate_one
#print axioms ApnRigidity.kernelJ_ordinaryKl
#print axioms ApnRigidity.kernelJ_total_zero
#print axioms ApnRigidity.normTraceWeighted_nontrivial
#print axioms ApnRigidity.normTraceWeighted_distribution

#print axioms ApnRigidity.baseQuintic_coordinates
#print axioms ApnRigidity.coefficientTrace_quintic
#print axioms ApnRigidity.inverseCharacter_one
#print axioms ApnRigidity.fixedKl_transport
#print axioms ApnRigidity.ordinaryWeightedH_as_normTrace
#print axioms ApnRigidity.ordinaryWeightedH_fourier_mellin

#print axioms ApnRigidity.additive_phase_square_one
#print axioms ApnRigidity.partialRefinement_extend
#print axioms ApnRigidity.quadraticRefinement_exists
#print axioms ApnRigidity.quintic_trace_fiber_phase
#print axioms ApnRigidity.quintic_trace_phase_sum
#print axioms ApnRigidity.quintic_normTrace_one

#print axioms ApnRigidity.ordinaryWeighted_test_as_normTrace
#print axioms ApnRigidity.ordinaryWeighted_first
#print axioms ApnRigidity.mem_originOrderedPairs
#print axioms ApnRigidity.mem_originAxisTriples
#print axioms ApnRigidity.originPair_distinct
#print axioms ApnRigidity.originOrderedPairs_normalize
#print axioms ApnRigidity.originOrderedPairs_character_count
#print axioms ApnRigidity.triple_set_card
#print axioms ApnRigidity.triple_set_sum
#print axioms ApnRigidity.originPairTriple_maps
#print axioms ApnRigidity.triple_zero_sum_recover
#print axioms ApnRigidity.originPairTriple_fiber
#print axioms ApnRigidity.originOrderedPairs_sixfold
#print axioms ApnRigidity.originAxisTriples_of_trace
#print axioms ApnRigidity.mellinFamily_exists
#print axioms ApnRigidity.normTraceWeighted_H_residual
#print axioms ApnRigidity.normTraceWeighted_Kl_unweighted
#print axioms ApnRigidity.section81_residual_equiv
#print axioms ApnRigidity.section81_unweighted_value
#print axioms ApnRigidity.section82_residual_equiv

#print axioms ApnRigidity.quintic_base_twist_values
#print axioms ApnRigidity.ordinaryWeightedH_residual
#print axioms ApnRigidity.ordinaryWeightedH_target_iff_residual
#print axioms ApnRigidity.axisTraceGoal_iff_mellinResidual

#print axioms ApnRigidity.momentRow_conv
#print axioms ApnRigidity.offDiagonalMoment_as_mixed
#print axioms ApnRigidity.mixedRefinementMoment_fourth_conv
#print axioms ApnRigidity.mixedRefinementMoment_sixth_conv
#print axioms ApnRigidity.refinement_pair_phase
#print axioms ApnRigidity.refinement_dual_law
#print axioms ApnRigidity.kernelJ_translate_one
#print axioms ApnRigidity.fourthKernel_nonzero_sum
#print axioms ApnRigidity.cubic_scale_square_sum
#print axioms ApnRigidity.mellinMoment_contraction
#print axioms ApnRigidity.quadratic_card_one_add_sign
#print axioms ApnRigidity.affine_character_sum_zero
#print axioms ApnRigidity.sixthConstant_zero
#print axioms ApnRigidity.affine_cubic_gauss
#print axioms ApnRigidity.cubic_quadratic_phase_sum
#print axioms ApnRigidity.sixth_single_boundary
#print axioms ApnRigidity.sixth_single_complete
#print axioms ApnRigidity.sixth_single_integral
#print axioms ApnRigidity.scale_nonzero_sum_sixth
#print axioms ApnRigidity.sixthB_zero_iff
#print axioms ApnRigidity.sixth_kernel_ratio
#print axioms ApnRigidity.sixth_kernel_sum
#print axioms ApnRigidity.sixth_left_argument
#print axioms ApnRigidity.sixth_right_argument
#print axioms ApnRigidity.sixth_boundary_left_sum
#print axioms ApnRigidity.sixth_boundary_right_sum
#print axioms ApnRigidity.sixthSingleLeft_value
#print axioms ApnRigidity.sixthSingleRight_reindex
#print axioms ApnRigidity.sixthSingleRight_value
#print axioms ApnRigidity.mem_horizontalPairs
#print axioms ApnRigidity.mem_horizontalAxisTriples
#print axioms ApnRigidity.horizontalPairs_scale
#print axioms ApnRigidity.horizontalPairs_zero_iff
#print axioms ApnRigidity.horizontalPairs_zero_card
#print axioms ApnRigidity.horizontalPairs_fourier
#print axioms ApnRigidity.horizontalPairs_fourier_value
#print axioms ApnRigidity.horizontalPairs_one_count
#print axioms ApnRigidity.horizontalPair_distinct
#print axioms ApnRigidity.horizontalPairTriple_maps
#print axioms ApnRigidity.triple_one_sum_recover
#print axioms ApnRigidity.horizontalPairTriple_fiber
#print axioms ApnRigidity.horizontalPairs_sixfold
#print axioms ApnRigidity.horizontalAxisMultiplicity_of_APN
#print axioms ApnRigidity.splitTraceProduct_one
#print axioms ApnRigidity.inverseCharacter_nonzero_gauss
#print axioms ApnRigidity.mellin_ordinaryKl_cube_split
#print axioms ApnRigidity.mellinMultiplier_split

#print axioms ApnRigidity.momentConv_last
#print axioms ApnRigidity.momentConv_triple_factor
#print axioms ApnRigidity.mixedRefinementMoment_sixth_expand
#print axioms ApnRigidity.tripleMomentProduct_scaleX
#print axioms ApnRigidity.tripleMomentProduct_scaleY
#print axioms ApnRigidity.tripleMomentPhase_scale
#print axioms ApnRigidity.mixedRefinementMoment_sixth_scale
#print axioms ApnRigidity.sixthPair_product_sum
#print axioms ApnRigidity.sixthPhase_fiber
#print axioms ApnRigidity.mixedRefinementMoment_sixth_fiber
#print axioms ApnRigidity.splitTraceProduct_equation
#print axioms ApnRigidity.splitTraceDensity_one
#print axioms ApnRigidity.splitSum_domain_equiv
#print axioms ApnRigidity.splitTraceDensity_as_sum
#print axioms ApnRigidity.scale_punctured_sum
#print axioms ApnRigidity.splitTraceDensity_value

#print axioms ApnRigidity.double_boundary_at
#print axioms ApnRigidity.sixthDouble_completion
#print axioms ApnRigidity.doubleCompletedAt_integrate
#print axioms ApnRigidity.double_character_recip_square
#print axioms ApnRigidity.doubleCompletedAt_equal
#print axioms ApnRigidity.doubleCompletedAt_one
#print axioms ApnRigidity.doubleRational_ne_zero
#print axioms ApnRigidity.doubleRational_fiber
#print axioms ApnRigidity.doubleRational_weighted
#print axioms ApnRigidity.doubleRational_phase
#print axioms ApnRigidity.doubleRational_coefficient
#print axioms ApnRigidity.pKernel_as
#print axioms ApnRigidity.pKernel_phase_one
#print axioms ApnRigidity.double_phase_combine
#print axioms ApnRigidity.doubleCoefficient_ratio
#print axioms ApnRigidity.doubleD_props
#print axioms ApnRigidity.doubleCompletedAt_rational
#print axioms ApnRigidity.doubleRational_constant
#print axioms ApnRigidity.doubleRational_split
#print axioms ApnRigidity.splitTraceMoment_density
#print axioms ApnRigidity.correctedSplitDensity_value
#print axioms ApnRigidity.mellinMultiplier_correctedSplit
#print axioms ApnRigidity.fourthMoment_split_assembly
#print axioms ApnRigidity.splitDensity_sixth_assembly

#print axioms ApnRigidity.doubleTime_add_one
#print axioms ApnRigidity.doubleTime_ratio
#print axioms ApnRigidity.doubleTime_mem
#print axioms ApnRigidity.doubleTime_injective
#print axioms ApnRigidity.doubleTime_surj_punctured
#print axioms ApnRigidity.doubleM_mem
#print axioms ApnRigidity.doubleM_add_one
#print axioms ApnRigidity.doubleM_involution
#print axioms ApnRigidity.doubleFreq_mem
#print axioms ApnRigidity.doublePair_reindex
#print axioms ApnRigidity.doubleSigned_reparam
#print axioms ApnRigidity.doubleCompletedAt_pair
#print axioms ApnRigidity.sixthDouble_value
#print axioms ApnRigidity.sixthMomentFiber_signs
#print axioms ApnRigidity.sixthMomentFiber_value

#print axioms ApnRigidity.mixedRefinementMoment_fourth_expand
#print axioms ApnRigidity.mixedRefinementMoment_fourth_scale
#print axioms ApnRigidity.fourthPair_fiber_sum
#print axioms ApnRigidity.punctured_reciprocal_sum
#print axioms ApnRigidity.fourthPair_density
#print axioms ApnRigidity.mixedRefinementMoment_fourth_mellin
#print axioms ApnRigidity.mellinResidual_as_weightedMoments
#print axioms ApnRigidity.correctedMultiplier_mellin
#print axioms ApnRigidity.correctedMultiplier_total
#print axioms ApnRigidity.correctedMultiplier_fourth_kernel
#print axioms ApnRigidity.weightedRefinementMoment_fourth

#print axioms ApnRigidity.doubleFreq_square_ratio
#print axioms ApnRigidity.doubleFreq_one_iff
#print axioms ApnRigidity.doubleFreq_J_argument
#print axioms ApnRigidity.sixthG_contract
#print axioms ApnRigidity.sixthG_one_diagonal
#print axioms ApnRigidity.punctured_square_character_sum
#print axioms ApnRigidity.punctured_square_gauss_at
#print axioms ApnRigidity.punctured_additive_at
#print axioms ApnRigidity.phiKernel_phase
#print axioms ApnRigidity.sixthG_one_value
#print axioms ApnRigidity.sixthG_total_value
#print axioms ApnRigidity.kernelJ_square_of_character_laws
#print axioms ApnRigidity.sixthG_weighted_kernel

#print axioms ApnRigidity.finalCorrelation_as_sixthCompletion
#print axioms ApnRigidity.sum_complete_punctured_sixth
#print axioms ApnRigidity.sixthCorrelation_zero_left
#print axioms ApnRigidity.sixthCorrelation_one_left
#print axioms ApnRigidity.sixthCorrelation_zero_right
#print axioms ApnRigidity.sixthCorrelation_one_right
#print axioms ApnRigidity.finalCorrelation_sixth_boundary
