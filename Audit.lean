/-
Audit file: run `lake env lean Audit.lean`.
Prints the axioms used by every main result. Expected output for each:
`[propext, Classical.choice, Quot.sound]` (no `sorryAx`, no custom axioms).
-/
import KBO

-- Proposition B.3 / Lemma H.2 / Proposition E.1
#print axioms KBO.Coercive.of_hasFDerivAt
#print axioms KBO.Coercive.toEquiv_apply
#print axioms KBO.StronglyMonotone.norm_sub_le
#print axioms KBO.adjoint_isMinOn
-- Equation (1) and Proposition B.4 / 2.2 (functional implicit differentiation)
#print axioms KBO.ImplicitDiffData.hasFDerivAt_hstar
#print axioms KBO.ImplicitDiffData.hasFDerivAt_value
-- Proposition 3.1
#print axioms KBO.EmpiricalKBO.prop_3_1
#print axioms KBO.EmpiricalKBO.fderiv_Fhat_eq_gradPlugin
-- Propositions D.1, E.2, E.3 (empirical side)
#print axioms KBO.EmpiricalKBO.norm_hhat_le
#print axioms KBO.EmpiricalKBO.abs_hhat_le
#print axioms KBO.EmpiricalKBO.hessIn_lipschitz
#print axioms KBO.EmpiricalKBO.crossIn_lipschitz
#print axioms KBO.EmpiricalKBO.norm_crossIn_le
-- Lemma H.1 and Proposition E.4
#print axioms KBO.totalGrad_sub_le
#print axioms KBO.value_error_bound
#print axioms KBO.GradErrorData.grad_error_bound
#print axioms KBO.EmpiricalKBO.prop_E_4_value
#print axioms KBO.EmpiricalKBO.prop_E_4_grad
-- Theorem 4.1 and remarks
#print axioms KBO.thm_4_1_value
#print axioms KBO.thm_4_1_value_rate
#print axioms KBO.thm_4_1_grad
#print axioms KBO.high_probability
#print axioms KBO.variance_le_of_bounded
-- Gradient descent and Corollary 4.2
#print axioms KBO.descent_lemma
#print axioms KBO.GDData.minGrad_le_rate
#print axioms KBO.GDData.population_minGrad_le
#print axioms KBO.GDData.population_limsup_le
#print axioms KBO.cor_4_2

-- Existence of the inner solutions
#print axioms KBO.exists_isMinOn_of_strongConvex
#print axioms KBO.EmpiricalKBO.exists_minimizer
#print axioms KBO.EmpiricalKBO.prop_3_1'
#print axioms KBO.PopulationKBO.exists_minimizer
-- Propositions D.2 and D.4
#print axioms KBO.StronglyMonotone.solution_lipschitz
#print axioms KBO.EmpiricalKBO.hhat_lipschitz
#print axioms KBO.EmpiricalKBO.hhat_lipschitz_of_D1
#print axioms KBO.PopulationKBO.hstar_lipschitz
#print axioms KBO.comp_lipschitz
#print axioms KBO.D4_constant
#print axioms KBO.EmpiricalKBO.Lout_comp_lipschitz
#print axioms KBO.EmpiricalKBO.dvIn_comp_lipschitz
-- Population Propositions B.1-B.3 and Proposition 2.2
#print axioms KBO.hasFDerivAt_integral_comp
#print axioms KBO.PopulationKBO.hasFDerivAt_gIn
#print axioms KBO.PopulationKBO.hasFDerivAt_Lout
#print axioms KBO.PopulationKBO.hasFDerivAt_Lin
#print axioms KBO.PopulationKBO.gIn_stronglyMonotone
#print axioms KBO.PopulationKBO.hessIn_symm
#print axioms KBO.PopulationKBO.prop_2_2
#print axioms KBO.PopulationKBO.fderiv_F
#print axioms KBO.PopulationKBO.totalGrad_toPopulationData
#print axioms KBO.PopulationKBO.norm_hstar_le
#print axioms KBO.PopulationKBO.abs_hstar_le
#print axioms KBO.PopulationKBO.norm_dOut_le
#print axioms KBO.PopulationKBO.norm_crossIn_le
-- Corollary 4.2 with the gap closed, a-priori bounds, Corollary E.8
#print axioms KBO.GDSetup.mem_and_le
#print axioms KBO.cor_4_2'
#print axioms KBO.EmpiricalKBO.Fhat_start_le
#print axioms KBO.EmpiricalKBO.sublevel_subset_ball
#print axioms KBO.proj_nonexpansive
#print axioms KBO.gradMap_sub_le
#print axioms KBO.PGDData.decrease
#print axioms KBO.PGDData.minGradMap_le_rate
#print axioms KBO.cor_E_8

-- End-to-end Theorem 4.1 and hypothesis-free Corollary 4.2 for the concrete problem
#print axioms KBO.exists_bound_on
#print axioms KBO.joint_lipschitz
#print axioms KBO.PopulationKBO.thm_4_1
#print axioms KBO.adjoint_lipschitz
#print axioms KBO.EmpiricalKBO.hessIn_comp_lipschitz
#print axioms KBO.EmpiricalKBO.dOut_comp_lipschitz
#print axioms KBO.EmpiricalKBO.gradPlugin_comp_lipschitz
#print axioms KBO.EmpiricalKBO.norm_gradPlugin_le
#print axioms KBO.cor_4_2_core
#print axioms KBO.PopulationKBO.cor_4_2

-- The statements of the headline results
#check @KBO.EmpiricalKBO.prop_3_1
#check @KBO.GradErrorData.grad_error_bound
#check @KBO.thm_4_1_grad
#check @KBO.cor_4_2
#check @KBO.PopulationKBO.prop_2_2
#check @KBO.cor_4_2'
#check @KBO.cor_E_8
#check @KBO.PopulationKBO.thm_4_1
#check @KBO.PopulationKBO.cor_4_2
-- Phase 4: kernel-matrix form (Prop C.1 / Lemma C.2), concrete Cor E.8, squared-loss instance,
-- Hilbert–Schmidt facts, Lemma H.3 and the fixed-ω i.i.d. rates (Lemmas E.5–E.6 core)
#print axioms KBO.Loss2.dvv_nonneg
#print axioms KBO.EmpiricalKBO.hhat_eq_sum
#print axioms KBO.EmpiricalKBO.Fhat_eq_gram
#print axioms KBO.EmpiricalKBO.ahat_eq_sum
#print axioms KBO.EmpiricalKBO.system_row1
#print axioms KBO.EmpiricalKBO.system_row2
#print axioms KBO.EmpiricalKBO.isUnit_M
#print axioms KBO.EmpiricalKBO.fderiv_Fhat_eq_gram
#print axioms KBO.cor_E_8_core
#print axioms KBO.PopulationKBO.cor_E_8
#print axioms KBO.ivRegression_convex
#print axioms KBO.ivRegression_coercive
#print axioms KBO.ivRegression_prop_2_2
#print axioms KBO.ivRegression_thm_4_1
#print axioms KBO.ivRegression_cor_4_2_hyps
#print axioms KBO.hasSum_sq_apply
#print axioms KBO.opNorm_sq_le_hs
#print axioms KBO.ofReal_opNorm_sq_le_hs
#print axioms KBO.hs_smulRight
#print axioms KBO.iid_pair_law
#print axioms KBO.iid_variance_identity
#print axioms KBO.iid_mean_dev_le
#print axioms KBO.iid_op_mean_dev_le
#print axioms KBO.PopulationKBO.hessIn_eq
#print axioms KBO.PopulationKBO.crossIn_eq
#print axioms KBO.PopulationKBO.rate_Lout
#print axioms KBO.PopulationKBO.rate_dωOut
#print axioms KBO.PopulationKBO.rate_dOut
#print axioms KBO.PopulationKBO.rate_gIn
#print axioms KBO.PopulationKBO.rate_hessIn
#print axioms KBO.PopulationKBO.rate_crossIn
#print axioms KBO.PopulationKBO.errorTerms_fixed_omega
-- Phase 5: Appendix F (uniform maximal inequalities) for i.i.d. samples; hypothesis-free
-- Theorem 4.1, Corollary 4.2 and Corollary E.8
#print axioms KBO.pow_step_bound
#print axioms KBO.iid_sum_moment
#print axioms KBO.iid_dev_moment
#print axioms KBO.lintegral_rpow_sum_le
#print axioms KBO.chain_ratio_lt_one
#print axioms KBO.chaining
#print axioms KBO.norm_hsEmb
#print axioms KBO.norm_le_of_coord
#print axioms KBO.dev_le_hsEmb
#print axioms KBO.dev_lipschitz
#print axioms KBO.iid_maximal_cube
#print axioms KBO.ParamCube.exists_superset
#print axioms KBO.iid_maximal
#print axioms KBO.aemeasurable_iSup_ofReal
#print axioms KBO.aemeasurable_sup_dev
#print axioms KBO.lifted_maximal
#print axioms KBO.lifted_maximal_rankOne
#print axioms KBO.comp_bounds
#print axioms KBO.PopulationKBO.maximalInequalities_iid
#print axioms KBO.PopulationKBO.thm_4_1_iid
#print axioms KBO.PopulationKBO.cor_4_2_iid
#print axioms KBO.PopulationKBO.cor_E_8_iid
-- Phase 6: statements of the paper in their exact form (Lemma H.3, Prop. G.1, Appendix F,
-- Assumption (A))
#print axioms KBO.iid_variance_identity
#print axioms KBO.inner_hsEmb_rankOne
#print axioms KBO.lemma_H_3
#print axioms KBO.hasFDerivAt_integral_comp_on
#print axioms KBO.prop_G_1
#print axioms KBO.measurable_inner_of_kernel
#print axioms KBO.stronglyMeasurable_of_kernel
#print axioms KBO.measurable_kernel_of_stronglyMeasurable
#print axioms KBO.card_separated_le
#print axioms KBO.prop_F_1
#print axioms KBO.Lr_tsum_le
#print axioms KBO.Lr_le_Lp
#print axioms KBO.chaining_on
#print axioms KBO.iid_maximal_Lr
#print axioms KBO.prop_F_3
#print axioms KBO.thm_F_2_one
#print axioms KBO.young_pow
#print axioms KBO.ustat_cons
#print axioms KBO.ustat_moment
#print axioms KBO.ustat_lintegral_moment
#print axioms KBO.ustat_maximal_Lr
#print axioms KBO.thm_F_2_two
#print axioms KBO.tau_decomp
#print axioms KBO.prop_F_4
-- Phase 7: Assumption (D) from C³, hyperparameter example (Section 2.2), Moore–Aronszajn
#print axioms KBO.IsC3Family.ofParam
#print axioms KBO.IsC3Family.symm
#print axioms KBO.CLoss1.ofC3
#print axioms KBO.CLoss2.ofC3
#print axioms KBO.hyperWeight_eq
#print axioms KBO.hyperShift_inner_eq
#print axioms KBO.hyperShift_convex
#print axioms KBO.hyperShift_thm_4_1
#print axioms KBO.moore_aronszajn
#print axioms KBO.norm_kernelFeature_sq
#print axioms KBO.stronglyMeasurable_kernelFeature
#print axioms KBO.exists_F3Bound
#print axioms KBO.PopulationKBO.LocalBounds.exists
#print axioms KBO.PopulationKBO.maximalInequalities_explicit
#print axioms KBO.PopulationKBO.thm_4_1_of_bounds
#print axioms KBO.PopulationKBO.thm_4_1_explicit
#print axioms KBO.countable_of_hilbertBasis
#print axioms KBO.stronglyMeasurable_of_kernel'
#print axioms KBO.rkhsEval_kernelFeature
#print axioms KBO.rkhsEval_injective
#print axioms KBO.abs_rkhsEval_le
#print axioms KBO.continuous_kernelFeature
#print axioms KBO.separableSpace_rkhs
#print axioms KBO.stronglyMeasurable_kernelFeature'
#print axioms KBO.PopulationKBO.pointwise_of_bounds
#print axioms KBO.norm_dev_sq_eq
#print axioms KBO.F4_hilbert
#print axioms KBO.expSup_grad_le_terms
#print axioms KBO.PopulationKBO.thm_E_7
