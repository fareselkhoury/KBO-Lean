/-
# The population problem: Propositions B.1–B.3 and Proposition 2.2

The population inner and outer objectives are Bochner integrals against the data distributions,
with functions evaluated through the feature map (`PopulationKBO`). Assumptions:
* (A) the feature map is strongly measurable; (B) the kernel is bounded on the diagonal;
* (C) the label space is a compact metric space (second countable, Borel);
* (D) the losses and their partial derivatives are jointly continuous and jointly Fréchet
  differentiable (`CLoss1`, `CLoss2`); the parameter space is finite dimensional;
* (E) convexity of the inner loss in its second argument.

Main results:
* `hasFDerivAt_integral_comp`: differentiation under the integral sign (dominated convergence),
  the engine behind Propositions B.1–B.2;
* `PopulationKBO.hasFDerivAt_gIn`, `hasFDerivAt_Lout`, `hasFDerivAt_Lin`: **Propositions B.1–B.2**;
* `PopulationKBO.gIn_stronglyMonotone`, `hessIn_symm`: **Proposition B.3** (and symmetry of the
  Hessian);
* `PopulationKBO.exists_minimizer`: existence of the population inner solution;
* `PopulationKBO.prop_2_2`: **Proposition 2.2** (the total gradient via the adjoint);
* `PopulationKBO.hstar_lipschitz`: **Proposition D.2** for the population problem.
-/
import KBO.Lipschitz
import KBO.PointwiseBounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.NormedSpace.OperatorNorm.Prod

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace
open MeasureTheory Filter Topology ContinuousLinearMap Metric

namespace KBO

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X Y : Type*} [MeasurableSpace X]
variable [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y]

noncomputable instance instContinuousENormProdCLM {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] : ContinuousENorm (E × H →L[ℝ] F) :=
  @SeminormedAddGroup.toContinuousENorm (E × H →L[ℝ] F)
    (inferInstance : NormedAddCommGroup (E × H →L[ℝ] F)).toSeminormedAddCommGroup.toSeminormedAddGroup

/-! ### Continuity of the losses (Assumption (D)) -/

structure CLoss1 (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]
    extends Loss1 E Y where
  cont_f : Continuous fun q : E × ℝ × Y => f q.1 q.2.1 q.2.2
  cont_dω : Continuous fun q : E × ℝ × Y => dω q.1 q.2.1 q.2.2
  cont_dv : Continuous fun q : E × ℝ × Y => dv q.1 q.2.1 q.2.2
  D_dω : E → ℝ → Y → (E × ℝ →L[ℝ] (E →L[ℝ] ℝ))
  hasFDerivAt_dωO : ∀ ω v y, HasFDerivAt (fun q : E × ℝ => dω q.1 q.2 y) (D_dω ω v y) (ω, v)
  cont_D_dω : Continuous fun q : E × ℝ × Y => D_dω q.1 q.2.1 q.2.2
  D_dv : E → ℝ → Y → (E × ℝ →L[ℝ] ℝ)
  hasFDerivAt_dvO : ∀ ω v y, HasFDerivAt (fun q : E × ℝ => dv q.1 q.2 y) (D_dv ω v y) (ω, v)
  cont_D_dv : Continuous fun q : E × ℝ × Y => D_dv q.1 q.2.1 q.2.2

structure CLoss2 (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace Y]
    extends Loss2 E Y where
  cont_f : Continuous fun q : E × ℝ × Y => f q.1 q.2.1 q.2.2
  cont_dω : Continuous fun q : E × ℝ × Y => dω q.1 q.2.1 q.2.2
  cont_dv : Continuous fun q : E × ℝ × Y => dv q.1 q.2.1 q.2.2
  cont_dωv : Continuous fun q : E × ℝ × Y => dωv q.1 q.2.1 q.2.2
  cont_dvv : Continuous fun q : E × ℝ × Y => dvv q.1 q.2.1 q.2.2
  D_dωv : E → ℝ → Y → (E × ℝ →L[ℝ] (E →L[ℝ] ℝ))
  hasFDerivAt_dωv : ∀ ω v y, HasFDerivAt (fun q : E × ℝ => dωv q.1 q.2 y) (D_dωv ω v y) (ω, v)
  cont_D_dωv : Continuous fun q : E × ℝ × Y => D_dωv q.1 q.2.1 q.2.2
  D_dvv : E → ℝ → Y → (E × ℝ →L[ℝ] ℝ)
  hasFDerivAt_dvv : ∀ ω v y, HasFDerivAt (fun q : E × ℝ => dvv q.1 q.2 y) (D_dvv ω v y) (ω, v)
  cont_D_dvv : Continuous fun q : E × ℝ × Y => D_dvv q.1 q.2.1 q.2.2

/-! ### Local bounds and measurability -/

theorem exists_bound_compact [ProperSpace E] {G : Type*} [SeminormedAddCommGroup G]
    {Φ : E × ℝ × Y → G} (hΦ : Continuous Φ) (ω₀ : E) (r R : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ ω ∈ closedBall ω₀ r, ∀ v : ℝ, |v| ≤ R → ∀ y : Y, ‖Φ (ω, v, y)‖ ≤ M := by
  have hK : IsCompact (closedBall ω₀ r ×ˢ (Set.Icc (-R) R ×ˢ (Set.univ : Set Y))) :=
    (isCompact_closedBall ω₀ r).prod ((isCompact_Icc).prod isCompact_univ)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hΦ.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun ω hω v hv y => (hC _ ?_).trans (le_max_left _ _)⟩
  exact ⟨hω, ⟨(abs_le.1 hv).1, (abs_le.1 hv).2⟩, Set.mem_univ _⟩

variable (φ : X → H)

/-- Composing a continuous function with a function of the RKHS is strongly measurable. -/
theorem stronglyMeasurable_comp_eval (hφ : StronglyMeasurable φ) {G : Type*} [TopologicalSpace G]
    {Φ : ℝ × Y → G} (hΦ : Continuous Φ) (h : H) :
    StronglyMeasurable fun z : X × Y => Φ (⟪φ z.1, h⟫, z.2) := by
  have h1 : StronglyMeasurable fun z : X × Y => ⟪φ z.1, h⟫ :=
    (continuous_id.inner continuous_const).comp_stronglyMeasurable
      (hφ.comp_measurable measurable_fst)
  have h2 : StronglyMeasurable fun z : X × Y => z.2 := measurable_snd.stronglyMeasurable
  exact hΦ.comp_stronglyMeasurable (h1.prodMk h2)

/-- A continuous function of the prediction and the label is bounded on compact sets. -/
theorem exists_bound_compact' {G : Type*} [SeminormedAddCommGroup G] {Φ : ℝ × Y → G}
    (hΦ : Continuous Φ) (R : ℝ) : ∃ M, 0 ≤ M ∧ ∀ v : ℝ, |v| ≤ R → ∀ y : Y, ‖Φ (v, y)‖ ≤ M := by
  have hK : IsCompact (Set.Icc (-R) R ×ˢ (Set.univ : Set Y)) := (isCompact_Icc).prod isCompact_univ
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hΦ.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun v hv y => (hC _ ?_).trans (le_max_left _ _)⟩
  exact ⟨⟨(abs_le.1 hv).1, (abs_le.1 hv).2⟩, Set.mem_univ _⟩

section Integrability

variable {φ}
variable (hφ : StronglyMeasurable φ) {κ : ℝ} (hκ : ∀ x, ‖φ x‖ ^ 2 ≤ κ)
include hφ hκ

theorem abs_eval_le_pop (x : X) (h : H) : |⟪φ x, h⟫| ≤ Real.sqrt κ * ‖h‖ :=
  (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (Real.le_sqrt_of_sq_le (hκ x)) (norm_nonneg _))

/-- Such compositions are bounded and strongly measurable, hence integrable. -/
theorem integrable_comp_eval {G : Type*} [NormedAddCommGroup G] {Φ : ℝ × Y → G}
    (hΦ : Continuous Φ) (h : H) (μ : Measure (X × Y)) [IsFiniteMeasure μ] :
    Integrable (fun z : X × Y => Φ (⟪φ z.1, h⟫, z.2)) μ := by
  obtain ⟨M, -, hM⟩ := exists_bound_compact' hΦ (Real.sqrt κ * ‖h‖)
  exact Integrable.of_bound (stronglyMeasurable_comp_eval φ hφ hΦ h).aestronglyMeasurable M
    (Eventually.of_forall fun z => hM _ (abs_eval_le_pop hφ hκ z.1 h) _)

/-- Such compositions multiplied by the feature map are integrable. -/
theorem integrable_comp_eval_smul {Φ : ℝ × Y → ℝ} (hΦ : Continuous Φ) (h : H)
    (μ : Measure (X × Y)) [IsFiniteMeasure μ] :
    Integrable (fun z : X × Y => Φ (⟪φ z.1, h⟫, z.2) • φ z.1) μ := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_compact' hΦ (Real.sqrt κ * ‖h‖)
  refine Integrable.of_bound ((stronglyMeasurable_comp_eval φ hφ hΦ h).smul
    (hφ.comp_measurable measurable_fst)).aestronglyMeasurable (M * Real.sqrt κ)
    (Eventually.of_forall fun z => ?_)
  rw [norm_smul]
  exact mul_le_mul (hM _ (abs_eval_le_pop hφ hκ z.1 h) _) (Real.le_sqrt_of_sq_le (hκ _))
    (norm_nonneg _) hM0

end Integrability

/-! ### Differentiation under the integral sign -/

section Engine

variable [ProperSpace E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

noncomputable def compDeriv (dcω : E → ℝ → Y → E →L[ℝ] ℝ) (dcv : E → ℝ → Y → ℝ)
    (p : E × H) (z : X × Y) (w : F) : E × H →L[ℝ] F :=
  ((dcω p.1 ⟪φ z.1, p.2⟫ z.2).comp (fst ℝ E H)
    + dcv p.1 ⟪φ z.1, p.2⟫ z.2 • (innerSL ℝ (φ z.1)).comp (snd ℝ E H)).smulRight w

theorem compDeriv_apply (dcω : E → ℝ → Y → E →L[ℝ] ℝ) (dcv : E → ℝ → Y → ℝ)
    (p : E × H) (z : X × Y) (w : F) (v : E) (k : H) :
    compDeriv φ dcω dcv p z w (v, k) =
      (dcω p.1 ⟪φ z.1, p.2⟫ z.2 v + dcv p.1 ⟪φ z.1, p.2⟫ z.2 * ⟪φ z.1, k⟫) • w := by
  simp [compDeriv]

variable {φ}

/-- **Differentiation under the integral sign.** -/
theorem hasFDerivAt_integral_comp (hφ : StronglyMeasurable φ) {κ : ℝ}
    (hκ : ∀ x, ‖φ x‖ ^ 2 ≤ κ) {c : E → ℝ → Y → ℝ} {dcω : E → ℝ → Y → E →L[ℝ] ℝ}
    {dcv : E → ℝ → Y → ℝ}
    (hc : ∀ ω v y, HasFDerivAt (fun q : E × ℝ => c q.1 q.2 y)
      ((dcω ω v y).coprod (dcv ω v y • ContinuousLinearMap.id ℝ ℝ)) (ω, v))
    (hcc : Continuous fun q : E × ℝ × Y => c q.1 q.2.1 q.2.2)
    (hcω : Continuous fun q : E × ℝ × Y => dcω q.1 q.2.1 q.2.2)
    (hcv : Continuous fun q : E × ℝ × Y => dcv q.1 q.2.1 q.2.2)
    {w : X × Y → F} (hw : StronglyMeasurable w) {Cw : ℝ} (hwb : ∀ z, ‖w z‖ ≤ Cw)
    (μ : Measure (X × Y)) [IsFiniteMeasure μ] (p₀ : E × H) :
    HasFDerivAt (fun p : E × H => ∫ z, c p.1 ⟪φ z.1, p.2⟫ z.2 • w z ∂μ)
      (∫ z, compDeriv φ dcω dcv p₀ z (w z) ∂μ) p₀ := by
  have hφb : ∀ x, ‖φ x‖ ≤ Real.sqrt κ := fun x => Real.le_sqrt_of_sq_le (hκ x)
  set Cw' := max Cw 0
  have hCw' : 0 ≤ Cw' := le_max_right _ _
  have hwb' : ∀ z, ‖w z‖ ≤ Cw' := fun z => (hwb z).trans (le_max_left _ _)
  set R := Real.sqrt κ * (‖p₀.2‖ + 1)
  obtain ⟨Mc, hMc0, hMc⟩ := exists_bound_compact hcc p₀.1 1 R
  obtain ⟨Mω, hMω0, hMω⟩ := exists_bound_compact hcω p₀.1 1 R
  obtain ⟨Mv, hMv0, hMv⟩ := exists_bound_compact hcv p₀.1 1 R
  have hball : ∀ p ∈ ball p₀ 1, ∀ x, p.1 ∈ closedBall p₀.1 1 ∧ |⟪φ x, p.2⟫| ≤ R := by
    intro p hp x
    have hp' : dist p p₀ < 1 := hp
    rw [Prod.dist_eq] at hp'
    have h1 : dist p.1 p₀.1 < 1 := lt_of_le_of_lt (le_max_left _ _) hp'
    have h2 : dist p.2 p₀.2 < 1 := lt_of_le_of_lt (le_max_right _ _) hp'
    refine ⟨mem_closedBall.2 h1.le, ?_⟩
    have h3 : ‖p.2‖ ≤ ‖p₀.2‖ + 1 := by
      calc ‖p.2‖ = ‖p₀.2 + (p.2 - p₀.2)‖ := by congr 1; abel
        _ ≤ ‖p₀.2‖ + ‖p.2 - p₀.2‖ := norm_add_le _ _
        _ ≤ ‖p₀.2‖ + 1 := by rw [← dist_eq_norm]; linarith
    calc |⟪φ x, p.2⟫| ≤ ‖φ x‖ * ‖p.2‖ := abs_real_inner_le_norm _ _
      _ ≤ Real.sqrt κ * (‖p₀.2‖ + 1) :=
        mul_le_mul (hφb x) h3 (norm_nonneg _) (Real.sqrt_nonneg _)
  have hp₀ : p₀ ∈ ball p₀ 1 := mem_ball_self one_pos
  -- measurability
  have hcont : ∀ ω : E, Continuous fun q : ℝ × Y => c ω q.1 q.2 := fun ω =>
    hcc.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
  have hmeasF : ∀ p : E × H, StronglyMeasurable fun z : X × Y => c p.1 ⟪φ z.1, p.2⟫ z.2 • w z :=
    fun p => (stronglyMeasurable_comp_eval φ hφ (hcont p.1) p.2).smul hw
  have m1 : StronglyMeasurable fun z : X × Y => (dcω p₀.1 ⟪φ z.1, p₀.2⟫ z.2).comp (fst ℝ E H) :=
    (continuous_id.clm_comp continuous_const).comp_stronglyMeasurable
      (stronglyMeasurable_comp_eval φ hφ
        (hcω.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))) p₀.2)
  have m2 : StronglyMeasurable fun z : X × Y => dcv p₀.1 ⟪φ z.1, p₀.2⟫ z.2 :=
    stronglyMeasurable_comp_eval φ hφ
      (hcv.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))) p₀.2
  have m3 : StronglyMeasurable fun z : X × Y => (innerSL ℝ (φ z.1)).comp (snd ℝ E H) :=
    ((innerSL ℝ).continuous.clm_comp continuous_const).comp_stronglyMeasurable
      (hφ.comp_measurable measurable_fst)
  have mD := m1.add (m2.smul m3)
  have hF'meas : StronglyMeasurable fun z => compDeriv φ dcω dcv p₀ z (w z) := by
    have := (smulRightL ℝ (E × H) F).continuous₂.comp_stronglyMeasurable (mD.prodMk hw)
    convert this using 1
  -- bounds
  have hF_int : Integrable (fun z : X × Y => c p₀.1 ⟪φ z.1, p₀.2⟫ z.2 • w z) μ := by
    refine Integrable.of_bound (hmeasF p₀).aestronglyMeasurable (Mc * Cw')
      (Eventually.of_forall fun z => ?_)
    obtain ⟨h1, h2⟩ := hball p₀ hp₀ z.1
    rw [norm_smul]
    exact mul_le_mul (hMc _ h1 _ h2 _) (hwb' z) (norm_nonneg _) hMc0
  have h_bound : ∀ᵐ z ∂μ, ∀ p ∈ ball p₀ 1,
      ‖compDeriv φ dcω dcv p z (w z)‖ ≤ (Mω + Mv * Real.sqrt κ) * Cw' := by
    refine Eventually.of_forall fun z p hp => ?_
    obtain ⟨h1, h2⟩ := hball p hp z.1
    rw [compDeriv, norm_smulRight_apply]
    refine mul_le_mul ?_ (hwb' z) (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (opNorm_comp_le _ _).trans ?_
      calc _ ≤ Mω * 1 := mul_le_mul (hMω _ h1 _ h2 _) (ContinuousLinearMap.norm_fst_le ..) (opNorm_nonneg _) hMω0
        _ = Mω := mul_one _
    · rw [norm_smul]
      refine mul_le_mul (hMv _ h1 _ h2 _) ?_ (norm_nonneg _) hMv0
      refine (opNorm_comp_le _ _).trans ?_
      rw [innerSL_apply_norm]
      calc _ ≤ Real.sqrt κ * 1 :=
            mul_le_mul (hφb _) (ContinuousLinearMap.norm_snd_le ..) (opNorm_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt κ := mul_one _
  have h_diff : ∀ᵐ z ∂μ, ∀ p ∈ ball p₀ 1,
      HasFDerivAt (fun p : E × H => c p.1 ⟪φ z.1, p.2⟫ z.2 • w z)
        (compDeriv φ dcω dcv p z (w z)) p :=
    Eventually.of_forall fun z p _ => (hasFDerivAt_comp_eval hc (φ z.1) z.2 p).smul_const (w z)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le one_pos
    (Eventually.of_forall fun p => (hmeasF p).aestronglyMeasurable) hF_int
    hF'meas.aestronglyMeasurable h_bound (integrable_const _) h_diff

/-- Strong measurability of the derivative integrand. -/
theorem stronglyMeasurable_compDeriv (hφ : StronglyMeasurable φ) {dcω : E → ℝ → Y → E →L[ℝ] ℝ}
    {dcv : E → ℝ → Y → ℝ} (hcω : Continuous fun q : E × ℝ × Y => dcω q.1 q.2.1 q.2.2)
    (hcv : Continuous fun q : E × ℝ × Y => dcv q.1 q.2.1 q.2.2) {w : X × Y → F}
    (hw : StronglyMeasurable w) (p₀ : E × H) :
    StronglyMeasurable fun z => compDeriv φ dcω dcv p₀ z (w z) := by
  have m1 : StronglyMeasurable fun z : X × Y => (dcω p₀.1 ⟪φ z.1, p₀.2⟫ z.2).comp (fst ℝ E H) :=
    (continuous_id.clm_comp continuous_const).comp_stronglyMeasurable
      (stronglyMeasurable_comp_eval φ hφ
        (hcω.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))) p₀.2)
  have m2 : StronglyMeasurable fun z : X × Y => dcv p₀.1 ⟪φ z.1, p₀.2⟫ z.2 :=
    stronglyMeasurable_comp_eval φ hφ
      (hcv.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))) p₀.2
  have m3 : StronglyMeasurable fun z : X × Y => (innerSL ℝ (φ z.1)).comp (snd ℝ E H) :=
    ((innerSL ℝ).continuous.clm_comp continuous_const).comp_stronglyMeasurable
      (hφ.comp_measurable measurable_fst)
  have mD := m1.add (m2.smul m3)
  have := (smulRightL ℝ (E × H) F).continuous₂.comp_stronglyMeasurable (mD.prodMk hw)
  convert this using 1

/-- Integrability of the derivative integrand. -/
theorem integrable_compDeriv (hφ : StronglyMeasurable φ) {κ : ℝ} (hκ : ∀ x, ‖φ x‖ ^ 2 ≤ κ)
    {dcω : E → ℝ → Y → E →L[ℝ] ℝ} {dcv : E → ℝ → Y → ℝ}
    (hcω : Continuous fun q : E × ℝ × Y => dcω q.1 q.2.1 q.2.2)
    (hcv : Continuous fun q : E × ℝ × Y => dcv q.1 q.2.1 q.2.2) {w : X × Y → F}
    (hw : StronglyMeasurable w) {Cw : ℝ} (hwb : ∀ z, ‖w z‖ ≤ Cw) (μ : Measure (X × Y))
    [IsFiniteMeasure μ] (p₀ : E × H) :
    Integrable (fun z => compDeriv φ dcω dcv p₀ z (w z)) μ := by
  set Cw' := max Cw 0
  have hwb' : ∀ z, ‖w z‖ ≤ Cw' := fun z => (hwb z).trans (le_max_left _ _)
  obtain ⟨Mω, hMω0, hMω⟩ := exists_bound_compact' (Φ := fun q : ℝ × Y => dcω p₀.1 q.1 q.2)
    (hcω.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
    (Real.sqrt κ * ‖p₀.2‖)
  obtain ⟨Mv, hMv0, hMv⟩ := exists_bound_compact' (Φ := fun q : ℝ × Y => dcv p₀.1 q.1 q.2)
    (hcv.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))
    (Real.sqrt κ * ‖p₀.2‖)
  refine ⟨(stronglyMeasurable_compDeriv hφ hcω hcv hw p₀).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (C := (Mω + Mv * Real.sqrt κ) * Cw')
      (Eventually.of_forall fun z => ?_)⟩
  have h2 := abs_eval_le_pop hφ hκ z.1 p₀.2
  rw [compDeriv, norm_smulRight_apply]
  refine mul_le_mul ?_ (hwb' z) (norm_nonneg _) (by positivity)
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (opNorm_comp_le _ _).trans ?_
    calc _ ≤ Mω * 1 := mul_le_mul (hMω _ h2 _) (ContinuousLinearMap.norm_fst_le ..)
          (opNorm_nonneg _) hMω0
      _ = Mω := mul_one _
  · rw [norm_smul]
    refine mul_le_mul (hMv _ h2 _) ?_ (norm_nonneg _) hMv0
    refine (opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm]
    calc _ ≤ Real.sqrt κ * 1 := mul_le_mul (Real.le_sqrt_of_sq_le (hκ _))
          (ContinuousLinearMap.norm_snd_le ..) (opNorm_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt κ := mul_one _

end Engine

theorem cont_slice {G : Type*} [TopologicalSpace G] {f : E → ℝ → Y → G}
    (hf : Continuous fun q : E × ℝ × Y => f q.1 q.2.1 q.2.2) (ω : E) :
    Continuous fun q : ℝ × Y => f ω q.1 q.2 :=
  hf.comp (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))

section InnerIntegral

variable {φ}

theorem inner_integral_smul [CompleteSpace H] (μ : Measure (X × Y)) {c : X × Y → ℝ}
    (hint : Integrable (fun z => c z • φ z.1) μ) (k : H) :
    ⟪∫ z, c z • φ z.1 ∂μ, k⟫ = ∫ z, c z * ⟪φ z.1, k⟫ ∂μ := by
  rw [real_inner_comm, ← integral_inner hint k]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [inner_smul_right, real_inner_comm]

variable (hφ : StronglyMeasurable φ) {κ : ℝ} (hκ : ∀ x, ‖φ x‖ ^ 2 ≤ κ)
include hφ hκ

theorem integrable_mul_inner_smul {Φ : ℝ × Y → ℝ} (hΦ : Continuous Φ) (h k : H)
    (μ : Measure (X × Y)) [IsFiniteMeasure μ] :
    Integrable (fun z : X × Y => (Φ (⟪φ z.1, h⟫, z.2) * ⟪φ z.1, k⟫) • φ z.1) μ := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_compact' hΦ (Real.sqrt κ * ‖h‖)
  have hk : StronglyMeasurable fun z : X × Y => ⟪φ z.1, k⟫ :=
    stronglyMeasurable_comp_eval φ hφ continuous_fst k
  refine Integrable.of_bound (((stronglyMeasurable_comp_eval φ hφ hΦ h).mul hk).smul
    (hφ.comp_measurable measurable_fst)).aestronglyMeasurable
    (M * (Real.sqrt κ * ‖k‖) * Real.sqrt κ) (Eventually.of_forall fun z => ?_)
  rw [norm_smul, norm_mul]
  refine mul_le_mul (mul_le_mul (hM _ (abs_eval_le_pop hφ hκ z.1 h) _)
    (abs_eval_le_pop hφ hκ z.1 k) (norm_nonneg _) hM0) (Real.le_sqrt_of_sq_le (hκ _))
    (norm_nonneg _) (by positivity)

theorem integrable_inner_smul_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : ℝ × Y → G} (hΦ : Continuous Φ) (h a : H) (μ : Measure (X × Y)) [IsFiniteMeasure μ] :
    Integrable (fun z : X × Y => ⟪φ z.1, a⟫ • Φ (⟪φ z.1, h⟫, z.2)) μ := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_compact' hΦ (Real.sqrt κ * ‖h‖)
  refine Integrable.of_bound ((stronglyMeasurable_comp_eval φ hφ continuous_fst a).smul
    (stronglyMeasurable_comp_eval φ hφ hΦ h)).aestronglyMeasurable
    (Real.sqrt κ * ‖a‖ * M) (Eventually.of_forall fun z => ?_)
  rw [norm_smul]
  exact mul_le_mul (abs_eval_le_pop hφ hκ z.1 a) (hM _ (abs_eval_le_pop hφ hκ z.1 h) _)
    (norm_nonneg _) (by positivity)

end InnerIntegral

/-! ### The population problem -/

/-- The population kernel bilevel problem (KBO), under Assumptions (A)–(D). -/
structure PopulationKBO (E H X Y : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] where
  φ : X → H
  φ_meas : StronglyMeasurable φ
  κ : ℝ
  φ_bound : ∀ x, ‖φ x‖ ^ 2 ≤ κ
  /-- losses (Assumption (D)) -/
  ℓin : CLoss2 E Y
  ℓout : CLoss1 E Y
  lam : ℝ
  lam_pos : 0 < lam
  /-- inner and outer data distributions -/
  P : Measure (X × Y)
  Q : Measure (X × Y)
  [P_prob : IsProbabilityMeasure P]
  [Q_prob : IsProbabilityMeasure Q]

attribute [instance] PopulationKBO.P_prob PopulationKBO.Q_prob

namespace PopulationKBO

variable (K : PopulationKBO E H X Y)

noncomputable def Lin (ω : E) (h : H) : ℝ :=
  ∫ z, K.ℓin.f ω ⟪K.φ z.1, h⟫ z.2 ∂K.P + K.lam / 2 * ‖h‖ ^ 2

noncomputable def gIn (p : E × H) : H :=
  ∫ z, K.ℓin.dv p.1 ⟪K.φ z.1, p.2⟫ z.2 • K.φ z.1 ∂K.P + K.lam • p.2

/-- The joint derivative of the population inner gradient (Proposition B.2). -/
noncomputable def gIn' (p : E × H) : E × H →L[ℝ] H :=
  ∫ z, compDeriv K.φ K.ℓin.dωv K.ℓin.dvv p z (K.φ z.1) ∂K.P + K.lam • snd ℝ E H

noncomputable def crossIn (ω : E) (h : H) : E →L[ℝ] H := (K.gIn' (ω, h)).comp (inl ℝ E H)

noncomputable def hessIn (ω : E) (h : H) : H →L[ℝ] H := (K.gIn' (ω, h)).comp (inr ℝ E H)

noncomputable def Lout (p : E × H) : ℝ := ∫ z, K.ℓout.f p.1 ⟪K.φ z.1, p.2⟫ z.2 ∂K.Q

/-- The joint derivative of the population outer objective (Proposition B.1). -/
noncomputable def Lout' (p : E × H) : E × H →L[ℝ] ℝ :=
  ∫ z, compDeriv K.φ K.ℓout.dω K.ℓout.dv p z (1 : ℝ) ∂K.Q

noncomputable def dOut (ω : E) (h : H) : H := ∫ z, K.ℓout.dv ω ⟪K.φ z.1, h⟫ z.2 • K.φ z.1 ∂K.Q

noncomputable def dωOut (ω : E) (h : H) : E →L[ℝ] ℝ := ∫ z, K.ℓout.dω ω ⟪K.φ z.1, h⟫ z.2 ∂K.Q

noncomputable def gradPop (ω : E) (h a : H) : E →L[ℝ] ℝ :=
  K.dωOut ω h + ∫ z, ⟪K.φ z.1, a⟫ • K.ℓin.dωv ω ⟪K.φ z.1, h⟫ z.2 ∂K.P

noncomputable def Ladj (ω : E) (h a : H) : ℝ :=
  (1 / 2 : ℝ) * ∫ z, K.ℓin.dvv ω ⟪K.φ z.1, h⟫ z.2 * ⟪K.φ z.1, a⟫ ^ 2 ∂K.P
    + ∫ z, K.ℓout.dv ω ⟪K.φ z.1, h⟫ z.2 * ⟪K.φ z.1, a⟫ ∂K.Q + K.lam / 2 * ‖a‖ ^ 2

theorem norm_φ_le (x : X) : ‖K.φ x‖ ≤ Real.sqrt K.κ := Real.le_sqrt_of_sq_le (K.φ_bound x)

variable [ProperSpace E] [CompleteSpace H]

/-! #### Propositions B.1 and B.2 -/

/-- **Proposition B.2.** The population inner gradient is jointly Fréchet differentiable. -/
theorem hasFDerivAt_gIn (p : E × H) : HasFDerivAt K.gIn (K.gIn' p) p := by
  have h1 := hasFDerivAt_integral_comp K.φ_meas K.φ_bound K.ℓin.hasFDerivAt_dv K.ℓin.cont_dv
    K.ℓin.cont_dωv K.ℓin.cont_dvv (w := fun z => K.φ z.1) (K.φ_meas.comp_measurable measurable_fst)
    (fun z => K.norm_φ_le z.1) K.P p
  exact h1.add ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_smul K.lam)

/-- **Proposition B.1.** `L_out` is jointly Fréchet differentiable. -/
theorem hasFDerivAt_Lout (p : E × H) : HasFDerivAt K.Lout (K.Lout' p) p := by
  have h1 := hasFDerivAt_integral_comp K.φ_meas K.φ_bound K.ℓout.hasFDerivAt K.ℓout.cont_f
    K.ℓout.cont_dω K.ℓout.cont_dv (w := fun _ => (1 : ℝ)) stronglyMeasurable_const
    (fun _ => le_refl ‖(1 : ℝ)‖) K.Q p
  simp only [smul_eq_mul, mul_one] at h1
  exact h1

theorem integrable_compDeriv_in (p : E × H) :
    Integrable (fun z => compDeriv K.φ K.ℓin.dωv K.ℓin.dvv p z (K.φ z.1)) K.P :=
  integrable_compDeriv K.φ_meas K.φ_bound K.ℓin.cont_dωv K.ℓin.cont_dvv
    (K.φ_meas.comp_measurable measurable_fst) (fun z => K.norm_φ_le z.1) K.P p

theorem integrable_compDeriv_out (p : E × H) :
    Integrable (fun z => compDeriv K.φ K.ℓout.dω K.ℓout.dv p z (1 : ℝ)) K.Q :=
  integrable_compDeriv K.φ_meas K.φ_bound K.ℓout.cont_dω K.ℓout.cont_dv
    (w := fun _ => (1 : ℝ)) stronglyMeasurable_const (fun _ => le_refl ‖(1 : ℝ)‖) K.Q p

theorem crossIn_apply (ω : E) (h : H) (v : E) :
    K.crossIn ω h v = ∫ z, K.ℓin.dωv ω ⟪K.φ z.1, h⟫ z.2 v • K.φ z.1 ∂K.P := by
  simp only [crossIn, gIn', comp_apply, inl_apply, add_apply, smul_apply, coe_snd', smul_zero,
    add_zero]
  rw [integral_apply (K.integrable_compDeriv_in _)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp [compDeriv_apply]

theorem hessIn_apply (ω : E) (h k : H) :
    K.hessIn ω h k = ∫ z, (K.ℓin.dvv ω ⟪K.φ z.1, h⟫ z.2 * ⟪K.φ z.1, k⟫) • K.φ z.1 ∂K.P
      + K.lam • k := by
  simp only [hessIn, gIn', comp_apply, inr_apply, add_apply, smul_apply, coe_snd']
  rw [integral_apply (K.integrable_compDeriv_in _)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp [compDeriv_apply]

theorem Lout'_inl (p : E × H) : (K.Lout' p).comp (inl ℝ E H) = K.dωOut p.1 p.2 := by
  ext v
  simp only [Lout', comp_apply, inl_apply, dωOut]
  rw [integral_apply (K.integrable_compDeriv_out _),
    integral_apply (integrable_comp_eval K.φ_meas K.φ_bound (cont_slice K.ℓout.cont_dω p.1) p.2 _)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp [compDeriv_apply]

theorem Lout'_inr (p : E × H) (k : H) : K.Lout' p (0, k) = ⟪K.dOut p.1 p.2, k⟫ := by
  simp only [Lout', dOut]
  rw [integral_apply (K.integrable_compDeriv_out _), inner_integral_smul _
    (integrable_comp_eval_smul K.φ_meas K.φ_bound (cont_slice K.ℓout.cont_dv p.1) p.2 _)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp [compDeriv_apply]

/-- **Proposition B.1 (inner objective).** -/
theorem hasFDerivAt_Lin (ω : E) (h : H) :
    HasFDerivAt (K.Lin ω) (innerSL ℝ (K.gIn (ω, h))) h := by
  have h1 := hasFDerivAt_integral_comp K.φ_meas K.φ_bound K.ℓin.hasFDerivAt K.ℓin.cont_f
    K.ℓin.cont_dω K.ℓin.cont_dv (w := fun _ => (1 : ℝ)) stronglyMeasurable_const
    (fun _ => le_refl ‖(1 : ℝ)‖) K.P (ω, h)
  simp only [smul_eq_mul, mul_one] at h1
  have h2 := (h1.comp h (hasFDerivAt_prodMk_right ω h)).add
    (((hasStrictFDerivAt_norm_sq h).hasFDerivAt).const_mul (K.lam / 2))
  convert h2 using 1
  ext k
  have hint := integrable_comp_eval_smul K.φ_meas K.φ_bound (cont_slice K.ℓin.cont_dv ω) h K.P
  have hint' := integrable_compDeriv K.φ_meas K.φ_bound K.ℓin.cont_dω K.ℓin.cont_dv
    (w := fun _ => (1 : ℝ)) stronglyMeasurable_const (fun _ => le_refl ‖(1 : ℝ)‖) K.P (ω, h)
  simp only [gIn, innerSL_apply, inner_add_left, real_inner_smul_left, add_apply, comp_apply,
    inr_apply, smul_apply, smul_eq_mul]
  rw [inner_integral_smul _ hint, integral_apply hint']
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp [compDeriv_apply]
  · simp; ring

/-! #### Proposition B.3 -/

/-- **Proposition B.3.** -/
theorem gIn_stronglyMonotone (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y))
    (ω : E) : StronglyMonotone (fun h => K.gIn (ω, h)) K.lam := by
  intro h h'
  have i1 := integrable_comp_eval_smul K.φ_meas K.φ_bound (cont_slice K.ℓin.cont_dv ω) h K.P
  have i2 := integrable_comp_eval_smul K.φ_meas K.φ_bound (cont_slice K.ℓin.cont_dv ω) h' K.P
  have hdiff : K.gIn (ω, h) - K.gIn (ω, h') = ∫ z, (K.ℓin.dv ω ⟪K.φ z.1, h⟫ z.2
      - K.ℓin.dv ω ⟪K.φ z.1, h'⟫ z.2) • K.φ z.1 ∂K.P + K.lam • (h - h') := by
    simp only [gIn, smul_sub, sub_smul]
    rw [integral_sub i1 i2]
    abel
  have hint : Integrable (fun z => (K.ℓin.dv ω ⟪K.φ z.1, h⟫ z.2
      - K.ℓin.dv ω ⟪K.φ z.1, h'⟫ z.2) • K.φ z.1) K.P := by
    simpa only [sub_smul] using i1.sub i2
  simp only
  rw [hdiff, inner_add_left, inner_integral_smul _ hint, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  have hnn : 0 ≤ ∫ z, (K.ℓin.dv ω ⟪K.φ z.1, h⟫ z.2 - K.ℓin.dv ω ⟪K.φ z.1, h'⟫ z.2)
      * ⟪K.φ z.1, h - h'⟫ ∂K.P := by
    refine integral_nonneg fun z => ?_
    rw [inner_sub_right]
    exact K.ℓin.toLoss1.dv_sub_mul_sub_nonneg (hconv ω z.2) _ _
  linarith

theorem gIn_eq_zero_of_isMinOn {ω : E} {h : H} (hmin : IsMinOn (K.Lin ω) Set.univ h) :
    K.gIn (ω, h) = 0 := by
  have := (hmin.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero (K.hasFDerivAt_Lin ω h)
  have h0 : ⟪K.gIn (ω, h), K.gIn (ω, h)⟫ = 0 := by
    have := congrArg (fun T : H →L[ℝ] ℝ => T (K.gIn (ω, h))) this
    simpa [innerSL_apply] using this
  exact inner_self_eq_zero.1 h0

theorem hasFDerivAt_gIn_right (ω : E) (h : H) :
    HasFDerivAt (fun h => K.gIn (ω, h)) (K.hessIn ω h) h :=
  (K.hasFDerivAt_gIn (ω, h)).comp h (hasFDerivAt_prodMk_right ω h)

theorem hessIn_coercive (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y))
    (ω : E) (h : H) : Coercive (K.hessIn ω h) K.lam :=
  Coercive.of_hasFDerivAt (K.gIn_stronglyMonotone hconv ω) (K.hasFDerivAt_gIn_right ω h)

theorem inner_hessIn (ω : E) (h x y : H) :
    ⟪K.hessIn ω h x, y⟫ = ∫ z, K.ℓin.dvv ω ⟪K.φ z.1, h⟫ z.2 * ⟪K.φ z.1, x⟫ * ⟪K.φ z.1, y⟫ ∂K.P
      + K.lam * ⟪x, y⟫ := by
  rw [K.hessIn_apply, inner_add_left, inner_integral_smul _
    (integrable_mul_inner_smul K.φ_meas K.φ_bound (cont_slice K.ℓin.cont_dvv ω) h x K.P),
    real_inner_smul_left]

theorem hessIn_symm (ω : E) (h : H) : Symm (K.hessIn ω h) := by
  intro x y
  rw [real_inner_comm (K.hessIn ω h y) x, K.inner_hessIn, K.inner_hessIn, real_inner_comm x y]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  ring

theorem Ladj_eq (ω : E) (h a : H) :
    K.Ladj ω h a = (1 / 2 : ℝ) * ⟪a, K.hessIn ω h a⟫ + ⟪a, K.dOut ω h⟫ := by
  rw [real_inner_comm (K.hessIn ω h a) a, K.inner_hessIn, real_inner_comm (K.dOut ω h) a, dOut,
    inner_integral_smul _
    (integrable_comp_eval_smul K.φ_meas K.φ_bound (cont_slice K.ℓout.cont_dv ω) h K.Q),
    real_inner_self_eq_norm_sq, Ladj]
  have : ∫ z, K.ℓin.dvv ω ⟪K.φ z.1, h⟫ z.2 * ⟪K.φ z.1, a⟫ * ⟪K.φ z.1, a⟫ ∂K.P =
      ∫ z, K.ℓin.dvv ω ⟪K.φ z.1, h⟫ z.2 * ⟪K.φ z.1, a⟫ ^ 2 ∂K.P := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only; ring
  rw [this]
  ring

/-! #### Existence of the population inner solution -/

theorem integrable_f (ω : E) (h : H) :
    Integrable (fun z => K.ℓin.f ω ⟪K.φ z.1, h⟫ z.2) K.P :=
  integrable_comp_eval K.φ_meas K.φ_bound (cont_slice K.ℓin.cont_f ω) h K.P

theorem continuous_Lin (ω : E) : Continuous (K.Lin ω) :=
  continuous_iff_continuousAt.2 fun h => (K.hasFDerivAt_Lin ω h).continuousAt

theorem Lin_midpoint (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) (ω : E)
    (x y : H) :
    K.Lin ω ((1 / 2 : ℝ) • (x + y)) ≤ (K.Lin ω x + K.Lin ω y) / 2 - K.lam / 8 * ‖x - y‖ ^ 2 := by
  have hmono : ∫ z, K.ℓin.f ω ⟪K.φ z.1, (1 / 2 : ℝ) • (x + y)⟫ z.2 ∂K.P ≤
      ∫ z, (K.ℓin.f ω ⟪K.φ z.1, x⟫ z.2 + K.ℓin.f ω ⟪K.φ z.1, y⟫ z.2) / 2 ∂K.P := by
    refine integral_mono (K.integrable_f ω _) (((K.integrable_f ω x).add
      (K.integrable_f ω y)).div_const 2) fun z => ?_
    have := (hconv ω z.2).2 (Set.mem_univ ⟪K.φ z.1, x⟫) (Set.mem_univ ⟪K.φ z.1, y⟫)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    simp only
    rw [inner_smul_right, inner_add_right, mul_add]
    exact this.trans (le_of_eq (by ring))
  rw [integral_div, integral_add (K.integrable_f ω x) (K.integrable_f ω y)] at hmono
  simp only [Lin]
  rw [norm_midpoint_sq]
  nlinarith [hmono]

theorem Lin_bddBelow (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) (ω : E) :
    BddBelow (Set.range (K.Lin ω)) := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_compact' (cont_slice K.ℓin.cont_dv ω) 0
  set A := ∫ z, K.ℓin.f ω 0 z.2 ∂K.P
  set C := M * Real.sqrt K.κ
  refine ⟨A - C ^ 2 / (2 * K.lam), ?_⟩
  rintro _ ⟨h, rfl⟩
  have hA : Integrable (fun z : X × Y => K.ℓin.f ω 0 z.2) K.P := by
    have := K.integrable_f ω 0
    simpa using this
  have hpt : ∀ z : X × Y, K.ℓin.f ω 0 z.2 - C * ‖h‖ ≤ K.ℓin.f ω ⟪K.φ z.1, h⟫ z.2 := by
    intro z
    have h1 := K.ℓin.toLoss1.tangent_le (hconv ω z.2) ⟪K.φ z.1, h⟫
    have h2 : |K.ℓin.dv ω 0 z.2| ≤ M := by
      have := hM 0 (by simp) z.2; simpa [Real.norm_eq_abs] using this
    have h3 : |K.ℓin.dv ω 0 z.2 * ⟪K.φ z.1, h⟫| ≤ C * ‖h‖ := by
      rw [abs_mul, mul_assoc]
      exact mul_le_mul h2 (abs_eval_le_pop K.φ_meas K.φ_bound z.1 h) (abs_nonneg _) hM0
    linarith [neg_abs_le (K.ℓin.dv ω 0 z.2 * ⟪K.φ z.1, h⟫)]
  have hint := integral_mono (f := fun z : X × Y => K.ℓin.f ω 0 z.2 - C * ‖h‖)
    (hA.sub (integrable_const (C * ‖h‖))) (K.integrable_f ω h) hpt
  rw [integral_sub hA (integrable_const _), integral_const, measureReal_univ_eq_one,
    one_smul] at hint
  have hq := mul_le_quadratic K.lam_pos C ‖h‖
  simp only [Lin]
  linarith

/-- **Existence of the population inner solution.** -/
theorem exists_minimizer
    (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) (ω : E) :
    ∃ h, IsMinOn (K.Lin ω) Set.univ h :=
  exists_isMinOn_of_strongConvex (K.continuous_Lin ω) K.lam_pos (K.Lin_midpoint hconv ω)
    (K.Lin_bddBelow hconv ω)

noncomputable def hstar
    (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) (ω : E) : H :=
  Classical.choose (K.exists_minimizer hconv ω)

theorem hstar_isMinOn
    (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) (ω : E) :
    IsMinOn (K.Lin ω) Set.univ (K.hstar hconv ω) :=
  Classical.choose_spec (K.exists_minimizer hconv ω)

/-! #### Proposition 2.2 -/

theorem gradPop_eq (ω : E) (h a : H) :
    (K.Lout' (ω, h)).comp (inl ℝ E H) + (innerSL ℝ a).comp (K.crossIn ω h) = K.gradPop ω h a := by
  rw [K.Lout'_inl]
  ext v
  simp only [gradPop, add_apply, comp_apply, innerSL_apply, K.crossIn_apply]
  rw [real_inner_comm, inner_integral_smul _
    (integrable_comp_eval_smul K.φ_meas K.φ_bound
      (Φ := fun q : ℝ × Y => K.ℓin.dωv ω q.1 q.2 v)
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp (cont_slice K.ℓin.cont_dωv ω)) h K.P),
    integral_apply (integrable_inner_smul_comp K.φ_meas K.φ_bound (cont_slice K.ℓin.cont_dωv ω)
      h a K.P)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [smul_apply, smul_eq_mul]
  ring

/-- **Proposition 2.2 (expression of the total gradient).** -/
theorem prop_2_2 (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) (ω₀ : E) :
    ∃! astar : H, K.hessIn ω₀ (K.hstar hconv ω₀) astar + K.dOut ω₀ (K.hstar hconv ω₀) = 0 ∧
      IsMinOn (K.Ladj ω₀ (K.hstar hconv ω₀)) Set.univ astar ∧
      HasFDerivAt (fun ω => K.Lout (ω, K.hstar hconv ω))
        (K.gradPop ω₀ (K.hstar hconv ω₀) astar) ω₀ := by
  set hs := K.hstar hconv
  let D : ImplicitDiffData K.gIn hs K.lam ω₀ :=
    { lam_pos := K.lam_pos
      crit := fun ω => K.gIn_eq_zero_of_isMinOn (K.hstar_isMinOn hconv ω)
      mono := K.gIn_stronglyMonotone hconv
      G' := K.gIn' (ω₀, hs ω₀)
      hasFDerivAt := K.hasFDerivAt_gIn _ }
  have hB : D.B = K.hessIn ω₀ (hs ω₀) := rfl
  have hA : D.A = K.crossIn ω₀ (hs ω₀) := rfl
  have hcoer : Coercive (K.hessIn ω₀ (hs ω₀)) K.lam := K.hessIn_coercive hconv _ _
  obtain ⟨a, ha⟩ := hcoer.exists_eq K.lam_pos (-K.dOut ω₀ (hs ω₀))
  have hadj : K.hessIn ω₀ (hs ω₀) a + K.dOut ω₀ (hs ω₀) = 0 := by rw [ha]; abel
  refine ⟨a, ⟨hadj, ?_, ?_⟩, ?_⟩
  · have hmin' := adjoint_isMinOn (K.hessIn_symm ω₀ (hs ω₀))
      (fun k => (mul_nonneg K.lam_pos.le (sq_nonneg _)).trans (hcoer k)) hadj
    have hL : K.Ladj ω₀ (hs ω₀) = fun x => (1 / 2 : ℝ) * ⟪x, K.hessIn ω₀ (hs ω₀) x⟫
        + ⟪x, K.dOut ω₀ (hs ω₀)⟫ := funext (K.Ladj_eq _ _)
    rw [hL]; exact hmin'
  · have := D.hasFDerivAt_value (K.hasFDerivAt_Lout _) (K.Lout'_inr _) (K.hessIn_symm _ _)
      (astar := a) hadj
    rw [hA, K.gradPop_eq] at this
    exact this
  · rintro b ⟨hb, -, -⟩
    have h1 : K.hessIn ω₀ (hs ω₀) (b - a) = 0 := by
      rw [map_sub]; exact sub_eq_zero.2 (add_right_cancel (hb.trans hadj.symm))
    have h0 := hcoer.norm_le_of_eq K.lam_pos h1
    rw [norm_zero, zero_div] at h0
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-! #### Proposition D.2 for the population problem -/

theorem gIn_sub_le {S : Set E} (hS : Convex ℝ S) {V : Set ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ ω ∈ S, ∀ v ∈ V, ∀ y, ‖K.ℓin.dωv ω v y‖ ≤ L) {h : H} (hV : ∀ x, ⟪K.φ x, h⟫ ∈ V)
    {ω ω' : E} (hω : ω ∈ S) (hω' : ω' ∈ S) :
    ‖K.gIn (ω', h) - K.gIn (ω, h)‖ ≤ L * Real.sqrt K.κ * ‖ω' - ω‖ := by
  have i1 := integrable_comp_eval_smul K.φ_meas K.φ_bound (cont_slice K.ℓin.cont_dv ω') h K.P
  have i2 := integrable_comp_eval_smul K.φ_meas K.φ_bound (cont_slice K.ℓin.cont_dv ω) h K.P
  have hrepr : K.gIn (ω', h) - K.gIn (ω, h) = ∫ z, (K.ℓin.dv ω' ⟪K.φ z.1, h⟫ z.2
      - K.ℓin.dv ω ⟪K.φ z.1, h⟫ z.2) • K.φ z.1 ∂K.P := by
    have e : (fun z : X × Y => (K.ℓin.dv ω' ⟪K.φ z.1, h⟫ z.2 - K.ℓin.dv ω ⟪K.φ z.1, h⟫ z.2)
        • K.φ z.1) = fun z => K.ℓin.dv ω' ⟪K.φ z.1, h⟫ z.2 • K.φ z.1
          - K.ℓin.dv ω ⟪K.φ z.1, h⟫ z.2 • K.φ z.1 := by
      funext z; rw [sub_smul]
    rw [e, integral_sub i1 i2]
    simp only [gIn]
    abel
  rw [hrepr]
  have hb : ∀ z : X × Y, ‖(K.ℓin.dv ω' ⟪K.φ z.1, h⟫ z.2 - K.ℓin.dv ω ⟪K.φ z.1, h⟫ z.2)
      • K.φ z.1‖ ≤ L * Real.sqrt K.κ * ‖ω' - ω‖ := by
    intro z
    rw [norm_smul, Real.norm_eq_abs]
    calc _ ≤ (L * ‖ω' - ω‖) * Real.sqrt K.κ := by
          gcongr
          · exact K.ℓin.dv_lipschitz_ω hS (fun ω hω => hL ω hω _ (hV _) _) hω hω'
          · exact K.norm_φ_le _
      _ = _ := by ring
  have := norm_integral_le_of_norm_le_const (μ := K.P) (Eventually.of_forall hb)
  rwa [measureReal_univ_eq_one, mul_one] at this

/-- **Proposition D.2 (population).** -/
theorem hstar_lipschitz (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y))
    {S : Set E} (hS : Convex ℝ S) {V : Set ℝ} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ ω ∈ S, ∀ v ∈ V, ∀ y, ‖K.ℓin.dωv ω v y‖ ≤ L)
    (hV : ∀ ω ∈ S, ∀ x, ⟪K.φ x, K.hstar hconv ω⟫ ∈ V) {ω ω' : E} (hω : ω ∈ S) (hω' : ω' ∈ S) :
    ‖K.hstar hconv ω' - K.hstar hconv ω‖ ≤ L * Real.sqrt K.κ / K.lam * ‖ω' - ω‖ := by
  have h1 := StronglyMonotone.solution_lipschitz K.lam_pos
    (fun ω => K.gIn_eq_zero_of_isMinOn (K.hstar_isMinOn hconv ω)) (K.gIn_stronglyMonotone hconv)
    ω ω'
  refine h1.trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right K.lam_pos]
  exact K.gIn_sub_le hS hL0 hL (hV ω hω) hω hω'

noncomputable def astar (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) (ω : E) :
    H :=
  ((K.hessIn_coercive hconv ω (K.hstar hconv ω)).toEquiv K.lam_pos).symm
    (-K.dOut ω (K.hstar hconv ω))

theorem astar_adj (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) (ω : E) :
    K.hessIn ω (K.hstar hconv ω) (K.astar hconv ω) + K.dOut ω (K.hstar hconv ω) = 0 := by
  have := ((K.hessIn_coercive hconv ω (K.hstar hconv ω)).toEquiv K.lam_pos).apply_symm_apply
    (-K.dOut ω (K.hstar hconv ω))
  rw [Coercive.toEquiv_apply] at this
  rw [astar, this]; abel

noncomputable def toPopulationData
    (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) (ω : E) :
    PopulationData E H K.lam where
  hstar := K.hstar hconv ω
  g := fun h => K.gIn (ω, h)
  Lout := fun h => K.Lout (ω, h)
  gω := K.dωOut ω (K.hstar hconv ω)
  A := K.crossIn ω (K.hstar hconv ω)
  B := K.hessIn ω (K.hstar hconv ω)
  d := K.dOut ω (K.hstar hconv ω)
  a := K.astar hconv ω
  g_hstar := K.gIn_eq_zero_of_isMinOn (K.hstar_isMinOn hconv ω)
  adj := K.astar_adj hconv ω
  coercive := K.hessIn_coercive hconv ω _

theorem totalGrad_toPopulationData
    (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) (ω : E) :
    totalGrad (K.toPopulationData hconv ω).gω (K.toPopulationData hconv ω).A
      (K.toPopulationData hconv ω).a = K.gradPop ω (K.hstar hconv ω) (K.astar hconv ω) := by
  rw [← K.gradPop_eq, K.Lout'_inl]
  rfl

theorem fderiv_F (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) (ω : E) :
    fderiv ℝ (fun ω => K.Lout (ω, K.hstar hconv ω)) ω =
      K.gradPop ω (K.hstar hconv ω) (K.astar hconv ω) := by
  obtain ⟨a, ⟨ha, -, hF⟩, huniq⟩ := K.prop_2_2 hconv ω
  have : K.astar hconv ω = a := huniq _ ⟨K.astar_adj hconv ω, by
    have hcoer := K.hessIn_coercive hconv ω (K.hstar hconv ω)
    have hmin' := adjoint_isMinOn (K.hessIn_symm ω (K.hstar hconv ω))
      (fun k => (mul_nonneg K.lam_pos.le (sq_nonneg _)).trans (hcoer k)) (K.astar_adj hconv ω)
    have hL : K.Ladj ω (K.hstar hconv ω) = fun x => (1 / 2 : ℝ) *
        ⟪x, K.hessIn ω (K.hstar hconv ω) x⟫ + ⟪x, K.dOut ω (K.hstar hconv ω)⟫ :=
      funext (K.Ladj_eq _ _)
    rw [hL]; exact hmin', by
    obtain ⟨a', ⟨ha', -, hF'⟩, -⟩ := K.prop_2_2 hconv ω
    have hcoer := K.hessIn_coercive hconv ω (K.hstar hconv ω)
    have h1 : K.hessIn ω (K.hstar hconv ω) (K.astar hconv ω - a') = 0 := by
      rw [map_sub]; exact sub_eq_zero.2 (add_right_cancel ((K.astar_adj hconv ω).trans ha'.symm))
    have h0 := hcoer.norm_le_of_eq K.lam_pos h1
    rw [norm_zero, zero_div] at h0
    rw [sub_eq_zero.1 (norm_le_zero_iff.1 h0)]
    exact hF'⟩
  rw [this]; exact hF.fderiv

/-! #### Propositions D.1 and E.3 for the population problem -/

/-- **Proposition D.1 (population).** -/
theorem norm_hstar_le (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) {ω : E}
    {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ y, |K.ℓin.dv ω 0 y| ≤ B) :
    ‖K.hstar hconv ω‖ ≤ B * Real.sqrt K.κ / K.lam := by
  have h1 := (K.gIn_stronglyMonotone hconv ω).norm_sub_le K.lam_pos
    (K.gIn_eq_zero_of_isMinOn (K.hstar_isMinOn hconv ω)) 0
  rw [zero_sub, norm_neg] at h1
  refine h1.trans (div_le_div_of_nonneg_right ?_ K.lam_pos.le)
  simp only [gIn, inner_zero_right, smul_zero, add_zero]
  have hb : ∀ z : X × Y, ‖K.ℓin.dv ω 0 z.2 • K.φ z.1‖ ≤ B * Real.sqrt K.κ := fun z => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hB _) (K.norm_φ_le _) (norm_nonneg _) hB0
  have := norm_integral_le_of_norm_le_const (μ := K.P) (Eventually.of_forall hb)
  rwa [measureReal_univ_eq_one, mul_one] at this

/-- **Proposition D.1 (population, values).** -/
theorem abs_hstar_le (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) {ω : E}
    {B : ℝ} (hB0 : 0 ≤ B) (hκ0 : 0 ≤ K.κ) (hB : ∀ y, |K.ℓin.dv ω 0 y| ≤ B) (x : X) :
    |⟪K.φ x, K.hstar hconv ω⟫| ≤ B * K.κ / K.lam := by
  refine (abs_eval_le_pop K.φ_meas K.φ_bound x _).trans ?_
  calc Real.sqrt K.κ * ‖K.hstar hconv ω‖ ≤ Real.sqrt K.κ * (B * Real.sqrt K.κ / K.lam) := by
        gcongr; exact K.norm_hstar_le hconv hB0 hB
    _ = B * (Real.sqrt K.κ * Real.sqrt K.κ) / K.lam := by ring
    _ = B * K.κ / K.lam := by rw [Real.mul_self_sqrt hκ0]

/-- **Proposition E.3 (population, outer gradient).** -/
theorem norm_dOut_le {ω : E} {h : H} {V : Set ℝ} {Mout : ℝ} (hM : 0 ≤ Mout)
    (hb : ∀ v ∈ V, ∀ y, |K.ℓout.dv ω v y| ≤ Mout) (hV : ∀ x, ⟪K.φ x, h⟫ ∈ V) :
    ‖K.dOut ω h‖ ≤ Mout * Real.sqrt K.κ := by
  have hb' : ∀ z : X × Y, ‖K.ℓout.dv ω ⟪K.φ z.1, h⟫ z.2 • K.φ z.1‖ ≤ Mout * Real.sqrt K.κ :=
    fun z => by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hb _ (hV _) _) (K.norm_φ_le _) (norm_nonneg _) hM
  have := norm_integral_le_of_norm_le_const (μ := K.Q) (Eventually.of_forall hb')
  rwa [measureReal_univ_eq_one, mul_one] at this

/-- **Proposition E.3 (population, cross derivative).** -/
theorem norm_crossIn_le {ω : E} {h : H} {V : Set ℝ} {Min : ℝ} (hM : 0 ≤ Min)
    (hb : ∀ v ∈ V, ∀ y, ‖K.ℓin.dωv ω v y‖ ≤ Min) (hV : ∀ x, ⟪K.φ x, h⟫ ∈ V) :
    ‖K.crossIn ω h‖ ≤ Min * Real.sqrt K.κ := by
  refine opNorm_le_bound _ (by positivity) fun v => ?_
  rw [K.crossIn_apply]
  have hb' : ∀ z : X × Y, ‖K.ℓin.dωv ω ⟪K.φ z.1, h⟫ z.2 v • K.φ z.1‖ ≤
      Min * Real.sqrt K.κ * ‖v‖ := fun z => by
    rw [norm_smul]
    calc _ ≤ (Min * ‖v‖) * Real.sqrt K.κ :=
          mul_le_mul ((le_opNorm _ _).trans (by gcongr; exact hb _ (hV _) _)) (K.norm_φ_le _)
            (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have := norm_integral_le_of_norm_le_const (μ := K.P) (Eventually.of_forall hb')
  rwa [measureReal_univ_eq_one, mul_one] at this

end PopulationKBO

end KBO
