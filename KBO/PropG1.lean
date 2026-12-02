/-
# Proposition G.1 (differentiability on an open set)

The local version of the differentiation-under-the-integral engine: the loss and its partial
derivatives are only assumed to exist and be continuous on an open set of parameters
(`hasFDerivAt_integral_comp_on`). This gives **Proposition G.1** (`prop_G_1`): the objective is
finite, Fréchet differentiable with the expected partial derivatives, its partial gradient is
differentiable with the expected second derivatives, and the Hessian is Hilbert–Schmidt.
(Propositions B.1–B.2 are the case of the whole parameter space.)
-/
import KBO.Population
import KBO.HSEmbed

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace ENNReal
open MeasureTheory Filter Topology ContinuousLinearMap Metric

namespace KBO

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X Y : Type*} [MeasurableSpace X]
variable [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem exists_bound_compact_on {G : Type*} [SeminormedAddCommGroup G] {Φ : E × ℝ × Y → G}
    {U : Set E} (hΦ : ContinuousOn Φ (U ×ˢ Set.univ)) {ω₀ : E} {r : ℝ}
    (hr : closedBall ω₀ r ⊆ U) (R : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ ω ∈ closedBall ω₀ r, ∀ v : ℝ, |v| ≤ R → ∀ y : Y, ‖Φ (ω, v, y)‖ ≤ M := by
  have hK : IsCompact (closedBall ω₀ r ×ˢ (Set.Icc (-R) R ×ˢ (Set.univ : Set Y))) :=
    (isCompact_closedBall ω₀ r).prod ((isCompact_Icc).prod isCompact_univ)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hΦ.mono (Set.prod_mono hr (Set.subset_univ _)))
  refine ⟨max C 0, le_max_right _ _, fun ω hω v hv y => (hC _ ?_).trans (le_max_left _ _)⟩
  exact ⟨hω, ⟨(abs_le.1 hv).1, (abs_le.1 hv).2⟩, Set.mem_univ _⟩

theorem continuous_slice_on {G : Type*} [TopologicalSpace G] {c : E → ℝ → Y → G} {U : Set E}
    (hcc : ContinuousOn (fun q : E × ℝ × Y => c q.1 q.2.1 q.2.2) (U ×ˢ Set.univ)) {ω : E}
    (hω : ω ∈ U) : Continuous fun q : ℝ × Y => c ω q.1 q.2 :=
  hcc.comp_continuous (continuous_const.prodMk (continuous_fst.prodMk continuous_snd))
    (fun _ => ⟨hω, Set.mem_univ _⟩)

variable (φ : X → H)

/-- **Differentiation under the integral sign on an open set** (engine of Proposition G.1). -/
theorem hasFDerivAt_integral_comp_on (hφ : StronglyMeasurable φ) {κ : ℝ}
    (hκ : ∀ x, ‖φ x‖ ^ 2 ≤ κ) {U : Set E} (hU : IsOpen U) {c : E → ℝ → Y → ℝ}
    {dcω : E → ℝ → Y → E →L[ℝ] ℝ} {dcv : E → ℝ → Y → ℝ}
    (hc : ∀ ω ∈ U, ∀ v y, HasFDerivAt (fun q : E × ℝ => c q.1 q.2 y)
      ((dcω ω v y).coprod (dcv ω v y • ContinuousLinearMap.id ℝ ℝ)) (ω, v))
    (hcc : ContinuousOn (fun q : E × ℝ × Y => c q.1 q.2.1 q.2.2) (U ×ˢ Set.univ))
    (hcω : ContinuousOn (fun q : E × ℝ × Y => dcω q.1 q.2.1 q.2.2) (U ×ˢ Set.univ))
    (hcv : ContinuousOn (fun q : E × ℝ × Y => dcv q.1 q.2.1 q.2.2) (U ×ˢ Set.univ))
    {w : X × Y → F} (hw : StronglyMeasurable w) {Cw : ℝ} (hwb : ∀ z, ‖w z‖ ≤ Cw)
    (μ : Measure (X × Y)) [IsFiniteMeasure μ] {p₀ : E × H} (hp₀U : p₀.1 ∈ U) :
    HasFDerivAt (fun p : E × H => ∫ z, c p.1 ⟪φ z.1, p.2⟫ z.2 • w z ∂μ)
      (∫ z, compDeriv φ dcω dcv p₀ z (w z) ∂μ) p₀ := by
  obtain ⟨r0, hr0, hr0U⟩ := Metric.isOpen_iff.1 hU p₀.1 hp₀U
  set ρ := min (r0 / 2) 1
  have hρ : 0 < ρ := lt_min (by linarith) one_pos
  have hρU : closedBall p₀.1 ρ ⊆ U := (closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _)
    (by linarith))).trans hr0U
  have hφb : ∀ x, ‖φ x‖ ≤ Real.sqrt κ := fun x => Real.le_sqrt_of_sq_le (hκ x)
  set Cw' := max Cw 0
  have hCw' : 0 ≤ Cw' := le_max_right _ _
  have hwb' : ∀ z, ‖w z‖ ≤ Cw' := fun z => (hwb z).trans (le_max_left _ _)
  set R := Real.sqrt κ * (‖p₀.2‖ + 1)
  obtain ⟨Mc, hMc0, hMc⟩ := exists_bound_compact_on hcc hρU R
  obtain ⟨Mω, hMω0, hMω⟩ := exists_bound_compact_on hcω hρU R
  obtain ⟨Mv, hMv0, hMv⟩ := exists_bound_compact_on hcv hρU R
  have hball : ∀ p ∈ ball p₀ ρ, ∀ x, p.1 ∈ closedBall p₀.1 ρ ∧ |⟪φ x, p.2⟫| ≤ R := by
    intro p hp x
    have hp' : dist p p₀ < ρ := hp
    rw [Prod.dist_eq] at hp'
    have h1 : dist p.1 p₀.1 < ρ := lt_of_le_of_lt (le_max_left _ _) hp'
    have h2 : dist p.2 p₀.2 < 1 := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hp')
      (min_le_right _ _)
    refine ⟨mem_closedBall.2 h1.le, ?_⟩
    have h3 : ‖p.2‖ ≤ ‖p₀.2‖ + 1 := by
      calc ‖p.2‖ = ‖p₀.2 + (p.2 - p₀.2)‖ := by congr 1; abel
        _ ≤ ‖p₀.2‖ + ‖p.2 - p₀.2‖ := norm_add_le _ _
        _ ≤ ‖p₀.2‖ + 1 := by rw [← dist_eq_norm]; linarith
    calc |⟪φ x, p.2⟫| ≤ ‖φ x‖ * ‖p.2‖ := abs_real_inner_le_norm _ _
      _ ≤ Real.sqrt κ * (‖p₀.2‖ + 1) :=
        mul_le_mul (hφb x) h3 (norm_nonneg _) (Real.sqrt_nonneg _)
  have hp₀ : p₀ ∈ ball p₀ ρ := mem_ball_self hρ
  have hU' : ∀ p ∈ ball p₀ ρ, p.1 ∈ U := fun p hp => by
    have hp' : dist p p₀ < ρ := hp
    rw [Prod.dist_eq] at hp'
    exact hρU (mem_closedBall.2 (lt_of_le_of_lt (le_max_left _ _) hp').le)
  have hmeasF : ∀ p ∈ ball p₀ ρ,
      StronglyMeasurable fun z : X × Y => c p.1 ⟪φ z.1, p.2⟫ z.2 • w z :=
    fun p hp => (stronglyMeasurable_comp_eval φ hφ (continuous_slice_on hcc (hU' p hp)) p.2).smul hw
  have m1 : StronglyMeasurable fun z : X × Y => (dcω p₀.1 ⟪φ z.1, p₀.2⟫ z.2).comp (fst ℝ E H) :=
    (continuous_id.clm_comp continuous_const).comp_stronglyMeasurable
      (stronglyMeasurable_comp_eval φ hφ (continuous_slice_on hcω hp₀U) p₀.2)
  have m2 : StronglyMeasurable fun z : X × Y => dcv p₀.1 ⟪φ z.1, p₀.2⟫ z.2 :=
    stronglyMeasurable_comp_eval φ hφ (continuous_slice_on hcv hp₀U) p₀.2
  have m3 : StronglyMeasurable fun z : X × Y => (innerSL ℝ (φ z.1)).comp (snd ℝ E H) :=
    ((innerSL ℝ).continuous.clm_comp continuous_const).comp_stronglyMeasurable
      (hφ.comp_measurable measurable_fst)
  have mD := m1.add (m2.smul m3)
  have hF'meas : StronglyMeasurable fun z => compDeriv φ dcω dcv p₀ z (w z) := by
    have := (smulRightL ℝ (E × H) F).continuous₂.comp_stronglyMeasurable (mD.prodMk hw)
    convert this using 1
  have hF_int : Integrable (fun z : X × Y => c p₀.1 ⟪φ z.1, p₀.2⟫ z.2 • w z) μ := by
    refine Integrable.of_bound (hmeasF p₀ hp₀).aestronglyMeasurable (Mc * Cw')
      (Eventually.of_forall fun z => ?_)
    obtain ⟨h1, h2⟩ := hball p₀ hp₀ z.1
    rw [norm_smul]
    exact mul_le_mul (hMc _ h1 _ h2 _) (hwb' z) (norm_nonneg _) hMc0
  have h_bound : ∀ᵐ z ∂μ, ∀ p ∈ ball p₀ ρ,
      ‖compDeriv φ dcω dcv p z (w z)‖ ≤ (Mω + Mv * Real.sqrt κ) * Cw' := by
    refine Eventually.of_forall fun z p hp => ?_
    obtain ⟨h1, h2⟩ := hball p hp z.1
    rw [compDeriv, norm_smulRight_apply]
    refine mul_le_mul ?_ (hwb' z) (norm_nonneg _) (by positivity)
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (opNorm_comp_le _ _).trans ?_
      calc _ ≤ Mω * 1 := mul_le_mul (hMω _ h1 _ h2 _) (ContinuousLinearMap.norm_fst_le ..)
            (opNorm_nonneg _) hMω0
        _ = Mω := mul_one _
    · rw [norm_smul]
      refine mul_le_mul (hMv _ h1 _ h2 _) ?_ (norm_nonneg _) hMv0
      refine (opNorm_comp_le _ _).trans ?_
      rw [innerSL_apply_norm]
      calc _ ≤ Real.sqrt κ * 1 := mul_le_mul (hφb _) (ContinuousLinearMap.norm_snd_le ..)
            (opNorm_nonneg _) (Real.sqrt_nonneg _)
        _ = Real.sqrt κ := mul_one _
  have h_diff : ∀ᵐ z ∂μ, ∀ p ∈ ball p₀ ρ,
      HasFDerivAt (fun p : E × H => c p.1 ⟪φ z.1, p.2⟫ z.2 • w z)
        (compDeriv φ dcω dcv p z (w z)) p := by
    refine Eventually.of_forall fun z p hp => ?_
    have hpU := hU' p hp
    have hQ : HasFDerivAt (fun q : E × H => (q.1, ⟪φ z.1, q.2⟫))
        ((fst ℝ E H).prod ((innerSL ℝ (φ z.1)).comp (snd ℝ E H))) p :=
      (hasFDerivAt_fst).prodMk ((innerSL ℝ (φ z.1)).hasFDerivAt.comp p hasFDerivAt_snd)
    have hD := (hc p.1 hpU ⟪φ z.1, p.2⟫ z.2).comp p hQ
    have := hD.smul_const (w z)
    convert this using 1
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hρ
    (eventually_of_mem (ball_mem_nhds p₀ hρ) fun p hp => (hmeasF p hp).aestronglyMeasurable) hF_int
    hF'meas.aestronglyMeasurable h_bound (integrable_const _) h_diff

variable {φ}

/-- **Proposition G.1.** -/
theorem prop_G_1 [CompleteSpace H] (hφ : StronglyMeasurable φ) {κ : ℝ}
    (hκ : ∀ x, ‖φ x‖ ^ 2 ≤ κ) {U : Set E} (hU : IsOpen U)
    {f : E → ℝ → Y → ℝ} {dω : E → ℝ → Y → E →L[ℝ] ℝ} {dv : E → ℝ → Y → ℝ}
    {dωv : E → ℝ → Y → E →L[ℝ] ℝ} {dvv : E → ℝ → Y → ℝ}
    (hf : ∀ ω ∈ U, ∀ v y, HasFDerivAt (fun q : E × ℝ => f q.1 q.2 y)
      ((dω ω v y).coprod (dv ω v y • ContinuousLinearMap.id ℝ ℝ)) (ω, v))
    (hdv : ∀ ω ∈ U, ∀ v y, HasFDerivAt (fun q : E × ℝ => dv q.1 q.2 y)
      ((dωv ω v y).coprod (dvv ω v y • ContinuousLinearMap.id ℝ ℝ)) (ω, v))
    (cf : ContinuousOn (fun q : E × ℝ × Y => f q.1 q.2.1 q.2.2) (U ×ˢ Set.univ))
    (cω : ContinuousOn (fun q : E × ℝ × Y => dω q.1 q.2.1 q.2.2) (U ×ˢ Set.univ))
    (cv : ContinuousOn (fun q : E × ℝ × Y => dv q.1 q.2.1 q.2.2) (U ×ˢ Set.univ))
    (cωv : ContinuousOn (fun q : E × ℝ × Y => dωv q.1 q.2.1 q.2.2) (U ×ˢ Set.univ))
    (cvv : ContinuousOn (fun q : E × ℝ × Y => dvv q.1 q.2.1 q.2.2) (U ×ˢ Set.univ))
    (D : Measure (X × Y)) [IsProbabilityMeasure D] {p₀ : E × H} (hp₀ : p₀.1 ∈ U) :
    Integrable (fun z => f p₀.1 ⟪φ z.1, p₀.2⟫ z.2) D ∧
    HasFDerivAt (fun p : E × H => ∫ z, f p.1 ⟪φ z.1, p.2⟫ z.2 ∂D)
      (∫ z, compDeriv φ dω dv p₀ z (1 : ℝ) ∂D) p₀ ∧
    (∫ z, compDeriv φ dω dv p₀ z (1 : ℝ) ∂D).comp (inl ℝ E H) =
      ∫ z, dω p₀.1 ⟪φ z.1, p₀.2⟫ z.2 ∂D ∧
    (∀ k : H, (∫ z, compDeriv φ dω dv p₀ z (1 : ℝ) ∂D) (0, k) =
      ⟪∫ z, dv p₀.1 ⟪φ z.1, p₀.2⟫ z.2 • φ z.1 ∂D, k⟫) ∧
    HasFDerivAt (fun p : E × H => ∫ z, dv p.1 ⟪φ z.1, p.2⟫ z.2 • φ z.1 ∂D)
      (∫ z, compDeriv φ dωv dvv p₀ z (φ z.1) ∂D) p₀ ∧
    (∀ u : E, (∫ z, compDeriv φ dωv dvv p₀ z (φ z.1) ∂D) (u, 0) =
      ∫ z, dωv p₀.1 ⟪φ z.1, p₀.2⟫ z.2 u • φ z.1 ∂D) ∧
    (∫ z, compDeriv φ dωv dvv p₀ z (φ z.1) ∂D).comp (inr ℝ E H) =
      ∫ z, (dvv p₀.1 ⟪φ z.1, p₀.2⟫ z.2 • innerSL ℝ (φ z.1)).smulRight (φ z.1) ∂D ∧
    ∀ {ι : Type*} (b : HilbertBasis ι ℝ H), Summable fun k =>
      ‖(∫ z, (dvv p₀.1 ⟪φ z.1, p₀.2⟫ z.2 • innerSL ℝ (φ z.1)).smulRight (φ z.1) ∂D) (b k)‖ ^ 2 := by
  have sf := continuous_slice_on cf hp₀
  have sω := continuous_slice_on cω hp₀
  have sv := continuous_slice_on cv hp₀
  have sωv := continuous_slice_on cωv hp₀
  have svv := continuous_slice_on cvv hp₀
  have hφm : StronglyMeasurable fun z : X × Y => φ z.1 := hφ.comp_measurable measurable_fst
  have hφb : ∀ z : X × Y, ‖φ z.1‖ ≤ Real.sqrt κ := fun z => Real.le_sqrt_of_sq_le (hκ z.1)
  have I1 : Integrable (fun z => compDeriv φ dω dv p₀ z (1 : ℝ)) D :=
    integrable_compDeriv hφ hκ (dcω := fun _ v y => dω p₀.1 v y) (dcv := fun _ v y => dv p₀.1 v y)
      (sω.comp (continuous_snd)) (sv.comp continuous_snd) (w := fun _ => (1 : ℝ))
      stronglyMeasurable_const (fun _ => le_refl ‖(1 : ℝ)‖) D p₀
  have I2 : Integrable (fun z => compDeriv φ dωv dvv p₀ z (φ z.1)) D :=
    integrable_compDeriv hφ hκ (dcω := fun _ v y => dωv p₀.1 v y)
      (dcv := fun _ v y => dvv p₀.1 v y) (sωv.comp continuous_snd) (svv.comp continuous_snd)
      hφm hφb D p₀
  have Iω : Integrable (fun z : X × Y => dω p₀.1 ⟪φ z.1, p₀.2⟫ z.2) D :=
    integrable_comp_eval hφ hκ sω p₀.2 D
  have Iv : Integrable (fun z : X × Y => dv p₀.1 ⟪φ z.1, p₀.2⟫ z.2 • φ z.1) D :=
    integrable_comp_eval_smul hφ hκ sv p₀.2 D
  obtain ⟨Mvv, hMvv0, hMvv⟩ := exists_bound_compact' svv (Real.sqrt κ * ‖p₀.2‖)
  have hvvb : ∀ z : X × Y, |dvv p₀.1 ⟪φ z.1, p₀.2⟫ z.2| ≤ Mvv := fun z => by
    simpa [Real.norm_eq_abs] using hMvv _ (abs_eval_le_pop hφ hκ z.1 p₀.2) z.2
  have hℓm : StronglyMeasurable fun z : X × Y => dvv p₀.1 ⟪φ z.1, p₀.2⟫ z.2 • innerSL ℝ (φ z.1) :=
    (stronglyMeasurable_comp_eval φ hφ svv p₀.2).smul
      ((innerSL ℝ (E := H)).continuous.comp_stronglyMeasurable hφm)
  have hℓb : ∀ z : X × Y, ‖dvv p₀.1 ⟪φ z.1, p₀.2⟫ z.2 • innerSL ℝ (φ z.1)‖ ≤ Mvv * Real.sqrt κ :=
    fun z => by
      rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs]
      exact mul_le_mul (hvvb z) (hφb z) (norm_nonneg _) hMvv0
  have IA : Integrable (fun z : X × Y =>
      (dvv p₀.1 ⟪φ z.1, p₀.2⟫ z.2 • innerSL ℝ (φ z.1)).smulRight (φ z.1)) D :=
    integrable_of_bdd ((smulRightL ℝ H H).continuous₂.comp_stronglyMeasurable (hℓm.prodMk hφm))
      (M := Mvv * Real.sqrt κ * Real.sqrt κ) fun z => by
        rw [norm_smulRight_apply]
        exact mul_le_mul (hℓb z) (hφb z) (norm_nonneg _) (by positivity)
  refine ⟨integrable_comp_eval hφ hκ sf p₀.2 D, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hasFDerivAt_integral_comp_on φ hφ hκ hU hf cf cω cv (w := fun _ => (1 : ℝ))
      stronglyMeasurable_const (fun _ => le_refl ‖(1 : ℝ)‖) D hp₀
    simpa using this
  · ext u
    rw [comp_apply, integral_apply I1, integral_apply Iω]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp [compDeriv_apply]
  · intro k
    rw [integral_apply I1, inner_integral_smul _ Iv]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp [compDeriv_apply]
  · exact hasFDerivAt_integral_comp_on φ hφ hκ hU hdv cv cωv cvv hφm hφb D hp₀
  · intro u
    rw [integral_apply I2]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp [compDeriv_apply]
  · ext k
    rw [comp_apply, integral_apply I2, integral_apply IA]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp [compDeriv_apply]
  · intro ι b
    set u : X × Y → L2 ι H := fun z =>
      hsEmb b (dvv p₀.1 ⟪φ z.1, p₀.2⟫ z.2 • innerSL ℝ (φ z.1)) (φ z.1)
    have hui : Integrable u D := integrable_of_bdd
      ((hsEmbL (G := H) b).continuous₂.comp_stronglyMeasurable (hℓm.prodMk hφm))
      (M := Mvv * Real.sqrt κ * Real.sqrt κ) fun z => by
        simp only [u, norm_hsEmb]
        exact mul_le_mul (hℓb z) (hφb z) (norm_nonneg _) (by positivity)
    have hc : ∀ k, (∫ z, u z ∂D) k =
        (∫ z, (dvv p₀.1 ⟪φ z.1, p₀.2⟫ z.2 • innerSL ℝ (φ z.1)).smulRight (φ z.1) ∂D) (b k) := by
      intro k
      rw [← lpEval_apply k, ← (lpEval k).integral_comp_comm hui, integral_apply IA]
      rfl
    simpa [hc] using lp2_summable (∫ z, u z ∂D)

end KBO
