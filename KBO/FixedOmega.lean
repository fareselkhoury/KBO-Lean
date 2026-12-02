/-
# Propositions E.5–E.6 at a fixed parameter under i.i.d. sampling

The inner and outer samples are drawn i.i.d. and independently of each other (`sampleMeasure`).

For a fixed parameter and a fixed function, we prove with constants independent of the sample
sizes that each of the six error terms of Appendix E.1 is integrable and decays at the
parametric rate (`PopulationKBO.fixed_omega_rates`), in particular for the population inner
solution (`PopulationKBO.errorTerms_fixed_omega`).

The real- and Hilbert-valued terms use the i.i.d. variance identity directly; the
operator-valued terms go through the Hilbert–Schmidt norm (`iid_op_mean_dev_le`), using a
countable Hilbert basis of the RKHS and an orthonormal basis of the parameter space.
-/
import KBO.IID
import KBO.EndToEnd

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace ENNReal
open MeasureTheory Filter ContinuousLinearMap

namespace KBO

theorem lift_fst {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ1 : Measure A}
    {μ2 : Measure B} [IsProbabilityMeasure μ1] [IsProbabilityMeasure μ2] {F : A → ℝ} {c : ℝ}
    (h : Integrable F μ1 ∧ ∫ a, F a ∂μ1 ≤ c) :
    Integrable (fun s : A × B => F s.1) (μ1.prod μ2) ∧ ∫ s, F s.1 ∂(μ1.prod μ2) ≤ c := by
  refine ⟨?_, ?_⟩
  · have : Integrable F ((μ1.prod μ2).map Prod.fst) := by
      rw [(measurePreserving_fst (μ := μ1) (ν := μ2)).map_eq]; exact h.1
    exact this.comp_measurable measurable_fst
  · rw [integral_fun_fst]; simpa using h.2

theorem lift_snd {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {μ1 : Measure A}
    {μ2 : Measure B} [IsProbabilityMeasure μ1] [IsProbabilityMeasure μ2] {F : B → ℝ} {c : ℝ}
    (h : Integrable F μ2 ∧ ∫ a, F a ∂μ2 ≤ c) :
    Integrable (fun s : A × B => F s.2) (μ1.prod μ2) ∧ ∫ s, F s.2 ∂(μ1.prod μ2) ≤ c := by
  refine ⟨?_, ?_⟩
  · have : Integrable F ((μ1.prod μ2).map Prod.snd) := by
      rw [(measurePreserving_snd (μ := μ1) (ν := μ2)).map_eq]; exact h.1
    exact this.comp_measurable measurable_snd
  · rw [integral_fun_snd]; simpa using h.2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X Y : Type*} [MeasurableSpace X]
variable [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y]

theorem cont_slice2 {G' : Type*} [TopologicalSpace G'] {f : E → ℝ → Y → G'}
    (hf : Continuous fun q : E × ℝ × Y => f q.1 q.2.1 q.2.2) (ω : E) :
    Continuous fun q : ℝ × Y => f ω q.1 q.2 :=
  hf.comp (continuous_const.prodMk continuous_id)

namespace PopulationKBO

variable (K : PopulationKBO E H X Y)

/-- The i.i.d. sampling measure of the inner and outer samples. -/
noncomputable abbrev sampleMeasure (n m : ℕ) : Measure ((Fin n → X × Y) × (Fin m → X × Y)) :=
  (iidMeasure K.P n).prod (iidMeasure K.Q m)

theorem bdd_comp_eval {G' : Type*} [SeminormedAddCommGroup G'] {Φ : ℝ × Y → G'}
    (hΦ : Continuous Φ) (h : H) : ∃ M, 0 ≤ M ∧ ∀ z : X × Y, ‖Φ (⟪K.φ z.1, h⟫, z.2)‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_bound_compact' hΦ (Real.sqrt K.κ * ‖h‖)
  exact ⟨M, hM0, fun z => hM _ (abs_eval_le_pop K.φ_meas K.φ_bound z.1 h) _⟩

/-- Generic RKHS-valued term. -/
theorem smul_term_facts {Φ : ℝ × Y → ℝ} (hΦ : Continuous Φ) (h : H) :
    ∃ M, 0 ≤ M ∧ StronglyMeasurable (fun z : X × Y => Φ (⟪K.φ z.1, h⟫, z.2) • K.φ z.1) ∧
      ∀ z : X × Y, ‖Φ (⟪K.φ z.1, h⟫, z.2) • K.φ z.1‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := K.bdd_comp_eval hΦ h
  refine ⟨M * Real.sqrt K.κ, by positivity, ?_, fun z => ?_⟩
  · exact (stronglyMeasurable_comp_eval K.φ K.φ_meas hΦ h).smul
      (K.φ_meas.comp_measurable measurable_fst)
  · rw [norm_smul]
    exact mul_le_mul (hM z) (K.norm_φ_le z.1) (norm_nonneg _) hM0

theorem stronglyMeasurable_smulRight {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ℓ : X × Y → V →L[ℝ] ℝ} (hℓ : StronglyMeasurable ℓ) :
    StronglyMeasurable (fun z : X × Y => (ℓ z).smulRight (K.φ z.1)) :=
  (smulRightL ℝ V H).continuous₂.comp_stronglyMeasurable
    (hℓ.prodMk (K.φ_meas.comp_measurable measurable_fst))

theorem norm_φ_le' (x : X) : ‖K.φ x‖ ≤ Real.sqrt (max K.κ 0) :=
  (K.norm_φ_le x).trans (Real.sqrt_le_sqrt (le_max_left _ _))

/-- Hilbert–Schmidt bound for rank-one terms. -/
theorem rankOne_hs {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [CompleteSpace H] {ι : Type*} (b : HilbertBasis ι ℝ V) {ℓ : X × Y → V →L[ℝ] ℝ} {L : ℝ}
    (hL0 : 0 ≤ L) (hL : ∀ z, ‖ℓ z‖ ≤ L) (z : X × Y) :
    ∑' k, ENNReal.ofReal (‖(ℓ z).smulRight (K.φ z.1) (b k)‖ ^ 2)
      ≤ ENNReal.ofReal ((L * Real.sqrt (max K.κ 0)) ^ 2) := by
  rw [hs_smulRight]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul (hL z) (K.norm_φ_le' z.1) (norm_nonneg _) hL0) 2

theorem rankOne_norm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ℓ : X × Y → V →L[ℝ] ℝ} {L : ℝ} (hL0 : 0 ≤ L) (hL : ∀ z, ‖ℓ z‖ ≤ L) (z : X × Y) :
    ‖(ℓ z).smulRight (K.φ z.1)‖ ≤ L * Real.sqrt (max K.κ 0) := by
  rw [norm_smulRight_apply]
  exact mul_le_mul (hL z) (K.norm_φ_le' z.1) (norm_nonneg _) hL0

noncomputable def hessTerm (ω : E) (h : H) (z : X × Y) : H →L[ℝ] H :=
  (K.ℓin.dvv ω ⟪K.φ z.1, h⟫ z.2 • innerSL ℝ (K.φ z.1)).smulRight (K.φ z.1)

noncomputable def crossTerm (ω : E) (h : H) (z : X × Y) : E →L[ℝ] H :=
  (K.ℓin.dωv ω ⟪K.φ z.1, h⟫ z.2).smulRight (K.φ z.1)

theorem hessTerm_facts (ω : E) (h : H) :
    ∃ L, 0 ≤ L ∧ StronglyMeasurable (fun z : X × Y => K.ℓin.dvv ω ⟪K.φ z.1, h⟫ z.2 •
        innerSL ℝ (K.φ z.1)) ∧
      ∀ z : X × Y, ‖K.ℓin.dvv ω ⟪K.φ z.1, h⟫ z.2 • innerSL ℝ (K.φ z.1)‖ ≤ L := by
  obtain ⟨M, hM0, hM⟩ := K.bdd_comp_eval (cont_slice2 K.ℓin.cont_dvv ω) h
  refine ⟨M * Real.sqrt (max K.κ 0), by positivity, ?_, fun z => ?_⟩
  · have hc := stronglyMeasurable_comp_eval K.φ K.φ_meas (cont_slice2 K.ℓin.cont_dvv ω) h
    have hi : StronglyMeasurable fun z : X × Y => innerSL ℝ (K.φ z.1) :=
      (innerSL ℝ (E := H)).continuous.comp_stronglyMeasurable
        (K.φ_meas.comp_measurable measurable_fst)
    exact hc.smul hi
  · rw [norm_smul, innerSL_apply_norm]
    exact mul_le_mul (hM z) (K.norm_φ_le' z.1) (norm_nonneg _) hM0

theorem crossTerm_facts (ω : E) (h : H) :
    ∃ L, 0 ≤ L ∧ StronglyMeasurable (fun z : X × Y => K.ℓin.dωv ω ⟪K.φ z.1, h⟫ z.2) ∧
      ∀ z : X × Y, ‖K.ℓin.dωv ω ⟪K.φ z.1, h⟫ z.2‖ ≤ L := by
  obtain ⟨M, hM0, hM⟩ := K.bdd_comp_eval (cont_slice2 K.ℓin.cont_dωv ω) h
  exact ⟨M, hM0, stronglyMeasurable_comp_eval K.φ K.φ_meas (cont_slice2 K.ℓin.cont_dωv ω) h, hM⟩

theorem hessIn_eq [ProperSpace E] [CompleteSpace H] (ω : E) (h : H) :
    K.hessIn ω h = ∫ z, K.hessTerm ω h z ∂K.P + K.lam • ContinuousLinearMap.id ℝ H := by
  obtain ⟨L, hL0, hLm, hL⟩ := K.hessTerm_facts ω h
  have hint : Integrable (K.hessTerm ω h) K.P :=
    integrable_of_bdd (K.stronglyMeasurable_smulRight hLm) (K.rankOne_norm hL0 hL)
  ext k
  rw [hessIn_apply, add_apply, integral_apply hint]
  congr 1

theorem crossIn_eq [ProperSpace E] [CompleteSpace H] (ω : E) (h : H) :
    K.crossIn ω h = ∫ z, K.crossTerm ω h z ∂K.P := by
  obtain ⟨L, hL0, hLm, hL⟩ := K.crossTerm_facts ω h
  have hint : Integrable (K.crossTerm ω h) K.P :=
    integrable_of_bdd (K.stronglyMeasurable_smulRight hLm) (K.rankOne_norm hL0 hL)
  ext v
  rw [crossIn_apply, integral_apply hint]
  rfl

/-! ### The six rates at a fixed parameter and function -/

section Rates

variable [ProperSpace E] [CompleteSpace H]

local notation "Smp" n "," m => (Fin n → X × Y) × (Fin m → X × Y)

theorem rate_Lout (ω : E) (h : H) : ∃ C, 0 ≤ C ∧ ∀ n m : ℕ, 0 < m →
    Integrable (fun s : Smp n, m => |K.Lout (ω, h) - (K.emp s.1 s.2).Lout (ω, h)|)
      (K.sampleMeasure n m) ∧
    ∫ s : Smp n, m, |K.Lout (ω, h) - (K.emp s.1 s.2).Lout (ω, h)| ∂K.sampleMeasure n m
      ≤ C / Real.sqrt m := by
  obtain ⟨g, hg⟩ : ∃ g : X × Y → ℝ, g = fun z => K.ℓout.f ω ⟪K.φ z.1, h⟫ z.2 := ⟨_, rfl⟩
  obtain ⟨M, hM0, hM⟩ := K.bdd_comp_eval (cont_slice2 K.ℓout.cont_f ω) h
  have hgm : StronglyMeasurable g := by
    rw [hg]; exact stronglyMeasurable_comp_eval K.φ K.φ_meas (cont_slice2 K.ℓout.cont_f ω) h
  refine ⟨M, hM0, fun n m hm => ?_⟩
  have key := iid_mean_dev_le K.Q hgm hM0 (fun z => by rw [hg]; exact hM z) hm
  have heq : (fun s : Smp n, m => |K.Lout (ω, h) - (K.emp s.1 s.2).Lout (ω, h)|) =
      fun s => ‖(1 / m : ℝ) • ∑ j, g (s.2 j) - ∫ z, g z ∂K.Q‖ := by
    funext s
    simp only [Lout, EmpiricalKBO.Lout, emp, hg, Real.norm_eq_abs, smul_eq_mul]
    rw [abs_sub_comm]
  rw [heq]
  exact lift_snd (F := fun zz : Fin m → X × Y => ‖(1 / m : ℝ) • ∑ j, g (zz j) - ∫ z, g z ∂K.Q‖)
    key

theorem rate_dOut (ω : E) (h : H) : ∃ C, 0 ≤ C ∧ ∀ n m : ℕ, 0 < m →
    Integrable (fun s : Smp n, m => ‖K.dOut ω h - (K.emp s.1 s.2).dOut ω h‖)
      (K.sampleMeasure n m) ∧
    ∫ s : Smp n, m, ‖K.dOut ω h - (K.emp s.1 s.2).dOut ω h‖ ∂K.sampleMeasure n m
      ≤ C / Real.sqrt m := by
  obtain ⟨g, hg⟩ : ∃ g : X × Y → H, g = fun z => K.ℓout.dv ω ⟪K.φ z.1, h⟫ z.2 • K.φ z.1 :=
    ⟨_, rfl⟩
  obtain ⟨M, hM0, hgm, hM⟩ := K.smul_term_facts (cont_slice2 K.ℓout.cont_dv ω) h
  rw [← hg] at hgm
  refine ⟨M, hM0, fun n m hm => ?_⟩
  have key := iid_mean_dev_le K.Q hgm hM0 (fun z => by rw [hg]; exact hM z) hm
  have heq : (fun s : Smp n, m => ‖K.dOut ω h - (K.emp s.1 s.2).dOut ω h‖) =
      fun s => ‖(1 / m : ℝ) • ∑ j, g (s.2 j) - ∫ z, g z ∂K.Q‖ := by
    funext s
    simp only [dOut, EmpiricalKBO.dOut, emp, hg]
    rw [norm_sub_rev]
  rw [heq]
  exact lift_snd (F := fun zz : Fin m → X × Y => ‖(1 / m : ℝ) • ∑ j, g (zz j) - ∫ z, g z ∂K.Q‖)
    key

theorem rate_gIn (ω : E) (h : H) : ∃ C, 0 ≤ C ∧ ∀ n m : ℕ, 0 < n →
    Integrable (fun s : Smp n, m => ‖K.gIn (ω, h) - (K.emp s.1 s.2).gIn (ω, h)‖)
      (K.sampleMeasure n m) ∧
    ∫ s : Smp n, m, ‖K.gIn (ω, h) - (K.emp s.1 s.2).gIn (ω, h)‖ ∂K.sampleMeasure n m
      ≤ C / Real.sqrt n := by
  obtain ⟨g, hg⟩ : ∃ g : X × Y → H, g = fun z => K.ℓin.dv ω ⟪K.φ z.1, h⟫ z.2 • K.φ z.1 :=
    ⟨_, rfl⟩
  obtain ⟨M, hM0, hgm, hM⟩ := K.smul_term_facts (cont_slice2 K.ℓin.cont_dv ω) h
  rw [← hg] at hgm
  refine ⟨M, hM0, fun n m hn => ?_⟩
  have key := iid_mean_dev_le K.P hgm hM0 (fun z => by rw [hg]; exact hM z) hn
  have heq : (fun s : Smp n, m => ‖K.gIn (ω, h) - (K.emp s.1 s.2).gIn (ω, h)‖) =
      fun s => ‖(1 / n : ℝ) • ∑ i, g (s.1 i) - ∫ z, g z ∂K.P‖ := by
    funext s
    simp only [gIn, EmpiricalKBO.gIn, emp, hg]
    rw [add_sub_add_right_eq_sub, norm_sub_rev]
  rw [heq]
  exact lift_fst (F := fun zz : Fin n → X × Y => ‖(1 / n : ℝ) • ∑ i, g (zz i) - ∫ z, g z ∂K.P‖)
    key

theorem rate_dωOut (ω : E) (h : H) : ∃ C, 0 ≤ C ∧ ∀ n m : ℕ, 0 < m →
    Integrable (fun s : Smp n, m => ‖K.dωOut ω h - (K.emp s.1 s.2).dωOut ω h‖)
      (K.sampleMeasure n m) ∧
    ∫ s : Smp n, m, ‖K.dωOut ω h - (K.emp s.1 s.2).dωOut ω h‖ ∂K.sampleMeasure n m
      ≤ C / Real.sqrt m := by
  haveI : FiniteDimensional ℝ E :=
    FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one (isCompact_closedBall 0 1)
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let bE := (stdOrthonormalBasis ℝ E).toHilbertBasis
  obtain ⟨A, hA⟩ : ∃ A : X × Y → E →L[ℝ] ℝ, A = fun z => K.ℓout.dω ω ⟪K.φ z.1, h⟫ z.2 :=
    ⟨_, rfl⟩
  obtain ⟨M, hM0, hM⟩ := K.bdd_comp_eval (cont_slice2 K.ℓout.cont_dω ω) h
  have hAm : StronglyMeasurable A := by
    rw [hA]; exact stronglyMeasurable_comp_eval K.φ K.φ_meas (cont_slice2 K.ℓout.cont_dω ω) h
  have hHS : ∀ z, ∑' k, ENNReal.ofReal (‖A z (bE k)‖ ^ 2) ≤ ENNReal.ofReal (M ^ 2) := by
    intro z
    rw [hs_functional]
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    rw [hA]; exact hM z
  refine ⟨M, hM0, fun n m hm => ?_⟩
  have key := iid_op_mean_dev_le K.Q bE hAm hM0 hHS hm
  have heq : (fun s : Smp n, m => ‖K.dωOut ω h - (K.emp s.1 s.2).dωOut ω h‖) =
      fun s => ‖(1 / m : ℝ) • ∑ j, A (s.2 j) - ∫ z, A z ∂K.Q‖ := by
    funext s
    simp only [dωOut, EmpiricalKBO.dωOut, emp, hA]
    rw [norm_sub_rev]
  rw [heq]
  exact lift_snd (F := fun zz : Fin m → X × Y => ‖(1 / m : ℝ) • ∑ j, A (zz j) - ∫ z, A z ∂K.Q‖)
    key

theorem rate_hessIn {ιH : Type*} [Countable ιH] (bH : HilbertBasis ιH ℝ H) (ω : E) (h : H) :
    ∃ C, 0 ≤ C ∧ ∀ n m : ℕ, 0 < n →
    Integrable (fun s : Smp n, m => ‖K.hessIn ω h - (K.emp s.1 s.2).hessIn ω h‖)
      (K.sampleMeasure n m) ∧
    ∫ s : Smp n, m, ‖K.hessIn ω h - (K.emp s.1 s.2).hessIn ω h‖ ∂K.sampleMeasure n m
      ≤ C / Real.sqrt n := by
  obtain ⟨L, hL0, hLm, hL⟩ := K.hessTerm_facts ω h
  have hAm : StronglyMeasurable (K.hessTerm ω h) := K.stronglyMeasurable_smulRight hLm
  have hHS := K.rankOne_hs bH hL0 hL
  refine ⟨L * Real.sqrt (max K.κ 0), by positivity, fun n m hn => ?_⟩
  have key := iid_op_mean_dev_le K.P bH hAm (by positivity) hHS hn
  have heq : (fun s : Smp n, m => ‖K.hessIn ω h - (K.emp s.1 s.2).hessIn ω h‖) =
      fun s => ‖(1 / n : ℝ) • ∑ i, K.hessTerm ω h (s.1 i) - ∫ z, K.hessTerm ω h z ∂K.P‖ := by
    funext s
    rw [K.hessIn_eq]
    simp only [EmpiricalKBO.hessIn, emp]
    rw [add_sub_add_right_eq_sub, norm_sub_rev]
    rfl
  rw [heq]
  exact lift_fst (F := fun zz : Fin n → X × Y =>
    ‖(1 / n : ℝ) • ∑ i, K.hessTerm ω h (zz i) - ∫ z, K.hessTerm ω h z ∂K.P‖) key

theorem rate_crossIn (ω : E) (h : H) : ∃ C, 0 ≤ C ∧ ∀ n m : ℕ, 0 < n →
    Integrable (fun s : Smp n, m => ‖K.crossIn ω h - (K.emp s.1 s.2).crossIn ω h‖)
      (K.sampleMeasure n m) ∧
    ∫ s : Smp n, m, ‖K.crossIn ω h - (K.emp s.1 s.2).crossIn ω h‖ ∂K.sampleMeasure n m
      ≤ C / Real.sqrt n := by
  haveI : FiniteDimensional ℝ E :=
    FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one (isCompact_closedBall 0 1)
  haveI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let bE := (stdOrthonormalBasis ℝ E).toHilbertBasis
  obtain ⟨L, hL0, hLm, hL⟩ := K.crossTerm_facts ω h
  have hAm : StronglyMeasurable (K.crossTerm ω h) := K.stronglyMeasurable_smulRight hLm
  have hHS := K.rankOne_hs bE hL0 hL
  refine ⟨L * Real.sqrt (max K.κ 0), by positivity, fun n m hn => ?_⟩
  have key := iid_op_mean_dev_le K.P bE hAm (by positivity) hHS hn
  have heq : (fun s : Smp n, m => ‖K.crossIn ω h - (K.emp s.1 s.2).crossIn ω h‖) =
      fun s => ‖(1 / n : ℝ) • ∑ i, K.crossTerm ω h (s.1 i) - ∫ z, K.crossTerm ω h z ∂K.P‖ := by
    funext s
    rw [K.crossIn_eq]
    simp only [EmpiricalKBO.crossIn, emp]
    rw [norm_sub_rev]
    rfl
  rw [heq]
  exact lift_fst (F := fun zz : Fin n → X × Y =>
    ‖(1 / n : ℝ) • ∑ i, K.crossTerm ω h (zz i) - ∫ z, K.crossTerm ω h z ∂K.P‖) key

theorem le_div_sqrt_of_le {a C C' : ℝ} (x : ℝ) (h : a ≤ C / Real.sqrt x) (hC : C ≤ C') :
    a ≤ C' / Real.sqrt x :=
  h.trans (div_le_div_of_nonneg_right hC (Real.sqrt_nonneg _))

/-- **Propositions E.5–E.6 at a fixed parameter (i.i.d. sampling).** -/
theorem errorTerms_fixed_omega (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y))
    {ιH : Type*} [Countable ιH] (bH : HilbertBasis ιH ℝ H) (ω : E) :
    ∃ C, 0 ≤ C ∧ ∀ n m : ℕ, 0 < n → 0 < m →
      (Integrable (fun s => (K.errorTerms hconv (fun s : Smp n, m => s.1) (fun s => s.2)).δout s ω)
          (K.sampleMeasure n m) ∧
        ∫ s, (K.errorTerms hconv (fun s : Smp n, m => s.1) (fun s => s.2)).δout s ω
          ∂K.sampleMeasure n m ≤ C / Real.sqrt m) ∧
      (Integrable (fun s =>
          (K.errorTerms hconv (fun s : Smp n, m => s.1) (fun s => s.2)).dω_δout s ω)
          (K.sampleMeasure n m) ∧
        ∫ s, (K.errorTerms hconv (fun s : Smp n, m => s.1) (fun s => s.2)).dω_δout s ω
          ∂K.sampleMeasure n m ≤ C / Real.sqrt m) ∧
      (Integrable (fun s =>
          (K.errorTerms hconv (fun s : Smp n, m => s.1) (fun s => s.2)).dh_δout s ω)
          (K.sampleMeasure n m) ∧
        ∫ s, (K.errorTerms hconv (fun s : Smp n, m => s.1) (fun s => s.2)).dh_δout s ω
          ∂K.sampleMeasure n m ≤ C / Real.sqrt m) ∧
      (Integrable (fun s =>
          (K.errorTerms hconv (fun s : Smp n, m => s.1) (fun s => s.2)).dh_δin s ω)
          (K.sampleMeasure n m) ∧
        ∫ s, (K.errorTerms hconv (fun s : Smp n, m => s.1) (fun s => s.2)).dh_δin s ω
          ∂K.sampleMeasure n m ≤ C / Real.sqrt n) ∧
      (Integrable (fun s =>
          (K.errorTerms hconv (fun s : Smp n, m => s.1) (fun s => s.2)).dh2_δin s ω)
          (K.sampleMeasure n m) ∧
        ∫ s, (K.errorTerms hconv (fun s : Smp n, m => s.1) (fun s => s.2)).dh2_δin s ω
          ∂K.sampleMeasure n m ≤ C / Real.sqrt n) ∧
      (Integrable (fun s =>
          (K.errorTerms hconv (fun s : Smp n, m => s.1) (fun s => s.2)).dωh_δin s ω)
          (K.sampleMeasure n m) ∧
        ∫ s, (K.errorTerms hconv (fun s : Smp n, m => s.1) (fun s => s.2)).dωh_δin s ω
          ∂K.sampleMeasure n m ≤ C / Real.sqrt n) := by
  set h := K.hstar hconv ω
  obtain ⟨C1, h1, H1⟩ := K.rate_Lout ω h
  obtain ⟨C2, h2, H2⟩ := K.rate_dωOut ω h
  obtain ⟨C3, h3, H3⟩ := K.rate_dOut ω h
  obtain ⟨C4, h4, H4⟩ := K.rate_gIn ω h
  obtain ⟨C5, h5, H5⟩ := K.rate_hessIn bH ω h
  obtain ⟨C6, h6, H6⟩ := K.rate_crossIn ω h
  refine ⟨max (max (max C1 C2) (max C3 C4)) (max C5 C6), le_max_of_le_right (le_max_of_le_left h5),
    fun n m hn hm => ?_⟩
  obtain ⟨i1, b1⟩ := H1 n m hm
  obtain ⟨i2, b2⟩ := H2 n m hm
  obtain ⟨i3, b3⟩ := H3 n m hm
  obtain ⟨i4, b4⟩ := H4 n m hn
  obtain ⟨i5, b5⟩ := H5 n m hn
  obtain ⟨i6, b6⟩ := H6 n m hn
  refine ⟨⟨i1, le_div_sqrt_of_le _ b1 ?_⟩, ⟨i2, le_div_sqrt_of_le _ b2 ?_⟩,
    ⟨i3, le_div_sqrt_of_le _ b3 ?_⟩, ⟨i4, le_div_sqrt_of_le _ b4 ?_⟩,
    ⟨i5, le_div_sqrt_of_le _ b5 ?_⟩, ⟨i6, le_div_sqrt_of_le _ b6 ?_⟩⟩ <;>
    simp only [le_max_iff, le_refl, true_or, or_true]

end Rates

end PopulationKBO

end KBO
