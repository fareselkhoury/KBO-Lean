/-
# Theorem 4.1 with explicit constants

The main-text statement of Theorem 4.1 says that its constant depends only on the compact set,
the dimension, the regularization parameter, the kernel bound and local bounds on the losses and
their derivatives. This file makes that dependence explicit:

* `LocalBounds K Ω` bundles the local bounds of Props. D.1, D.3, D.4. They always exist
  (`LocalBounds.exists`).
* `Cout`, `Cin` are the constants of Prop. E.2.
* `Mo`, `Lo`, `Mi`, `Li` are the bounds and Lipschitz constants of Prop. D.4, and `Rout`, `Rin`
  are the constants of Props. E.5–E.6, built from the constant of Prop. F.3.
* `thm_4_1_explicit`: there is a constant depending only on the compact set such that, for every
  choice of local bounds and all sample sizes, the bounds of Theorem 4.1 hold with these
  constants.
-/
import KBO.IIDMain
import KBO.PropF3

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace ENNReal NNReal
open MeasureTheory Filter ContinuousLinearMap Metric

universe u v a b i uE uH uX uY

namespace KBO

/-! ### Proposition F.3 as a reusable property of a constant -/

section F3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def F3Bound (Ω : Set E) (c : ℝ) : Prop :=
  ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
    (G : Type v) [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (t : E → Z → G), (∀ ω, StronglyMeasurable (t ω)) → ∀ M L : ℝ, 0 ≤ M → 0 ≤ L →
    (∀ ω ∈ Ω, ∀ z, ‖t ω z‖ ≤ M) →
    (∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ z, ‖t ω z - t ω' z‖ ≤ L * ‖ω - ω'‖) →
    ∀ n : ℕ, 0 < n →
    ∫⁻ zz, ⨆ ω ∈ Ω, ‖(1 / n : ℝ) • ∑ i, t ω (zz i) - ∫ x, t ω x ∂P‖ₑ ∂iidMeasure P n ≤
      ENNReal.ofReal (c / Real.sqrt n * Real.sqrt (max (M * L * diam Ω) (M ^ 2)))

theorem exists_F3Bound [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : IsCompact Ω) :
    ∃ c : ℝ, 1 ≤ c ∧ F3Bound.{u, v} Ω c := by
  obtain ⟨c, hc, H⟩ := prop_F_3.{u, v} hΩ
  refine ⟨c, hc, fun Z _ P _ G _ _ _ t htm M L hM0 hL0 hM hL n hn => ?_⟩
  have := H Z P G t htm M L hM0 hL0 hM hL n hn 1 (Or.inl rfl)
  simp only [ENNReal.rpow_one, div_one] at this
  simpa only [enorm_sub_comm' (∫ x, t _ x ∂P)] using this

theorem F3Bound.mono {Ω : Set E} {c c' : ℝ} (h : F3Bound.{u, v} Ω c) (hc : c ≤ c') :
    F3Bound.{u, v} Ω c' := by
  intro Z _ P _ G _ _ _ t htm M L hM0 hL0 hM hL n hn
  refine (h Z P G t htm M L hM0 hL0 hM hL n hn).trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr

end F3

/-! ### Prop. F.3 on a sample space carrying an i.i.d. sample -/

section Lifted

variable {Z : Type u} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
variable {S : Type*} [MeasurableSpace S] {μS : Measure S}

theorem lifted_F3 {G : Type v} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {Ω : Set E} {c : ℝ} (hc : F3Bound.{u, v} Ω c) {n : ℕ}
    {π : S → Fin n → Z} (hπ : MeasurePreserving π μS (iidMeasure P n)) (t : E → Z → G)
    (htm : ∀ ω, StronglyMeasurable (t ω)) {M L : ℝ} (hM0 : 0 ≤ M) (hL0 : 0 ≤ L)
    (hM : ∀ ω ∈ Ω, ∀ z, ‖t ω z‖ ≤ M)
    (hL : ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ z, ‖t ω z - t ω' z‖ ≤ L * ‖ω - ω'‖) (hn : 0 < n) :
    ∫⁻ s, ⨆ ω ∈ Ω, ENNReal.ofReal ‖(1 / n : ℝ) • ∑ i, t ω (π s i) - ∫ x, t ω x ∂P‖ ∂μS ≤
      ENNReal.ofReal (c / Real.sqrt n * Real.sqrt (max (M * L * diam Ω) (M ^ 2))) := by
  have hF : AEMeasurable (fun zz : Fin n → Z => ⨆ ω ∈ Ω,
      ENNReal.ofReal ‖(1 / n : ℝ) • ∑ i, t ω (zz i) - ∫ x, t ω x ∂P‖) (iidMeasure P n) :=
    aemeasurable_sup_dev P (π := id) measurable_id subset_rfl t htm hM hL hn
  rw [← lintegral_map' (f := fun zz : Fin n → Z => ⨆ ω ∈ Ω,
      ENNReal.ofReal ‖(1 / n : ℝ) • ∑ i, t ω (zz i) - ∫ x, t ω x ∂P‖)
    (by rw [hπ.map_eq]; exact hF) hπ.measurable.aemeasurable, hπ.map_eq]
  simp only [ofReal_norm_eq_enorm]
  exact hc Z P G t htm M L hM0 hL0 hM hL n hn

theorem lifted_F3_rankOne {V : Type a} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {G : Type b} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] {ι : Type i} (bs : HilbertBasis ι ℝ V)
    {Ω : Set E} {c : ℝ} (hc : F3Bound.{u, max i b} Ω c) {n : ℕ}
    {π : S → Fin n → Z} (hπ : MeasurePreserving π μS (iidMeasure P n))
    (ℓ : E → Z → V →L[ℝ] ℝ) (w : Z → G)
    (hℓm : ∀ ω, StronglyMeasurable (ℓ ω)) (hwm : StronglyMeasurable w) {Mℓ Lℓ W : ℝ}
    (hMℓ0 : 0 ≤ Mℓ) (hLℓ0 : 0 ≤ Lℓ) (hW0 : 0 ≤ W) (hw : ∀ z, ‖w z‖ ≤ W)
    (hMℓ : ∀ ω ∈ Ω, ∀ z, ‖ℓ ω z‖ ≤ Mℓ)
    (hLℓ : ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ z, ‖ℓ ω z - ℓ ω' z‖ ≤ Lℓ * ‖ω - ω'‖) (hn : 0 < n) :
    ∫⁻ s, ⨆ ω ∈ Ω, ENNReal.ofReal ‖(1 / n : ℝ) •
      ∑ i, (ℓ ω (π s i)).smulRight (w (π s i)) - ∫ x, (ℓ ω x).smulRight (w x) ∂P‖ ∂μS ≤
      ENNReal.ofReal (c / Real.sqrt n *
        Real.sqrt (max ((Mℓ * W) * (Lℓ * W) * diam Ω) ((Mℓ * W) ^ 2))) := by
  set A : E → Z → V →L[ℝ] G := fun ω z => (ℓ ω z).smulRight (w z) with hA
  have hAm : ∀ ω, StronglyMeasurable (A ω) := fun ω =>
    (smulRightL ℝ V G).continuous₂.comp_stronglyMeasurable ((hℓm ω).prodMk hwm)
  have hAM : ∀ ω ∈ Ω, ∀ z, ‖A ω z‖ ≤ Mℓ * W := fun ω hω z => by
    simp only [hA, norm_smulRight_apply]
    exact mul_le_mul (hMℓ ω hω z) (hw z) (norm_nonneg _) hMℓ0
  set g : E → Z → L2 ι G := fun ω z => hsEmb bs (ℓ ω z) (w z) with hg
  have hgm : ∀ ω, StronglyMeasurable (g ω) := fun ω =>
    (hsEmbL (G := G) bs).continuous₂.comp_stronglyMeasurable ((hℓm ω).prodMk hwm)
  have hgM : ∀ ω ∈ Ω, ∀ z, ‖g ω z‖ ≤ Mℓ * W := fun ω hω z => by
    simp only [hg, norm_hsEmb]
    exact mul_le_mul (hMℓ ω hω z) (hw z) (norm_nonneg _) hMℓ0
  have hgL : ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ z, ‖g ω z - g ω' z‖ ≤ Lℓ * W * ‖ω - ω'‖ := by
    intro ω hω ω' hω' z
    have e : g ω z - g ω' z = hsEmb bs (ℓ ω z - ℓ ω' z) (w z) := by
      simp only [hg, ← hsEmbL_apply, map_sub, sub_apply]
    rw [e, norm_hsEmb]
    calc ‖ℓ ω z - ℓ ω' z‖ * ‖w z‖ ≤ (Lℓ * ‖ω - ω'‖) * W :=
          mul_le_mul (hLℓ ω hω ω' hω' z) (hw z) (norm_nonneg _) (by positivity)
      _ = Lℓ * W * ‖ω - ω'‖ := by ring
  have key := lifted_F3 P hc hπ g hgm (by positivity) (by positivity) hgM hgL hn
  refine le_trans (lintegral_mono fun s => iSup₂_le fun ω hω => ?_) key
  refine le_iSup₂_of_le (f := fun ω _ => ENNReal.ofReal ‖(1 / n : ℝ) • ∑ i, g ω (π s i) -
    ∫ x, g ω x ∂P‖) ω hω (ENNReal.ofReal_le_ofReal ?_)
  exact dev_le_hsEmb P bs (integrable_of_bdd (hAm ω) (hAM ω hω))
    (integrable_of_bdd (hgm ω) (hgM ω hω)) _ (π s)

end Lifted

/-! ### Local bounds (Props. D.1, D.3, D.4) and the explicit constants -/

theorem sqrt_max_mono {M L M' L' D : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hD : 0 ≤ D) (hMM : M ≤ M')
    (hLL : L ≤ L') : Real.sqrt (max (M * L * D) (M ^ 2)) ≤ Real.sqrt (max (M' * L' * D) (M' ^ 2)) := by
  refine Real.sqrt_le_sqrt (max_le_max ?_ ?_)
  · have := mul_le_mul hMM hLL hL (hM.trans hMM)
    exact mul_le_mul_of_nonneg_right this hD
  · exact pow_le_pow_left₀ hM hMM 2

theorem div_sqrt_mul_le {c S S' : ℝ} {k : ℕ} (hc : 0 ≤ c) (h : S' ≤ S) :
    c / Real.sqrt k * S' ≤ c * S / Real.sqrt k := by
  rw [div_mul_eq_mul_div]; gcongr

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X : Type uX} {Y : Type uY} [MeasurableSpace X]
variable [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y]

namespace PopulationKBO

/-- **Local bounds of Props. D.1, D.3, D.4.** -/
structure LocalBounds (K : PopulationKBO E H X Y) (Ω : Set E) where
  B : ℝ
  Mout : ℝ
  Mbout : ℝ
  Min : ℝ
  Mbin : ℝ
  B_nonneg : 0 ≤ B
  Mout_nonneg : 0 ≤ Mout
  Mbout_nonneg : 0 ≤ Mbout
  Min_nonneg : 0 ≤ Min
  Mbin_nonneg : 0 ≤ Mbin
  hB : ∀ ω ∈ convexHull ℝ Ω, ∀ y, |K.ℓin.dv ω 0 y| ≤ B
  hout : ∀ ω ∈ convexHull ℝ Ω, ∀ v : ℝ, |v| ≤ B * K.κ / K.lam → ∀ y,
    |K.ℓout.f ω v y| ≤ Mout ∧ ‖K.ℓout.dω ω v y‖ ≤ Mout ∧ |K.ℓout.dv ω v y| ≤ Mout
  hbout : ∀ ω ∈ convexHull ℝ Ω, ∀ v : ℝ, |v| ≤ B * K.κ / K.lam → ∀ y,
    ‖K.ℓout.D_dω ω v y‖ ≤ Mbout ∧ ‖K.ℓout.D_dv ω v y‖ ≤ Mbout
  hin : ∀ ω ∈ convexHull ℝ Ω, ∀ v : ℝ, |v| ≤ B * K.κ / K.lam → ∀ y,
    |K.ℓin.dv ω v y| ≤ Min ∧ |K.ℓin.dvv ω v y| ≤ Min ∧ ‖K.ℓin.dωv ω v y‖ ≤ Min
  hbin : ∀ ω ∈ convexHull ℝ Ω, ∀ v : ℝ, |v| ≤ B * K.κ / K.lam → ∀ y,
    ‖K.ℓin.D_dvv ω v y‖ ≤ Mbin ∧ ‖K.ℓin.D_dωv ω v y‖ ≤ Mbin

namespace LocalBounds

variable {K : PopulationKBO E H X Y} {Ω : Set E} (b : K.LocalBounds Ω)

/-- The constant of Prop. E.2 for the outer terms. -/
noncomputable def Cout : ℝ :=
  max (b.Mout * Real.sqrt K.κ) (max (b.Mbout * K.κ) (b.Mbout * Real.sqrt K.κ))
noncomputable def Cin : ℝ :=
  max (b.Mbin * K.κ * Real.sqrt K.κ) (max (b.Mbin * K.κ) (b.Min * Real.sqrt K.κ))
noncomputable def lipFac : ℝ := 1 + K.κ * b.Min / K.lam
noncomputable def Mo : ℝ := b.Mout * max 1 (Real.sqrt K.κ)
/-- Lipschitz constant of the outer families (Prop. D.4). -/
noncomputable def Lo : ℝ := 2 * max b.Mout b.Mbout * b.lipFac * max 1 (Real.sqrt K.κ)
/-- Uniform bound of the inner families. -/
noncomputable def Mi : ℝ := b.Min * max (Real.sqrt K.κ) K.κ
/-- Lipschitz constant of the inner families. -/
noncomputable def Li : ℝ := 2 * max b.Min b.Mbin * b.lipFac * max (Real.sqrt K.κ) K.κ
noncomputable def Rout (c : ℝ) : ℝ := c * Real.sqrt (max (b.Mo * b.Lo * diam Ω) (b.Mo ^ 2))
/-- The constant of Prop. E.6 for the inner terms. -/
noncomputable def Rin (c : ℝ) : ℝ := c * Real.sqrt (max (b.Mi * b.Li * diam Ω) (b.Mi ^ 2))

theorem Cout_nonneg : 0 ≤ b.Cout :=
  le_max_of_le_left (mul_nonneg b.Mout_nonneg (Real.sqrt_nonneg _))
theorem Cin_nonneg (hκ0 : 0 ≤ K.κ) : 0 ≤ b.Cin :=
  le_max_of_le_right (le_max_of_le_left (mul_nonneg b.Mbin_nonneg hκ0))
theorem lipFac_nonneg (hκ0 : 0 ≤ K.κ) : 0 ≤ b.lipFac := by
  have := b.Min_nonneg; have := K.lam_pos; unfold lipFac; positivity
theorem Rout_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ b.Rout c := mul_nonneg hc (Real.sqrt_nonneg _)
theorem Rin_nonneg {c : ℝ} (hc : 0 ≤ c) : 0 ≤ b.Rin c := mul_nonneg hc (Real.sqrt_nonneg _)

end LocalBounds

variable (K : PopulationKBO E H X Y) [ProperSpace E] [CompleteSpace H]

/-- Local bounds always exist (Props. D.1, D.3, D.4 by compactness). -/
theorem LocalBounds.exists {Ω : Set E} (hΩ : IsCompact Ω) : Nonempty (K.LocalBounds Ω) := by
  obtain ⟨r, hr⟩ := hΩ.isBounded.subset_closedBall 0
  set C := closedBall (0 : E) r
  have hC : IsCompact C := isCompact_closedBall 0 r
  have hhull : convexHull ℝ Ω ⊆ C := convexHull_min hr (convex_closedBall 0 r)
  obtain ⟨B, hB0, hB⟩ := exists_bound_on (G := ℝ) K.ℓin.cont_dv hC 0
  set R := B * K.κ / K.lam
  obtain ⟨m1, h10, h1⟩ := exists_bound_on (G := ℝ) K.ℓout.cont_f hC R
  obtain ⟨m2, h20, h2⟩ := exists_bound_on (G := E →L[ℝ] ℝ) K.ℓout.cont_dω hC R
  obtain ⟨m3, h30, h3⟩ := exists_bound_on (G := ℝ) K.ℓout.cont_dv hC R
  obtain ⟨m4, h40, h4⟩ := exists_bound_on (G := E × ℝ →L[ℝ] (E →L[ℝ] ℝ)) K.ℓout.cont_D_dω hC R
  obtain ⟨m5, h50, h5⟩ := exists_bound_on (G := E × ℝ →L[ℝ] ℝ) K.ℓout.cont_D_dv hC R
  obtain ⟨m6, h60, h6⟩ := exists_bound_on (G := ℝ) K.ℓin.cont_dv hC R
  obtain ⟨m7, h70, h7⟩ := exists_bound_on (G := ℝ) K.ℓin.cont_dvv hC R
  obtain ⟨m8, h80, h8⟩ := exists_bound_on (G := E →L[ℝ] ℝ) K.ℓin.cont_dωv hC R
  obtain ⟨m9, h90, h9⟩ := exists_bound_on (G := E × ℝ →L[ℝ] ℝ) K.ℓin.cont_D_dvv hC R
  obtain ⟨m0, h00, h0⟩ :=
    exists_bound_on (G := E × ℝ →L[ℝ] (E →L[ℝ] ℝ)) K.ℓin.cont_D_dωv hC R
  refine ⟨⟨B, max m1 (max m2 m3), max m4 m5, max m6 (max m7 m8), max m9 m0, hB0,
    le_max_of_le_left h10, le_max_of_le_left h40, le_max_of_le_left h60, le_max_of_le_left h90,
    fun ω hω y => ?_, fun ω hω v hv y => ?_, fun ω hω v hv y => ?_, fun ω hω v hv y => ?_,
    fun ω hω v hv y => ?_⟩⟩
  · simpa [Real.norm_eq_abs] using hB ω (hhull hω) 0 (by simp) y
  · have a1 := h1 ω (hhull hω) v hv y; have a2 := h2 ω (hhull hω) v hv y
    have a3 := h3 ω (hhull hω) v hv y
    simp only [Real.norm_eq_abs] at a1 a3
    exact ⟨a1.trans (le_max_left _ _), a2.trans (le_max_of_le_right (le_max_left _ _)),
      a3.trans (le_max_of_le_right (le_max_right _ _))⟩
  · exact ⟨(h4 ω (hhull hω) v hv y).trans (le_max_left _ _),
      (h5 ω (hhull hω) v hv y).trans (le_max_right _ _)⟩
  · have a6 := h6 ω (hhull hω) v hv y; have a7 := h7 ω (hhull hω) v hv y
    have a8 := h8 ω (hhull hω) v hv y
    simp only [Real.norm_eq_abs] at a6 a7
    exact ⟨a6.trans (le_max_left _ _), a7.trans (le_max_of_le_right (le_max_left _ _)),
      a8.trans (le_max_of_le_right (le_max_right _ _))⟩
  · exact ⟨(h9 ω (hhull hω) v hv y).trans (le_max_left _ _),
      (h0 ω (hhull hω) v hv y).trans (le_max_right _ _)⟩

theorem lip_le_aux {k a A f s w : ℝ} (_hk0 : 0 ≤ k) (hk : k ≤ 2) (ha : 0 ≤ a) (haA : a ≤ A)
    (hf : 0 ≤ f) (hs : 0 ≤ s) (hsw : s ≤ w) : k * a * f * s ≤ 2 * A * f * w := by
  have h1 : k * a ≤ 2 * A := mul_le_mul hk haA ha (by norm_num)
  have h2 : k * a * f ≤ 2 * A * f := mul_le_mul_of_nonneg_right h1 hf
  have hA : 0 ≤ A := ha.trans haA
  exact mul_le_mul h2 hsw hs (by positivity)

variable (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y))

local notation "Smp" n "," m => (Fin n → X × Y) × (Fin m → X × Y)

set_option maxHeartbeats 4000000 in
/-- **Propositions E.5–E.6 with explicit constants.** -/
theorem maximalInequalities_explicit (hκ0 : 0 ≤ K.κ) {Ω : Set E} (hΩ : IsCompact Ω) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ b : K.LocalBounds Ω, ∀ n m : ℕ, 0 < n → 0 < m →
      MaximalInequalities (K.sampleMeasure n m) Ω
        (K.errorTerms hconv (fun s : Smp n, m => s.1) (fun s => s.2)) (b.Rout c) (b.Rin c) m n := by
  haveI : FiniteDimensional ℝ E :=
    FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one (isCompact_closedBall 0 1)
  obtain ⟨TE, bE, -⟩ := exists_hilbertBasis ℝ E
  obtain ⟨TH, bH, -⟩ := exists_hilbertBasis ℝ H
  obtain ⟨c1, hc1, F1⟩ := exists_F3Bound.{max uX uY, 0} hΩ
  obtain ⟨c2, hc2, F2⟩ := exists_F3Bound.{max uX uY, uH} hΩ
  obtain ⟨c3, hc3, F3⟩ := exists_F3Bound.{max uX uY, uE} hΩ
  obtain ⟨c4, hc4, F4⟩ := exists_F3Bound.{max uX uY, max uE uH} hΩ
  set c := max c1 (max c2 (max c3 c4))
  have hc1c : c1 ≤ c := le_max_left _ _
  have hc2c : c2 ≤ c := le_max_of_le_right (le_max_left _ _)
  have hc3c : c3 ≤ c := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hc4c : c4 ≤ c := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hc0 : 0 ≤ c := zero_le_one.trans (hc1.trans hc1c)
  replace F1 := F1.mono hc1c
  replace F2 := F2.mono hc2c
  replace F3 := F3.mono hc3c
  replace F4 := F4.mono hc4c
  refine ⟨c, hc1.trans hc1c, fun b n m hn hm => ?_⟩
  set C := convexHull ℝ Ω
  have hCv : Convex ℝ C := convex_convexHull ℝ Ω
  have hΩC : ∀ {ω}, ω ∈ Ω → ω ∈ C := fun hω => subset_convexHull ℝ Ω hω
  set RV := b.B * K.κ / K.lam
  have hv : ∀ ω ∈ C, ∀ x, |⟪K.φ x, K.hstar hconv ω⟫| ≤ RV := fun ω hω x =>
    K.abs_hstar_le hconv b.B_nonneg hκ0 (b.hB ω hω) x
  set sκ := Real.sqrt K.κ
  have hsκ : 0 ≤ sκ := Real.sqrt_nonneg _
  have hss : sκ * sκ = K.κ := Real.mul_self_sqrt hκ0
  set Lv := sκ * (b.Min * sκ / K.lam)
  have hLvf : 1 + Lv = b.lipFac := by
    simp only [LocalBounds.lipFac, Lv]; rw [← hss]; ring
  have hf0 : 0 ≤ 1 + Lv := hLvf ▸ b.lipFac_nonneg hκ0
  have hLv0 : 0 ≤ Lv := mul_nonneg hsκ (div_nonneg (mul_nonneg b.Min_nonneg hsκ) K.lam_pos.le)
  have hLv : ∀ ω ∈ C, ∀ ω' ∈ C, ∀ x,
      |⟪K.φ x, K.hstar hconv ω⟫ - ⟪K.φ x, K.hstar hconv ω'⟫| ≤ Lv * ‖ω - ω'‖ := by
    intro ω hω ω' hω' x
    have h1 := K.hstar_lipschitz hconv hCv b.Min_nonneg (V := Set.Icc (-RV) RV)
      (fun ω hω v hv y => (b.hin ω hω v (abs_le.2 hv) y).2.2) (fun ω hω x => abs_le.1 (hv ω hω x))
      hω' hω
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖K.φ x‖ * ‖K.hstar hconv ω - K.hstar hconv ω'‖
        ≤ sκ * (b.Min * sκ / K.lam * ‖ω - ω'‖) :=
          mul_le_mul (K.norm_φ_le x) h1 (norm_nonneg _) hsκ
      _ = Lv * ‖ω - ω'‖ := by ring
  have hMo0 := b.Mout_nonneg
  have hMbo0 := b.Mbout_nonneg
  have hMi0 := b.Min_nonneg
  have hMbi0 := b.Mbin_nonneg
  set v : E → X → ℝ := fun ω x => ⟪K.φ x, K.hstar hconv ω⟫ with hvdef
  have cb1 := comp_bounds (Φ := K.ℓout.f)
    (DΦ := fun ω v y => (K.ℓout.dω ω v y).coprod (K.ℓout.dv ω v y • ContinuousLinearMap.id ℝ ℝ))
    K.ℓout.hasFDerivAt hCv (R := RV) (MΦ := b.Mout) (MD := b.Mout + b.Mout) (v := v)
    (fun ω hω w hw y => by simpa [Real.norm_eq_abs] using (b.hout ω hω w hw y).1)
    (fun ω hω w hw y => (norm_coprod_le' _ _).trans (add_le_add (b.hout ω hω w hw y).2.1
      ((norm_smul_id_le _).trans (b.hout ω hω w hw y).2.2)))
    (by positivity) hv hLv
  have cb2 := comp_bounds (Φ := K.ℓout.dω) (DΦ := K.ℓout.D_dω) K.ℓout.hasFDerivAt_dωO hCv
    (R := RV) (v := v) (fun ω hω w hw y => (b.hout ω hω w hw y).2.1)
    (fun ω hω w hw y => (b.hbout ω hω w hw y).1) hMbo0 hv hLv
  have cb3 := comp_bounds (Φ := K.ℓout.dv) (DΦ := K.ℓout.D_dv) K.ℓout.hasFDerivAt_dvO hCv
    (R := RV) (v := v) (fun ω hω w hw y => by simpa [Real.norm_eq_abs] using (b.hout ω hω w hw y).2.2)
    (fun ω hω w hw y => (b.hbout ω hω w hw y).2) hMbo0 hv hLv
  have cb4 := comp_bounds (Φ := K.ℓin.dv)
    (DΦ := fun ω v y => (K.ℓin.dωv ω v y).coprod (K.ℓin.dvv ω v y • ContinuousLinearMap.id ℝ ℝ))
    K.ℓin.hasFDerivAt_dv hCv (R := RV) (MΦ := b.Min) (MD := b.Min + b.Min) (v := v)
    (fun ω hω w hw y => by simpa [Real.norm_eq_abs] using (b.hin ω hω w hw y).1)
    (fun ω hω w hw y => (norm_coprod_le' _ _).trans (add_le_add (b.hin ω hω w hw y).2.2
      ((norm_smul_id_le _).trans (b.hin ω hω w hw y).2.1)))
    (by positivity) hv hLv
  have cb5 := comp_bounds (Φ := K.ℓin.dvv) (DΦ := K.ℓin.D_dvv) K.ℓin.hasFDerivAt_dvv hCv
    (R := RV) (v := v) (fun ω hω w hw y => by simpa [Real.norm_eq_abs] using (b.hin ω hω w hw y).2.1)
    (fun ω hω w hw y => (b.hbin ω hω w hw y).1) hMbi0 hv hLv
  have cb6 := comp_bounds (Φ := K.ℓin.dωv) (DΦ := K.ℓin.D_dωv) K.ℓin.hasFDerivAt_dωv hCv
    (R := RV) (v := v) (fun ω hω w hw y => (b.hin ω hω w hw y).2.2)
    (fun ω hω w hw y => (b.hbin ω hω w hw y).2) hMbi0 hv hLv
  have hw : ∀ z : X × Y, ‖K.φ z.1‖ ≤ sκ := fun z => K.norm_φ_le z.1
  have hwm : StronglyMeasurable fun z : X × Y => K.φ z.1 := K.φ_meas.comp_measurable measurable_fst
  have hπ1 : MeasurePreserving (fun s : Smp n, m => s.1) (K.sampleMeasure n m)
      (iidMeasure K.P n) := measurePreserving_fst
  have hπ2 : MeasurePreserving (fun s : Smp n, m => s.2) (K.sampleMeasure n m)
      (iidMeasure K.Q m) := measurePreserving_snd
  have hD0 : 0 ≤ diam Ω := diam_nonneg
  -- comparison of the per-term constants with `Mo, Lo, Mi, Li`
  have hLo : ∀ {k a s : ℝ}, 0 ≤ k → k ≤ 2 → 0 ≤ a → a ≤ max b.Mout b.Mbout → 0 ≤ s →
      s ≤ max 1 sκ → k * a * (1 + Lv) * s ≤ b.Lo := fun hk0 hk ha haA hs hsw => by
    rw [LocalBounds.Lo, ← hLvf]; exact lip_le_aux hk0 hk ha haA hf0 hs hsw
  have hLi : ∀ {k a s : ℝ}, 0 ≤ k → k ≤ 2 → 0 ≤ a → a ≤ max b.Min b.Mbin → 0 ≤ s →
      s ≤ max sκ K.κ → k * a * (1 + Lv) * s ≤ b.Li := fun hk0 hk ha haA hs hsw => by
    rw [LocalBounds.Li, ← hLvf]; exact lip_le_aux hk0 hk ha haA hf0 hs hsw
  have hMo1 : b.Mout * 1 ≤ b.Mo := mul_le_mul_of_nonneg_left (le_max_left _ _) hMo0
  have hMos : b.Mout * sκ ≤ b.Mo := mul_le_mul_of_nonneg_left (le_max_right _ _) hMo0
  have hMis : b.Min * sκ ≤ b.Mi := mul_le_mul_of_nonneg_left (le_max_left _ _) hMi0
  have hMik : b.Min * sκ * sκ ≤ b.Mi := by
    rw [mul_assoc, hss]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) hMi0
  have E1 := K.errorTerms_δout_eq hconv (fun s : Smp n, m => s.1) (fun s => s.2)
  have E2 := K.errorTerms_dω_δout_eq hconv (fun s : Smp n, m => s.1) (fun s => s.2)
  have E3 := K.errorTerms_dh_δout_eq hconv (fun s : Smp n, m => s.1) (fun s => s.2)
  have E4 := K.errorTerms_dh_δin_eq hconv (fun s : Smp n, m => s.1) (fun s => s.2)
  have E5 := K.errorTerms_dh2_δin_eq hconv (fun s : Smp n, m => s.1) (fun s => s.2)
  have E6 := K.errorTerms_dωh_δin_eq hconv (fun s : Smp n, m => s.1) (fun s => s.2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `δ_out`
    unfold expSup; simp only [E1]
    refine (lifted_F3 K.Q F1 hπ2
      (fun ω (z : X × Y) => K.ℓout.f ω ⟪K.φ z.1, K.hstar hconv ω⟫ z.2)
      (fun ω => stronglyMeasurable_comp_eval K.φ K.φ_meas (cont_slice2 K.ℓout.cont_f ω) _)
      (L := (b.Mout + b.Mout) * (1 + Lv)) hMo0 (by positivity)
      (fun ω hω z => cb1.1 ω (hΩC hω) z.1 z.2)
      (fun ω hω ω' hω' z => cb1.2 ω (hΩC hω) ω' (hΩC hω') z.1 z.2) hm).trans ?_
    rw [LocalBounds.Rout]
    refine ENNReal.ofReal_le_ofReal (div_sqrt_mul_le hc0 (sqrt_max_mono hMo0 (by positivity) hD0
      (le_mul_of_one_le_right hMo0 (le_max_left _ _)) ?_))
    calc (b.Mout + b.Mout) * (1 + Lv) = 2 * b.Mout * (1 + Lv) * 1 := by ring
      _ ≤ b.Lo := hLo (by norm_num) le_rfl hMo0 (le_max_left _ _) zero_le_one (le_max_left _ _)
  · -- `∂_ω δ_out`
    unfold expSup; simp only [E2]
    refine (lifted_F3_rankOne K.Q bE F3 hπ2
      (fun ω (z : X × Y) => K.ℓout.dω ω ⟪K.φ z.1, K.hstar hconv ω⟫ z.2) (fun _ => (1 : ℝ))
      (fun ω => stronglyMeasurable_comp_eval K.φ K.φ_meas (cont_slice2 K.ℓout.cont_dω ω) _)
      stronglyMeasurable_const (Lℓ := b.Mbout * (1 + Lv)) hMo0 (by positivity) zero_le_one
      (fun _ => by simp)
      (fun ω hω z => cb2.1 ω (hΩC hω) z.1 z.2)
      (fun ω hω ω' hω' z => cb2.2 ω (hΩC hω) ω' (hΩC hω') z.1 z.2) hm).trans ?_
    rw [LocalBounds.Rout]
    refine ENNReal.ofReal_le_ofReal (div_sqrt_mul_le hc0 (sqrt_max_mono (by positivity)
      (by positivity) hD0 hMo1 ?_))
    calc b.Mbout * (1 + Lv) * 1 = 1 * b.Mbout * (1 + Lv) * 1 := by ring
      _ ≤ b.Lo := hLo zero_le_one (by norm_num) hMbo0 (le_max_right _ _) zero_le_one
          (le_max_left _ _)
  · -- `∂_h δ_out`
    unfold expSup; simp only [E3]
    refine (lifted_F3 K.Q F2 hπ2
      (fun ω (z : X × Y) => K.ℓout.dv ω ⟪K.φ z.1, K.hstar hconv ω⟫ z.2 • K.φ z.1)
      (fun ω => (stronglyMeasurable_comp_eval K.φ K.φ_meas (cont_slice2 K.ℓout.cont_dv ω) _).smul
        hwm)
      (M := b.Mout * sκ) (L := b.Mbout * (1 + Lv) * sκ) (by positivity) (by positivity)
      (fun ω hω z => by
        rw [norm_smul]
        exact mul_le_mul (cb3.1 ω (hΩC hω) z.1 z.2) (hw z) (norm_nonneg _) hMo0)
      (fun ω hω ω' hω' z => by
        rw [← sub_smul, norm_smul]
        calc ‖_‖ * ‖K.φ z.1‖ ≤ (b.Mbout * (1 + Lv) * ‖ω - ω'‖) * sκ :=
              mul_le_mul (cb3.2 ω (hΩC hω) ω' (hΩC hω') z.1 z.2) (hw z) (norm_nonneg _)
                (by positivity)
          _ = b.Mbout * (1 + Lv) * sκ * ‖ω - ω'‖ := by ring) hm).trans ?_
    rw [LocalBounds.Rout]
    refine ENNReal.ofReal_le_ofReal (div_sqrt_mul_le hc0 (sqrt_max_mono (by positivity)
      (by positivity) hD0 hMos ?_))
    calc b.Mbout * (1 + Lv) * sκ = 1 * b.Mbout * (1 + Lv) * sκ := by ring
      _ ≤ b.Lo := hLo zero_le_one (by norm_num) hMbo0 (le_max_right _ _) hsκ (le_max_right _ _)
  · -- `∂_h δ_in`
    unfold expSup; simp only [E4]
    refine (lifted_F3 K.P F2 hπ1
      (fun ω (z : X × Y) => K.ℓin.dv ω ⟪K.φ z.1, K.hstar hconv ω⟫ z.2 • K.φ z.1)
      (fun ω => (stronglyMeasurable_comp_eval K.φ K.φ_meas (cont_slice2 K.ℓin.cont_dv ω) _).smul
        hwm)
      (M := b.Min * sκ) (L := (b.Min + b.Min) * (1 + Lv) * sκ) (by positivity) (by positivity)
      (fun ω hω z => by
        rw [norm_smul]
        exact mul_le_mul (cb4.1 ω (hΩC hω) z.1 z.2) (hw z) (norm_nonneg _) hMi0)
      (fun ω hω ω' hω' z => by
        rw [← sub_smul, norm_smul]
        calc ‖_‖ * ‖K.φ z.1‖ ≤ ((b.Min + b.Min) * (1 + Lv) * ‖ω - ω'‖) * sκ :=
              mul_le_mul (cb4.2 ω (hΩC hω) ω' (hΩC hω') z.1 z.2) (hw z) (norm_nonneg _)
                (by positivity)
          _ = (b.Min + b.Min) * (1 + Lv) * sκ * ‖ω - ω'‖ := by ring) hn).trans ?_
    rw [LocalBounds.Rin]
    refine ENNReal.ofReal_le_ofReal (div_sqrt_mul_le hc0 (sqrt_max_mono (by positivity)
      (by positivity) hD0 hMis ?_))
    calc (b.Min + b.Min) * (1 + Lv) * sκ = 2 * b.Min * (1 + Lv) * sκ := by ring
      _ ≤ b.Li := hLi (by norm_num) le_rfl hMi0 (le_max_left _ _) hsκ (le_max_left _ _)
  · -- `∂²_h δ_in`
    unfold expSup; simp only [E5]
    have hi : StronglyMeasurable fun z : X × Y => innerSL ℝ (K.φ z.1) :=
      (innerSL ℝ (E := H)).continuous.comp_stronglyMeasurable hwm
    refine (lifted_F3_rankOne K.P bH F2 hπ1
      (fun ω (z : X × Y) => K.ℓin.dvv ω ⟪K.φ z.1, K.hstar hconv ω⟫ z.2 • innerSL ℝ (K.φ z.1))
      (fun z : X × Y => K.φ z.1)
      (fun ω => (stronglyMeasurable_comp_eval K.φ K.φ_meas (cont_slice2 K.ℓin.cont_dvv ω) _).smul
        hi)
      hwm (Mℓ := b.Min * sκ) (Lℓ := b.Mbin * (1 + Lv) * sκ) (by positivity) (by positivity) hsκ hw
      (fun ω hω z => by
        rw [norm_smul, innerSL_apply_norm]
        exact mul_le_mul (cb5.1 ω (hΩC hω) z.1 z.2) (hw z) (norm_nonneg _) hMi0)
      (fun ω hω ω' hω' z => by
        rw [← sub_smul, norm_smul, innerSL_apply_norm]
        calc ‖_‖ * ‖K.φ z.1‖ ≤ (b.Mbin * (1 + Lv) * ‖ω - ω'‖) * sκ :=
              mul_le_mul (cb5.2 ω (hΩC hω) ω' (hΩC hω') z.1 z.2) (hw z) (norm_nonneg _)
                (by positivity)
          _ = b.Mbin * (1 + Lv) * sκ * ‖ω - ω'‖ := by ring) hn).trans ?_
    rw [LocalBounds.Rin]
    refine ENNReal.ofReal_le_ofReal (div_sqrt_mul_le hc0 (sqrt_max_mono (by positivity)
      (by positivity) hD0 hMik ?_))
    calc b.Mbin * (1 + Lv) * sκ * sκ = 1 * b.Mbin * (1 + Lv) * K.κ := by rw [← hss]; ring
      _ ≤ b.Li := hLi zero_le_one (by norm_num) hMbi0 (le_max_right _ _) hκ0 (le_max_right _ _)
  · -- `∂²_{ω,h} δ_in`
    unfold expSup; simp only [E6]
    refine (lifted_F3_rankOne K.P bE F4 hπ1
      (fun ω (z : X × Y) => K.ℓin.dωv ω ⟪K.φ z.1, K.hstar hconv ω⟫ z.2) (fun z : X × Y => K.φ z.1)
      (fun ω => stronglyMeasurable_comp_eval K.φ K.φ_meas (cont_slice2 K.ℓin.cont_dωv ω) _)
      hwm (Lℓ := b.Mbin * (1 + Lv)) hMi0 (by positivity) hsκ hw
      (fun ω hω z => cb6.1 ω (hΩC hω) z.1 z.2)
      (fun ω hω ω' hω' z => cb6.2 ω (hΩC hω) ω' (hΩC hω') z.1 z.2) hn).trans ?_
    rw [LocalBounds.Rin]
    refine ENNReal.ofReal_le_ofReal (div_sqrt_mul_le hc0 (sqrt_max_mono (by positivity)
      (by positivity) hD0 hMis ?_))
    calc b.Mbin * (1 + Lv) * sκ = 1 * b.Mbin * (1 + Lv) * sκ := by ring
      _ ≤ b.Li := hLi zero_le_one (by norm_num) hMbi0 (le_max_right _ _) hsκ (le_max_left _ _)

/-- **Proposition E.4 with the constants of Prop. E.2.** -/
theorem pointwise_of_bounds (hκ0 : 0 ≤ K.κ) {Ω : Set E} (b : K.LocalBounds Ω)
    {S : Type*} {n m : ℕ} (z : S → Fin n → X × Y) (z' : S → Fin m → X × Y) :
    (∀ s, ∀ ω ∈ Ω, K.errF hconv z z' s ω ≤ (K.errorTerms hconv z z').δout s ω +
        b.Cout / K.lam * (K.errorTerms hconv z z').dh_δin s ω) ∧
    (∀ s, ∀ ω ∈ Ω, K.errG hconv z z' s ω ≤ (K.errorTerms hconv z z').dω_δout s ω +
        b.Cin / K.lam * (K.errorTerms hconv z z').dh_δout s ω
        + b.Cout * b.Cin / K.lam ^ 2 * (K.errorTerms hconv z z').dh2_δin s ω
        + b.Cout / K.lam * (K.errorTerms hconv z z').dωh_δin s ω
        + b.Cout / K.lam * (1 + 2 * b.Cin / K.lam + b.Cin ^ 2 / K.lam ^ 2) *
          (K.errorTerms hconv z z').dh_δin s ω) := by
  have hΩC : ∀ {ω}, ω ∈ Ω → ω ∈ convexHull ℝ Ω := fun hω => subset_convexHull ℝ Ω hω
  set R := b.B * K.κ / K.lam
  set V := Set.Icc (-R) R
  have hVc : Convex ℝ V := convex_Icc _ _
  have hBω : ∀ ω ∈ Ω, ∀ y, |K.ℓin.dv ω 0 y| ≤ b.B := fun ω hω y => b.hB ω (hΩC hω) y
  have hB0 := b.B_nonneg
  set Mout := b.Mout
  set Min := b.Min
  set Mbout := b.Mbout
  set Mbin := b.Mbin
  have hMout0 : 0 ≤ Mout := b.Mout_nonneg
  have hMin0 : 0 ≤ Min := b.Min_nonneg
  have hMb10 : 0 ≤ Mbout := b.Mbout_nonneg
  have hMb30 : 0 ≤ Mbin := b.Mbin_nonneg
  have hMout : ∀ ω ∈ Ω, ∀ v : ℝ, |v| ≤ R → ∀ y, ‖K.ℓout.dv ω v y‖ ≤ Mout := fun ω hω v hv y => by
    simpa [Real.norm_eq_abs] using (b.hout ω (hΩC hω) v hv y).2.2
  have hMin : ∀ ω ∈ Ω, ∀ v : ℝ, |v| ≤ R → ∀ y, ‖K.ℓin.dωv ω v y‖ ≤ Min := fun ω hω v hv y =>
    (b.hin ω (hΩC hω) v hv y).2.2
  have hMb1 : ∀ ω ∈ Ω, ∀ v : ℝ, |v| ≤ R → ∀ y, ‖K.ℓout.D_dv ω v y‖ ≤ Mbout :=
    fun ω hω v hv y => (b.hbout ω (hΩC hω) v hv y).2
  have hMb2 : ∀ ω ∈ Ω, ∀ v : ℝ, |v| ≤ R → ∀ y, ‖K.ℓout.D_dω ω v y‖ ≤ Mbout :=
    fun ω hω v hv y => (b.hbout ω (hΩC hω) v hv y).1
  have hMb3 : ∀ ω ∈ Ω, ∀ v : ℝ, |v| ≤ R → ∀ y, ‖K.ℓin.D_dvv ω v y‖ ≤ Mbin :=
    fun ω hω v hv y => (b.hbin ω (hΩC hω) v hv y).1
  have hMb4 : ∀ ω ∈ Ω, ∀ v : ℝ, |v| ≤ R → ∀ y, ‖K.ℓin.D_dωv ω v y‖ ≤ Mbin :=
    fun ω hω v hv y => (b.hbin ω (hΩC hω) v hv y).2
  set sκ := Real.sqrt K.κ
  have hCout0 : 0 ≤ b.Cout := b.Cout_nonneg
  have hCin0 : 0 ≤ b.Cin := b.Cin_nonneg hκ0
  have memV : ∀ {v : ℝ}, v ∈ V → |v| ≤ R := fun hv => abs_le.2 hv
  have hVpop : ∀ ω ∈ Ω, ∀ x, ⟪K.φ x, K.hstar hconv ω⟫ ∈ V := fun ω hω x =>
    abs_le.1 (K.abs_hstar_le hconv hB0 hκ0 (hBω ω hω) x)
  have hVemp : ∀ s, ∀ ω ∈ Ω, ∀ x,
      ⟪K.φ x, (K.emp (z s) (z' s)).hhat hconv ω⟫ ∈ V := fun s ω hω x =>
    abs_le.1 ((K.emp (z s) (z' s)).abs_hhat_le hconv
      ((K.emp (z s) (z' s)).hhat_isMinOn hconv ω) hB0 hκ0 (fun i => hBω ω hω _) K.φ_bound x)
  constructor
  · intro s ω hω
    exact (K.emp (z s) (z' s)).prop_E_4_value (Cout := b.Cout) hconv
      ((K.emp (z s) (z' s)).hhat_isMinOn hconv ω) (K.toPopulationData hconv ω) K.φ_bound
      hMout0 (hVpop ω hω) (hVemp s ω hω)
      (fun v hv v' hv' y => K.ℓout.toLoss1.lipschitz_v hVc
        (fun v hv => by simpa [Real.norm_eq_abs] using hMout ω hω v (memV hv) y) hv' hv)
      (le_max_left _ _)
  · intro s ω hω
    set Ks := K.emp (z s) (z' s)
    have hconv' : ∀ ω y, ConvexOn ℝ Set.univ (fun v => Ks.ℓin.f ω v y) := hconv
    have l1 : ∀ v ∈ V, ∀ v' ∈ V, ∀ y, |Ks.ℓin.dvv ω v y - Ks.ℓin.dvv ω v' y| ≤ Mbin * |v - v'| := by
      intro v hv v' hv' y
      have := joint_lipschitz_v K.ℓin.hasFDerivAt_dvv hVc (M := Mbin)
        (fun v hv y => hMb3 ω hω v (memV hv) y) hv' hv y
      simpa [Real.norm_eq_abs] using this
    have l2 : ∀ v ∈ V, ∀ v' ∈ V, ∀ y, ‖Ks.ℓin.dωv ω v y - Ks.ℓin.dωv ω v' y‖ ≤ Mbin * |v - v'| :=
      fun v hv v' hv' y => joint_lipschitz_v K.ℓin.hasFDerivAt_dωv hVc (M := Mbin)
        (fun v hv y => hMb4 ω hω v (memV hv) y) hv' hv y
    have l3 : ∀ v ∈ V, ∀ v' ∈ V, ∀ y, |Ks.ℓout.dv ω v y - Ks.ℓout.dv ω v' y| ≤ Mbout * |v - v'| := by
      intro v hv v' hv' y
      have := joint_lipschitz_v K.ℓout.hasFDerivAt_dvO hVc (M := Mbout)
        (fun v hv y => hMb1 ω hω v (memV hv) y) hv' hv y
      simpa [Real.norm_eq_abs] using this
    have l4 : ∀ v ∈ V, ∀ v' ∈ V, ∀ y, ‖Ks.ℓout.dω ω v y - Ks.ℓout.dω ω v' y‖ ≤ Mbout * |v - v'| :=
      fun v hv v' hv' y => joint_lipschitz_v K.ℓout.hasFDerivAt_dωO hVc (M := Mbout)
        (fun v hv y => hMb2 ω hω v (memV hv) y) hv' hv y
    have b1 : ∀ i, ‖Ks.ℓin.dωv ω ⟪Ks.φ (Ks.z i).1, Ks.hhat hconv' ω⟫ (Ks.z i).2‖ ≤ Min :=
      fun i => hMin ω hω _ (memV (hVemp s ω hω _)) _
    have bd_d : ‖(K.toPopulationData hconv ω).d‖ ≤ b.Cout :=
      (K.norm_dOut_le hMout0 (fun v hv y => by
          simpa [Real.norm_eq_abs] using hMout ω hω v (memV hv) y) (hVpop ω hω)).trans
        (le_max_left _ _)
    have bd_A : ‖(K.toPopulationData hconv ω).A‖ ≤ b.Cin :=
      (K.norm_crossIn_le hMin0 (fun v hv y => hMin ω hω v (memV hv) y) (hVpop ω hω)).trans
        (le_max_of_le_right (le_max_right _ _))
    have := Ks.prop_E_4_grad hconv' (Ks.hhat_isMinOn hconv' ω) (Ks.ahat_adj hconv' ω)
      (K.toPopulationData hconv ω) K.φ_bound hκ0 hMin0 hMb30
      hMb10 (hVpop ω hω) (hVemp s ω hω) l1 l2 l3 l4 b1
      (le_max_of_le_right (le_max_right _ _)) (le_max_of_le_right (le_max_left _ _))
      (le_max_left _ _) (le_max_of_le_right (le_max_left _ _))
      (le_max_of_le_right (le_max_right _ _)) bd_d bd_A
    rw [K.totalGrad_toPopulationData] at this
    exact this

/-- **Theorem 4.1 from Props. E.4–E.6 with the constants of Prop. E.2.** -/
theorem thm_4_1_of_bounds (hκ0 : 0 ≤ K.κ) {Ω : Set E} (b : K.LocalBounds Ω)
    {S : Type*} [MeasurableSpace S] (μ : Measure S) (n m : ℕ) (z : S → Fin n → X × Y)
    (z' : S → Fin m → X × Y) (Rout Rin : ℝ)
    (hmax : MaximalInequalities μ Ω (K.errorTerms hconv z z') Rout Rin m n)
    (hmeas : SupMeasurable μ Ω (K.errorTerms hconv z z')) :
      expSup μ Ω (K.errF hconv z z') ≤
          ENNReal.ofReal (Rout / Real.sqrt m) + ENNReal.ofReal (b.Cout / K.lam) *
            ENNReal.ofReal (Rin / Real.sqrt n) ∧
      expSup μ Ω (K.errG hconv z z') ≤
          ENNReal.ofReal (Rout / Real.sqrt m) + ENNReal.ofReal (b.Cin / K.lam) *
            ENNReal.ofReal (Rout / Real.sqrt m)
          + ENNReal.ofReal (b.Cout * b.Cin / K.lam ^ 2) * ENNReal.ofReal (Rin / Real.sqrt n)
          + ENNReal.ofReal (b.Cout / K.lam) * ENNReal.ofReal (Rin / Real.sqrt n)
          + ENNReal.ofReal (b.Cout / K.lam * (1 + 2 * b.Cin / K.lam + b.Cin ^ 2 / K.lam ^ 2)) *
            ENNReal.ofReal (Rin / Real.sqrt n) := by
  have pw := K.pointwise_of_bounds hconv hκ0 b z z'
  exact ⟨thm_4_1_value (K.errorTerms hconv z z') K.lam_pos b.Cout_nonneg hmax hmeas _ pw.1,
    thm_4_1_grad (K.errorTerms hconv z z') K.lam_pos (b.Cin_nonneg hκ0) b.Cout_nonneg hmax hmeas _
      pw.2⟩

/-- **Theorem 4.1 (and E.7) with explicit constants, for i.i.d. samples.** -/
theorem thm_4_1_explicit (hκ0 : 0 ≤ K.κ) {Ω : Set E} (hΩ : IsCompact Ω) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ b : K.LocalBounds Ω, ∀ n m : ℕ, 0 < n → 0 < m →
      expSup (K.sampleMeasure n m) Ω (K.errF hconv (fun s : Smp n, m => s.1) (fun s => s.2)) ≤
          ENNReal.ofReal (b.Rout c / Real.sqrt m) + ENNReal.ofReal (b.Cout / K.lam) *
            ENNReal.ofReal (b.Rin c / Real.sqrt n) ∧
      expSup (K.sampleMeasure n m) Ω (K.errG hconv (fun s : Smp n, m => s.1) (fun s => s.2)) ≤
          ENNReal.ofReal (b.Rout c / Real.sqrt m) + ENNReal.ofReal (b.Cin / K.lam) *
            ENNReal.ofReal (b.Rout c / Real.sqrt m)
          + ENNReal.ofReal (b.Cout * b.Cin / K.lam ^ 2) * ENNReal.ofReal (b.Rin c / Real.sqrt n)
          + ENNReal.ofReal (b.Cout / K.lam) * ENNReal.ofReal (b.Rin c / Real.sqrt n)
          + ENNReal.ofReal (b.Cout / K.lam * (1 + 2 * b.Cin / K.lam + b.Cin ^ 2 / K.lam ^ 2)) *
            ENNReal.ofReal (b.Rin c / Real.sqrt n) := by
  obtain ⟨c, hc, HM⟩ := K.maximalInequalities_explicit hconv hκ0 hΩ
  obtain ⟨_, _, _, _, Hmeas⟩ := K.maximalInequalities_iid hconv hκ0 hΩ
  refine ⟨c, hc, fun b n m hn hm => ?_⟩
  exact K.thm_4_1_of_bounds hconv hκ0 b _ n m _ _ _ _ (HM b n m hn hm) (Hmeas n m hn hm).2

end PopulationKBO

end KBO
