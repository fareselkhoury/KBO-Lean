/-
# Maximal inequalities on a general sample space

Versions of `iid_maximal` for a sample space carrying an i.i.d. sample through a
measure-preserving map (e.g. one factor of the joint sample measure), for Hilbert-valued
families (`lifted_maximal`) and for rank-one operator families (`lifted_maximal_rankOne`, via
the `ℓ²` embedding of `HSEmbed.lean`). Both also give the a.e.-measurability of the suprema.
-/
import KBO.MaxIneq

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace ENNReal NNReal
open MeasureTheory Finset Metric ContinuousLinearMap

namespace KBO

variable {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
variable {S : Type*} [MeasurableSpace S] {μS : Measure S}

/-- Measurability of the supremum of a deviation field (any Banach-valued Lipschitz family). -/
theorem aemeasurable_sup_dev {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {n : ℕ} {π : S → Fin n → Z} (hπ : Measurable π) {C Ω : Set E} (hΩ : Ω ⊆ C) (A : E → Z → F)
    (hAm : ∀ ω, StronglyMeasurable (A ω)) {M L : ℝ} (hM : ∀ ω ∈ C, ∀ z, ‖A ω z‖ ≤ M)
    (hL : ∀ ω ∈ C, ∀ ω' ∈ C, ∀ z, ‖A ω z - A ω' z‖ ≤ L * ‖ω - ω'‖) (hn : 0 < n) :
    AEMeasurable (fun s => ⨆ ω ∈ Ω,
      ENNReal.ofReal ‖(1 / n : ℝ) • ∑ i, A ω (π s i) - ∫ x, A ω x ∂P‖) μS := by
  refine aemeasurable_iSup_ofReal (fun ω => ?_) (fun s => ⟨2 * L, fun θ hθ θ' hθ' => ?_⟩)
  · have hs : StronglyMeasurable (fun z : Fin n → Z => ∑ i, A ω (z i)) :=
      Finset.stronglyMeasurable_fun_sum _ fun i _ => (hAm ω).comp_measurable (measurable_pi_apply i)
    exact (((hs.const_smul (1 / n : ℝ)).sub stronglyMeasurable_const).norm.measurable.comp
      hπ).aemeasurable
  · rw [dist_eq_norm]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have := dev_lipschitz P (integrable_of_bdd (hAm θ) (hM θ (hΩ hθ)))
      (integrable_of_bdd (hAm θ') (hM θ' (hΩ hθ'))) (hL θ (hΩ hθ) θ' (hΩ hθ')) hn (π s)
    linarith

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- **Lifted maximal inequality, Hilbert-valued.** -/
theorem lifted_maximal {n : ℕ} {π : S → Fin n → Z} (hπ : MeasurePreserving π μS (iidMeasure P n))
    (Q : ParamCube E) {Ω : Set E} (hΩ : Ω ⊆ Q.set) (g : E → Z → G)
    (hgm : ∀ ω, StronglyMeasurable (g ω)) {M L : ℝ} (hM0 : 0 ≤ M) (hL0 : 0 ≤ L)
    (hM : ∀ ω ∈ Q.set, ∀ z, ‖g ω z‖ ≤ M)
    (hL : ∀ ω ∈ Q.set, ∀ ω' ∈ Q.set, ∀ z, ‖g ω z - g ω' z‖ ≤ L * ‖ω - ω'‖) (hn : 0 < n) :
    AEMeasurable (fun s => ⨆ ω ∈ Ω,
      ENNReal.ofReal ‖(1 / n : ℝ) • ∑ i, g ω (π s i) - ∫ x, g ω x ∂P‖) μS ∧
    ∫⁻ s, ⨆ ω ∈ Ω, ENNReal.ofReal ‖(1 / n : ℝ) • ∑ i, g ω (π s i) - ∫ x, g ω x ∂P‖ ∂μS ≤
      ENNReal.ofReal (maxConst Q.d * (M + Q.R * (‖Q.e‖ * L)) / Real.sqrt n) := by
  refine ⟨aemeasurable_sup_dev P hπ.measurable hΩ g hgm hM hL hn, ?_⟩
  have hF : AEMeasurable (fun zz : Fin n → Z => ⨆ ω ∈ Ω,
      ENNReal.ofReal ‖(1 / n : ℝ) • ∑ i, g ω (zz i) - ∫ x, g ω x ∂P‖) (iidMeasure P n) :=
    aemeasurable_sup_dev P (π := id) measurable_id hΩ g hgm hM hL hn
  rw [← lintegral_map' (f := fun zz : Fin n → Z => ⨆ ω ∈ Ω,
      ENNReal.ofReal ‖(1 / n : ℝ) • ∑ i, g ω (zz i) - ∫ x, g ω x ∂P‖)
    (by rw [hπ.map_eq]; exact hF) hπ.measurable.aemeasurable, hπ.map_eq]
  simp only [ofReal_norm_eq_enorm]
  exact iid_maximal P Q hΩ g hgm hM0 hL0 hM hL hn

/-- **Lifted maximal inequality for rank-one operator families.** -/
theorem lifted_maximal_rankOne {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {n : ℕ} {π : S → Fin n → Z} (hπ : MeasurePreserving π μS (iidMeasure P n))
    (Q : ParamCube E) {Ω : Set E} (hΩ : Ω ⊆ Q.set) (ℓ : E → Z → V →L[ℝ] ℝ) (w : Z → G)
    (hℓm : ∀ ω, StronglyMeasurable (ℓ ω)) (hwm : StronglyMeasurable w) {Mℓ Lℓ W : ℝ}
    (hMℓ0 : 0 ≤ Mℓ) (hLℓ0 : 0 ≤ Lℓ) (hW0 : 0 ≤ W) (hw : ∀ z, ‖w z‖ ≤ W)
    (hMℓ : ∀ ω ∈ Q.set, ∀ z, ‖ℓ ω z‖ ≤ Mℓ)
    (hLℓ : ∀ ω ∈ Q.set, ∀ ω' ∈ Q.set, ∀ z, ‖ℓ ω z - ℓ ω' z‖ ≤ Lℓ * ‖ω - ω'‖) (hn : 0 < n) :
    AEMeasurable (fun s => ⨆ ω ∈ Ω, ENNReal.ofReal ‖(1 / n : ℝ) •
      ∑ i, (ℓ ω (π s i)).smulRight (w (π s i)) - ∫ x, (ℓ ω x).smulRight (w x) ∂P‖) μS ∧
    ∫⁻ s, ⨆ ω ∈ Ω, ENNReal.ofReal ‖(1 / n : ℝ) •
      ∑ i, (ℓ ω (π s i)).smulRight (w (π s i)) - ∫ x, (ℓ ω x).smulRight (w x) ∂P‖ ∂μS ≤
      ENNReal.ofReal (maxConst Q.d * (Mℓ * W + Q.R * (‖Q.e‖ * (Lℓ * W))) / Real.sqrt n) := by
  set A : E → Z → V →L[ℝ] G := fun ω z => (ℓ ω z).smulRight (w z) with hA
  have hAm : ∀ ω, StronglyMeasurable (A ω) := fun ω =>
    (smulRightL ℝ V G).continuous₂.comp_stronglyMeasurable ((hℓm ω).prodMk hwm)
  have hAM : ∀ ω ∈ Q.set, ∀ z, ‖A ω z‖ ≤ Mℓ * W := fun ω hω z => by
    simp only [hA, norm_smulRight_apply]
    exact mul_le_mul (hMℓ ω hω z) (hw z) (norm_nonneg _) hMℓ0
  have hAL : ∀ ω ∈ Q.set, ∀ ω' ∈ Q.set, ∀ z, ‖A ω z - A ω' z‖ ≤ Lℓ * W * ‖ω - ω'‖ := by
    intro ω hω ω' hω' z
    have e : A ω z - A ω' z = (ℓ ω z - ℓ ω' z).smulRight (w z) := by
      simp only [hA]; ext v; simp [sub_smul]
    rw [e, norm_smulRight_apply]
    calc ‖ℓ ω z - ℓ ω' z‖ * ‖w z‖ ≤ (Lℓ * ‖ω - ω'‖) * W :=
          mul_le_mul (hLℓ ω hω ω' hω' z) (hw z) (norm_nonneg _) (by positivity)
      _ = Lℓ * W * ‖ω - ω'‖ := by ring
  refine ⟨aemeasurable_sup_dev P hπ.measurable hΩ A hAm hAM hAL hn, ?_⟩
  obtain ⟨T, b, -⟩ := exists_hilbertBasis ℝ V
  set g : E → Z → L2 T G := fun ω z => hsEmb b (ℓ ω z) (w z) with hg
  have hgm : ∀ ω, StronglyMeasurable (g ω) := fun ω =>
    (hsEmbL (G := G) b).continuous₂.comp_stronglyMeasurable ((hℓm ω).prodMk hwm)
  have hgM : ∀ ω ∈ Q.set, ∀ z, ‖g ω z‖ ≤ Mℓ * W := fun ω hω z => by
    simp only [hg, norm_hsEmb]
    exact mul_le_mul (hMℓ ω hω z) (hw z) (norm_nonneg _) hMℓ0
  have hgL : ∀ ω ∈ Q.set, ∀ ω' ∈ Q.set, ∀ z, ‖g ω z - g ω' z‖ ≤ Lℓ * W * ‖ω - ω'‖ := by
    intro ω hω ω' hω' z
    have e : g ω z - g ω' z = hsEmb b (ℓ ω z - ℓ ω' z) (w z) := by
      simp only [hg, ← hsEmbL_apply, map_sub, sub_apply]
    rw [e, norm_hsEmb]
    calc ‖ℓ ω z - ℓ ω' z‖ * ‖w z‖ ≤ (Lℓ * ‖ω - ω'‖) * W :=
          mul_le_mul (hLℓ ω hω ω' hω' z) (hw z) (norm_nonneg _) (by positivity)
      _ = Lℓ * W * ‖ω - ω'‖ := by ring
  have key := (lifted_maximal P hπ Q hΩ g hgm (by positivity) (by positivity) hgM hgL hn).2
  refine le_trans (lintegral_mono fun s => iSup₂_le fun ω hω => ?_) (key.trans (le_of_eq ?_))
  · refine le_iSup₂_of_le (f := fun ω _ => ENNReal.ofReal ‖(1 / n : ℝ) • ∑ i, g ω (π s i) -
      ∫ x, g ω x ∂P‖) ω hω (ENNReal.ofReal_le_ofReal ?_)
    exact dev_le_hsEmb P b (integrable_of_bdd (hAm ω) (hAM ω (hΩ hω)))
      (integrable_of_bdd (hgm ω) (hgM ω (hΩ hω))) _ (π s)
  · congr 3

end KBO
