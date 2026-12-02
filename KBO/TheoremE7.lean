/-
# Theorem E.7: the bounds of Theorem 4.1 with the paper's powers of the regularization parameter

`thm_E_7` proves Theorem E.7: the bounds of Theorem 4.1 with the dependence on the
regularization parameter made explicit, as in the paper, with constants that depend only on the
local bounds of Prop. D.4, the kernel bound, the compact set and the dimension. The powers for
the RKHS-valued terms are those of the paper, and the first term has a better power than in the
paper.

* The terms of Prop. E.5 use Prop. F.3.
* The RKHS-valued terms of Prop. E.6 use, as in the paper, a second-moment bound, the identity
  writing the squared deviation as a `U`-statistic (`norm_dev_sq_eq`, the Hilbert-space form of
  Lemma H.3) and the `U`-process bound of Prop. F.4 (`F4_hilbert`).
-/
import KBO.ExplicitConstants
import KBO.PropF4

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace ENNReal NNReal
open MeasureTheory Filter ContinuousLinearMap Metric Finset

universe u uE uH uX uY

namespace KBO

/-! ### The squared deviation as a `U`-statistic (Hilbert-space form of Lemma H.3) -/

section DevSq

variable {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

theorem norm_dev_sq_eq (t : Z → G) (htm : StronglyMeasurable t) {M : ℝ} (hM : ∀ z, ‖t z‖ ≤ M)
    {n : ℕ} (zz : Fin n → Z) :
    ‖(1 / n : ℝ) • ∑ i, t (zz i) - ∫ x, t x ∂P‖ ^ 2 =
      (∫ x, ∫ y, ⟪t x, t y⟫ ∂P ∂P) + (1 / (n : ℝ) ^ 2) * ∑ i, ∑ j, ⟪t (zz i), t (zz j)⟫ -
        (2 / n) * ∑ i, ∫ x, ⟪t x, t (zz i)⟫ ∂P := by
  have hint : Integrable t P := integrable_of_bdd htm hM
  set a := ∫ x, t x ∂P
  have h1 : ∀ x, ∫ y, ⟪t x, t y⟫ ∂P = ⟪t x, a⟫ := fun x => integral_inner hint (t x)
  have h2 : ∫ x, ⟪t x, a⟫ ∂P = ⟪a, a⟫ := by
    simp_rw [real_inner_comm a]; exact integral_inner hint a
  have h3 : ∀ i, ∫ x, ⟪t x, t (zz i)⟫ ∂P = ⟪t (zz i), a⟫ := fun i => by
    simp_rw [real_inner_comm (t (zz i))]; rw [integral_inner hint (t (zz i))]
  simp only [h1, h2, h3]
  rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [inner_smul_left, inner_smul_right, sum_inner, inner_sum, conj_trivial]
  have hc : ∑ x, ∑ i, ⟪t (zz i), t (zz x)⟫ = ∑ i, ∑ j, ⟪t (zz i), t (zz j)⟫ := Finset.sum_comm
  simp only [← Finset.mul_sum, hc]
  ring

end DevSq

/-! ### Prop. F.4 for Hilbert-valued empirical processes -/

section F4

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]

def F4Bound (Ω : Set E) (c : ℝ) : Prop :=
  ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
    (t : E → Z → Z → ℝ), (∀ ω, StronglyMeasurable (Function.uncurry (t ω))) →
    (∀ ω ∈ Ω, ∀ x y, t ω x y = t ω y x) →
    ∀ M L : ℝ, 0 ≤ M → 0 ≤ L → (∀ ω ∈ Ω, ∀ x y, |t ω x y| ≤ M) →
    (∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ x y, |t ω x y - t ω' x y| ≤ L * ‖ω - ω'‖) →
    ∀ n : ℕ, 0 < n →
    ∫⁻ zz, ⨆ ω ∈ Ω, ‖(∫ x, ∫ y, t ω x y ∂P ∂P) +
        (1 / (n : ℝ) ^ 2) * ∑ i, ∑ j, t ω (zz i) (zz j) -
        (2 / n) * ∑ i, ∫ x, t ω x (zz i) ∂P‖ₑ ∂iidMeasure P n ≤
      ENNReal.ofReal (c / n * Real.sqrt (max (M * L * diam Ω) (M ^ 2)))

theorem exists_F4Bound [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : IsCompact Ω) :
    ∃ c : ℝ, 1 ≤ c ∧ F4Bound.{u} Ω c := prop_F_4.{u} hΩ

theorem F4Bound.mono {Ω : Set E} {c c' : ℝ} (h : F4Bound.{u} Ω c) (hc : c ≤ c') :
    F4Bound.{u} Ω c' := by
  intro Z _ P _ t htm hsym M L hM0 hL0 hM hL n hn
  refine (h Z P t htm hsym M L hM0 hL0 hM hL n hn).trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr

noncomputable def f4q (M L D : ℝ) : ℝ := max (M ^ 2 * (2 * M * L) * D) ((M ^ 2) ^ 2)

theorem f4q_nonneg (M L D : ℝ) : 0 ≤ f4q M L D := le_max_of_le_right (by positivity)

theorem f4q_mono {M L M' L' D : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L) (hD : 0 ≤ D) (hMM : M ≤ M')
    (hLL : L ≤ L') : f4q M L D ≤ f4q M' L' D := by
  have hM' : 0 ≤ M' := hM.trans hMM
  have h2 : M ^ 2 ≤ M' ^ 2 := pow_le_pow_left₀ hM hMM 2
  refine max_le_max ?_ (pow_le_pow_left₀ (by positivity) h2 2)
  have h3 : 2 * M * L ≤ 2 * M' * L' := by
    have := mul_le_mul hMM hLL hL hM'; nlinarith
  have := mul_le_mul h2 h3 (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right this hD

variable {Z : Type u} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]

/-- **Prop. F.4 for Hilbert-valued processes.** -/
theorem F4_hilbert {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {Ω : Set E} {c : ℝ} (hc : F4Bound.{u} Ω c) (hc0 : 0 ≤ c) (t : E → Z → G)
    (htm : ∀ ω, StronglyMeasurable (t ω)) {M L : ℝ} (hM0 : 0 ≤ M) (hL0 : 0 ≤ L)
    (hM : ∀ ω ∈ Ω, ∀ z, ‖t ω z‖ ≤ M)
    (hL : ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ z, ‖t ω z - t ω' z‖ ≤ L * ‖ω - ω'‖) {n : ℕ} (hn : 0 < n) :
    ∫⁻ zz, ⨆ ω ∈ Ω, ENNReal.ofReal ‖(1 / n : ℝ) • ∑ i, t ω (zz i) - ∫ x, t ω x ∂P‖
        ∂iidMeasure P n ≤
      ENNReal.ofReal (Real.sqrt (c / n * Real.sqrt (f4q M L (diam Ω)))) := by
  set g : (Fin n → Z) → ℝ≥0∞ := fun zz => ⨆ ω ∈ Ω,
    ENNReal.ofReal ‖(1 / n : ℝ) • ∑ i, t ω (zz i) - ∫ x, t ω x ∂P‖ with hg
  have hgm : AEMeasurable g (iidMeasure P n) :=
    aemeasurable_sup_dev P (π := id) measurable_id subset_rfl t htm hM hL hn
  -- the kernel `⟪t_ω(x), t_ω(y)⟫`
  set s : E → Z → Z → ℝ := fun ω x y => ⟪t ω x, t ω y⟫ with hs
  have hsm : ∀ ω, StronglyMeasurable (Function.uncurry (s ω)) := fun ω =>
    ((htm ω).comp_measurable measurable_fst).inner ((htm ω).comp_measurable measurable_snd)
  have hsym : ∀ ω ∈ Ω, ∀ x y, s ω x y = s ω y x := fun ω _ x y => real_inner_comm _ _
  have hsM : ∀ ω ∈ Ω, ∀ x y, |s ω x y| ≤ M ^ 2 := fun ω hω x y => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [sq]; exact mul_le_mul (hM ω hω x) (hM ω hω y) (norm_nonneg _) hM0
  have hsL : ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ x y, |s ω x y - s ω' x y| ≤ 2 * M * L * ‖ω - ω'‖ := by
    intro ω hω ω' hω' x y
    have e : s ω x y - s ω' x y = ⟪t ω x - t ω' x, t ω y⟫ + ⟪t ω' x, t ω y - t ω' y⟫ := by
      simp only [hs, inner_sub_left, inner_sub_right]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have a1 := (abs_real_inner_le_norm (t ω x - t ω' x) (t ω y)).trans
      (mul_le_mul (hL ω hω ω' hω' x) (hM ω hω y) (norm_nonneg _) (by positivity))
    have a2 := (abs_real_inner_le_norm (t ω' x) (t ω y - t ω' y)).trans
      (mul_le_mul (hM ω' hω' x) (hL ω hω ω' hω' y) (norm_nonneg _) hM0)
    nlinarith
  have hU := hc Z P s hsm hsym (M ^ 2) (2 * M * L) (by positivity) (by positivity) hsM hsL n hn
  -- `g² ≤ sup |τ|`
  have hg2 : ∀ zz, g zz ^ (2 : ℝ) ≤ ⨆ ω ∈ Ω, ‖(∫ x, ∫ y, s ω x y ∂P ∂P) +
      (1 / (n : ℝ) ^ 2) * ∑ i, ∑ j, s ω (zz i) (zz j) - (2 / n) * ∑ i, ∫ x, s ω x (zz i) ∂P‖ₑ := by
    intro zz
    simp only [hg]
    rw [iSup_rpow_eq _ two_pos]
    refine iSup_mono fun ω => ?_
    by_cases hω : ω ∈ Ω
    swap
    · simp [iSup_neg hω, ENNReal.zero_rpow_of_pos two_pos]
    rw [iSup_pos hω, iSup_pos hω]
    rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two,
      norm_dev_sq_eq P (t ω) (htm ω) (hM ω hω) zz, Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self _)
  have h12 := Lr_le_Lp hgm (r := 1) (p := 2) one_pos one_lt_two
  simp only [ENNReal.rpow_one, div_one] at h12
  refine h12.trans ?_
  calc (∫⁻ zz, g zz ^ (2 : ℝ) ∂iidMeasure P n) ^ (1 / (2 : ℝ))
      ≤ (ENNReal.ofReal (c / n * Real.sqrt (max (M ^ 2 * (2 * M * L) * diam Ω) ((M ^ 2) ^ 2))))
          ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow ((lintegral_mono hg2).trans hU) (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt (c / n * Real.sqrt (f4q M L (diam Ω)))) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
        rfl

variable {S : Type*} [MeasurableSpace S] {μS : Measure S}

theorem lifted_F4 {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    {Ω : Set E} {c : ℝ} (hc : F4Bound.{u} Ω c) (hc0 : 0 ≤ c) {n : ℕ}
    {π : S → Fin n → Z} (hπ : MeasurePreserving π μS (iidMeasure P n)) (t : E → Z → G)
    (htm : ∀ ω, StronglyMeasurable (t ω)) {M L : ℝ} (hM0 : 0 ≤ M) (hL0 : 0 ≤ L)
    (hM : ∀ ω ∈ Ω, ∀ z, ‖t ω z‖ ≤ M)
    (hL : ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ z, ‖t ω z - t ω' z‖ ≤ L * ‖ω - ω'‖) (hn : 0 < n) :
    ∫⁻ s, ⨆ ω ∈ Ω, ENNReal.ofReal ‖(1 / n : ℝ) • ∑ i, t ω (π s i) - ∫ x, t ω x ∂P‖ ∂μS ≤
      ENNReal.ofReal (Real.sqrt (c / n * Real.sqrt (f4q M L (diam Ω)))) := by
  have hF : AEMeasurable (fun zz : Fin n → Z => ⨆ ω ∈ Ω,
      ENNReal.ofReal ‖(1 / n : ℝ) • ∑ i, t ω (zz i) - ∫ x, t ω x ∂P‖) (iidMeasure P n) :=
    aemeasurable_sup_dev P (π := id) measurable_id subset_rfl t htm hM hL hn
  rw [← lintegral_map' (f := fun zz : Fin n → Z => ⨆ ω ∈ Ω,
      ENNReal.ofReal ‖(1 / n : ℝ) • ∑ i, t ω (zz i) - ∫ x, t ω x ∂P‖)
    (by rw [hπ.map_eq]; exact hF) hπ.measurable.aemeasurable, hπ.map_eq]
  exact F4_hilbert P hc hc0 t htm hM0 hL0 hM hL hn

theorem lifted_F4_rankOne {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] {ι : Type*} (bs : HilbertBasis ι ℝ V)
    {Ω : Set E} {c : ℝ} (hc : F4Bound.{u} Ω c) (hc0 : 0 ≤ c) {n : ℕ}
    {π : S → Fin n → Z} (hπ : MeasurePreserving π μS (iidMeasure P n))
    (ℓ : E → Z → V →L[ℝ] ℝ) (w : Z → G)
    (hℓm : ∀ ω, StronglyMeasurable (ℓ ω)) (hwm : StronglyMeasurable w) {Mℓ Lℓ W : ℝ}
    (hMℓ0 : 0 ≤ Mℓ) (hLℓ0 : 0 ≤ Lℓ) (hW0 : 0 ≤ W) (hw : ∀ z, ‖w z‖ ≤ W)
    (hMℓ : ∀ ω ∈ Ω, ∀ z, ‖ℓ ω z‖ ≤ Mℓ)
    (hLℓ : ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ z, ‖ℓ ω z - ℓ ω' z‖ ≤ Lℓ * ‖ω - ω'‖) (hn : 0 < n) :
    ∫⁻ s, ⨆ ω ∈ Ω, ENNReal.ofReal ‖(1 / n : ℝ) •
      ∑ i, (ℓ ω (π s i)).smulRight (w (π s i)) - ∫ x, (ℓ ω x).smulRight (w x) ∂P‖ ∂μS ≤
      ENNReal.ofReal (Real.sqrt (c / n * Real.sqrt (f4q (Mℓ * W) (Lℓ * W) (diam Ω)))) := by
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
  have key := lifted_F4 P hc hc0 hπ g hgm (by positivity) (by positivity) hgM hgL hn
  refine le_trans (lintegral_mono fun s => iSup₂_le fun ω hω => ?_) key
  refine le_iSup₂_of_le (f := fun ω _ => ENNReal.ofReal ‖(1 / n : ℝ) • ∑ i, g ω (π s i) -
    ∫ x, g ω x ∂P‖) ω hω (ENNReal.ofReal_le_ofReal ?_)
  exact dev_le_hsEmb P bs (integrable_of_bdd (hAm ω) (hAM ω hω))
    (integrable_of_bdd (hgm ω) (hgM ω hω)) _ (π s)

end F4

/-! ### Abstract assembly (Prop. E.4 + per-term bounds) -/

section Assembly

variable {S Θ : Type*} [MeasurableSpace S] {μ : Measure S} {Ω : Set Θ}

theorem expSup_value_le_terms (T : ErrorTerms S Θ) {lam Cout : ℝ} (hlam : 0 < lam)
    (hCout : 0 ≤ Cout) (hmeas : SupMeasurable μ Ω T) (errF : S → Θ → ℝ)
    (hpt : ∀ s, ∀ ω ∈ Ω, errF s ω ≤ T.δout s ω + Cout / lam * T.dh_δin s ω) :
    expSup μ Ω errF ≤ expSup μ Ω T.δout + ENNReal.ofReal (Cout / lam) * expSup μ Ω T.dh_δin := by
  have hc : 0 ≤ Cout / lam := div_nonneg hCout hlam.le
  calc expSup μ Ω errF
      ≤ ∫⁻ s, (⨆ ω ∈ Ω, ENNReal.ofReal (T.δout s ω)) +
          ENNReal.ofReal (Cout / lam) * ⨆ ω ∈ Ω, ENNReal.ofReal (T.dh_δin s ω) ∂μ := by
        refine lintegral_mono fun s => (iSup_ofReal_mono (hpt s)).trans ?_
        exact (iSup_ofReal_add_le _ _).trans (add_le_add_left (iSup_ofReal_const_mul hc _) _)
    _ = expSup μ Ω T.δout + ENNReal.ofReal (Cout / lam) * expSup μ Ω T.dh_δin := by
        rw [lintegral_add_left' hmeas.δout, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl

theorem expSup_grad_le_terms (T : ErrorTerms S Θ) {lam Cin Cout : ℝ}
    (hlam : 0 < lam) (hCin : 0 ≤ Cin) (hCout : 0 ≤ Cout) (hmeas : SupMeasurable μ Ω T)
    (errG : S → Θ → ℝ)
    (hpt : ∀ s, ∀ ω ∈ Ω, errG s ω ≤ T.dω_δout s ω + Cin / lam * T.dh_δout s ω
      + Cout * Cin / lam ^ 2 * T.dh2_δin s ω + Cout / lam * T.dωh_δin s ω
      + Cout / lam * (1 + 2 * Cin / lam + Cin ^ 2 / lam ^ 2) * T.dh_δin s ω) :
    expSup μ Ω errG ≤ expSup μ Ω T.dω_δout + ENNReal.ofReal (Cin / lam) * expSup μ Ω T.dh_δout
        + ENNReal.ofReal (Cout * Cin / lam ^ 2) * expSup μ Ω T.dh2_δin
        + ENNReal.ofReal (Cout / lam) * expSup μ Ω T.dωh_δin
        + ENNReal.ofReal (Cout / lam * (1 + 2 * Cin / lam + Cin ^ 2 / lam ^ 2)) *
          expSup μ Ω T.dh_δin := by
  set c1 := Cin / lam
  set c2 := Cout * Cin / lam ^ 2
  set c3 := Cout / lam
  set c4 := Cout / lam * (1 + 2 * Cin / lam + Cin ^ 2 / lam ^ 2)
  have h1 : 0 ≤ c1 := by positivity
  have h2 : 0 ≤ c2 := by positivity
  have h3 : 0 ≤ c3 := by positivity
  have h4 : 0 ≤ c4 := by positivity
  set sup := fun (f : S → Θ → ℝ) (s : S) => ⨆ ω ∈ Ω, ENNReal.ofReal (f s ω)
  have hpt' : ∀ s, sup errG s ≤ sup T.dω_δout s + ENNReal.ofReal c1 * sup T.dh_δout s
      + ENNReal.ofReal c2 * sup T.dh2_δin s + ENNReal.ofReal c3 * sup T.dωh_δin s
      + ENNReal.ofReal c4 * sup T.dh_δin s := by
    intro s
    refine (iSup_ofReal_mono (hpt s)).trans ?_
    refine (iSup_ofReal_add_le _ _).trans (add_le_add ?_ (iSup_ofReal_const_mul h4 _))
    refine (iSup_ofReal_add_le _ _).trans (add_le_add ?_ (iSup_ofReal_const_mul h3 _))
    refine (iSup_ofReal_add_le _ _).trans (add_le_add ?_ (iSup_ofReal_const_mul h2 _))
    exact (iSup_ofReal_add_le _ _).trans (add_le_add le_rfl (iSup_ofReal_const_mul h1 _))
  have hm1 : AEMeasurable (fun s => sup T.dω_δout s + ENNReal.ofReal c1 * sup T.dh_δout s
      + ENNReal.ofReal c2 * sup T.dh2_δin s + ENNReal.ofReal c3 * sup T.dωh_δin s) μ :=
    ((hmeas.dω_δout.add (hmeas.dh_δout.const_mul _)).add (hmeas.dh2_δin.const_mul _)).add
      (hmeas.dωh_δin.const_mul _)
  have hm2 : AEMeasurable (fun s => sup T.dω_δout s + ENNReal.ofReal c1 * sup T.dh_δout s
      + ENNReal.ofReal c2 * sup T.dh2_δin s) μ :=
    (hmeas.dω_δout.add (hmeas.dh_δout.const_mul _)).add (hmeas.dh2_δin.const_mul _)
  have hm3 : AEMeasurable (fun s => sup T.dω_δout s + ENNReal.ofReal c1 * sup T.dh_δout s) μ :=
    hmeas.dω_δout.add (hmeas.dh_δout.const_mul _)
  calc expSup μ Ω errG ≤ ∫⁻ s, (sup T.dω_δout s + ENNReal.ofReal c1 * sup T.dh_δout s
      + ENNReal.ofReal c2 * sup T.dh2_δin s + ENNReal.ofReal c3 * sup T.dωh_δin s
      + ENNReal.ofReal c4 * sup T.dh_δin s) ∂μ := lintegral_mono hpt'
    _ = _ := by
        rw [lintegral_add_left' hm1, lintegral_add_left' hm2, lintegral_add_left' hm3,
          lintegral_add_left' hmeas.dω_δout]
        simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl

end Assembly

/-! ### Powers of the regularization parameter -/

theorem lam_max_le {lam Lam X X' Y : ℝ} (hlam : 0 < lam) (hL : lam ≤ Lam) (hY : 0 ≤ Y)
    (hX : lam * X ≤ X') :
    Real.sqrt (max X Y) ≤ Real.sqrt (max X' (Lam * Y)) / Real.sqrt lam := by
  have hs : 0 < Real.sqrt lam := Real.sqrt_pos.2 hlam
  rw [le_div_iff₀ hs, ← Real.sqrt_mul (le_max_of_le_right hY)]
  refine Real.sqrt_le_sqrt ?_
  rw [max_mul_of_nonneg _ _ hlam.le]
  refine max_le_max (by linarith) ?_
  rw [mul_comm]; exact mul_le_mul_of_nonneg_right hL hY

theorem f3_lam {M L L' D lam : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D) (h : lam * L ≤ L') :
    lam * (M * L * D) ≤ M * L' * D := by
  calc lam * (M * L * D) = (M * D) * (lam * L) := by ring
    _ ≤ (M * D) * L' := mul_le_mul_of_nonneg_left h (by positivity)
    _ = M * L' * D := by ring

theorem f4_lam {M L L' D lam : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D) (h : lam * L ≤ L') :
    lam * (M ^ 2 * (2 * M * L) * D) ≤ M ^ 2 * (2 * M * L') * D := by
  calc lam * (M ^ 2 * (2 * M * L) * D) = (M ^ 2 * (2 * M) * D) * (lam * L) := by ring
    _ ≤ (M ^ 2 * (2 * M) * D) * L' := mul_le_mul_of_nonneg_left h (by positivity)
    _ = M ^ 2 * (2 * M * L') * D := by ring

theorem f3_conv {c S X' lam : ℝ} {m : ℕ} (hc : 0 ≤ c) (h : S ≤ Real.sqrt X' / Real.sqrt lam) :
    c / Real.sqrt m * S ≤ c * Real.sqrt X' / (Real.sqrt lam * Real.sqrt m) := by
  calc c / Real.sqrt m * S ≤ c / Real.sqrt m * (Real.sqrt X' / Real.sqrt lam) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = c * Real.sqrt X' / (Real.sqrt lam * Real.sqrt m) := by ring

theorem rpow_quarter_sq {lam : ℝ} (hlam : 0 ≤ lam) : (lam ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt lam := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hlam]; norm_num

theorem f4_conv {c S S' lam : ℝ} {n : ℕ} (hc : 0 ≤ c) (hlam : 0 < lam)
    (h : S ≤ S' / Real.sqrt lam) :
    Real.sqrt (c / n * S) ≤ Real.sqrt (c * S') / (lam ^ (1 / 4 : ℝ) * Real.sqrt n) := by
  have hq : 0 ≤ lam ^ (1 / 4 : ℝ) := Real.rpow_nonneg hlam.le _
  have e : c / n * (S' / Real.sqrt lam) = c * S' / (lam ^ (1 / 4 : ℝ) * Real.sqrt n) ^ 2 := by
    rw [mul_pow, rpow_quarter_sq hlam.le, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  calc Real.sqrt (c / n * S) ≤ Real.sqrt (c / n * (S' / Real.sqrt lam)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h (by positivity))
    _ = Real.sqrt (c * S') / (lam ^ (1 / 4 : ℝ) * Real.sqrt n) := by
        rw [e, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]

theorem lam_lip_le {k a A f s w lam Lam q : ℝ} (hk0 : 0 ≤ k) (hk : k ≤ 2) (ha : 0 ≤ a)
    (haA : a ≤ A) (hs : 0 ≤ s) (hsw : s ≤ w) (hf : lam * f = lam + q) (hlL : lam ≤ Lam)
    (hq : 0 ≤ q) (hlam : 0 ≤ lam) : lam * (k * a * f * s) ≤ 2 * ((Lam + q) * A) * w := by
  have e : lam * (k * a * f * s) = k * a * (lam + q) * s := by rw [← hf]; ring
  rw [e]
  have h1 := PopulationKBO.lip_le_aux hk0 hk ha haA (f := Lam + q) (by linarith) hs hsw
  have h2 : k * a * (lam + q) * s ≤ k * a * (Lam + q) * s := by
    have : 0 ≤ k * a := mul_nonneg hk0 ha
    gcongr
  linarith [h1, h2, show 2 * A * (Lam + q) * w = 2 * ((Lam + q) * A) * w by ring]

/-! ### Theorem E.7 -/

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X : Type uX} {Y : Type uY} [MeasurableSpace X]
variable [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y]

namespace PopulationKBO

namespace LocalBounds

variable {K : PopulationKBO E H X Y} {Ω : Set E} (b : K.LocalBounds Ω)

noncomputable def LipOut (Λ : ℝ) : ℝ := (Λ + K.κ * b.Min) * max b.Mout b.Mbout
noncomputable def LipIn (Λ : ℝ) : ℝ := (Λ + K.κ * b.Min) * max b.Min b.Mbin
noncomputable def LoΛ (Λ : ℝ) : ℝ := 2 * b.LipOut Λ * max 1 (Real.sqrt K.κ)
noncomputable def LiΛ (Λ : ℝ) : ℝ := 2 * b.LipIn Λ * max (Real.sqrt K.κ) K.κ
noncomputable def A5 (c Λ : ℝ) : ℝ :=
  c * Real.sqrt (max (b.Mo * b.LoΛ Λ * diam Ω) (Λ * b.Mo ^ 2))
noncomputable def A6out (c Λ : ℝ) : ℝ :=
  Real.sqrt (c * Real.sqrt (max (b.Mo ^ 2 * (2 * b.Mo * b.LoΛ Λ) * diam Ω) (Λ * (b.Mo ^ 2) ^ 2)))
noncomputable def A6in (c Λ : ℝ) : ℝ :=
  Real.sqrt (c * Real.sqrt (max (b.Mi ^ 2 * (2 * b.Mi * b.LiΛ Λ) * diam Ω) (Λ * (b.Mi ^ 2) ^ 2)))

end LocalBounds

variable (K : PopulationKBO E H X Y) [ProperSpace E] [CompleteSpace H]
variable (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y))

local notation "Smp" n "," m => (Fin n → X × Y) × (Fin m → X × Y)

set_option maxHeartbeats 8000000 in
/-- **Theorem E.7.** -/
theorem thm_E_7 (hκ0 : 0 ≤ K.κ) {Ω : Set E} (hΩ : IsCompact Ω) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ Λ : ℝ, K.lam ≤ Λ → ∀ b : K.LocalBounds Ω, ∀ n m : ℕ, 0 < n → 0 < m →
      expSup (K.sampleMeasure n m) Ω (K.errF hconv (fun s : Smp n, m => s.1) (fun s => s.2)) ≤
          ENNReal.ofReal (b.A5 c Λ / (Real.sqrt K.lam * Real.sqrt m)) +
          ENNReal.ofReal (b.Cout / K.lam) *
            ENNReal.ofReal (b.A6in c Λ / (K.lam ^ (1 / 4 : ℝ) * Real.sqrt n)) ∧
      expSup (K.sampleMeasure n m) Ω (K.errG hconv (fun s : Smp n, m => s.1) (fun s => s.2)) ≤
          ENNReal.ofReal (b.A5 c Λ / (Real.sqrt K.lam * Real.sqrt m)) +
          ENNReal.ofReal (b.Cin / K.lam) *
            ENNReal.ofReal (b.A6out c Λ / (K.lam ^ (1 / 4 : ℝ) * Real.sqrt m))
          + ENNReal.ofReal (b.Cout * b.Cin / K.lam ^ 2) *
            ENNReal.ofReal (b.A6in c Λ / (K.lam ^ (1 / 4 : ℝ) * Real.sqrt n))
          + ENNReal.ofReal (b.Cout / K.lam) *
            ENNReal.ofReal (b.A6in c Λ / (K.lam ^ (1 / 4 : ℝ) * Real.sqrt n))
          + ENNReal.ofReal (b.Cout / K.lam * (1 + 2 * b.Cin / K.lam + b.Cin ^ 2 / K.lam ^ 2)) *
            ENNReal.ofReal (b.A6in c Λ / (K.lam ^ (1 / 4 : ℝ) * Real.sqrt n)) := by
  haveI : FiniteDimensional ℝ E :=
    FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one (isCompact_closedBall 0 1)
  obtain ⟨TE, bE, -⟩ := exists_hilbertBasis ℝ E
  obtain ⟨TH, bH, -⟩ := exists_hilbertBasis ℝ H
  obtain ⟨c1, hc1, F1⟩ := exists_F3Bound.{max uX uY, 0} hΩ
  obtain ⟨c3, hc3, F3⟩ := exists_F3Bound.{max uX uY, uE} hΩ
  obtain ⟨c4, hc4, F4⟩ := exists_F4Bound.{max uX uY} hΩ
  set c := max c1 (max c3 c4)
  have hc1c : c1 ≤ c := le_max_left _ _
  have hc3c : c3 ≤ c := le_max_of_le_right (le_max_left _ _)
  have hc4c : c4 ≤ c := le_max_of_le_right (le_max_right _ _)
  have hc0 : 0 ≤ c := zero_le_one.trans (hc1.trans hc1c)
  replace F1 := F1.mono hc1c
  replace F3 := F3.mono hc3c
  replace F4 := F4.mono hc4c
  obtain ⟨_, _, _, _, Hmeas⟩ := K.maximalInequalities_iid hconv hκ0 hΩ
  refine ⟨c, hc1.trans hc1c, fun Λ hΛ b n m hn hm => ?_⟩
  have hlam := K.lam_pos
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
  have hLv0 : 0 ≤ Lv := mul_nonneg hsκ (div_nonneg (mul_nonneg b.Min_nonneg hsκ) hlam.le)
  have hf0 : 0 ≤ 1 + Lv := by linarith
  have hlf : K.lam * (1 + Lv) = K.lam + K.κ * b.Min := by
    simp only [Lv]; rw [← hss]; field_simp; ring
  have hq : 0 ≤ K.κ * b.Min := mul_nonneg hκ0 b.Min_nonneg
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
  have hMo : 0 ≤ b.Mo := mul_nonneg hMo0 (le_max_of_le_left zero_le_one)
  have hMi : 0 ≤ b.Mi := mul_nonneg hMi0 (le_max_of_le_left hsκ)
  -- `λ ×` the per-term Lipschitz constants are bounded by `LoΛ`, `LiΛ`
  have hLo : ∀ {k a s : ℝ}, 0 ≤ k → k ≤ 2 → 0 ≤ a → a ≤ max b.Mout b.Mbout → 0 ≤ s →
      s ≤ max 1 sκ → K.lam * (k * a * (1 + Lv) * s) ≤ b.LoΛ Λ := fun hk0 hk ha haA hs hsw => by
    rw [LocalBounds.LoΛ, LocalBounds.LipOut]
    exact lam_lip_le hk0 hk ha haA hs hsw hlf hΛ hq hlam.le
  have hLi : ∀ {k a s : ℝ}, 0 ≤ k → k ≤ 2 → 0 ≤ a → a ≤ max b.Min b.Mbin → 0 ≤ s →
      s ≤ max sκ K.κ → K.lam * (k * a * (1 + Lv) * s) ≤ b.LiΛ Λ := fun hk0 hk ha haA hs hsw => by
    rw [LocalBounds.LiΛ, LocalBounds.LipIn]
    exact lam_lip_le hk0 hk ha haA hs hsw hlf hΛ hq hlam.le
  have hMo1 : b.Mout * 1 ≤ b.Mo := mul_le_mul_of_nonneg_left (le_max_left _ _) hMo0
  have hMo1' : b.Mout ≤ b.Mo := le_mul_of_one_le_right hMo0 (le_max_left _ _)
  have hMos : b.Mout * sκ ≤ b.Mo := mul_le_mul_of_nonneg_left (le_max_right _ _) hMo0
  have hMis : b.Min * sκ ≤ b.Mi := mul_le_mul_of_nonneg_left (le_max_left _ _) hMi0
  have hMik : b.Min * sκ * sκ ≤ b.Mi := by
    rw [mul_assoc, hss]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) hMi0
  -- generic conversions
  have conv5 : ∀ {M L : ℝ} {k : ℕ}, 0 ≤ M → 0 ≤ L → M ≤ b.Mo → K.lam * L ≤ b.LoΛ Λ →
      c / Real.sqrt k * Real.sqrt (max (M * L * diam Ω) (M ^ 2)) ≤
        b.A5 c Λ / (Real.sqrt K.lam * Real.sqrt k) := fun hM hL hMM hLL => by
    rw [LocalBounds.A5]
    refine f3_conv hc0 ((sqrt_max_mono hM hL hD0 hMM le_rfl).trans ?_)
    exact lam_max_le hlam hΛ (sq_nonneg _) (f3_lam hMo hD0 hLL)
  have conv6o : ∀ {M L : ℝ} {k : ℕ}, 0 ≤ M → 0 ≤ L → M ≤ b.Mo → K.lam * L ≤ b.LoΛ Λ →
      Real.sqrt (c / k * Real.sqrt (f4q M L (diam Ω))) ≤
        b.A6out c Λ / (K.lam ^ (1 / 4 : ℝ) * Real.sqrt k) := fun hM hL hMM hLL => by
    rw [LocalBounds.A6out]
    refine f4_conv hc0 hlam ((Real.sqrt_le_sqrt (f4q_mono hM hL hD0 hMM le_rfl)).trans ?_)
    exact lam_max_le hlam hΛ (by positivity) (f4_lam hMo hD0 hLL)
  have conv6i : ∀ {M L : ℝ} {k : ℕ}, 0 ≤ M → 0 ≤ L → M ≤ b.Mi → K.lam * L ≤ b.LiΛ Λ →
      Real.sqrt (c / k * Real.sqrt (f4q M L (diam Ω))) ≤
        b.A6in c Λ / (K.lam ^ (1 / 4 : ℝ) * Real.sqrt k) := fun hM hL hMM hLL => by
    rw [LocalBounds.A6in]
    refine f4_conv hc0 hlam ((Real.sqrt_le_sqrt (f4q_mono hM hL hD0 hMM le_rfl)).trans ?_)
    exact lam_max_le hlam hΛ (by positivity) (f4_lam hMi hD0 hLL)
  have E1 := K.errorTerms_δout_eq hconv (fun s : Smp n, m => s.1) (fun s => s.2)
  have E2 := K.errorTerms_dω_δout_eq hconv (fun s : Smp n, m => s.1) (fun s => s.2)
  have E3 := K.errorTerms_dh_δout_eq hconv (fun s : Smp n, m => s.1) (fun s => s.2)
  have E4 := K.errorTerms_dh_δin_eq hconv (fun s : Smp n, m => s.1) (fun s => s.2)
  have E5 := K.errorTerms_dh2_δin_eq hconv (fun s : Smp n, m => s.1) (fun s => s.2)
  have E6 := K.errorTerms_dωh_δin_eq hconv (fun s : Smp n, m => s.1) (fun s => s.2)
  set T := K.errorTerms hconv (fun s : Smp n, m => s.1) (fun s => s.2)
  set μ := K.sampleMeasure n m
  -- (1) `δ_out` (Prop. E.5)
  have a1 : expSup μ Ω T.δout ≤
      ENNReal.ofReal (b.A5 c Λ / (Real.sqrt K.lam * Real.sqrt m)) := by
    unfold expSup; simp only [T, E1]
    refine (lifted_F3 K.Q F1 hπ2
      (fun ω (z : X × Y) => K.ℓout.f ω ⟪K.φ z.1, K.hstar hconv ω⟫ z.2)
      (fun ω => stronglyMeasurable_comp_eval K.φ K.φ_meas (cont_slice2 K.ℓout.cont_f ω) _)
      (L := (b.Mout + b.Mout) * (1 + Lv)) hMo0 (by positivity)
      (fun ω hω z => cb1.1 ω (hΩC hω) z.1 z.2)
      (fun ω hω ω' hω' z => cb1.2 ω (hΩC hω) ω' (hΩC hω') z.1 z.2) hm).trans ?_
    refine ENNReal.ofReal_le_ofReal (conv5 hMo0 (by positivity) hMo1' ?_)
    calc K.lam * ((b.Mout + b.Mout) * (1 + Lv)) = K.lam * (2 * b.Mout * (1 + Lv) * 1) := by ring
      _ ≤ b.LoΛ Λ := hLo (by norm_num) le_rfl hMo0 (le_max_left _ _) zero_le_one (le_max_left _ _)
  -- (2) `∂_ω δ_out` (Prop. E.5)
  have a2 : expSup μ Ω T.dω_δout ≤
      ENNReal.ofReal (b.A5 c Λ / (Real.sqrt K.lam * Real.sqrt m)) := by
    unfold expSup; simp only [T, E2]
    refine (lifted_F3_rankOne K.Q bE F3 hπ2
      (fun ω (z : X × Y) => K.ℓout.dω ω ⟪K.φ z.1, K.hstar hconv ω⟫ z.2) (fun _ => (1 : ℝ))
      (fun ω => stronglyMeasurable_comp_eval K.φ K.φ_meas (cont_slice2 K.ℓout.cont_dω ω) _)
      stronglyMeasurable_const (Lℓ := b.Mbout * (1 + Lv)) hMo0 (by positivity) zero_le_one
      (fun _ => by simp)
      (fun ω hω z => cb2.1 ω (hΩC hω) z.1 z.2)
      (fun ω hω ω' hω' z => cb2.2 ω (hΩC hω) ω' (hΩC hω') z.1 z.2) hm).trans ?_
    refine ENNReal.ofReal_le_ofReal (conv5 (by positivity) (by positivity) hMo1 ?_)
    calc K.lam * (b.Mbout * (1 + Lv) * 1) = K.lam * (1 * b.Mbout * (1 + Lv) * 1) := by ring
      _ ≤ b.LoΛ Λ := hLo zero_le_one (by norm_num) hMbo0 (le_max_right _ _) zero_le_one
          (le_max_left _ _)
  -- (3) `∂_h δ_out` (Prop. E.6)
  have a3 : expSup μ Ω T.dh_δout ≤
      ENNReal.ofReal (b.A6out c Λ / (K.lam ^ (1 / 4 : ℝ) * Real.sqrt m)) := by
    unfold expSup; simp only [T, E3]
    refine (lifted_F4 K.Q F4 hc0 hπ2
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
    refine ENNReal.ofReal_le_ofReal (conv6o (by positivity) (by positivity) hMos ?_)
    calc K.lam * (b.Mbout * (1 + Lv) * sκ) = K.lam * (1 * b.Mbout * (1 + Lv) * sκ) := by ring
      _ ≤ b.LoΛ Λ := hLo zero_le_one (by norm_num) hMbo0 (le_max_right _ _) hsκ (le_max_right _ _)
  -- (4) `∂_h δ_in` (Prop. E.6)
  have a4 : expSup μ Ω T.dh_δin ≤
      ENNReal.ofReal (b.A6in c Λ / (K.lam ^ (1 / 4 : ℝ) * Real.sqrt n)) := by
    unfold expSup; simp only [T, E4]
    refine (lifted_F4 K.P F4 hc0 hπ1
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
    refine ENNReal.ofReal_le_ofReal (conv6i (by positivity) (by positivity) hMis ?_)
    calc K.lam * ((b.Min + b.Min) * (1 + Lv) * sκ) = K.lam * (2 * b.Min * (1 + Lv) * sκ) := by
          ring
      _ ≤ b.LiΛ Λ := hLi (by norm_num) le_rfl hMi0 (le_max_left _ _) hsκ (le_max_left _ _)
  -- (5) `∂²_h δ_in` (Prop. E.6)
  have a5 : expSup μ Ω T.dh2_δin ≤
      ENNReal.ofReal (b.A6in c Λ / (K.lam ^ (1 / 4 : ℝ) * Real.sqrt n)) := by
    unfold expSup; simp only [T, E5]
    have hi : StronglyMeasurable fun z : X × Y => innerSL ℝ (K.φ z.1) :=
      (innerSL ℝ (E := H)).continuous.comp_stronglyMeasurable hwm
    refine (lifted_F4_rankOne K.P bH F4 hc0 hπ1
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
    refine ENNReal.ofReal_le_ofReal (conv6i (by positivity) (by positivity) hMik ?_)
    calc K.lam * (b.Mbin * (1 + Lv) * sκ * sκ) = K.lam * (1 * b.Mbin * (1 + Lv) * K.κ) := by
          rw [← hss]; ring
      _ ≤ b.LiΛ Λ := hLi zero_le_one (by norm_num) hMbi0 (le_max_right _ _) hκ0 (le_max_right _ _)
  -- (6) `∂²_{ω,h} δ_in` (Prop. E.6)
  have a6 : expSup μ Ω T.dωh_δin ≤
      ENNReal.ofReal (b.A6in c Λ / (K.lam ^ (1 / 4 : ℝ) * Real.sqrt n)) := by
    unfold expSup; simp only [T, E6]
    refine (lifted_F4_rankOne K.P bE F4 hc0 hπ1
      (fun ω (z : X × Y) => K.ℓin.dωv ω ⟪K.φ z.1, K.hstar hconv ω⟫ z.2) (fun z : X × Y => K.φ z.1)
      (fun ω => stronglyMeasurable_comp_eval K.φ K.φ_meas (cont_slice2 K.ℓin.cont_dωv ω) _)
      hwm (Lℓ := b.Mbin * (1 + Lv)) hMi0 (by positivity) hsκ hw
      (fun ω hω z => cb6.1 ω (hΩC hω) z.1 z.2)
      (fun ω hω ω' hω' z => cb6.2 ω (hΩC hω) ω' (hΩC hω') z.1 z.2) hn).trans ?_
    refine ENNReal.ofReal_le_ofReal (conv6i (by positivity) (by positivity) hMis ?_)
    calc K.lam * (b.Mbin * (1 + Lv) * sκ) = K.lam * (1 * b.Mbin * (1 + Lv) * sκ) := by ring
      _ ≤ b.LiΛ Λ := hLi zero_le_one (by norm_num) hMbi0 (le_max_right _ _) hsκ (le_max_left _ _)
  -- assemble with Prop. E.4
  have pw := K.pointwise_of_bounds hconv hκ0 b (fun s : Smp n, m => s.1) (fun s => s.2)
  have hmeas := (Hmeas n m hn hm).2
  refine ⟨(expSup_value_le_terms T hlam b.Cout_nonneg hmeas _ pw.1).trans ?_,
    (expSup_grad_le_terms T hlam (b.Cin_nonneg hκ0) b.Cout_nonneg hmeas _ pw.2).trans ?_⟩
  · gcongr
  · gcongr

end PopulationKBO

end KBO
