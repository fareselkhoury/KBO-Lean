/-
# Lemma H.3: the Hilbert–Schmidt norm of the Hessian deviation

The squared Hilbert–Schmidt norm of the difference between the population and empirical
Hessian-type operators equals the combination of kernel double sums and integrals stated in
Lemma H.3 (`lemma_H_3`), for any Hilbert basis of the RKHS. The proof goes through the `ℓ²`
embedding of `HSEmbed.lean`, where inner products of rank-one operators are squared kernel
values (`inner_hsEmb_rankOne`).
-/
import KBO.HSEmbed

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace ENNReal
open MeasureTheory ContinuousLinearMap

namespace KBO

variable {ι : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem inner_hsEmb_rankOne (b : HilbertBasis ι ℝ H) (c c' : ℝ) (u u' : H) :
    ⟪hsEmb b (c • innerSL ℝ u) u, hsEmb b (c' • innerSL ℝ u') u'⟫ = c * c' * ⟪u, u'⟫ ^ 2 := by
  rw [lp.inner_eq_tsum]
  simp only [hsEmb_apply, smul_apply, innerSL_apply, smul_eq_mul, real_inner_smul_left,
    real_inner_smul_right]
  have h := b.tsum_inner_mul_inner u u'
  have e : ∀ k, c' * ⟪u', b k⟫ * (c * ⟪u, b k⟫ * ⟪u, u'⟫) =
      (c * c' * ⟪u, u'⟫) * (⟪u, b k⟫ * ⟪b k, u'⟫) := fun k => by
    rw [real_inner_comm (b k) u']; ring
  simp only [e]
  rw [tsum_mul_left, h]; ring

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **Lemma H.3** (Hilbert–Schmidt norm of the empirical Hessian deviation). -/
theorem lemma_H_3 (b : HilbertBasis ι ℝ H) (P : Measure (X × Y)) [IsProbabilityMeasure P]
    {φ : X → H} (hφ : StronglyMeasurable φ) {κ : ℝ} (hκ : ∀ x, ‖φ x‖ ^ 2 ≤ κ)
    {g : X × Y → ℝ} (hg : StronglyMeasurable g) {M : ℝ} (hM : ∀ z, |g z| ≤ M)
    {n : ℕ} (zz : Fin n → X × Y) :
    ∑' k, ‖(∫ z, (g z • innerSL ℝ (φ z.1)).smulRight (φ z.1) ∂P -
        (1 / n : ℝ) • ∑ i, (g (zz i) • innerSL ℝ (φ (zz i).1)).smulRight (φ (zz i).1)) (b k)‖ ^ 2
      = ∫ z, ∫ z', g z * g z' * ⟪φ z.1, φ z'.1⟫ ^ 2 ∂P ∂P
        + (1 / n ^ 2 : ℝ) * ∑ i, ∑ j, g (zz i) * g (zz j) * ⟪φ (zz i).1, φ (zz j).1⟫ ^ 2
        - (2 / n : ℝ) * ∑ i, ∫ z, g (zz i) * g z * ⟪φ z.1, φ (zz i).1⟫ ^ 2 ∂P := by
  have hM : ∀ z, |g z| ≤ max M 0 := fun z => (hM z).trans (le_max_left _ _)
  have hM0 : 0 ≤ max M 0 := le_max_right _ _
  have hφb : ∀ x, ‖φ x‖ ≤ Real.sqrt κ := fun x => Real.le_sqrt_of_sq_le (hκ x)
  set A : X × Y → H →L[ℝ] H := fun z => (g z • innerSL ℝ (φ z.1)).smulRight (φ z.1) with hA
  set u : X × Y → L2 ι H := fun z => hsEmb b (g z • innerSL ℝ (φ z.1)) (φ z.1) with hu
  have hφm : StronglyMeasurable fun z : X × Y => φ z.1 := hφ.comp_measurable measurable_fst
  have hℓm : StronglyMeasurable fun z : X × Y => g z • innerSL ℝ (φ z.1) :=
    hg.smul ((innerSL ℝ (E := H)).continuous.comp_stronglyMeasurable hφm)
  have hℓb : ∀ z : X × Y, ‖g z • innerSL ℝ (φ z.1)‖ ≤ max M 0 * Real.sqrt κ := fun z => by
    rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs]
    exact mul_le_mul (hM z) (hφb _) (norm_nonneg _) hM0
  have hAi : Integrable A P := integrable_of_bdd
    ((smulRightL ℝ H H).continuous₂.comp_stronglyMeasurable (hℓm.prodMk hφm))
    (M := max M 0 * Real.sqrt κ * Real.sqrt κ) fun z => by
      simp only [hA, norm_smulRight_apply]
      exact mul_le_mul (hℓb z) (hφb _) (norm_nonneg _) (by positivity)
  have hui : Integrable u P := integrable_of_bdd
    ((hsEmbL (G := H) b).continuous₂.comp_stronglyMeasurable (hℓm.prodMk hφm))
    (M := max M 0 * Real.sqrt κ * Real.sqrt κ) fun z => by
      simp only [hu, norm_hsEmb]
      exact mul_le_mul (hℓb z) (hφb _) (norm_nonneg _) (by positivity)
  set U : L2 ι H := ∫ z, u z ∂P - (1 / n : ℝ) • ∑ i, u (zz i) with hU
  -- coordinates of `U` are the columns of the operator
  have hcoord : ∀ k, U k = (∫ z, A z ∂P - (1 / n : ℝ) • ∑ i, A (zz i)) (b k) := by
    intro k
    have h1 : (∫ z, u z ∂P) k = ∫ z, A z (b k) ∂P := by
      rw [← lpEval_apply k, ← (lpEval k).integral_comp_comm hui]; rfl
    rw [hU, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum,
      Finset.sum_apply, h1, sub_apply, integral_apply hAi, smul_apply, sum_apply]
    rfl
  have hnorm : ∑' k, ‖(∫ z, A z ∂P - (1 / n : ℝ) • ∑ i, A (zz i)) (b k)‖ ^ 2 = ‖U‖ ^ 2 := by
    rw [lp2_norm_sq]; simp only [hcoord]
  -- inner products of the rank-one vectors
  have hin : ∀ z z', ⟪u z, u z'⟫ = g z * g z' * ⟪φ z.1, φ z'.1⟫ ^ 2 := fun z z' =>
    inner_hsEmb_rankOne b _ _ _ _
  have hinner_int : ∀ v : L2 ι H, ⟪∫ z, u z ∂P, v⟫ = ∫ z, ⟪u z, v⟫ ∂P := fun v => by
    rw [real_inner_comm, ← integral_inner hui]
    simp only [real_inner_comm]
  have hint2 : ∀ z, Integrable (fun z' => ⟪u z, u z'⟫) P := fun z => hui.const_inner _
  rw [hnorm,
    ← real_inner_self_eq_norm_sq, hU, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    sum_inner, inner_sum, hinner_int, inner_sum]
  simp only [sum_inner, hinner_int]
  have e1 : ∀ z, ⟪u z, ∫ z', u z' ∂P⟫ = ∫ z', ⟪u z, u z'⟫ ∂P := fun z => (integral_inner hui _).symm
  simp only [e1, hin]
  have e3 : ∀ i, ∫ z, g z * g (zz i) * ⟪φ z.1, φ (zz i).1⟫ ^ 2 ∂P =
      ∫ z, g (zz i) * g z * ⟪φ z.1, φ (zz i).1⟫ ^ 2 ∂P := fun i => by
    congr 1; ext z; ring
  have e4 : ∀ i, ∫ z, g (zz i) * g z * ⟪φ (zz i).1, φ z.1⟫ ^ 2 ∂P =
      ∫ z, g (zz i) * g z * ⟪φ z.1, φ (zz i).1⟫ ^ 2 ∂P := fun i => by
    congr 1; ext z; rw [real_inner_comm]
  simp only [e3, e4, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i j => (1 / (n : ℝ) ^ 2) * (g (zz i) * g (zz j) *
    ⟪φ (zz i).1, φ (zz j).1⟫ ^ 2))]
  ring_nf
  simp only [Finset.sum_mul]
  ring

end KBO
