/-
# Proposition F.3 and Theorem F.2 (first order) in the form of the paper

For an i.i.d. sample and a family of functions (here allowed to be Hilbert-space valued;
real-valued in the paper) that is uniformly bounded and Lipschitz in the parameter on a compact
set, the supremum of the empirical process satisfies the bound of Proposition F.3 in the two
moment orders used in the paper (`prop_F_3`), and the degenerate case gives Theorem F.2 for
first-order processes (`thm_F_2_one`).

Proof: `chaining_on` with ½-Hölder increments, plus the moment bounds of `Moments.lean`.
-/
import KBO.ChainingLp
import KBO.PropF1

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace ENNReal NNReal
open MeasureTheory Finset Metric

namespace KBO

variable {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem enorm_sub_comm' {F : Type*} [NormedAddCommGroup F] (a b : F) : ‖a - b‖ₑ = ‖b - a‖ₑ := by
  rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, norm_sub_rev]

theorem enorm_neg' {F : Type*} [NormedAddCommGroup F] (a : F) : ‖-a‖ₑ = ‖a‖ₑ := by
  rw [← ofReal_norm_eq_enorm, ← ofReal_norm_eq_enorm, norm_neg]

theorem le_sqrt_of_le_le {x a b : ℝ} (hx : 0 ≤ x) (ha : x ≤ a) (hb : x ≤ b) :
    x ≤ Real.sqrt (a * b) :=
  Real.le_sqrt_of_sq_le (by nlinarith)

noncomputable def F3K0 (d : ℕ) : ℝ := (((2 : ℝ≥0∞) ^ (1 / ((2 * (2 * d + 2) : ℕ) : ℝ))) ^ d).toReal

noncomputable def F3K1 (d : ℕ) : ℝ :=
  (((2 : ℝ≥0∞) ^ (1 / ((2 * (2 * d + 2) : ℕ) : ℝ))) ^ (3 * d) *
    (1 - ((2 : ℝ≥0∞) ^ (1 / ((2 * (2 * d + 2) : ℕ) : ℝ))) ^ (2 * d) *
      ENNReal.ofReal (1 / Real.sqrt 2))⁻¹).toReal

theorem F3K0_nonneg (d : ℕ) : 0 ≤ F3K0 d := ENNReal.toReal_nonneg
theorem F3K1_nonneg (d : ℕ) : 0 ≤ F3K1 d := ENNReal.toReal_nonneg

/-- Maximal inequality with ½-Hölder chaining (core of Prop. F.3). -/
theorem iid_maximal_Lr (Q : ParamCube E) {Ω : Set E} (hΩ : Ω ⊆ Q.set) (g : E → Z → G)
    (hgm : ∀ ω, StronglyMeasurable (g ω)) {M L : ℝ} (hM0 : 0 ≤ M) (hL0 : 0 ≤ L)
    (hM : ∀ ω ∈ Ω, ∀ z, ‖g ω z‖ ≤ M)
    (hL : ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ z, ‖g ω z - g ω' z‖ ≤ L * ‖ω - ω'‖) {n : ℕ} (hn : 0 < n)
    {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    (∫⁻ zz, (⨆ ω ∈ Ω, ‖(1 / n : ℝ) • ∑ i, g ω (zz i) - ∫ x, g ω x ∂P‖ₑ) ^ r
        ∂iidMeasure P n) ^ (1 / r) ≤
      ENNReal.ofReal (F3K0 Q.d * (momRoot (2 * Q.d + 2) * (2 * M) / Real.sqrt n) +
        F3K1 Q.d * (momRoot (2 * Q.d + 2) * 2 * Real.sqrt (2 * M * L) / Real.sqrt n *
          Real.sqrt (6 * Q.R * ‖Q.e‖))) := by
  set d := Q.d
  set q := 2 * d + 2
  have hq : 0 < q := by omega
  set p : ℝ := ((2 * q : ℕ) : ℝ) with hp
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hpval : p = 4 * d + 4 := by rw [hp]; push_cast [q]; ring
  have hp1 : 1 < p := by rw [hpval]; linarith
  have hrp : r < p := by rw [hpval]; linarith
  have hp4 : 4 * (d : ℝ) < p := by rw [hpval]; linarith
  set Dp := momRoot q
  have hDp := momRoot_nonneg q
  set X : (Fin n → Z) → E → G := fun zz ω => (1 / n : ℝ) • ∑ i, g ω (zz i) - ∫ x, g ω x ∂P with hX
  have hmeas : ∀ ω, AEStronglyMeasurable (fun zz => X zz ω) (iidMeasure P n) := fun ω => by
    have hs : StronglyMeasurable (fun z : Fin n → Z => ∑ i, g ω (z i)) :=
      Finset.stronglyMeasurable_fun_sum _ fun i _ => (hgm ω).comp_measurable (measurable_pi_apply i)
    exact ((hs.const_smul (1 / n : ℝ)).sub stronglyMeasurable_const).aestronglyMeasurable
  have hint : ∀ ω ∈ Ω, Integrable (g ω) P := fun ω hω => integrable_of_bdd (hgm ω) (hM ω hω)
  have hlip : ∀ zz, ∃ Λ, ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ‖X zz ω - X zz ω'‖ ≤ Λ * ‖ω - ω'‖ :=
    fun zz => ⟨2 * L, fun ω hω ω' hω' => by
      have := dev_lipschitz P (hint ω hω) (hint ω' hω') (hL ω hω ω' hω') hn zz
      simp only [hX]; linarith⟩
  have h0 : ∀ ω ∈ Ω, ∫⁻ zz, ‖X zz ω‖ₑ ^ p ∂iidMeasure P n ≤
      ENNReal.ofReal (Dp * (2 * M) / Real.sqrt n) ^ p := fun ω hω =>
    dev_lintegral_moment P (hgm ω) hM0 (fun z => hM ω hω z) hn hq
  set Γ := Dp * 2 * Real.sqrt (2 * M * L) / Real.sqrt n
  have hΓ : 0 ≤ Γ := by positivity
  have h1 : ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∫⁻ zz, ‖X zz ω - X zz ω'‖ₑ ^ p ∂iidMeasure P n ≤
      ENNReal.ofReal (Γ * Real.sqrt ‖ω - ω'‖) ^ p := by
    intro ω hω ω' hω'
    have e : ∀ zz, X zz ω - X zz ω' =
        (1 / n : ℝ) • ∑ i, (g ω - g ω') (zz i) - ∫ x, (g ω - g ω') x ∂P := fun zz => by
      simp only [hX, Pi.sub_apply]
      rw [integral_sub (hint ω hω) (hint ω' hω'), Finset.sum_sub_distrib, smul_sub]; abel
    simp only [e]
    set B := Real.sqrt (L * ‖ω - ω'‖ * (2 * M))
    have hB : ∀ z, ‖(g ω - g ω') z‖ ≤ B := fun z => by
      refine le_sqrt_of_le_le (norm_nonneg _) (hL ω hω ω' hω' z) ?_
      rw [Pi.sub_apply]
      exact (norm_sub_le _ _).trans (by linarith [hM ω hω z, hM ω' hω' z])
    refine (dev_lintegral_moment P ((hgm ω).sub (hgm ω')) (Real.sqrt_nonneg _) hB hn hq).trans
      (le_of_eq ?_)
    congr 2
    simp only [Γ]
    rw [show L * ‖ω - ω'‖ * (2 * M) = (2 * M * L) * ‖ω - ω'‖ by ring,
      Real.sqrt_mul (by positivity)]
    ring
  have hch := chaining_on Q hΩ X hp1 hr1 hrp hmeas hlip hΓ h0 h1
  refine hch.trans ?_
  set c : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (1 / p)
  have hc : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)
  have hr := chain_ratio_half_lt_one (d := d) hp4
  have hK1 : c ^ (3 * d) * (1 - c ^ (2 * d) * ENNReal.ofReal (1 / Real.sqrt 2))⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top hc) (ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hr).ne')
  have e0 : c ^ d = ENNReal.ofReal (F3K0 d) := (ENNReal.ofReal_toReal (ENNReal.pow_ne_top hc)).symm
  have e1 : c ^ (3 * d) * (1 - c ^ (2 * d) * ENNReal.ofReal (1 / Real.sqrt 2))⁻¹ =
      ENNReal.ofReal (F3K1 d) := (ENNReal.ofReal_toReal hK1).symm
  rw [e0, e1, ← ENNReal.ofReal_mul (F3K0_nonneg d), ← ENNReal.ofReal_mul (F3K1_nonneg d),
    ← ENNReal.ofReal_add (mul_nonneg (F3K0_nonneg d) (by positivity))
      (mul_nonneg (F3K1_nonneg d) (by positivity))]


universe u v

/-- **Proposition F.3.** -/
theorem prop_F_3 [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : IsCompact Ω) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
      (G : Type v) [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
      (t : E → Z → G), (∀ ω, StronglyMeasurable (t ω)) → ∀ M L : ℝ, 0 ≤ M → 0 ≤ L →
      (∀ ω ∈ Ω, ∀ z, ‖t ω z‖ ≤ M) →
      (∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ z, ‖t ω z - t ω' z‖ ≤ L * ‖ω - ω'‖) →
      ∀ n : ℕ, 0 < n → ∀ r : ℝ, (r = 1 ∨ r = 2) →
      (∫⁻ zz, (⨆ ω ∈ Ω, ‖∫ x, t ω x ∂P - (1 / n : ℝ) • ∑ i, t ω (zz i)‖ₑ) ^ r
          ∂iidMeasure P n) ^ (1 / r) ≤
        ENNReal.ofReal (c / Real.sqrt n * Real.sqrt (max (M * L * diam Ω) (M ^ 2))) := by
  obtain ⟨Q, -, hQ⟩ := ParamCube.exists_superset hΩ.isBounded
  set D := diam Ω
  set κΩ := max 1 (12 * Q.R * ‖Q.e‖ / D)
  set Dp := momRoot (2 * Q.d + 2)
  have hDp := momRoot_nonneg (2 * Q.d + 2)
  set c := max 1 (F3K0 Q.d * Dp * 2 + F3K1 Q.d * Dp * 2 * Real.sqrt κΩ)
  refine ⟨c, le_max_left _ _, ?_⟩
  intro Z _ P _ G _ _ _ t htm M L hM0 hL0 hM hL n hn r hr
  have hr1 : 1 ≤ r := by rcases hr with rfl | rfl <;> norm_num
  have hr2 : r ≤ 2 := by rcases hr with rfl | rfl <;> norm_num
  simp only [enorm_sub_comm' (∫ x, _ ∂P)]
  set S := Real.sqrt (max (M * L * D) (M ^ 2))
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hMS : M ≤ S := by
    rw [← Real.sqrt_sq hM0]; exact Real.sqrt_le_sqrt (le_max_right _ _)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hK0 := F3K0_nonneg Q.d
  have hK1 := F3K1_nonneg Q.d
  have hc1 : F3K0 Q.d * Dp * 2 + F3K1 Q.d * Dp * 2 * Real.sqrt κΩ ≤ c := le_max_right _ _
  -- the subsingleton case is handled with Lipschitz constant 0
  by_cases hD : D = 0
  · have hsub : Ω.Subsingleton := by
      by_contra h
      exact (ne_of_gt (diam_pos (Set.not_subsingleton_iff.1 h) hΩ.isBounded)) hD
    have hL' : ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ z, ‖t ω z - t ω' z‖ ≤ 0 * ‖ω - ω'‖ := by
      intro ω hω ω' hω' z; rw [hsub hω hω']; simp
    refine (iid_maximal_Lr P Q hQ t htm hM0 le_rfl hM hL' hn hr1
      hr2).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [mul_zero, Real.sqrt_zero, zero_div, zero_mul, add_zero]
    calc F3K0 Q.d * (Dp * (2 * M) / Real.sqrt n) = (F3K0 Q.d * Dp * 2) * M / Real.sqrt n := by ring
      _ ≤ c * S / Real.sqrt n := by
          gcongr
          · exact (le_add_of_nonneg_right (by positivity)).trans hc1
      _ = c / Real.sqrt n * S := by ring
  · have hDpos : 0 < D := lt_of_le_of_ne diam_nonneg (Ne.symm hD)
    refine (iid_maximal_Lr P Q hQ t htm hM0 hL0 hM hL hn hr1 hr2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h12 : Real.sqrt (2 * M * L) * Real.sqrt (6 * Q.R * ‖Q.e‖) ≤ Real.sqrt κΩ * S := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have hκ : 12 * Q.R * ‖Q.e‖ ≤ κΩ * D := by
        have := le_max_right 1 (12 * Q.R * ‖Q.e‖ / D)
        rwa [div_le_iff₀ hDpos] at this
      have hQR : 0 ≤ 12 * Q.R * ‖Q.e‖ := by have := Q.hR; positivity
      calc 2 * M * L * (6 * Q.R * ‖Q.e‖) = (12 * Q.R * ‖Q.e‖) * (M * L) := by ring
        _ ≤ (κΩ * D) * (M * L) := mul_le_mul_of_nonneg_right hκ (by positivity)
        _ = κΩ * (M * L * D) := by ring
        _ ≤ κΩ * max (M * L * D) (M ^ 2) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    calc F3K0 Q.d * (Dp * (2 * M) / Real.sqrt n) + F3K1 Q.d * (Dp * 2 * Real.sqrt (2 * M * L) /
          Real.sqrt n * Real.sqrt (6 * Q.R * ‖Q.e‖))
        = (F3K0 Q.d * Dp * 2 * M + F3K1 Q.d * Dp * 2 *
            (Real.sqrt (2 * M * L) * Real.sqrt (6 * Q.R * ‖Q.e‖))) / Real.sqrt n := by ring
      _ ≤ (F3K0 Q.d * Dp * 2 * S + F3K1 Q.d * Dp * 2 * (Real.sqrt κΩ * S)) / Real.sqrt n := by
          gcongr
      _ = (F3K0 Q.d * Dp * 2 + F3K1 Q.d * Dp * 2 * Real.sqrt κΩ) * S / Real.sqrt n := by ring
      _ ≤ c * S / Real.sqrt n := by gcongr
      _ = c / Real.sqrt n * S := by ring

/-- **Theorem F.2, first order.** -/
theorem thm_F_2_one [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : IsCompact Ω) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
      (G : Type v) [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
      (t : E → Z → G), (∀ ω, StronglyMeasurable (t ω)) → (∀ ω, ∫ x, t ω x ∂P = 0) →
      ∀ M L : ℝ, 0 ≤ M → 0 ≤ L →
      (∀ ω ∈ Ω, ∀ z, ‖t ω z‖ ≤ M) →
      (∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ z, ‖t ω z - t ω' z‖ ≤ L * ‖ω - ω'‖) →
      ∀ n : ℕ, 0 < n → ∀ r : ℝ, (r = 1 ∨ r = 2) →
      (∫⁻ zz, (⨆ ω ∈ Ω, ‖(1 / n : ℝ) • ∑ i, t ω (zz i)‖ₑ) ^ r ∂iidMeasure P n) ^ (1 / r) ≤
        ENNReal.ofReal (c / Real.sqrt n * Real.sqrt (max (M * L * diam Ω) (M ^ 2))) := by
  obtain ⟨c, hc, H⟩ := prop_F_3.{u, v} hΩ
  refine ⟨c, hc, fun Z _ P _ G _ _ _ t htm h0 M L hM0 hL0 hM hL n hn r hr => ?_⟩
  have := H Z P G t htm M L hM0 hL0 hM hL n hn r hr
  simpa [h0, enorm_neg'] using this

end KBO
