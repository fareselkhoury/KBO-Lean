/-
# Gradient descent on the empirical value function (Section 4.3, Appendix E.4)

* `descent_lemma`: the descent lemma for functions with Lipschitz gradient on a convex set.
* `gd_sum_sq_le` / `gd_min_le`: the rate of nonconvex gradient descent [Beck, Thm 4.25].
* `gd_tendsto_zero`: the gradients along the iterates tend to zero.
* `gd_population_min_le`, `gd_population_limsup_le`: the deterministic part of Corollary 4.2,
  bounding the population gradient along the iterates by the optimization error plus the
  uniform gradient estimation error.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas

open scoped RealInnerProductSpace ENNReal
open Filter Topology Finset

namespace KBO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Descent lemma.** -/
theorem descent_lemma {f : E → ℝ} {G : E → E} {S : Set E} (hS : Convex ℝ S) {L : ℝ}
    (hL0 : 0 ≤ L) (hf : ∀ x ∈ S, HasFDerivAt f (innerSL ℝ (G x)) x)
    (hL : ∀ x ∈ S, ∀ y ∈ S, ‖G x - G y‖ ≤ L * ‖x - y‖) {x y : E} (hx : x ∈ S) (hy : y ∈ S) :
    f y ≤ f x + ⟪G x, y - x⟫ + L * ‖y - x‖ ^ 2 := by
  set s := segment ℝ x y
  have hsS : s ⊆ S := hS.segment_subset hx hy
  set ψ : E → ℝ := fun z => f z - ⟪G x, z⟫
  have hψ : ∀ z ∈ s, HasFDerivWithinAt ψ (innerSL ℝ (G z) - innerSL ℝ (G x)) s z := fun z hz =>
    ((hf z (hsS hz)).sub (innerSL ℝ (G x)).hasFDerivAt).hasFDerivWithinAt
  have hbound : ∀ z ∈ s, ‖innerSL ℝ (G z) - innerSL ℝ (G x)‖ ≤ L * ‖y - x‖ := by
    intro z hz
    rw [← map_sub, innerSL_apply_norm]
    refine (hL z (hsS hz) x hx).trans (mul_le_mul_of_nonneg_left ?_ hL0)
    -- `‖z - x‖ ≤ ‖y - x‖` on the segment
    have hz' : z ∈ segment ℝ x y := hz
    rw [segment_eq_image'] at hz'
    obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hz'
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  have hmv := (convex_segment x y).norm_image_sub_le_of_norm_hasFDerivWithin_le hψ hbound
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
  have h1 : ψ y - ψ x ≤ L * ‖y - x‖ * ‖y - x‖ := (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]; exact hmv)
  simp only [ψ] at h1
  rw [inner_sub_right]
  nlinarith [h1]

structure GDData (f : E → ℝ) (G : E → E) (ω : ℕ → E) (η L finf : ℝ) (S : Set E) : Prop where
  convex : Convex ℝ S
  mem : ∀ k, ω k ∈ S
  step : ∀ k, ω (k + 1) = ω k - η • G (ω k)
  hasFDerivAt : ∀ x ∈ S, HasFDerivAt f (innerSL ℝ (G x)) x
  lip : ∀ x ∈ S, ∀ y ∈ S, ‖G x - G y‖ ≤ L * ‖x - y‖
  L_nonneg : 0 ≤ L
  eta_pos : 0 < η
  eta_le : 2 * L * η ≤ 1
  lower : ∀ x ∈ S, finf ≤ f x

namespace GDData

variable {f : E → ℝ} {G : E → E} {ω : ℕ → E} {η L finf : ℝ} {S : Set E}
variable (hgd : GDData f G ω η L finf S)
include hgd

theorem decrease (k : ℕ) : f (ω (k + 1)) ≤ f (ω k) - η / 2 * ‖G (ω k)‖ ^ 2 := by
  have h := descent_lemma hgd.convex hgd.L_nonneg hgd.hasFDerivAt hgd.lip (hgd.mem k)
    (hgd.mem (k + 1))
  rw [hgd.step k] at h ⊢
  rw [ sub_sub_cancel_left, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
    real_inner_self_eq_norm_sq, Real.norm_of_nonneg hgd.eta_pos.le] at h
  have hη := hgd.eta_pos
  have hL := hgd.eta_le
  have hg := sq_nonneg ‖G (ω k)‖
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hL) hη.le) hg]

theorem sum_sq_le_telescope (t : ℕ) :
    η / 2 * ∑ k ∈ range t, ‖G (ω k)‖ ^ 2 ≤ f (ω 0) - f (ω t) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, mul_add]
    linarith [hgd.decrease t]

theorem sum_sq_le (t : ℕ) : ∑ k ∈ range t, ‖G (ω k)‖ ^ 2 ≤ 2 * (f (ω 0) - finf) / η := by
  have h1 := hgd.sum_sq_le_telescope t
  have h2 := hgd.lower _ (hgd.mem t)
  have hη := hgd.eta_pos
  rw [le_div_iff₀ hη]
  nlinarith

noncomputable def minGrad (G : E → E) (ω : ℕ → E) (t : ℕ) : ℝ :=
  (range (t + 1)).inf' nonempty_range_succ fun i => ‖G (ω i)‖

omit [InnerProductSpace ℝ E] hgd in
theorem minGrad_le (t : ℕ) {i : ℕ} (hi : i ≤ t) : minGrad G ω t ≤ ‖G (ω i)‖ :=
  inf'_le _ (mem_range_succ_iff.2 hi)

omit [InnerProductSpace ℝ E] hgd in
theorem minGrad_nonneg (t : ℕ) : 0 ≤ minGrad G ω t :=
  (le_inf'_iff _ _).2 fun _ _ => norm_nonneg _

/-- **Nonconvex gradient descent rate.** -/
theorem minGrad_le_rate (t : ℕ) :
    minGrad G ω t ≤ Real.sqrt (2 * (f (ω 0) - finf) / η) / Real.sqrt (t + 1) := by
  have hsum := hgd.sum_sq_le (t + 1)
  have hmin : ∀ i ∈ range (t + 1), minGrad G ω t ^ 2 ≤ ‖G (ω i)‖ ^ 2 := fun i hi =>
    pow_le_pow_left₀ (minGrad_nonneg t) (minGrad_le t (mem_range_succ_iff.1 hi)) 2
  have h1 : (t + 1 : ℝ) * minGrad G ω t ^ 2 ≤ 2 * (f (ω 0) - finf) / η := by
    have := sum_le_sum hmin
    simp only [sum_const, card_range, nsmul_eq_mul] at this
    push_cast at this
    linarith
  have ht : (0 : ℝ) < t + 1 := by positivity
  rw [le_div_iff₀ (Real.sqrt_pos.2 ht), ← Real.sqrt_sq (minGrad_nonneg t),
    ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  linarith

theorem tendsto_zero : Tendsto (fun k => ‖G (ω k)‖) atTop (𝓝 0) := by
  have hs : Summable fun k => ‖G (ω k)‖ ^ 2 :=
    summable_of_sum_range_le (fun _ => sq_nonneg _) hgd.sum_sq_le
  have h2 := hs.tendsto_atTop_zero
  have : (fun k => ‖G (ω k)‖) = fun k => Real.sqrt (‖G (ω k)‖ ^ 2) := by
    funext k; rw [Real.sqrt_sq (norm_nonneg _)]
  rw [this, ← Real.sqrt_zero]
  exact (Real.continuous_sqrt.tendsto 0).comp h2

/-- **Corollary 4.2, deterministic part (min).** -/
theorem population_minGrad_le {gradF : E → E} {Ω : Set E} {ε : ℝ} (hΩ : ∀ k, ω k ∈ Ω)
    (herr : ∀ θ ∈ Ω, ‖gradF θ - G θ‖ ≤ ε) (t : ℕ) :
    minGrad gradF ω t ≤ Real.sqrt (2 * (f (ω 0) - finf) / η) / Real.sqrt (t + 1) + ε := by
  obtain ⟨i, hi, hieq⟩ := exists_mem_eq_inf' (s := range (t + 1)) nonempty_range_succ
    (fun i => ‖G (ω i)‖)
  have h1 : minGrad gradF ω t ≤ ‖gradF (ω i)‖ := minGrad_le t (mem_range_succ_iff.1 hi)
  have h2 : ‖gradF (ω i)‖ ≤ ‖G (ω i)‖ + ε := by
    calc ‖gradF (ω i)‖ = ‖G (ω i) + (gradF (ω i) - G (ω i))‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (herr _ (hΩ i)) _)
  have h3 : ‖G (ω i)‖ = minGrad G ω t := hieq.symm
  linarith [hgd.minGrad_le_rate t]

/-- **Corollary 4.2, deterministic part (limsup).** -/
theorem population_limsup_le {gradF : E → E} {Ω : Set E} (hΩ : ∀ k, ω k ∈ Ω) :
    limsup (fun k => ENNReal.ofReal ‖gradF (ω k)‖) atTop ≤
      ⨆ θ ∈ Ω, ENNReal.ofReal ‖gradF θ - G θ‖ := by
  set M := ⨆ θ ∈ Ω, ENNReal.ofReal ‖gradF θ - G θ‖
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hev : ∀ᶠ k in atTop, ‖G (ω k)‖ < ε :=
    (tendsto_order.1 hgd.tendsto_zero).2 ε (by exact_mod_cast hε)
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hev] with k hk
  have h1 : ‖gradF (ω k)‖ ≤ ‖G (ω k)‖ + ‖gradF (ω k) - G (ω k)‖ := by
    calc ‖gradF (ω k)‖ = ‖G (ω k) + (gradF (ω k) - G (ω k))‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
  calc ENNReal.ofReal ‖gradF (ω k)‖
      ≤ ENNReal.ofReal ‖G (ω k)‖ + ENNReal.ofReal ‖gradF (ω k) - G (ω k)‖ :=
        (ENNReal.ofReal_le_ofReal h1).trans ENNReal.ofReal_add_le
    _ ≤ M + ε := by
        rw [add_comm]
        gcongr
        · exact le_iSup₂ (f := fun θ _ => ENNReal.ofReal ‖gradF θ - G θ‖) (ω k) (hΩ k)
        · rw [ENNReal.ofReal_le_iff_le_toReal (by simp)]
          simpa using hk.le

end GDData

/-! ### Closing the gap in the proof of Corollary 4.2

The paper shows that the empirical gradient is Lipschitz on the ball and then appeals to the
standard analysis of gradient descent, which assumes a globally Lipschitz gradient. To keep the
iterates inside the ball, one needs the descent lemma on segments that may leave the ball.
The fix: require the Lipschitz bound on a convex enlargement of the ball. Then the iterates
provably stay in the ball.
-/

/-- **not.** -/
structure GDSetup (f : E → ℝ) (G : E → E) (ω : ℕ → E) (η L finf Gmax : ℝ) (Ω S : Set E) :
    Prop where
  convex : Convex ℝ S
  step : ∀ k, ω (k + 1) = ω k - η • G (ω k)
  start : ω 0 ∈ Ω
  sublevel : ∀ x ∈ S, f x ≤ f (ω 0) → x ∈ Ω
  thick : ∀ x ∈ Ω, ∀ y, ‖y - x‖ ≤ η * Gmax → y ∈ S
  gbound : ∀ x ∈ Ω, ‖G x‖ ≤ Gmax
  hasFDerivAt : ∀ x ∈ S, HasFDerivAt f (innerSL ℝ (G x)) x
  lip : ∀ x ∈ S, ∀ y ∈ S, ‖G x - G y‖ ≤ L * ‖x - y‖
  L_nonneg : 0 ≤ L
  eta_pos : 0 < η
  eta_le : 2 * L * η ≤ 1
  lower : ∀ x ∈ S, finf ≤ f x

namespace GDSetup

variable {f : E → ℝ} {G : E → E} {ω : ℕ → E} {η L finf Gmax : ℝ} {Ω S : Set E}
variable (hs : GDSetup f G ω η L finf Gmax Ω S)
include hs

theorem subset : Ω ⊆ S := fun x hx => hs.thick x hx x (by
  rw [sub_self, norm_zero]
  exact mul_nonneg hs.eta_pos.le ((norm_nonneg _).trans (hs.gbound x hx)))

/-- **The iterates stay in the ball.** -/
theorem mem_and_le (k : ℕ) : ω k ∈ Ω ∧ f (ω k) ≤ f (ω 0) := by
  induction k with
  | zero => exact ⟨hs.start, le_rfl⟩
  | succ k ih =>
    obtain ⟨hk, hfk⟩ := ih
    have hkS : ω k ∈ S := hs.subset hk
    have hk1S : ω (k + 1) ∈ S := by
      refine hs.thick _ hk _ ?_
      rw [hs.step k, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hs.eta_pos.le]
      exact mul_le_mul_of_nonneg_left (hs.gbound _ hk) hs.eta_pos.le
    have hdesc := descent_lemma hs.convex hs.L_nonneg hs.hasFDerivAt hs.lip hkS hk1S
    rw [hs.step k, sub_sub_cancel_left, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
      real_inner_self_eq_norm_sq, Real.norm_of_nonneg hs.eta_pos.le] at hdesc
    have hdec : f (ω (k + 1)) ≤ f (ω k) := by
      rw [hs.step k]
      have hη := hs.eta_pos
      have hL := hs.eta_le
      have hg := sq_nonneg ‖G (ω k)‖
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hL) hη.le) hg]
    exact ⟨hs.sublevel _ hk1S (hdec.trans hfk), hdec.trans hfk⟩

theorem toGDData : GDData f G ω η L finf S where
  convex := hs.convex
  mem k := hs.subset (hs.mem_and_le k).1
  step := hs.step
  hasFDerivAt := hs.hasFDerivAt
  lip := hs.lip
  L_nonneg := hs.L_nonneg
  eta_pos := hs.eta_pos
  eta_le := hs.eta_le
  lower := hs.lower

end GDSetup

end KBO
