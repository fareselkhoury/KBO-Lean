/-
# Projected gradient descent (Appendix E.4, Corollary E.8)

* `proj`: the metric projection onto a nonempty closed convex set of a Hilbert space, with its
  variational characterization `proj_inner_le` and nonexpansiveness `proj_nonexpansive`
  [Beck, Thm 6.42].
* `gradMap`: the gradient mapping [Beck, §10.3], and `gradMap_sub_le`: the error between
  empirical and population gradient mappings is bounded by the gradient error.
* `PGDData.decrease`: sufficient decrease, the rate `PGDData.minGradMap_le_rate` and the limit
  `PGDData.tendsto_zero` [Beck, Thm 10.15].
* `PGDData.population_minGradMap_le`, `PGDData.population_limsup_le`: deterministic part of
  Corollary E.8. The iterates stay in the constraint set by construction, so no a-priori bound
  is needed.
-/
import KBO.GradientDescent
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

open scoped RealInnerProductSpace ENNReal
open Filter Topology Finset

namespace KBO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A nonempty closed convex set. -/
structure ClosedConvex (C : Set E) : Prop where
  nonempty : C.Nonempty
  closed : IsClosed C
  convex : Convex ℝ C

variable [CompleteSpace E] {C : Set E}

theorem ClosedConvex.exists_proj (hC : ClosedConvex C) (x : E) :
    ∃ v ∈ C, ‖x - v‖ = ⨅ w : C, ‖x - w‖ :=
  exists_norm_eq_iInf_of_complete_convex hC.nonempty hC.closed.isComplete hC.convex x

/-- The metric projection. -/
noncomputable def proj (hC : ClosedConvex C) (x : E) : E := Classical.choose (hC.exists_proj x)

theorem proj_mem (hC : ClosedConvex C) (x : E) : proj hC x ∈ C :=
  (Classical.choose_spec (hC.exists_proj x)).1

theorem proj_inner_le (hC : ClosedConvex C) (x : E) {w : E} (hw : w ∈ C) :
    ⟪x - proj hC x, w - proj hC x⟫ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero hC.convex (proj_mem hC x)).1
    (Classical.choose_spec (hC.exists_proj x)).2 w hw

/-- **The projection is nonexpansive** [Beck, Thm 6.42]. -/
theorem proj_nonexpansive (hC : ClosedConvex C) (x y : E) :
    ‖proj hC x - proj hC y‖ ≤ ‖x - y‖ := by
  have h1 := proj_inner_le hC x (proj_mem hC y)
  have h2 := proj_inner_le hC y (proj_mem hC x)
  set p := proj hC x
  set q := proj hC y
  have key : ‖p - q‖ ^ 2 ≤ ⟪x - y, p - q⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    have e1 : ⟪x - p, q - p⟫ = -⟪x - p, p - q⟫ := by
      rw [← inner_neg_right, neg_sub]
    have e2 : ⟪x - y, p - q⟫ = ⟪x - p, p - q⟫ + ⟪p - q, p - q⟫ + ⟪q - y, p - q⟫ := by
      rw [← inner_add_left, ← inner_add_left]; congr 1; abel
    have e3 : ⟪q - y, p - q⟫ = -⟪y - q, p - q⟫ := by
      rw [← inner_neg_left, neg_sub]
    linarith
  have h3 : ⟪x - y, p - q⟫ ≤ ‖x - y‖ * ‖p - q‖ := real_inner_le_norm _ _
  rcases (norm_nonneg (p - q)).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg _
  · nlinarith

noncomputable def gradMap (hC : ClosedConvex C) (η : ℝ) (g : E → E) (x : E) : E :=
  η⁻¹ • (x - proj hC (x - η • g x))

theorem gradMap_sub_le (hC : ClosedConvex C) {η : ℝ} (hη : 0 < η) (g g' : E → E) (x : E) :
    ‖gradMap hC η g x - gradMap hC η g' x‖ ≤ ‖g x - g' x‖ := by
  have : gradMap hC η g x - gradMap hC η g' x =
      η⁻¹ • (proj hC (x - η • g' x) - proj hC (x - η • g x)) := by
    simp only [gradMap, ← smul_sub]; congr 1; abel
  rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hη.le)]
  have h := proj_nonexpansive hC (x - η • g' x) (x - η • g x)
  have e : x - η • g' x - (x - η • g x) = η • (g x - g' x) := by
    rw [smul_sub]; abel
  rw [e, norm_smul, Real.norm_of_nonneg hη.le] at h
  calc η⁻¹ * ‖proj hC (x - η • g' x) - proj hC (x - η • g x)‖ ≤ η⁻¹ * (η * ‖g x - g' x‖) := by
        gcongr
    _ = ‖g x - g' x‖ := by field_simp

/-! ### Generic telescoping -/

theorem sum_sq_le_of_decrease {a r : ℕ → ℝ} {η ainf : ℝ} (hη : 0 < η)
    (hdec : ∀ k, a (k + 1) ≤ a k - η / 2 * r k ^ 2) (hlow : ∀ k, ainf ≤ a k) (t : ℕ) :
    ∑ k ∈ range t, r k ^ 2 ≤ 2 * (a 0 - ainf) / η := by
  have htel : ∀ t, η / 2 * ∑ k ∈ range t, r k ^ 2 ≤ a 0 - a t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih => rw [sum_range_succ, mul_add]; linarith [hdec t]
  rw [le_div_iff₀ hη]
  nlinarith [htel t, hlow t]

theorem minResidual_le_of_decrease {a r : ℕ → ℝ} {η ainf : ℝ} (hη : 0 < η)
    (hdec : ∀ k, a (k + 1) ≤ a k - η / 2 * r k ^ 2) (hlow : ∀ k, ainf ≤ a k)
    (hr : ∀ k, 0 ≤ r k) (t : ℕ) :
    (range (t + 1)).inf' nonempty_range_succ r ≤
      Real.sqrt (2 * (a 0 - ainf) / η) / Real.sqrt (t + 1) := by
  set μ := (range (t + 1)).inf' nonempty_range_succ r
  have hμ0 : 0 ≤ μ := (le_inf'_iff _ _).2 fun i _ => hr i
  have hsum := sum_sq_le_of_decrease hη hdec hlow (t + 1)
  have hmin : ∀ i ∈ range (t + 1), μ ^ 2 ≤ r i ^ 2 := fun i hi =>
    pow_le_pow_left₀ hμ0 (inf'_le _ hi) 2
  have h1 : (t + 1 : ℝ) * μ ^ 2 ≤ 2 * (a 0 - ainf) / η := by
    have := sum_le_sum hmin
    simp only [sum_const, card_range, nsmul_eq_mul] at this
    push_cast at this
    linarith
  have ht : (0 : ℝ) < t + 1 := by positivity
  rw [le_div_iff₀ (Real.sqrt_pos.2 ht), ← Real.sqrt_sq hμ0, ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  linarith

theorem tendsto_zero_of_decrease {a r : ℕ → ℝ} {η ainf : ℝ} (hη : 0 < η)
    (hdec : ∀ k, a (k + 1) ≤ a k - η / 2 * r k ^ 2) (hlow : ∀ k, ainf ≤ a k)
    (hr : ∀ k, 0 ≤ r k) : Tendsto r atTop (𝓝 0) := by
  have hs : Summable fun k => r k ^ 2 :=
    summable_of_sum_range_le (fun _ => sq_nonneg _) (sum_sq_le_of_decrease hη hdec hlow)
  have h2 := hs.tendsto_atTop_zero
  have : r = fun k => Real.sqrt (r k ^ 2) := by
    funext k; rw [Real.sqrt_sq (hr k)]
  rw [this, ← Real.sqrt_zero]
  exact (Real.continuous_sqrt.tendsto 0).comp h2

/-! ### Projected gradient descent -/

structure PGDData (f : E → ℝ) (G : E → E) (hC : ClosedConvex C) (ω : ℕ → E) (η L finf : ℝ) :
    Prop where
  start : ω 0 ∈ C
  step : ∀ k, ω (k + 1) = proj hC (ω k - η • G (ω k))
  hasFDerivAt : ∀ x ∈ C, HasFDerivAt f (innerSL ℝ (G x)) x
  lip : ∀ x ∈ C, ∀ y ∈ C, ‖G x - G y‖ ≤ L * ‖x - y‖
  L_nonneg : 0 ≤ L
  eta_pos : 0 < η
  eta_le : 2 * L * η ≤ 1
  lower : ∀ x ∈ C, finf ≤ f x

namespace PGDData

variable {f : E → ℝ} {G : E → E} {hC : ClosedConvex C} {ω : ℕ → E} {η L finf : ℝ}
variable (hp : PGDData f G hC ω η L finf)
include hp

/-- All iterates lie in the constraint set. -/
theorem mem (k : ℕ) : ω k ∈ C := by
  cases k with
  | zero => exact hp.start
  | succ k => rw [hp.step k]; exact proj_mem hC _

/-- **Sufficient decrease** for projected gradient descent. -/
theorem decrease (k : ℕ) :
    f (ω (k + 1)) ≤ f (ω k) - η / 2 * ‖gradMap hC η G (ω k)‖ ^ 2 := by
  set x := ω k
  set xp := ω (k + 1)
  have hxp : xp = proj hC (x - η • G x) := hp.step k
  have hη := hp.eta_pos
  -- variational inequality with `w = x`
  have hvi := proj_inner_le hC (x - η • G x) (hp.mem k)
  rw [← hxp] at hvi
  have hvi' : ‖x - xp‖ ^ 2 ≤ η * ⟪G x, x - xp⟫ := by
    have e : x - η • G x - xp = (x - xp) - η • G x := by abel
    rw [e, inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] at hvi
    have : ⟪G x, x - xp⟫ = -⟪G x, xp - x⟫ := by rw [← inner_neg_right, neg_sub]
    rw [← real_inner_self_eq_norm_sq] at *
    nlinarith [real_inner_comm (G x) (x - xp)]
  -- descent lemma on the convex set `C`
  have hdesc := descent_lemma hC.convex hp.L_nonneg hp.hasFDerivAt hp.lip (hp.mem k)
    (hp.mem (k + 1))
  have e1 : ⟪G x, xp - x⟫ = -⟪G x, x - xp⟫ := by rw [← inner_neg_right, neg_sub]
  have e2 : ‖xp - x‖ = ‖x - xp‖ := norm_sub_rev _ _
  rw [e1, e2] at hdesc
  -- `‖G_η x‖ = η⁻¹ ‖x - xp‖`
  have hg : ‖gradMap hC η G x‖ ^ 2 = ‖x - xp‖ ^ 2 / η ^ 2 := by
    rw [gradMap, ← hxp, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hη.le), mul_pow, inv_pow]
    ring
  rw [hg]
  have hL := hp.eta_le
  have hd := sq_nonneg ‖x - xp‖
  have key : η / 2 * (‖x - xp‖ ^ 2 / η ^ 2) = ‖x - xp‖ ^ 2 / (2 * η) := by field_simp; ring
  rw [key]
  -- `f(xp) ≤ f(x) - ‖d‖²/η + L ‖d‖² ≤ f(x) - ‖d‖²/(2η)`
  have h1 : ⟪G x, x - xp⟫ ≥ ‖x - xp‖ ^ 2 / η := by rw [ge_iff_le, div_le_iff₀ hη]; linarith
  have h2 : L * ‖x - xp‖ ^ 2 ≤ ‖x - xp‖ ^ 2 / (2 * η) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have h3 : ‖x - xp‖ ^ 2 / η = 2 * (‖x - xp‖ ^ 2 / (2 * η)) := by field_simp; ring
  linarith

/-- **Nonconvex projected gradient descent rate** [Beck, Thm 10.15]. -/
theorem minGradMap_le_rate (t : ℕ) :
    (range (t + 1)).inf' nonempty_range_succ (fun i => ‖gradMap hC η G (ω i)‖) ≤
      Real.sqrt (2 * (f (ω 0) - finf) / η) / Real.sqrt (t + 1) :=
  minResidual_le_of_decrease (a := fun k => f (ω k)) hp.eta_pos hp.decrease
    (fun k => hp.lower _ (hp.mem k)) (fun _ => norm_nonneg _) t

theorem tendsto_zero : Tendsto (fun k => ‖gradMap hC η G (ω k)‖) atTop (𝓝 0) :=
  tendsto_zero_of_decrease (a := fun k => f (ω k)) hp.eta_pos hp.decrease
    (fun k => hp.lower _ (hp.mem k)) (fun _ => norm_nonneg _)

/-- **Corollary E.8, deterministic part (min).** -/
theorem population_min_le {gradF : E → E} {ε : ℝ} (herr : ∀ θ ∈ C, ‖gradF θ - G θ‖ ≤ ε)
    (t : ℕ) :
    (range (t + 1)).inf' nonempty_range_succ (fun i => ‖gradMap hC η gradF (ω i)‖) ≤
      Real.sqrt (2 * (f (ω 0) - finf) / η) / Real.sqrt (t + 1) + ε := by
  obtain ⟨i, hi, hieq⟩ := exists_mem_eq_inf' (s := range (t + 1)) nonempty_range_succ
    (fun i => ‖gradMap hC η G (ω i)‖)
  have h1 := inf'_le (fun i => ‖gradMap hC η gradF (ω i)‖) hi
  have h2 : ‖gradMap hC η gradF (ω i)‖ ≤ ‖gradMap hC η G (ω i)‖ + ε := by
    calc ‖gradMap hC η gradF (ω i)‖
        = ‖gradMap hC η G (ω i) + (gradMap hC η gradF (ω i) - gradMap hC η G (ω i))‖ := by
          congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left
          ((gradMap_sub_le hC hp.eta_pos _ _ _).trans (herr _ (hp.mem i))) _)
  have h3 := hp.minGradMap_le_rate t
  rw [hieq] at h3
  linarith

/-- **Corollary E.8, deterministic part (limsup).** -/
theorem population_limsup_le {gradF : E → E} :
    limsup (fun k => ENNReal.ofReal ‖gradMap hC η gradF (ω k)‖) atTop ≤
      ⨆ θ ∈ C, ENNReal.ofReal ‖gradF θ - G θ‖ := by
  set M := ⨆ θ ∈ C, ENNReal.ofReal ‖gradF θ - G θ‖
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hev : ∀ᶠ k in atTop, ‖gradMap hC η G (ω k)‖ < ε :=
    (tendsto_order.1 hp.tendsto_zero).2 ε (by exact_mod_cast hε)
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hev] with k hk
  have h1 : ‖gradMap hC η gradF (ω k)‖ ≤ ‖gradMap hC η G (ω k)‖ + ‖gradF (ω k) - G (ω k)‖ := by
    calc ‖gradMap hC η gradF (ω k)‖
        = ‖gradMap hC η G (ω k) + (gradMap hC η gradF (ω k) - gradMap hC η G (ω k))‖ := by
          congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (gradMap_sub_le hC hp.eta_pos _ _ _) _)
  calc ENNReal.ofReal ‖gradMap hC η gradF (ω k)‖
      ≤ ENNReal.ofReal ‖gradMap hC η G (ω k)‖ + ENNReal.ofReal ‖gradF (ω k) - G (ω k)‖ :=
        (ENNReal.ofReal_le_ofReal h1).trans ENNReal.ofReal_add_le
    _ ≤ M + ε := by
        rw [add_comm]
        gcongr
        · exact le_iSup₂ (f := fun θ _ => ENNReal.ofReal ‖gradF θ - G θ‖) (ω k) (hp.mem k)
        · rw [ENNReal.ofReal_le_iff_le_toReal (by simp)]
          simpa using hk.le

end PGDData

end KBO
