/-
# A-priori bounds for Corollary 4.2 (Appendix E.4)

The proof of Corollary 4.2 uses the coercivity assumption on the outer loss to show that the
gradient-descent iterates stay in a fixed ball. We formalize the two facts it uses:

* `EmpiricalKBO.Fhat_start_le`: the empirical value function at the starting point is bounded by
  a constant independent of the samples (via Prop. D.1);
* `EmpiricalKBO.sublevel_subset_ball`: the corresponding sublevel set of the empirical value
  function lies in the ball of the paper. This is the `sublevel` field of `GDSetup`.
-/
import KBO.Lipschitz

open scoped RealInnerProductSpace
open Finset

namespace KBO

namespace EmpiricalKBO

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X Y : Type*}
variable (K : EmpiricalKBO E H X Y)

theorem Lout_ge_coercive (hm : 0 < K.m) {c : ℝ}
    (hc : ∀ ω v y, c * ‖ω‖ ^ 2 ≤ K.ℓout.f ω v y) (ω : E) (h : H) :
    c * ‖ω‖ ^ 2 ≤ K.Lout (ω, h) := by
  have hs : ∑ _j : Fin K.m, c * ‖ω‖ ^ 2 ≤ ∑ j, K.ℓout.f ω ⟪K.φ (K.z' j).1, h⟫ (K.z' j).2 :=
    Finset.sum_le_sum fun j _ => hc _ _ _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hm' : (0 : ℝ) < K.m := by exact_mod_cast hm
  simp only [Lout]
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hm']
  linarith

theorem Fhat_start_le (hm : 0 < K.m)
    (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) {ω₀ : E} {h : H} (hmin : IsMinOn (K.Lin ω₀) Set.univ h) {B κ lbar : ℝ} (hB0 : 0 ≤ B)
    (hκ0 : 0 ≤ κ) (hB : ∀ i, |K.ℓin.dv ω₀ 0 (K.z i).2| ≤ B) (hκ : ∀ x, ‖K.φ x‖ ^ 2 ≤ κ)
    (hl : ∀ v ∈ Set.Icc (-(B * κ / K.lam)) (B * κ / K.lam), ∀ y, K.ℓout.f ω₀ v y ≤ lbar) :
    K.Lout (ω₀, h) ≤ lbar := by
  have hs : ∑ j, K.ℓout.f ω₀ ⟪K.φ (K.z' j).1, h⟫ (K.z' j).2 ≤ ∑ _j : Fin K.m, lbar :=
    Finset.sum_le_sum fun j _ => hl _ (abs_le.1 (K.abs_hhat_le hconv hmin hB0 hκ0 hB hκ _)) _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hm' : (0 : ℝ) < K.m := by exact_mod_cast hm
  simp only [Lout]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hm']
  linarith

/-- **The sublevel set lies in the ball.** -/
theorem sublevel_subset_ball (hm : 0 < K.m) {c : ℝ} (hc0 : 0 < c)
    (hc : ∀ ω v y, c * ‖ω‖ ^ 2 ≤ K.ℓout.f ω v y) {hhat : E → H} {ω₀ ω : E} {lbar : ℝ}
    (h0 : K.Lout (ω₀, hhat ω₀) ≤ lbar) (hle : K.Lout (ω, hhat ω) ≤ K.Lout (ω₀, hhat ω₀)) :
    ω ∈ Metric.closedBall (0 : E) (Real.sqrt (lbar / c)) := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 := K.Lout_ge_coercive hm hc ω (hhat ω)
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ hc0]
  linarith

end EmpiricalKBO

end KBO
