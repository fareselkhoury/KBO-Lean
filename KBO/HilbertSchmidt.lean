/-
# Hilbert–Schmidt facts (used in Appendix H)

For a Hilbert basis and an operator into a Hilbert space, the squared Hilbert–Schmidt norm is
defined as an extended nonnegative sum, so no summability condition is needed.

* `hasSum_sq_apply`: Parseval's identity for functionals;
* `opNorm_sq_le_hs`, `ofReal_opNorm_sq_le_hs`: the operator norm is bounded by the
  Hilbert–Schmidt norm;
* `hs_smulRight`: the Hilbert–Schmidt norm of a rank-one operator, which is how the Hessian and
  cross-derivative terms are handled.
-/
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace ENNReal
open ContinuousLinearMap

namespace KBO

variable {ι : Type*} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- Parseval's identity for a continuous linear functional. -/
theorem hasSum_sq_apply (b : HilbertBasis ι ℝ V) (ℓ : V →L[ℝ] ℝ) :
    HasSum (fun k => (ℓ (b k)) ^ 2) (‖ℓ‖ ^ 2) := by
  set r := (InnerProductSpace.toDual ℝ V).symm ℓ
  have hr : ∀ v, ℓ v = ⟪r, v⟫ := fun v => by
    simp [r, InnerProductSpace.toDual_symm_apply]
  have hn : ‖ℓ‖ = ‖r‖ := by simp [r]
  have := b.hasSum_inner_mul_inner r r
  rw [real_inner_self_eq_norm_sq] at this
  rw [hn]
  convert this using 1
  ext k
  rw [hr, real_inner_comm (b k) r, sq]

theorem opNorm_sq_le_hs (b : HilbertBasis ι ℝ V) (T : V →L[ℝ] G)
    (hS : Summable fun k => ‖T (b k)‖ ^ 2) : ‖T‖ ^ 2 ≤ ∑' k, ‖T (b k)‖ ^ 2 := by
  set S := ∑' k, ‖T (b k)‖ ^ 2
  have hS0 : 0 ≤ S := tsum_nonneg fun _ => by positivity
  -- bound the adjoint
  have hadj : ∀ y : G, ‖(adjoint T) y‖ ^ 2 ≤ S * ‖y‖ ^ 2 := by
    intro y
    have hp := hasSum_sq_apply b (innerSL ℝ ((adjoint T) y))
    have hn : ‖innerSL ℝ ((adjoint T) y)‖ = ‖(adjoint T) y‖ := by simp
    rw [hn] at hp
    rw [← hp.tsum_eq, ← tsum_mul_right]
    refine hp.summable.tsum_le_tsum (fun k => ?_) (hS.mul_right _)
    rw [innerSL_apply, adjoint_inner_left, real_inner_comm, sq, sq, sq]
    have := abs_real_inner_le_norm (T (b k)) y
    rw [← abs_mul_abs_self, ← mul_mul_mul_comm]
    exact mul_le_mul this this (abs_nonneg _) (by positivity)
  have hnorm : ‖adjoint T‖ ≤ Real.sqrt S := by
    refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun y => ?_
    rw [← Real.sqrt_sq (norm_nonneg ((adjoint T) y)), ← Real.sqrt_sq (norm_nonneg y),
      ← Real.sqrt_mul hS0]
    exact Real.sqrt_le_sqrt (hadj y)
  have : ‖T‖ = ‖adjoint T‖ := (LinearIsometryEquiv.norm_map _ T).symm
  rw [this]
  calc ‖adjoint T‖ ^ 2 ≤ (Real.sqrt S) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = S := Real.sq_sqrt hS0

theorem ofReal_opNorm_sq_le_hs (b : HilbertBasis ι ℝ V) (T : V →L[ℝ] G) :
    ENNReal.ofReal (‖T‖ ^ 2) ≤ ∑' k, ENNReal.ofReal (‖T (b k)‖ ^ 2) := by
  by_cases hS : Summable fun k => ‖T (b k)‖ ^ 2
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hS]
    exact ENNReal.ofReal_le_ofReal (opNorm_sq_le_hs b T hS)
  · have : ∑' k, ENNReal.ofReal (‖T (b k)‖ ^ 2) = ⊤ := by
      by_contra hne
      apply hS
      have := ENNReal.summable_toReal hne
      simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using this
    rw [this]; exact le_top

/-- Hilbert–Schmidt norm of a rank-one operator. -/
theorem hs_smulRight (b : HilbertBasis ι ℝ V) (ℓ : V →L[ℝ] ℝ) (w : G) :
    ∑' k, ENNReal.ofReal (‖(ℓ.smulRight w) (b k)‖ ^ 2) = ENNReal.ofReal (‖ℓ‖ ^ 2 * ‖w‖ ^ 2) := by
  have hp := (hasSum_sq_apply b ℓ).mul_right (‖w‖ ^ 2)
  have he : ∀ k, ‖(ℓ.smulRight w) (b k)‖ ^ 2 = (ℓ (b k)) ^ 2 * ‖w‖ ^ 2 := fun k => by
    rw [smulRight_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hp.summable, hp.tsum_eq]

theorem hs_functional (b : HilbertBasis ι ℝ V) (ℓ : V →L[ℝ] ℝ) :
    ∑' k, ENNReal.ofReal (‖ℓ (b k)‖ ^ 2) = ENNReal.ofReal (‖ℓ‖ ^ 2) := by
  have hp := hasSum_sq_apply b ℓ
  simp only [Real.norm_eq_abs, sq_abs]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hp.summable, hp.tsum_eq]

end KBO
