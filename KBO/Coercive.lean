/-
Copyright (c) 2025. Formalization of "Learning Theory for Kernel Bilevel Optimization"
(El Khoury, Pauwels, Vaiter, Arbel, NeurIPS 2025).

# Coercive operators and strongly monotone maps on a Hilbert space

Basic tools used throughout the formalization:

* `KBO.Coercive B lam`: coercive operators (the Hessian lower bound of Proposition B.3).
* `KBO.StronglyMonotone g lam`: strongly monotone maps (the gradient of a strongly convex
  function).

Main results
* `Coercive.mul_norm_le`, `Coercive.norm_le_of_eq`: norm bound for the inverse (Prop. B.3).
* `Coercive.toEquiv`: a coercive operator is invertible (Lax–Milgram).
* `StronglyMonotone.norm_sub_le`: Lemma H.2 / Prop. E.1.
* `Coercive.of_hasFDerivAt`: the derivative of a strongly monotone map is coercive.
* `adjoint_isMinOn`: the solution of the adjoint equation minimizes the adjoint objective.
-/
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

open scoped RealInnerProductSpace
open Filter Topology

namespace KBO

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def Coercive (B : H →L[ℝ] H) (lam : ℝ) : Prop :=
  ∀ k : H, lam * ‖k‖ ^ 2 ≤ ⟪B k, k⟫

/-- A bounded operator is symmetric (self-adjoint). -/
def Symm (B : H →L[ℝ] H) : Prop :=
  ∀ x y : H, ⟪B x, y⟫ = ⟪x, B y⟫

def StronglyMonotone (g : H → H) (lam : ℝ) : Prop :=
  ∀ h h' : H, lam * ‖h - h'‖ ^ 2 ≤ ⟪g h - g h', h - h'⟫

namespace Coercive

variable {B : H →L[ℝ] H} {lam : ℝ}

theorem mul_norm_le (hB : Coercive B lam) (k : H) : lam * ‖k‖ ≤ ‖B k‖ := by
  have h1 := hB k
  have h2 : ⟪B k, k⟫ ≤ ‖B k‖ * ‖k‖ := real_inner_le_norm _ _
  rcases (norm_nonneg k).eq_or_lt with h | h
  · rw [← h]; simp
  · nlinarith [norm_nonneg (B k)]

theorem norm_le_div (hB : Coercive B lam) (hlam : 0 < lam) (k : H) : ‖k‖ ≤ ‖B k‖ / lam := by
  rw [le_div_iff₀ hlam, mul_comm]; exact hB.mul_norm_le k

theorem norm_le_of_eq (hB : Coercive B lam) (hlam : 0 < lam) {a d : H} (h : B a = d) :
    ‖a‖ ≤ ‖d‖ / lam := by
  rw [← h]; exact hB.norm_le_div hlam a

theorem mono (hB : Coercive B lam) {lam' : ℝ} (h : lam' ≤ lam) : Coercive B lam' := fun k =>
  le_trans (mul_le_mul_of_nonneg_right h (sq_nonneg _)) (hB k)

section Complete

variable [CompleteSpace H]

noncomputable def bilin (B : H →L[ℝ] H) : H →L[ℝ] H →L[ℝ] ℝ := (innerSL ℝ).comp B

omit [CompleteSpace H] in
theorem bilin_apply (B : H →L[ℝ] H) (v w : H) : bilin B v w = ⟪B v, w⟫ := by
  simp [bilin, innerSL_apply]

omit [CompleteSpace H] in
theorem isCoercive (hB : Coercive B lam) (hlam : 0 < lam) : IsCoercive (bilin B) :=
  ⟨lam, hlam, fun u => by rw [bilin_apply]; nlinarith [hB u]⟩

/-- **Lax–Milgram.** A coercive operator on a Hilbert space is a linear homeomorphism. -/
noncomputable def toEquiv (hB : Coercive B lam) (hlam : 0 < lam) : H ≃L[ℝ] H :=
  (hB.isCoercive hlam).continuousLinearEquivOfBilin

@[simp]
theorem toEquiv_apply (hB : Coercive B lam) (hlam : 0 < lam) (v : H) :
    hB.toEquiv hlam v = B v := by
  apply ext_inner_right ℝ
  intro w
  simp only [toEquiv]
  rw [IsCoercive.continuousLinearEquivOfBilin_apply, bilin_apply]

theorem exists_eq (hB : Coercive B lam) (hlam : 0 < lam) (d : H) : ∃ a, B a = d :=
  ⟨(hB.toEquiv hlam).symm d, by
    rw [← hB.toEquiv_apply hlam]; exact (hB.toEquiv hlam).apply_symm_apply d⟩

end Complete

end Coercive

namespace StronglyMonotone

variable {g : H → H} {lam : ℝ}

/-- **Lemma H.2 / Proposition E.1.** -/
theorem norm_sub_le (hg : StronglyMonotone g lam) (hlam : 0 < lam) {h₀ : H} (h0 : g h₀ = 0)
    (h : H) : ‖h - h₀‖ ≤ ‖g h‖ / lam := by
  have h1 := hg h h₀
  rw [h0, sub_zero] at h1
  have h2 : ⟪g h, h - h₀⟫ ≤ ‖g h‖ * ‖h - h₀‖ := real_inner_le_norm _ _
  rw [le_div_iff₀ hlam]
  rcases (norm_nonneg (h - h₀)).eq_or_lt with h3 | h3
  · rw [← h3]; simp
  · nlinarith [norm_nonneg (g h)]

/-- Uniqueness of the critical point of a strongly monotone map. -/
theorem eq_of_eq_zero (hg : StronglyMonotone g lam) (hlam : 0 < lam) {h₀ h₁ : H}
    (h0 : g h₀ = 0) (h1 : g h₁ = 0) : h₁ = h₀ := by
  have := hg.norm_sub_le hlam h0 h₁
  rw [h1, norm_zero, zero_div] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

end StronglyMonotone

/-- **The derivative of a strongly monotone map is coercive.** -/
theorem Coercive.of_hasFDerivAt {g : H → H} {lam : ℝ} (hg : StronglyMonotone g lam)
    {B : H →L[ℝ] H} {h₀ : H} (hB : HasFDerivAt g B h₀) : Coercive B lam := by
  intro k
  -- `ψ t = ⟪g (h₀ + t k), k⟫` has derivative `⟪B k, k⟫` at `0`.
  set ψ : ℝ → ℝ := fun t => ⟪g (h₀ + t • k), k⟫ with hψ
  have hline : HasDerivAt (fun t : ℝ => h₀ + t • k) k 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const k).const_add h₀
  have hB' : HasFDerivAt g B (h₀ + (0 : ℝ) • k) := by simpa using hB
  have hgl : HasDerivAt (fun t : ℝ => g (h₀ + t • k)) (B k) 0 :=
    hB'.comp_hasDerivAt (x := (0 : ℝ)) hline
  have hψd : HasDerivAt ψ ⟪B k, k⟫ 0 := by
    have := ((innerSL ℝ).flip k).hasFDerivAt.comp_hasDerivAt (x := (0 : ℝ)) hgl
    simpa [ψ, Function.comp_def, innerSL_apply, real_inner_comm k] using this
  have hlim := hψd.tendsto_slope_zero_right
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hm := hg (h₀ + t • k) h₀
  simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
    inner_smul_right] at hm
  simp only [ψ, zero_smul, add_zero, zero_add, smul_eq_mul]
  rw [← inner_sub_left, le_inv_mul_iff₀ ht]
  nlinarith [hm]

/-- **Adjoint problem (Equation (3)/(7)).** -/
theorem adjoint_isMinOn {B : H →L[ℝ] H} (hS : Symm B) (hpos : ∀ k, 0 ≤ ⟪B k, k⟫) {a d : H}
    (ha : B a + d = 0) :
    IsMinOn (fun x : H => (1 / 2 : ℝ) * ⟪x, B x⟫ + ⟪x, d⟫) Set.univ a := by
  rw [isMinOn_iff]
  intro x _
  have hd : d = -B a := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact ha
  subst hd
  have hp := hpos (x - a)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right] at hp
  have e1 : ⟪B x, x⟫ = ⟪x, B x⟫ := real_inner_comm x (B x)
  have e2 : ⟪B x, a⟫ = ⟪x, B a⟫ := hS x a
  have e3 : ⟪B a, x⟫ = ⟪x, B a⟫ := real_inner_comm x (B a)
  have e4 : ⟪B a, a⟫ = ⟪a, B a⟫ := real_inner_comm a (B a)
  simp only [inner_neg_right]
  linarith

end KBO
