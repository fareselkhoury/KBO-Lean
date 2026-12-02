/-
# Functional implicit differentiation (Proposition B.4 / Proposition 2.2)

We prove an abstract version of the functional implicit differentiation result used for the
kernel bilevel problem. The setting is a parameter space (any real normed space), a real Hilbert
space (the RKHS), the partial gradient of the inner objective, the inner solution characterized
as its zero, and the outer objective with the associated value function.

Assuming the partial gradient is strongly monotone in `h` (Proposition B.3) and Fréchet
differentiable at the point (Propositions B.1–B.2), we show that:

1. the inner solution is Fréchet differentiable, with Jacobian solving Equation (1);
2. the value function is differentiable, with the derivative of Equation (2)/(6), where the
   adjoint is the unique solution of the adjoint equation, i.e. the minimizer of the adjoint
   objective (Equation (3)/(7)).

The proof does not invoke an implicit function theorem: it uses strong monotonicity directly to
get a local Lipschitz bound on the inner solution and a first-order expansion, and Lax–Milgram
for the invertibility of the Hessian.
-/
import KBO.Coercive
import Mathlib.Analysis.Calculus.FDeriv.Prod

open scoped RealInnerProductSpace
open Filter Topology Asymptotics ContinuousLinearMap

namespace KBO

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

structure ImplicitDiffData (g : E × H → H) (hstar : E → H) (lam : ℝ) (ω₀ : E) where
  /-- the regularization parameter is positive -/
  lam_pos : 0 < lam
  crit : ∀ ω, g (ω, hstar ω) = 0
  mono : ∀ ω, StronglyMonotone (fun h => g (ω, h)) lam
  G' : E × H →L[ℝ] H
  hasFDerivAt : HasFDerivAt g G' (ω₀, hstar ω₀)

namespace ImplicitDiffData

variable {g : E × H → H} {hstar : E → H} {lam : ℝ} {ω₀ : E}
variable (D : ImplicitDiffData g hstar lam ω₀)
include D

noncomputable def A : E →L[ℝ] H := D.G'.comp (inl ℝ E H)

noncomputable def B : H →L[ℝ] H := D.G'.comp (inr ℝ E H)

theorem G'_apply (v : E) (k : H) : D.G' (v, k) = D.A v + D.B k := by
  have : ((v, k) : E × H) = (v, 0) + (0, k) := by simp
  rw [this, map_add]; rfl

/-- The partial derivative of the inner gradient in the inner variable. -/
theorem hasFDerivAt_right : HasFDerivAt (fun h => g (ω₀, h)) D.B (hstar ω₀) := by
  have := D.hasFDerivAt.comp (hstar ω₀) (hasFDerivAt_prodMk_right ω₀ (hstar ω₀))
  simpa [B] using this

theorem hasFDerivAt_left : HasFDerivAt (fun ω => g (ω, hstar ω₀)) D.A ω₀ := by
  have := D.hasFDerivAt.comp ω₀ (hasFDerivAt_prodMk_left (𝕜 := ℝ) ω₀ (hstar ω₀))
  simpa [A] using this

theorem coercive_B : Coercive D.B lam := Coercive.of_hasFDerivAt (D.mono ω₀) D.hasFDerivAt_right

theorem norm_sub_le (ω : E) : ‖hstar ω - hstar ω₀‖ ≤ (1 / lam) * ‖g (ω, hstar ω₀)‖ := by
  have := (D.mono ω).norm_sub_le D.lam_pos (D.crit ω) (hstar ω₀)
  rw [norm_sub_rev] at this
  calc ‖hstar ω - hstar ω₀‖ ≤ ‖g (ω, hstar ω₀)‖ / lam := this
    _ = (1 / lam) * ‖g (ω, hstar ω₀)‖ := by ring

theorem isBigO_sub : (fun ω => hstar ω - hstar ω₀) =O[𝓝 ω₀] (fun ω => ω - ω₀) := by
  have h1 : (fun ω => hstar ω - hstar ω₀) =O[𝓝 ω₀] (fun ω => g (ω, hstar ω₀)) :=
    IsBigO.of_bound (1 / lam) (Eventually.of_forall fun ω => D.norm_sub_le ω)
  have h2 : (fun ω => g (ω, hstar ω₀) - g (ω₀, hstar ω₀)) =O[𝓝 ω₀] (fun ω => ω - ω₀) :=
    HasFDerivAtFilter.isBigO_sub D.hasFDerivAt_left
  simp only [D.crit ω₀, sub_zero] at h2
  exact h1.trans h2

theorem tendsto : Tendsto hstar (𝓝 ω₀) (𝓝 (hstar ω₀)) := by
  have h : Tendsto (fun ω => ω - ω₀) (𝓝 ω₀) (𝓝 0) := tendsto_sub_nhds_zero_iff.2 tendsto_id
  have := D.isBigO_sub.trans_tendsto h
  exact tendsto_sub_nhds_zero_iff.1 this

variable [CompleteSpace H]

noncomputable def J : E →L[ℝ] H :=
  -(((D.coercive_B.toEquiv D.lam_pos).symm : H →L[ℝ] H).comp D.A)

theorem B_J (v : E) : D.B (D.J v) = - D.A v := by
  have := (D.coercive_B.toEquiv D.lam_pos).apply_symm_apply (D.A v)
  rw [Coercive.toEquiv_apply] at this
  simp [J, map_neg, this]

/-- **Implicit differentiation (Equation (1)).** -/
theorem hasFDerivAt_hstar : HasFDerivAt hstar D.J ω₀ := by
  -- little-o expansion of `g` at `(ω₀, h⋆)`, composed with `ω ↦ (ω, h⋆_ω)`
  have hg := HasFDerivAtFilter.isLittleO D.hasFDerivAt
  have hT : Tendsto (fun ω => (ω, hstar ω)) (𝓝 ω₀) (𝓝 (ω₀, hstar ω₀)) :=
    tendsto_id.prodMk_nhds D.tendsto
  have h1 := hg.comp_tendsto hT
  -- the right-hand side is `O(ω - ω₀)`
  have h2 : (fun ω => (ω, hstar ω) - (ω₀, hstar ω₀)) =O[𝓝 ω₀] (fun ω => ω - ω₀) := by
    have := (isBigO_refl (fun ω => ω - ω₀) (𝓝 ω₀)).prod_left D.isBigO_sub
    simpa [Function.comp_def, Prod.mk_sub_mk] using this
  have h3 := h1.trans_isBigO h2
  -- since `g(ω, h⋆_ω) = 0`, we get `A δω + B δh = o(δω)`
  have h4 : (fun ω => D.B (hstar ω - hstar ω₀ - D.J (ω - ω₀))) =o[𝓝 ω₀] (fun ω => ω - ω₀) := by
    refine (h3.neg_left).congr_left fun ω => ?_
    simp only [Function.comp_apply, D.crit, sub_self, zero_sub, Prod.mk_sub_mk, D.G'_apply,
      map_sub, D.B_J, neg_add_rev, sub_neg_eq_add, neg_neg]
    abel
  -- coercivity of `B` gives `δh - J δω = o(δω)`
  have h5 : (fun ω => hstar ω - hstar ω₀ - D.J (ω - ω₀)) =O[𝓝 ω₀]
      (fun ω => D.B (hstar ω - hstar ω₀ - D.J (ω - ω₀))) := by
    refine IsBigO.of_bound (1 / lam) (Eventually.of_forall fun ω => ?_)
    have := D.coercive_B.norm_le_div D.lam_pos (hstar ω - hstar ω₀ - D.J (ω - ω₀))
    calc _ ≤ _ := this
      _ = _ := by ring
  exact HasFDerivAtFilter.of_isLittleO (h5.trans_isLittleO h4)

/-- **Proposition B.4 (total gradient via the adjoint).** -/
theorem hasFDerivAt_value {Lout : E × H → ℝ} {Lout' : E × H →L[ℝ] ℝ}
    (hLout : HasFDerivAt Lout Lout' (ω₀, hstar ω₀)) {d : H}
    (hd : ∀ k, Lout' (0, k) = ⟪d, k⟫) (hS : Symm D.B) {astar : H}
    (ha : D.B astar + d = 0) :
    HasFDerivAt (fun ω => Lout (ω, hstar ω))
      (Lout'.comp (inl ℝ E H) + (innerSL ℝ astar).comp D.A) ω₀ := by
  have hpair : HasFDerivAt (fun ω => (ω, hstar ω)) ((ContinuousLinearMap.id ℝ E).prod D.J) ω₀ :=
    (hasFDerivAt_id ω₀).prodMk D.hasFDerivAt_hstar
  have hcomp := hLout.comp ω₀ hpair
  convert hcomp using 1
  ext v
  have hdd : d = - D.B astar := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact ha
  have hsplit : Lout' (v, D.J v) = Lout' (v, 0) + Lout' (0, D.J v) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  simp only [add_apply, comp_apply, inl_apply, innerSL_apply, prod_apply, id_apply, hsplit, hd,
    hdd, inner_neg_left]
  rw [hS, D.B_J, inner_neg_right, neg_neg]

end ImplicitDiffData

end KBO
