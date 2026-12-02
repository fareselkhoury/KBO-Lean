/-
# Proposition E.4 for the empirical plug-in estimators

We instantiate the abstract error decomposition (`KBO.ErrorDecomposition`) with the empirical
objects of `KBO.EmpiricalKBO`, using the Lipschitz estimates of Proposition E.2 proved in
`KBO.Bounds`. The population side is abstract (`PopulationData`): its properties are those
established in Propositions B.1–B.4 for the population objectives.

The resulting point-wise bounds are exactly the hypotheses of `KBO.thm_4_1_value` and
`KBO.thm_4_1_grad`.
-/
import KBO.Bounds
import KBO.ErrorDecomposition

open scoped RealInnerProductSpace
open ContinuousLinearMap Finset

namespace KBO

structure PopulationData (E H : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (lam : ℝ) where
  hstar : H
  g : H → H
  Lout : H → ℝ
  gω : E →L[ℝ] ℝ
  A : E →L[ℝ] H
  B : H →L[ℝ] H
  d : H
  a : H
  g_hstar : g hstar = 0
  adj : B a + d = 0
  coercive : Coercive B lam

namespace EmpiricalKBO

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {X Y : Type*}
variable (K : EmpiricalKBO E H X Y)

omit [CompleteSpace H] in
theorem gradPlugin_eq_totalGrad (ω : E) (h a : H) :
    K.gradPlugin ω h a = totalGrad (K.dωOut ω h) (K.crossIn ω h) a := by
  ext v
  simp [gradPlugin, totalGrad, dωOut, crossIn, inner_sum, inner_smul_right, Finset.mul_sum,
    real_inner_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

omit [CompleteSpace H] in
/-- **Proposition E.4 (value function), empirical instance.** -/
theorem prop_E_4_value (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) {ω : E}
    {hhat : H} (hmin : IsMinOn (K.Lin ω) Set.univ hhat) (P : PopulationData E H K.lam)
    {κ Mout Cout : ℝ} {V : Set ℝ} (hκ : ∀ x, ‖K.φ x‖ ^ 2 ≤ κ) (hMout : 0 ≤ Mout)
    (hV : ∀ x, ⟪K.φ x, P.hstar⟫ ∈ V) (hV' : ∀ x, ⟪K.φ x, hhat⟫ ∈ V)
    (hlip : ∀ v ∈ V, ∀ v' ∈ V, ∀ y, |K.ℓout.f ω v y - K.ℓout.f ω v' y| ≤ Mout * |v - v'|)
    (hC : Mout * Real.sqrt κ ≤ Cout) :
    |P.Lout P.hstar - K.Lout (ω, hhat)| ≤ |P.Lout P.hstar - K.Lout (ω, P.hstar)|
      + Cout / K.lam * ‖P.g P.hstar - K.gIn (ω, P.hstar)‖ := by
  have hCout : 0 ≤ Cout := le_trans (by positivity) hC
  refine value_error_bound (Lout := P.Lout) (Louthat := fun h => K.Lout (ω, h))
    (ghat := fun h => K.gIn (ω, h)) K.lam_pos (K.gIn_stronglyMonotone hconv ω)
    (K.gIn_eq_zero_of_isMinOn hmin) P.g_hstar hCout ?_
  refine (K.Lout_lipschitz hκ hMout ω hlip hV hV').trans ?_
  gcongr

/-- **Proposition E.4 (gradient), empirical instance.** -/
theorem prop_E_4_grad (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) {ω : E}
    {hhat ahat : H} (hmin : IsMinOn (K.Lin ω) Set.univ hhat)
    (hadj : K.hessIn ω hhat ahat + K.dOut ω hhat = 0) (P : PopulationData E H K.lam)
    {κ Min Mbin Mbout Cin Cout : ℝ} {V : Set ℝ} (hκ : ∀ x, ‖K.φ x‖ ^ 2 ≤ κ) (hκ0 : 0 ≤ κ)
    (hMin : 0 ≤ Min) (hMbin : 0 ≤ Mbin) (hMbout : 0 ≤ Mbout)
    (hV : ∀ x, ⟪K.φ x, P.hstar⟫ ∈ V) (hV' : ∀ x, ⟪K.φ x, hhat⟫ ∈ V)
    (lip_dvv : ∀ v ∈ V, ∀ v' ∈ V, ∀ y, |K.ℓin.dvv ω v y - K.ℓin.dvv ω v' y| ≤ Mbin * |v - v'|)
    (lip_dωv : ∀ v ∈ V, ∀ v' ∈ V, ∀ y, ‖K.ℓin.dωv ω v y - K.ℓin.dωv ω v' y‖ ≤ Mbin * |v - v'|)
    (lip_dv : ∀ v ∈ V, ∀ v' ∈ V, ∀ y, |K.ℓout.dv ω v y - K.ℓout.dv ω v' y| ≤ Mbout * |v - v'|)
    (lip_dω : ∀ v ∈ V, ∀ v' ∈ V, ∀ y, ‖K.ℓout.dω ω v y - K.ℓout.dω ω v' y‖ ≤ Mbout * |v - v'|)
    (bd_dωv : ∀ i, ‖K.ℓin.dωv ω ⟪K.φ (K.z i).1, hhat⟫ (K.z i).2‖ ≤ Min)
    (hC1 : Mbout * Real.sqrt κ ≤ Cout) (hC2 : Mbout * κ ≤ Cout)
    (hC3 : Mbin * κ * Real.sqrt κ ≤ Cin) (hC4 : Mbin * κ ≤ Cin) (hC5 : Min * Real.sqrt κ ≤ Cin)
    (bd_d : ‖P.d‖ ≤ Cout) (bd_A : ‖P.A‖ ≤ Cin) :
    ‖totalGrad P.gω P.A P.a - K.gradPlugin ω hhat ahat‖ ≤
      ‖P.gω - K.dωOut ω P.hstar‖ + Cin / K.lam * ‖P.d - K.dOut ω P.hstar‖
        + Cout * Cin / K.lam ^ 2 * ‖P.B - K.hessIn ω P.hstar‖
        + Cout / K.lam * ‖P.A - K.crossIn ω P.hstar‖
        + Cout / K.lam * (1 + 2 * Cin / K.lam + Cin ^ 2 / K.lam ^ 2)
          * ‖P.g P.hstar - K.gIn (ω, P.hstar)‖ := by
  let D : GradErrorData E H K.lam Cin Cout :=
    { hstar := P.hstar, hhat := hhat, g := P.g, gω := P.gω, A := P.A, B := P.B, d := P.d,
      a := P.a, ghat := fun h => K.gIn (ω, h), gωhat := K.dωOut ω, Ahat := K.crossIn ω,
      Bhat := K.hessIn ω, dhat := K.dOut ω, ahat := ahat,
      g_hstar := P.g_hstar, ghat_hhat := K.gIn_eq_zero_of_isMinOn hmin, adj := P.adj,
      adj_hat := hadj, mono := K.gIn_stronglyMonotone hconv ω, coercive := P.coercive,
      coercive_hat := K.hessIn_coercive hconv ω hhat,
      lip_gω := (K.dωOut_lipschitz hκ hMbout ω lip_dω hV hV').trans (by gcongr),
      lip_d := (K.dOut_lipschitz hκ hκ0 hMbout ω lip_dv hV hV').trans (by gcongr),
      lip_B := (K.hessIn_lipschitz hκ hκ0 hMbin ω lip_dvv hV hV').trans (by gcongr),
      lip_A := (K.crossIn_lipschitz hκ hκ0 hMbin ω lip_dωv hV hV').trans (by gcongr),
      bd_d := bd_d, bd_A := bd_A,
      bd_Ahat := (K.norm_crossIn_le hκ hMin ω hhat bd_dωv).trans hC5 }
  have := D.grad_error_bound K.lam_pos
  rw [K.gradPlugin_eq_totalGrad]
  exact this

end EmpiricalKBO

end KBO
