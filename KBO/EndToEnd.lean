/-
# Theorem 4.1 for the concrete kernel bilevel problem

For a population problem and arbitrary samples indexed by a measure space of draws, we build the
empirical problem, its inner solution, its adjoint, and the six concrete error terms of
Appendix E.1 (`errorTerms`), together with the value and gradient errors (`errF`, `errG`).

`PopulationKBO.thm_4_1`: for every compact set, there are constants depending only on the
population problem and the set (not on the samples or their number) such that the maximal
inequalities of Propositions E.5–E.6 imply the two bounds of Theorem 4.1. The pointwise error
decomposition (Proposition E.4) is discharged here with uniform constants. No independence is
used: the result holds for any sampling scheme satisfying E.5–E.6.
-/
import KBO.Uniform
import KBO.Generalization

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace ENNReal
open MeasureTheory Filter Topology ContinuousLinearMap Metric

universe u

namespace KBO

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X Y : Type*} [MeasurableSpace X]
variable [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y]

namespace EmpiricalKBO

variable (K : EmpiricalKBO E H X Y) [CompleteSpace H]

noncomputable def ahat (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) (ω : E) :
    H :=
  ((K.hessIn_coercive hconv ω (K.hhat hconv ω)).toEquiv K.lam_pos).symm
    (-K.dOut ω (K.hhat hconv ω))

theorem ahat_adj (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) (ω : E) :
    K.hessIn ω (K.hhat hconv ω) (K.ahat hconv ω) + K.dOut ω (K.hhat hconv ω) = 0 := by
  have := ((K.hessIn_coercive hconv ω (K.hhat hconv ω)).toEquiv K.lam_pos).apply_symm_apply
    (-K.dOut ω (K.hhat hconv ω))
  rw [Coercive.toEquiv_apply] at this
  rw [ahat, this]; abel

theorem hasFDerivAt_Fhat (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y))
    (ω₀ : E) :
    HasFDerivAt (fun ω => K.Lout (ω, K.hhat hconv ω))
      (K.gradPlugin ω₀ (K.hhat hconv ω₀) (K.ahat hconv ω₀)) ω₀ := by
  obtain ⟨a, ⟨ha, -, hF⟩, -⟩ := K.prop_3_1' hconv ω₀
  have hcoer := K.hessIn_coercive hconv ω₀ (K.hhat hconv ω₀)
  have h1 : K.hessIn ω₀ (K.hhat hconv ω₀) (K.ahat hconv ω₀ - a) = 0 := by
    rw [map_sub]; exact sub_eq_zero.2 (add_right_cancel ((K.ahat_adj hconv ω₀).trans ha.symm))
  have h0 := hcoer.norm_le_of_eq K.lam_pos h1
  rw [norm_zero, zero_div] at h0
  rw [sub_eq_zero.1 (norm_le_zero_iff.1 h0)]
  exact hF

end EmpiricalKBO

namespace PopulationKBO

variable (K : PopulationKBO E H X Y)

/-- The empirical problem built from inner and outer samples. -/
noncomputable def emp {n m : ℕ} (zz : Fin n → X × Y) (zz' : Fin m → X × Y) :
    EmpiricalKBO E H X Y where
  φ := K.φ
  ℓin := K.ℓin.toLoss2
  ℓout := K.ℓout.toLoss1
  lam := K.lam
  lam_pos := K.lam_pos
  n := n
  m := m
  z := zz
  z' := zz'

variable [ProperSpace E] [CompleteSpace H]
variable (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y))

noncomputable def errorTerms {S : Type*} {n m : ℕ} (z : S → Fin n → X × Y)
    (z' : S → Fin m → X × Y) : ErrorTerms S E where
  δout s ω := |K.Lout (ω, K.hstar hconv ω) - (K.emp (z s) (z' s)).Lout (ω, K.hstar hconv ω)|
  dω_δout s ω := ‖K.dωOut ω (K.hstar hconv ω) - (K.emp (z s) (z' s)).dωOut ω (K.hstar hconv ω)‖
  dh_δout s ω := ‖K.dOut ω (K.hstar hconv ω) - (K.emp (z s) (z' s)).dOut ω (K.hstar hconv ω)‖
  dh_δin s ω := ‖K.gIn (ω, K.hstar hconv ω) - (K.emp (z s) (z' s)).gIn (ω, K.hstar hconv ω)‖
  dh2_δin s ω :=
    ‖K.hessIn ω (K.hstar hconv ω) - (K.emp (z s) (z' s)).hessIn ω (K.hstar hconv ω)‖
  dωh_δin s ω :=
    ‖K.crossIn ω (K.hstar hconv ω) - (K.emp (z s) (z' s)).crossIn ω (K.hstar hconv ω)‖

noncomputable def errF {S : Type*} {n m : ℕ} (z : S → Fin n → X × Y) (z' : S → Fin m → X × Y)
    (s : S) (ω : E) : ℝ :=
  |K.Lout (ω, K.hstar hconv ω) - (K.emp (z s) (z' s)).Lout (ω, (K.emp (z s) (z' s)).hhat hconv ω)|

noncomputable def errG {S : Type*} {n m : ℕ} (z : S → Fin n → X × Y) (z' : S → Fin m → X × Y)
    (s : S) (ω : E) : ℝ :=
  ‖K.gradPop ω (K.hstar hconv ω) (K.astar hconv ω) -
    (K.emp (z s) (z' s)).gradPlugin ω ((K.emp (z s) (z' s)).hhat hconv ω)
      ((K.emp (z s) (z' s)).ahat hconv ω)‖

/-- **Theorem 4.1 for the concrete kernel bilevel problem.** -/
theorem thm_4_1 (hκ0 : 0 ≤ K.κ) {Ω : Set E} (hΩ : IsCompact Ω) :
    ∃ Cin Cout : ℝ, 0 ≤ Cin ∧ 0 ≤ Cout ∧
    ∀ (S : Type u) [MeasurableSpace S] (μ : Measure S) (n m : ℕ) (z : S → Fin n → X × Y)
      (z' : S → Fin m → X × Y) (Rout Rin : ℝ),
      MaximalInequalities μ Ω (K.errorTerms hconv z z') Rout Rin m n →
      SupMeasurable μ Ω (K.errorTerms hconv z z') →
      expSup μ Ω (K.errF hconv z z') ≤
          ENNReal.ofReal (Rout / Real.sqrt m) + ENNReal.ofReal (Cout / K.lam) *
            ENNReal.ofReal (Rin / Real.sqrt n) ∧
      expSup μ Ω (K.errG hconv z z') ≤
          ENNReal.ofReal (Rout / Real.sqrt m) + ENNReal.ofReal (Cin / K.lam) *
            ENNReal.ofReal (Rout / Real.sqrt m)
          + ENNReal.ofReal (Cout * Cin / K.lam ^ 2) * ENNReal.ofReal (Rin / Real.sqrt n)
          + ENNReal.ofReal (Cout / K.lam) * ENNReal.ofReal (Rin / Real.sqrt n)
          + ENNReal.ofReal (Cout / K.lam * (1 + 2 * Cin / K.lam + Cin ^ 2 / K.lam ^ 2)) *
            ENNReal.ofReal (Rin / Real.sqrt n) := by
  -- Proposition D.1: the range `V = [-Bκ/λ, Bκ/λ]`
  obtain ⟨B, hB0, hB⟩ := exists_bound_on (G := ℝ) K.ℓin.cont_dv hΩ 0
  set R := B * K.κ / K.lam
  have hR0 : 0 ≤ R := div_nonneg (mul_nonneg hB0 hκ0) K.lam_pos.le
  set V := Set.Icc (-R) R
  have hVc : Convex ℝ V := convex_Icc _ _
  have hBω : ∀ ω ∈ Ω, ∀ y, |K.ℓin.dv ω 0 y| ≤ B := fun ω hω y => by
    simpa [Real.norm_eq_abs] using hB ω hω 0 (by simp) y
  -- Proposition D.3: local bounds on `Ω × V × Y`
  obtain ⟨Mout, hMout0, hMout⟩ := exists_bound_on (G := ℝ) K.ℓout.cont_dv hΩ R
  obtain ⟨Min, hMin0, hMin⟩ := exists_bound_on (G := E →L[ℝ] ℝ) K.ℓin.cont_dωv hΩ R
  obtain ⟨Mb1, hMb10, hMb1⟩ := exists_bound_on (G := E × ℝ →L[ℝ] ℝ) K.ℓout.cont_D_dv hΩ R
  obtain ⟨Mb2, hMb20, hMb2⟩ := exists_bound_on (G := E × ℝ →L[ℝ] (E →L[ℝ] ℝ)) K.ℓout.cont_D_dω hΩ R
  obtain ⟨Mb3, hMb30, hMb3⟩ := exists_bound_on (G := E × ℝ →L[ℝ] ℝ) K.ℓin.cont_D_dvv hΩ R
  obtain ⟨Mb4, hMb40, hMb4⟩ := exists_bound_on (G := E × ℝ →L[ℝ] (E →L[ℝ] ℝ)) K.ℓin.cont_D_dωv hΩ R
  set Mbout := max Mb1 Mb2
  set Mbin := max Mb3 Mb4
  set sκ := Real.sqrt K.κ
  set Cout := max (Mout * sκ) (max (Mbout * K.κ) (Mbout * sκ))
  set Cin := max (Mbin * K.κ * sκ) (max (Mbin * K.κ) (Min * sκ))
  have hCout0 : 0 ≤ Cout := le_max_of_le_left (by positivity)
  have hCin0 : 0 ≤ Cin := le_max_of_le_right (le_max_of_le_left (by positivity))
  have memV : ∀ {v : ℝ}, v ∈ V → |v| ≤ R := fun hv => abs_le.2 hv
  refine ⟨Cin, Cout, hCin0, hCout0, ?_⟩
  intro S _ μ n m z z' Rout Rin hmax hmeas
  -- population range
  have hVpop : ∀ ω ∈ Ω, ∀ x, ⟪K.φ x, K.hstar hconv ω⟫ ∈ V := fun ω hω x =>
    abs_le.1 (K.abs_hstar_le hconv hB0 hκ0 (hBω ω hω) x)
  -- empirical range
  have hVemp : ∀ s, ∀ ω ∈ Ω, ∀ x,
      ⟪K.φ x, (K.emp (z s) (z' s)).hhat hconv ω⟫ ∈ V := fun s ω hω x =>
    abs_le.1 ((K.emp (z s) (z' s)).abs_hhat_le hconv
      ((K.emp (z s) (z' s)).hhat_isMinOn hconv ω) hB0 hκ0 (fun i => hBω ω hω _) K.φ_bound x)
  constructor
  · refine thm_4_1_value (K.errorTerms hconv z z') K.lam_pos hCout0 hmax hmeas _ ?_
    intro s ω hω
    have := (K.emp (z s) (z' s)).prop_E_4_value (Cout := Cout) hconv
      ((K.emp (z s) (z' s)).hhat_isMinOn hconv ω) (K.toPopulationData hconv ω) K.φ_bound
      hMout0 (hVpop ω hω) (hVemp s ω hω)
      (fun v hv v' hv' y => K.ℓout.toLoss1.lipschitz_v hVc
        (fun v hv => by simpa [Real.norm_eq_abs] using hMout ω hω v (memV hv) y) hv' hv)
      (le_max_left _ _)
    exact this
  · refine thm_4_1_grad (K.errorTerms hconv z z') K.lam_pos hCin0 hCout0 hmax hmeas _ ?_
    intro s ω hω
    set Ks := K.emp (z s) (z' s)
    have hconv' : ∀ ω y, ConvexOn ℝ Set.univ (fun v => Ks.ℓin.f ω v y) := hconv
    have l1 : ∀ v ∈ V, ∀ v' ∈ V, ∀ y, |Ks.ℓin.dvv ω v y - Ks.ℓin.dvv ω v' y| ≤ Mbin * |v - v'| := by
      intro v hv v' hv' y
      have := joint_lipschitz_v K.ℓin.hasFDerivAt_dvv hVc (M := Mbin)
        (fun v hv y => (hMb3 ω hω v (memV hv) y).trans (le_max_left _ _)) hv' hv y
      simpa [Real.norm_eq_abs] using this
    have l2 : ∀ v ∈ V, ∀ v' ∈ V, ∀ y, ‖Ks.ℓin.dωv ω v y - Ks.ℓin.dωv ω v' y‖ ≤ Mbin * |v - v'| :=
      fun v hv v' hv' y => joint_lipschitz_v K.ℓin.hasFDerivAt_dωv hVc (M := Mbin)
        (fun v hv y => (hMb4 ω hω v (memV hv) y).trans (le_max_right _ _)) hv' hv y
    have l3 : ∀ v ∈ V, ∀ v' ∈ V, ∀ y, |Ks.ℓout.dv ω v y - Ks.ℓout.dv ω v' y| ≤ Mbout * |v - v'| := by
      intro v hv v' hv' y
      have := joint_lipschitz_v K.ℓout.hasFDerivAt_dvO hVc (M := Mbout)
        (fun v hv y => (hMb1 ω hω v (memV hv) y).trans (le_max_left _ _)) hv' hv y
      simpa [Real.norm_eq_abs] using this
    have l4 : ∀ v ∈ V, ∀ v' ∈ V, ∀ y, ‖Ks.ℓout.dω ω v y - Ks.ℓout.dω ω v' y‖ ≤ Mbout * |v - v'| :=
      fun v hv v' hv' y => joint_lipschitz_v K.ℓout.hasFDerivAt_dωO hVc (M := Mbout)
        (fun v hv y => (hMb2 ω hω v (memV hv) y).trans (le_max_right _ _)) hv' hv y
    have b1 : ∀ i, ‖Ks.ℓin.dωv ω ⟪Ks.φ (Ks.z i).1, Ks.hhat hconv' ω⟫ (Ks.z i).2‖ ≤ Min :=
      fun i => hMin ω hω _ (memV (hVemp s ω hω _)) _
    have bd_d : ‖(K.toPopulationData hconv ω).d‖ ≤ Cout :=
      (K.norm_dOut_le hMout0 (fun v hv y => by
          simpa [Real.norm_eq_abs] using hMout ω hω v (memV hv) y) (hVpop ω hω)).trans
        (le_max_left _ _)
    have bd_A : ‖(K.toPopulationData hconv ω).A‖ ≤ Cin :=
      (K.norm_crossIn_le hMin0 (fun v hv y => hMin ω hω v (memV hv) y) (hVpop ω hω)).trans
        (le_max_of_le_right (le_max_right _ _))
    have := Ks.prop_E_4_grad hconv' (Ks.hhat_isMinOn hconv' ω) (Ks.ahat_adj hconv' ω)
      (K.toPopulationData hconv ω) K.φ_bound hκ0 hMin0 (le_max_of_le_left hMb30)
      (le_max_of_le_left hMb10) (hVpop ω hω) (hVemp s ω hω) l1 l2 l3 l4 b1
      (le_max_of_le_right (le_max_right _ _)) (le_max_of_le_right (le_max_left _ _))
      (le_max_left _ _) (le_max_of_le_right (le_max_left _ _))
      (le_max_of_le_right (le_max_right _ _)) bd_d bd_A
    rw [K.totalGrad_toPopulationData] at this
    exact this

end PopulationKBO

end KBO
