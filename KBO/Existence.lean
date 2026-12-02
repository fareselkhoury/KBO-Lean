/-
# Existence of the inner solutions

* `exists_isMinOn_of_strongConvex`: on a real Hilbert space, a continuous, bounded-below,
  strongly convex function attains its minimum (a minimizing sequence is Cauchy; no weak
  compactness is needed).
* `Loss1.tangent_le`: a convex differentiable loss lies above its tangent line.
* `EmpiricalKBO.exists_minimizer`: the empirical inner objective has a unique minimizer.
* `EmpiricalKBO.hhat`: a choice of the minimizers, and `EmpiricalKBO.prop_3_1'`: Proposition 3.1
  with no existence hypothesis.
-/
import KBO.Empirical
import Mathlib.Analysis.SpecificLimits.Basic

open scoped RealInnerProductSpace
open Filter Topology Finset

namespace KBO

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem norm_midpoint_sq (x y : H) :
    ‖(1 / 2 : ℝ) • (x + y)‖ ^ 2 = (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 - ‖x - y‖ ^ 2 / 4 := by
  have h := parallelogram_law_with_norm ℝ x y
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  nlinarith [h]

/-- **Existence of minimizers of strongly convex functions on a Hilbert space.** -/
theorem exists_isMinOn_of_strongConvex [CompleteSpace H] {f : H → ℝ} (hf : Continuous f)
    {lam : ℝ} (hlam : 0 < lam)
    (hsc : ∀ x y, f ((1 / 2 : ℝ) • (x + y)) ≤ (f x + f y) / 2 - lam / 8 * ‖x - y‖ ^ 2)
    (hbdd : BddBelow (Set.range f)) : ∃ x, IsMinOn f Set.univ x := by
  set m := ⨅ x, f x
  have hm : ∀ x, m ≤ f x := fun x => ciInf_le hbdd x
  have hex : ∀ n : ℕ, ∃ x, f x < m + 1 / ((n : ℝ) + 1) := fun n => by
    have : m < m + 1 / ((n : ℝ) + 1) := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    exact exists_lt_of_ciInf_lt this
  choose u hu using hex
  have hdist : ∀ n k N : ℕ, N ≤ n → N ≤ k →
      dist (u n) (u k) ≤ Real.sqrt (8 / lam * (1 / ((N : ℝ) + 1))) := by
    intro n k N hn hk
    have h1 := hsc (u n) (u k)
    have h2 := hm ((1 / 2 : ℝ) • (u n + u k))
    have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    have hk' : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    have h3 := hu n
    have h4 := hu k
    have key : ‖u n - u k‖ ^ 2 ≤ 8 / lam * (1 / ((N : ℝ) + 1)) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
      nlinarith
    rw [dist_eq_norm]
    exact Real.le_sqrt_of_sq_le key
  have hb : Tendsto (fun N : ℕ => Real.sqrt (8 / lam * (1 / ((N : ℝ) + 1)))) atTop (𝓝 0) := by
    have : Tendsto (fun N : ℕ => 8 / lam * (1 / ((N : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (8 / lam)
    simpa using (Real.continuous_sqrt.tendsto 0).comp this
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0 _ hdist hb)
  refine ⟨x, ?_⟩
  have hfx : Tendsto (fun n => f (u n)) atTop (𝓝 (f x)) := (hf.tendsto x).comp hx
  have hup : Tendsto (fun n : ℕ => m + 1 / ((n : ℝ) + 1)) atTop (𝓝 m) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add m
  have hfm : Tendsto (fun n => f (u n)) atTop (𝓝 m) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun n => hm _)
      (fun n => (hu n).le)
  have hxm := tendsto_nhds_unique hfx hfm
  rw [isMinOn_iff]
  intro y _
  rw [hxm]
  exact hm y

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {X Y : Type*}

theorem Loss1.tangent_le (ℓ : Loss1 E Y) {ω : E} {y : Y}
    (hconv : ConvexOn ℝ Set.univ (fun v => ℓ.f ω v y)) (v : ℝ) :
    ℓ.f ω 0 y + ℓ.dv ω 0 y * v ≤ ℓ.f ω v y := by
  have hd0 := ℓ.hasDerivAt_v ω 0 y
  rcases lt_trichotomy v 0 with hv | hv | hv
  · have := hconv.slope_le_deriv (Set.mem_univ v) (Set.mem_univ 0) hv hd0.differentiableAt
    rw [hd0.deriv, slope_def_field] at this
    have hpos : 0 < 0 - v := by linarith
    rw [div_le_iff₀ hpos] at this
    nlinarith
  · subst hv; simp
  · have := hconv.deriv_le_slope (Set.mem_univ 0) (Set.mem_univ v) hv hd0.differentiableAt
    rw [hd0.deriv, slope_def_field] at this
    have hpos : 0 < v - 0 := by linarith
    rw [le_div_iff₀ hpos] at this
    nlinarith

theorem mul_le_quadratic {lam : ℝ} (hlam : 0 < lam) (C t : ℝ) :
    C * t ≤ lam / 2 * t ^ 2 + C ^ 2 / (2 * lam) := by
  have h2l : 0 < 2 * lam := by positivity
  rw [show lam / 2 * t ^ 2 + C ^ 2 / (2 * lam) = (lam ^ 2 * t ^ 2 + C ^ 2) / (2 * lam) by
    field_simp; ring]
  rw [le_div_iff₀ h2l]
  nlinarith [sq_nonneg (lam * t - C)]

namespace EmpiricalKBO

variable (K : EmpiricalKBO E H X Y)

theorem continuous_Lin (ω : E) : Continuous (K.Lin ω) :=
  continuous_iff_continuousAt.2 fun h => (K.hasFDerivAt_Lin ω h).continuousAt

theorem Lin_midpoint (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) (ω : E)
    (x y : H) :
    K.Lin ω ((1 / 2 : ℝ) • (x + y)) ≤ (K.Lin ω x + K.Lin ω y) / 2 - K.lam / 8 * ‖x - y‖ ^ 2 := by
  have hsum : ∑ i, K.ℓin.f ω ⟪K.φ (K.z i).1, (1 / 2 : ℝ) • (x + y)⟫ (K.z i).2 ≤
      ∑ i, (K.ℓin.f ω ⟪K.φ (K.z i).1, x⟫ (K.z i).2 + K.ℓin.f ω ⟪K.φ (K.z i).1, y⟫ (K.z i).2) / 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := (hconv ω (K.z i).2).2 (Set.mem_univ ⟪K.φ (K.z i).1, x⟫)
      (Set.mem_univ ⟪K.φ (K.z i).1, y⟫) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at this
    rw [inner_smul_right, inner_add_right, mul_add]
    exact this.trans (le_of_eq (by ring))
  have hn : (0 : ℝ) ≤ 1 / K.n := by positivity
  have hmid := norm_midpoint_sq x y
  simp only [Lin]
  rw [hmid]
  have := mul_le_mul_of_nonneg_left hsum hn
  rw [← Finset.sum_div, Finset.sum_add_distrib] at this
  nlinarith [this]

theorem Lin_bddBelow (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) (ω : E) :
    BddBelow (Set.range (K.Lin ω)) := by
  set A := (1 / K.n : ℝ) * ∑ i, K.ℓin.f ω 0 (K.z i).2
  set C := (1 / K.n : ℝ) * ∑ i, |K.ℓin.dv ω 0 (K.z i).2| * ‖K.φ (K.z i).1‖
  refine ⟨A - C ^ 2 / (2 * K.lam), ?_⟩
  rintro _ ⟨h, rfl⟩
  have hn : (0 : ℝ) ≤ 1 / K.n := by positivity
  have hterm : ∀ i, K.ℓin.f ω 0 (K.z i).2 - |K.ℓin.dv ω 0 (K.z i).2| * ‖K.φ (K.z i).1‖ * ‖h‖ ≤
      K.ℓin.f ω ⟪K.φ (K.z i).1, h⟫ (K.z i).2 := by
    intro i
    have h1 := K.ℓin.toLoss1.tangent_le (hconv ω (K.z i).2) ⟪K.φ (K.z i).1, h⟫
    have h2 : -(|K.ℓin.dv ω 0 (K.z i).2| * ‖K.φ (K.z i).1‖ * ‖h‖) ≤
        K.ℓin.dv ω 0 (K.z i).2 * ⟪K.φ (K.z i).1, h⟫ := by
      have := abs_real_inner_le_norm (K.φ (K.z i).1) h
      have h3 : |K.ℓin.dv ω 0 (K.z i).2 * ⟪K.φ (K.z i).1, h⟫| ≤
          |K.ℓin.dv ω 0 (K.z i).2| * ‖K.φ (K.z i).1‖ * ‖h‖ := by
        rw [abs_mul, mul_assoc]; gcongr
      linarith [neg_abs_le (K.ℓin.dv ω 0 (K.z i).2 * ⟪K.φ (K.z i).1, h⟫)]
    linarith
  have hs := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i (_ : i ∈ univ) => hterm i) hn
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at hs
  have hq := mul_le_quadratic K.lam_pos C ‖h‖
  simp only [Lin]
  have : A - C * ‖h‖ ≤ (1 / K.n : ℝ) * ∑ i, K.ℓin.f ω ⟪K.φ (K.z i).1, h⟫ (K.z i).2 := by
    simp only [A, C]; nlinarith [hs]
  linarith

/-- **Existence of the empirical inner solution.** -/
theorem exists_minimizer [CompleteSpace H]
    (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) (ω : E) :
    ∃ h, IsMinOn (K.Lin ω) Set.univ h :=
  exists_isMinOn_of_strongConvex (K.continuous_Lin ω) K.lam_pos (K.Lin_midpoint hconv ω)
    (K.Lin_bddBelow hconv ω)

/-- Uniqueness of the minimizer. -/
theorem minimizer_unique (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) {ω : E}
    {h h' : H} (hh : IsMinOn (K.Lin ω) Set.univ h) (hh' : IsMinOn (K.Lin ω) Set.univ h') :
    h' = h :=
  (K.gIn_stronglyMonotone hconv ω).eq_of_eq_zero K.lam_pos (K.gIn_eq_zero_of_isMinOn hh)
    (K.gIn_eq_zero_of_isMinOn hh')

noncomputable def hhat [CompleteSpace H]
    (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) (ω : E) : H :=
  Classical.choose (K.exists_minimizer hconv ω)

theorem hhat_isMinOn [CompleteSpace H]
    (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) (ω : E) :
    IsMinOn (K.Lin ω) Set.univ (K.hhat hconv ω) :=
  Classical.choose_spec (K.exists_minimizer hconv ω)

/-- **Proposition 3.1 without any existence hypothesis.** -/
theorem prop_3_1' [CompleteSpace H]
    (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) (ω₀ : E) :
    ∃! ahat : H, K.hessIn ω₀ (K.hhat hconv ω₀) ahat + K.dOut ω₀ (K.hhat hconv ω₀) = 0 ∧
      IsMinOn (K.Ladj ω₀ (K.hhat hconv ω₀)) Set.univ ahat ∧
      HasFDerivAt (fun ω => K.Lout (ω, K.hhat hconv ω))
        (K.gradPlugin ω₀ (K.hhat hconv ω₀) ahat) ω₀ :=
  K.prop_3_1 hconv (K.hhat hconv) (K.hhat_isMinOn hconv) ω₀

end EmpiricalKBO

end KBO
