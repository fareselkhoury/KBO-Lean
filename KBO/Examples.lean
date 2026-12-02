/-
# Example: instrumental-variable regression (Section 2.2) satisfies the assumptions

For a feature map, a continuous treatment feature, a continuous outcome, a ridge weight and a
regularization parameter, the squared inner and outer losses of instrumental-variable regression
form a `PopulationKBO` (`ivRegression`). Every derivative field of Assumption (D) is computed and
proved, and convexity (E) holds (`ivRegression_convex`). With a positive ridge weight, the
coercivity hypothesis of Corollary 4.2 holds (`ivRegression_coercive`). Consequently
`ivRegression_thm_4_1`, `ivRegression_cor_4_2` and `ivRegression_prop_2_2` instantiate the main
theorems, which shows that their hypotheses can be met.
-/
import KBO.CorE8
import Mathlib.Analysis.Convex.Mul

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace
open MeasureTheory ContinuousLinearMap

universe u

namespace KBO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X Y : Type*} [MeasurableSpace X]
variable [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y]

theorem convexOn_half_sq_sub (a : ℝ) : ConvexOn ℝ Set.univ (fun v : ℝ => (1 / 2 : ℝ) * (v - a) ^ 2) := by
  have h := ((Even.convexOn_pow (𝕜 := ℝ) (n := 2) even_two).translate_right (-a)).smul
    (by norm_num : (0 : ℝ) ≤ 1 / 2)
  convert h using 1
  funext v; simp only [Function.comp_apply, smul_eq_mul]; ring

/-- The inner squared loss of instrumental-variable regression, with all its derivatives. -/
noncomputable def ivInnerLoss (ψ : Y → E) (hψ : Continuous ψ) : CLoss2 E Y where
  f ω v y := (1 / 2 : ℝ) * (v - ⟪ψ y, ω⟫) ^ 2
  dω ω v y := -(v - ⟪ψ y, ω⟫) • innerSL ℝ (ψ y)
  dv ω v y := v - ⟪ψ y, ω⟫
  hasFDerivAt ω v y := by
    have hg : HasFDerivAt (fun q : E × ℝ => q.2 - ⟪ψ y, q.1⟫)
        (snd ℝ E ℝ - (innerSL ℝ (ψ y)).comp (fst ℝ E ℝ)) (ω, v) :=
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (ω, v))).sub ((innerSL ℝ (ψ y)).hasFDerivAt.comp (ω, v)
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (ω, v))))
    have := (hg.pow 2).const_mul (1 / 2 : ℝ)
    convert this using 1
    ext
    · simp; ring
    · simp
  dωv ω v y := -innerSL ℝ (ψ y)
  dvv _ _ _ := 1
  hasFDerivAt_dv ω v y := by
    have hg : HasFDerivAt (fun q : E × ℝ => q.2 - ⟪ψ y, q.1⟫)
        (snd ℝ E ℝ - (innerSL ℝ (ψ y)).comp (fst ℝ E ℝ)) (ω, v) :=
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (ω, v))).sub ((innerSL ℝ (ψ y)).hasFDerivAt.comp (ω, v)
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (ω, v))))
    convert hg using 1
    ext <;> simp
  cont_f := by fun_prop
  cont_dω := by fun_prop
  cont_dv := by fun_prop
  cont_dωv := ((innerSL ℝ).continuous.comp (hψ.comp (continuous_snd.comp continuous_snd))).neg
  cont_dvv := continuous_const
  D_dωv _ _ _ := 0
  hasFDerivAt_dωv ω v y := hasFDerivAt_const _ _
  cont_D_dωv := continuous_const
  D_dvv _ _ _ := 0
  hasFDerivAt_dvv ω v y := hasFDerivAt_const _ _
  cont_D_dvv := continuous_const

noncomputable def ivOuterLoss (r : Y → ℝ) (hr : Continuous r) (c : ℝ) : CLoss1 E Y where
  f ω v y := (1 / 2 : ℝ) * (v - r y) ^ 2 + c * ‖ω‖ ^ 2
  dω ω _ _ := (2 * c) • innerSL ℝ ω
  dv _ v y := v - r y
  hasFDerivAt ω v y := by
    have h1 : HasFDerivAt (fun q : E × ℝ => q.2 - r y) (snd ℝ E ℝ) (ω, v) :=
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (ω, v))).sub_const _
    have h2 := (hasStrictFDerivAt_norm_sq ω).hasFDerivAt.comp (ω, v)
          (hasFDerivAt_fst (𝕜 := ℝ) (p := (ω, v)))
    have := ((h1.pow 2).const_mul (1 / 2 : ℝ)).add (h2.const_mul c)
    convert this using 1
    ext
    · simp; ring
    · simp
  cont_f := by fun_prop
  cont_dω := by
    have : Continuous fun q : E × ℝ × Y => innerSL ℝ q.1 := (innerSL ℝ).continuous.comp continuous_fst
    exact this.const_smul _
  cont_dv := by fun_prop
  D_dω _ _ _ := ((2 * c) • innerSL ℝ).comp (fst ℝ E ℝ)
  hasFDerivAt_dωO ω v y := by
    have := (((2 * c) • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).comp (fst ℝ E ℝ)).hasFDerivAt (x := (ω, v))
    convert this using 1
  cont_D_dω := continuous_const
  D_dv _ _ _ := snd ℝ E ℝ
  hasFDerivAt_dvO ω v y := (hasFDerivAt_snd (𝕜 := ℝ) (p := (ω, v))).sub_const _
  cont_D_dv := continuous_const

/-- **Instrumental-variable regression as a kernel bilevel problem.** -/
noncomputable def ivRegression (φ : X → H) (hφ : StronglyMeasurable φ) (κ : ℝ)
    (hκ : ∀ x, ‖φ x‖ ^ 2 ≤ κ) (ψ : Y → E) (hψ : Continuous ψ) (r : Y → ℝ) (hr : Continuous r)
    (c lam : ℝ) (hlam : 0 < lam) (P Q : Measure (X × Y)) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] : PopulationKBO E H X Y where
  φ := φ
  φ_meas := hφ
  κ := κ
  φ_bound := hκ
  ℓin := ivInnerLoss ψ hψ
  ℓout := ivOuterLoss r hr c
  lam := lam
  lam_pos := hlam
  P := P
  Q := Q

section Instance

variable (φ : X → H) (hφ : StronglyMeasurable φ) (κ : ℝ) (hκ : ∀ x, ‖φ x‖ ^ 2 ≤ κ)
  (ψ : Y → E) (hψ : Continuous ψ) (r : Y → ℝ) (hr : Continuous r) (c lam : ℝ) (hlam : 0 < lam)
  (P Q : Measure (X × Y)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Assumption (E) holds for instrumental-variable regression. -/
theorem ivRegression_convex :
    ∀ ω y, ConvexOn ℝ Set.univ
      (fun v => (ivRegression φ hφ κ hκ ψ hψ r hr c lam hlam P Q).ℓin.f ω v y) :=
  fun ω y => by
    show ConvexOn ℝ Set.univ (fun v : ℝ => (1 / 2 : ℝ) * (v - ⟪ψ y, ω⟫) ^ 2)
    exact convexOn_half_sq_sub _

theorem ivRegression_coercive :
    ∀ ω v y, c * ‖ω‖ ^ 2 - 0 ≤ (ivRegression φ hφ κ hκ ψ hψ r hr c lam hlam P Q).ℓout.f ω v y := by
  intro ω v y
  show c * ‖ω‖ ^ 2 - 0 ≤ (1 / 2 : ℝ) * (v - r y) ^ 2 + c * ‖ω‖ ^ 2
  nlinarith [sq_nonneg (v - r y)]

variable [ProperSpace E] [CompleteSpace H]

/-- **Proposition 2.2 for instrumental-variable regression.** -/
theorem ivRegression_prop_2_2 (ω₀ : E) :
    let K := ivRegression φ hφ κ hκ ψ hψ r hr c lam hlam P Q
    let hconv := ivRegression_convex φ hφ κ hκ ψ hψ r hr c lam hlam P Q
    ∃! astar : H, K.hessIn ω₀ (K.hstar hconv ω₀) astar + K.dOut ω₀ (K.hstar hconv ω₀) = 0 ∧
      IsMinOn (K.Ladj ω₀ (K.hstar hconv ω₀)) Set.univ astar ∧
      HasFDerivAt (fun ω => K.Lout (ω, K.hstar hconv ω))
        (K.gradPop ω₀ (K.hstar hconv ω₀) astar) ω₀ :=
  (ivRegression φ hφ κ hκ ψ hψ r hr c lam hlam P Q).prop_2_2
    (ivRegression_convex φ hφ κ hκ ψ hψ r hr c lam hlam P Q) ω₀

/-- **Theorem 4.1 for instrumental-variable regression.** -/
theorem ivRegression_thm_4_1 (hκ0 : 0 ≤ κ) {Ω : Set E} (hΩ : IsCompact Ω) :
    let K := ivRegression φ hφ κ hκ ψ hψ r hr c lam hlam P Q
    let hconv := ivRegression_convex φ hφ κ hκ ψ hψ r hr c lam hlam P Q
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
            ENNReal.ofReal (Rin / Real.sqrt n) :=
  (ivRegression φ hφ κ hκ ψ hψ r hr c lam hlam P Q).thm_4_1
    (ivRegression_convex φ hφ κ hκ ψ hψ r hr c lam hlam P Q) hκ0 hΩ

/-- **Corollary 4.2 for instrumental-variable regression.** -/
theorem ivRegression_cor_4_2_hyps (hc : 0 < c) :
    0 < c ∧ (∀ ω v y, c * ‖ω‖ ^ 2 - 0 ≤
      (ivRegression φ hφ κ hκ ψ hψ r hr c lam hlam P Q).ℓout.f ω v y) :=
  ⟨hc, ivRegression_coercive φ hφ κ hκ ψ hψ r hr c lam hlam P Q⟩

end Instance

end KBO
