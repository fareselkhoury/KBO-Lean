/-
# Generalization bounds: Theorem 4.1 and Corollary 4.2 (abstract form)

The samples are modelled by an abstract probability space; all error quantities are functions
of the draw and of the parameter.

The proof of Theorem 4.1 in the paper (Appendix E.3) combines the point-wise error decomposition
of Proposition E.4 with the maximal inequalities of Propositions E.5–E.6. In this file the
maximal inequalities are taken as hypotheses (`MaximalInequalities`), so that the results apply
to any sampling scheme; they are proved for i.i.d. samples in `Uniform56.lean`. Expectations of
suprema are expressed as lower Lebesgue integrals (`expSup`), which avoids integrability
side-conditions.
-/
import KBO.ProjectedGD
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Probability.Moments.Variance

open scoped ENNReal
open MeasureTheory Finset

namespace KBO

variable {S Θ : Type*} [MeasurableSpace S]

noncomputable def expSup (μ : Measure S) (Ω : Set Θ) (f : S → Θ → ℝ) : ℝ≥0∞ :=
  ∫⁻ s, ⨆ ω ∈ Ω, ENNReal.ofReal (f s ω) ∂μ

structure ErrorTerms (S Θ : Type*) where
  δout : S → Θ → ℝ      -- `|L_out(ω,h⋆) - L̂_out(ω,h⋆)|`
  dω_δout : S → Θ → ℝ   -- `‖∂_ω L_out - ∂_ω L̂_out‖` at `h⋆`
  dh_δout : S → Θ → ℝ   -- `‖∂_h L_out - ∂_h L̂_out‖` at `h⋆`
  dh_δin : S → Θ → ℝ    -- `‖∂_h L_in - ∂_h L̂_in‖` at `h⋆`
  dh2_δin : S → Θ → ℝ   -- `‖∂²_h L_in - ∂²_h L̂_in‖_op` at `h⋆`
  dωh_δin : S → Θ → ℝ   -- `‖∂²_{ω,h} L_in - ∂²_{ω,h} L̂_in‖_op` at `h⋆`

/-- **Propositions E.5 and E.6 (maximal inequalities), as hypotheses.** -/
structure MaximalInequalities (μ : Measure S) (Ω : Set Θ) (T : ErrorTerms S Θ)
    (Rout Rin : ℝ) (m n : ℕ) : Prop where
  δout : expSup μ Ω T.δout ≤ ENNReal.ofReal (Rout / Real.sqrt m)          -- Prop. E.5
  dω_δout : expSup μ Ω T.dω_δout ≤ ENNReal.ofReal (Rout / Real.sqrt m)    -- Prop. E.5
  dh_δout : expSup μ Ω T.dh_δout ≤ ENNReal.ofReal (Rout / Real.sqrt m)    -- Prop. E.6
  dh_δin : expSup μ Ω T.dh_δin ≤ ENNReal.ofReal (Rin / Real.sqrt n)       -- Prop. E.6
  dh2_δin : expSup μ Ω T.dh2_δin ≤ ENNReal.ofReal (Rin / Real.sqrt n)     -- Prop. E.6
  dωh_δin : expSup μ Ω T.dωh_δin ≤ ENNReal.ofReal (Rin / Real.sqrt n)     -- Prop. E.6

/-- Measurability of the suprema (the paper treats these implicitly). -/
structure SupMeasurable (μ : Measure S) (Ω : Set Θ) (T : ErrorTerms S Θ) : Prop where
  δout : AEMeasurable (fun s => ⨆ ω ∈ Ω, ENNReal.ofReal (T.δout s ω)) μ
  dω_δout : AEMeasurable (fun s => ⨆ ω ∈ Ω, ENNReal.ofReal (T.dω_δout s ω)) μ
  dh_δout : AEMeasurable (fun s => ⨆ ω ∈ Ω, ENNReal.ofReal (T.dh_δout s ω)) μ
  dh_δin : AEMeasurable (fun s => ⨆ ω ∈ Ω, ENNReal.ofReal (T.dh_δin s ω)) μ
  dh2_δin : AEMeasurable (fun s => ⨆ ω ∈ Ω, ENNReal.ofReal (T.dh2_δin s ω)) μ
  dωh_δin : AEMeasurable (fun s => ⨆ ω ∈ Ω, ENNReal.ofReal (T.dωh_δin s ω)) μ

section Aux

variable {Ω : Set Θ}

theorem iSup_ofReal_add_le (f g : Θ → ℝ) :
    (⨆ ω ∈ Ω, ENNReal.ofReal (f ω + g ω)) ≤
      (⨆ ω ∈ Ω, ENNReal.ofReal (f ω)) + ⨆ ω ∈ Ω, ENNReal.ofReal (g ω) := by
  refine iSup₂_le fun ω hω => ENNReal.ofReal_add_le.trans ?_
  gcongr
  · exact le_iSup₂ (f := fun ω _ => ENNReal.ofReal (f ω)) ω hω
  · exact le_iSup₂ (f := fun ω _ => ENNReal.ofReal (g ω)) ω hω

theorem iSup_ofReal_const_mul {c : ℝ} (hc : 0 ≤ c) (f : Θ → ℝ) :
    (⨆ ω ∈ Ω, ENNReal.ofReal (c * f ω)) ≤ ENNReal.ofReal c * ⨆ ω ∈ Ω, ENNReal.ofReal (f ω) := by
  refine iSup₂_le fun ω hω => ?_
  rw [ENNReal.ofReal_mul hc]
  gcongr
  exact le_iSup₂ (f := fun ω _ => ENNReal.ofReal (f ω)) ω hω

theorem iSup_ofReal_mono {f g : Θ → ℝ} (h : ∀ ω ∈ Ω, f ω ≤ g ω) :
    (⨆ ω ∈ Ω, ENNReal.ofReal (f ω)) ≤ ⨆ ω ∈ Ω, ENNReal.ofReal (g ω) :=
  iSup₂_mono fun ω hω => ENNReal.ofReal_le_ofReal (h ω hω)

end Aux

variable {μ : Measure S} {Ω : Set Θ}

/-- **Theorem 4.1 (value function).** -/
theorem thm_4_1_value (T : ErrorTerms S Θ) {Rout Rin lam Cout : ℝ} {m n : ℕ}
    (hlam : 0 < lam) (hCout : 0 ≤ Cout) (hmax : MaximalInequalities μ Ω T Rout Rin m n)
    (hmeas : SupMeasurable μ Ω T) (errF : S → Θ → ℝ)
    (hpt : ∀ s, ∀ ω ∈ Ω, errF s ω ≤ T.δout s ω + Cout / lam * T.dh_δin s ω) :
    expSup μ Ω errF ≤
      ENNReal.ofReal (Rout / Real.sqrt m) + ENNReal.ofReal (Cout / lam) *
        ENNReal.ofReal (Rin / Real.sqrt n) := by
  have hc : 0 ≤ Cout / lam := div_nonneg hCout hlam.le
  calc expSup μ Ω errF
      ≤ ∫⁻ s, (⨆ ω ∈ Ω, ENNReal.ofReal (T.δout s ω)) +
          ENNReal.ofReal (Cout / lam) * ⨆ ω ∈ Ω, ENNReal.ofReal (T.dh_δin s ω) ∂μ := by
        refine lintegral_mono fun s => (iSup_ofReal_mono (hpt s)).trans ?_
        exact (iSup_ofReal_add_le _ _).trans (add_le_add_left (iSup_ofReal_const_mul hc _) _)
    _ = expSup μ Ω T.δout + ENNReal.ofReal (Cout / lam) * expSup μ Ω T.dh_δin := by
        rw [lintegral_add_left' hmeas.δout, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl
    _ ≤ _ := by gcongr; exacts [hmax.δout, hmax.dh_δin]

/-- **Theorem 4.1 (gradient).** -/
theorem thm_4_1_grad (T : ErrorTerms S Θ) {Rout Rin lam Cin Cout : ℝ} {m n : ℕ}
    (hlam : 0 < lam) (hCin : 0 ≤ Cin) (hCout : 0 ≤ Cout)
    (hmax : MaximalInequalities μ Ω T Rout Rin m n) (hmeas : SupMeasurable μ Ω T)
    (errG : S → Θ → ℝ)
    (hpt : ∀ s, ∀ ω ∈ Ω, errG s ω ≤ T.dω_δout s ω + Cin / lam * T.dh_δout s ω
      + Cout * Cin / lam ^ 2 * T.dh2_δin s ω + Cout / lam * T.dωh_δin s ω
      + Cout / lam * (1 + 2 * Cin / lam + Cin ^ 2 / lam ^ 2) * T.dh_δin s ω) :
    expSup μ Ω errG ≤
      ENNReal.ofReal (Rout / Real.sqrt m) + ENNReal.ofReal (Cin / lam) *
        ENNReal.ofReal (Rout / Real.sqrt m)
      + ENNReal.ofReal (Cout * Cin / lam ^ 2) * ENNReal.ofReal (Rin / Real.sqrt n)
      + ENNReal.ofReal (Cout / lam) * ENNReal.ofReal (Rin / Real.sqrt n)
      + ENNReal.ofReal (Cout / lam * (1 + 2 * Cin / lam + Cin ^ 2 / lam ^ 2)) *
        ENNReal.ofReal (Rin / Real.sqrt n) := by
  set c1 := Cin / lam
  set c2 := Cout * Cin / lam ^ 2
  set c3 := Cout / lam
  set c4 := Cout / lam * (1 + 2 * Cin / lam + Cin ^ 2 / lam ^ 2)
  have h1 : 0 ≤ c1 := by positivity
  have h2 : 0 ≤ c2 := by positivity
  have h3 : 0 ≤ c3 := by positivity
  have h4 : 0 ≤ c4 := by positivity
  set sup := fun (f : S → Θ → ℝ) (s : S) => ⨆ ω ∈ Ω, ENNReal.ofReal (f s ω)
  have hpt' : ∀ s, sup errG s ≤ sup T.dω_δout s + ENNReal.ofReal c1 * sup T.dh_δout s
      + ENNReal.ofReal c2 * sup T.dh2_δin s + ENNReal.ofReal c3 * sup T.dωh_δin s
      + ENNReal.ofReal c4 * sup T.dh_δin s := by
    intro s
    refine (iSup_ofReal_mono (hpt s)).trans ?_
    refine (iSup_ofReal_add_le _ _).trans (add_le_add ?_ (iSup_ofReal_const_mul h4 _))
    refine (iSup_ofReal_add_le _ _).trans (add_le_add ?_ (iSup_ofReal_const_mul h3 _))
    refine (iSup_ofReal_add_le _ _).trans (add_le_add ?_ (iSup_ofReal_const_mul h2 _))
    exact (iSup_ofReal_add_le _ _).trans (add_le_add le_rfl (iSup_ofReal_const_mul h1 _))
  have hm1 : AEMeasurable (fun s => sup T.dω_δout s + ENNReal.ofReal c1 * sup T.dh_δout s
      + ENNReal.ofReal c2 * sup T.dh2_δin s + ENNReal.ofReal c3 * sup T.dωh_δin s) μ :=
    ((hmeas.dω_δout.add (hmeas.dh_δout.const_mul _)).add (hmeas.dh2_δin.const_mul _)).add
      (hmeas.dωh_δin.const_mul _)
  have hm2 : AEMeasurable (fun s => sup T.dω_δout s + ENNReal.ofReal c1 * sup T.dh_δout s
      + ENNReal.ofReal c2 * sup T.dh2_δin s) μ :=
    (hmeas.dω_δout.add (hmeas.dh_δout.const_mul _)).add (hmeas.dh2_δin.const_mul _)
  have hm3 : AEMeasurable (fun s => sup T.dω_δout s + ENNReal.ofReal c1 * sup T.dh_δout s) μ :=
    hmeas.dω_δout.add (hmeas.dh_δout.const_mul _)
  calc expSup μ Ω errG ≤ ∫⁻ s, (sup T.dω_δout s + ENNReal.ofReal c1 * sup T.dh_δout s
      + ENNReal.ofReal c2 * sup T.dh2_δin s + ENNReal.ofReal c3 * sup T.dωh_δin s
      + ENNReal.ofReal c4 * sup T.dh_δin s) ∂μ := lintegral_mono hpt'
    _ = expSup μ Ω T.dω_δout + ENNReal.ofReal c1 * expSup μ Ω T.dh_δout
        + ENNReal.ofReal c2 * expSup μ Ω T.dh2_δin + ENNReal.ofReal c3 * expSup μ Ω T.dωh_δin
        + ENNReal.ofReal c4 * expSup μ Ω T.dh_δin := by
        rw [lintegral_add_left' hm1, lintegral_add_left' hm2, lintegral_add_left' hm3,
          lintegral_add_left' hmeas.dω_δout]
        simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl
    _ ≤ _ := by
        gcongr
        exacts [hmax.dω_δout, hmax.dh_δout, hmax.dh2_δin, hmax.dωh_δin, hmax.dh_δin]

theorem rate_le (Rout Rin c : ℝ) (m n : ℕ) :
    Rout / Real.sqrt m + c * (Rin / Real.sqrt n) ≤
      max Rout (c * Rin) * (1 / Real.sqrt m + 1 / Real.sqrt n) := by
  have hm : 0 ≤ 1 / Real.sqrt m := by positivity
  have hn : 0 ≤ 1 / Real.sqrt n := by positivity
  have e1 : Rout / Real.sqrt m = Rout * (1 / Real.sqrt m) := by ring
  have e2 : c * (Rin / Real.sqrt n) = (c * Rin) * (1 / Real.sqrt n) := by ring
  rw [e1, e2, mul_add]
  gcongr
  exacts [le_max_left _ _, le_max_right _ _]

/-- **Theorem 4.1 (value function), rate form.** -/
theorem thm_4_1_value_rate (T : ErrorTerms S Θ) {Rout Rin lam Cout : ℝ} {m n : ℕ}
    (hlam : 0 < lam) (hCout : 0 ≤ Cout) (hRout : 0 ≤ Rout) (hRin : 0 ≤ Rin)
    (hmax : MaximalInequalities μ Ω T Rout Rin m n)
    (hmeas : SupMeasurable μ Ω T) (errF : S → Θ → ℝ)
    (hpt : ∀ s, ∀ ω ∈ Ω, errF s ω ≤ T.δout s ω + Cout / lam * T.dh_δin s ω) :
    expSup μ Ω errF ≤ ENNReal.ofReal
      (max Rout (Cout / lam * Rin) * (1 / Real.sqrt m + 1 / Real.sqrt n)) := by
  have hc : 0 ≤ Cout / lam := div_nonneg hCout hlam.le
  refine (thm_4_1_value T hlam hCout hmax hmeas errF hpt).trans ?_
  rw [← ENNReal.ofReal_mul hc, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (rate_le Rout Rin (Cout / lam) m n)

/-- **High-probability bound (Section 4.1, Markov's inequality).** -/
theorem high_probability {Z : S → ℝ≥0∞} (hZ : AEMeasurable Z μ) {ε : ℝ≥0∞} (hε : ε ≠ 0)
    (hε' : ε ≠ ∞) : μ {s | ε ≤ Z s} ≤ (∫⁻ s, Z s ∂μ) / ε :=
  meas_ge_le_lintegral_div hZ hε hε'

/-- **Variance bound (Section 4.1).** -/
theorem variance_le_of_bounded [IsProbabilityMeasure μ] {Z : S → ℝ} {z : ℝ}
    (hZm : AEStronglyMeasurable Z μ) (hZ : ∀ s, 0 ≤ Z s ∧ Z s ≤ z) :
    ProbabilityTheory.variance Z μ ≤ z * ∫ s, Z s ∂μ := by
  have hint : Integrable Z μ :=
    Integrable.of_bound hZm z (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_of_nonneg (hZ s).1]; exact (hZ s).2)
  calc ProbabilityTheory.variance Z μ ≤ ∫ s, Z s ^ 2 ∂μ :=
        ProbabilityTheory.variance_le_expectation_sq hZm
    _ ≤ ∫ s, z * Z s ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun s => sq_nonneg _)
          (hint.const_mul z) (Filter.Eventually.of_forall fun s => ?_)
        have := hZ s; simp only [sq]; nlinarith
    _ = z * ∫ s, Z s ∂μ := integral_const_mul _ _

/-! ### Corollary 4.2 (expectation form) -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Corollary 4.2.** -/
theorem cor_4_2 [IsProbabilityMeasure μ] {Ω : Set E}
    (Fhat : S → E → ℝ) (Ghat : S → E → E) (gradF : E → E) (ω : S → ℕ → E)
    {η L D Cg : ℝ} {m n : ℕ} (finf : S → ℝ)
    (hgd : ∀ s, GDData (Fhat s) (Ghat s) (ω s) η L (finf s) Ω)
    (hD : ∀ s, Fhat s (ω s 0) - finf s ≤ D)
    (hThm41 : expSup μ Ω (fun s θ => ‖gradF θ - Ghat s θ‖) ≤
      ENNReal.ofReal (Cg * (1 / Real.sqrt m + 1 / Real.sqrt n))) (t : ℕ) :
    (∫⁻ s, ENNReal.ofReal (GDData.minGrad gradF (ω s) t) ∂μ ≤
      ENNReal.ofReal (Real.sqrt (2 * D / η) / Real.sqrt (t + 1)) +
        ENNReal.ofReal (Cg * (1 / Real.sqrt m + 1 / Real.sqrt n))) ∧
    (∫⁻ s, Filter.limsup (fun k => ENNReal.ofReal ‖gradF (ω s k)‖) Filter.atTop ∂μ ≤
      ENNReal.ofReal (Cg * (1 / Real.sqrt m + 1 / Real.sqrt n))) := by
  constructor
  · set c := ENNReal.ofReal (Real.sqrt (2 * D / η) / Real.sqrt (t + 1))
    have hpt : ∀ s, ENNReal.ofReal (GDData.minGrad gradF (ω s) t) ≤
        c + ⨆ θ ∈ Ω, ENNReal.ofReal ‖gradF θ - Ghat s θ‖ := by
      intro s
      have hη := (hgd s).eta_pos
      -- deterministic bound with `ε = ‖gradF - Ĝ_s‖` evaluated at the best iterate
      obtain ⟨i, hi, hieq⟩ := exists_mem_eq_inf' (s := range (t + 1)) nonempty_range_succ
        (fun i => ‖Ghat s (ω s i)‖)
      have h1 : GDData.minGrad gradF (ω s) t ≤ ‖gradF (ω s i)‖ :=
        GDData.minGrad_le t (mem_range_succ_iff.1 hi)
      have h2 : ‖gradF (ω s i)‖ ≤ ‖Ghat s (ω s i)‖ + ‖gradF (ω s i) - Ghat s (ω s i)‖ := by
        calc ‖gradF (ω s i)‖ = ‖Ghat s (ω s i) + (gradF (ω s i) - Ghat s (ω s i))‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      have h3 : ‖Ghat s (ω s i)‖ ≤ Real.sqrt (2 * D / η) / Real.sqrt (t + 1) := by
        rw [← hieq]
        refine ((hgd s).minGrad_le_rate t).trans ?_
        gcongr
        linarith [hD s]
      calc ENNReal.ofReal (GDData.minGrad gradF (ω s) t)
          ≤ ENNReal.ofReal (‖Ghat s (ω s i)‖ + ‖gradF (ω s i) - Ghat s (ω s i)‖) :=
            ENNReal.ofReal_le_ofReal (h1.trans h2)
        _ ≤ ENNReal.ofReal ‖Ghat s (ω s i)‖ + ENNReal.ofReal ‖gradF (ω s i) - Ghat s (ω s i)‖ :=
            ENNReal.ofReal_add_le
        _ ≤ _ := by
            gcongr
            · exact ENNReal.ofReal_le_ofReal h3
            · exact le_iSup₂ (f := fun θ _ => ENNReal.ofReal ‖gradF θ - Ghat s θ‖) (ω s i)
                ((hgd s).mem i)
    calc _ ≤ ∫⁻ s, c + ⨆ θ ∈ Ω, ENNReal.ofReal ‖gradF θ - Ghat s θ‖ ∂μ := lintegral_mono hpt
      _ = c + expSup μ Ω (fun s θ => ‖gradF θ - Ghat s θ‖) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]; rfl
      _ ≤ _ := by gcongr
  · calc _ ≤ ∫⁻ s, ⨆ θ ∈ Ω, ENNReal.ofReal ‖gradF θ - Ghat s θ‖ ∂μ :=
          lintegral_mono fun s => (hgd s).population_limsup_le (hgd s).mem
      _ ≤ _ := hThm41

/-- **Corollary 4.2, with the gap closed.** -/
theorem cor_4_2' [IsProbabilityMeasure μ] {Ω Sset : Set E}
    (Fhat : S → E → ℝ) (Ghat : S → E → E) (gradF : E → E) (ω : S → ℕ → E)
    {η L D Cg Gmax : ℝ} {m n : ℕ} (finf : S → ℝ)
    (hgd : ∀ s, GDSetup (Fhat s) (Ghat s) (ω s) η L (finf s) Gmax Ω Sset)
    (hD : ∀ s, Fhat s (ω s 0) - finf s ≤ D)
    (hThm41 : expSup μ Ω (fun s θ => ‖gradF θ - Ghat s θ‖) ≤
      ENNReal.ofReal (Cg * (1 / Real.sqrt m + 1 / Real.sqrt n))) (t : ℕ) :
    (∫⁻ s, ENNReal.ofReal (GDData.minGrad gradF (ω s) t) ∂μ ≤
      ENNReal.ofReal (Real.sqrt (2 * D / η) / Real.sqrt (t + 1)) +
        ENNReal.ofReal (Cg * (1 / Real.sqrt m + 1 / Real.sqrt n))) ∧
    (∫⁻ s, Filter.limsup (fun k => ENNReal.ofReal ‖gradF (ω s k)‖) Filter.atTop ∂μ ≤
      ENNReal.ofReal (Cg * (1 / Real.sqrt m + 1 / Real.sqrt n))) := by
  constructor
  · set c := ENNReal.ofReal (Real.sqrt (2 * D / η) / Real.sqrt (t + 1))
    have hpt : ∀ s, ENNReal.ofReal (GDData.minGrad gradF (ω s) t) ≤
        c + ⨆ θ ∈ Ω, ENNReal.ofReal ‖gradF θ - Ghat s θ‖ := by
      intro s
      have hdat := (hgd s).toGDData
      have hη := hdat.eta_pos
      have hΩ : ∀ k, ω s k ∈ Ω := fun k => ((hgd s).mem_and_le k).1
      obtain ⟨i, hi, hieq⟩ := exists_mem_eq_inf' (s := range (t + 1)) nonempty_range_succ
        (fun i => ‖Ghat s (ω s i)‖)
      have h1 : GDData.minGrad gradF (ω s) t ≤ ‖gradF (ω s i)‖ :=
        GDData.minGrad_le t (mem_range_succ_iff.1 hi)
      have h2 : ‖gradF (ω s i)‖ ≤ ‖Ghat s (ω s i)‖ + ‖gradF (ω s i) - Ghat s (ω s i)‖ := by
        calc ‖gradF (ω s i)‖ = ‖Ghat s (ω s i) + (gradF (ω s i) - Ghat s (ω s i))‖ := by
              congr 1; abel
          _ ≤ _ := norm_add_le _ _
      have h3 : ‖Ghat s (ω s i)‖ ≤ Real.sqrt (2 * D / η) / Real.sqrt (t + 1) := by
        rw [← hieq]
        refine (hdat.minGrad_le_rate t).trans ?_
        gcongr
        linarith [hD s]
      calc ENNReal.ofReal (GDData.minGrad gradF (ω s) t)
          ≤ ENNReal.ofReal (‖Ghat s (ω s i)‖ + ‖gradF (ω s i) - Ghat s (ω s i)‖) :=
            ENNReal.ofReal_le_ofReal (h1.trans h2)
        _ ≤ ENNReal.ofReal ‖Ghat s (ω s i)‖ + ENNReal.ofReal ‖gradF (ω s i) - Ghat s (ω s i)‖ :=
            ENNReal.ofReal_add_le
        _ ≤ _ := by
            gcongr
            · exact ENNReal.ofReal_le_ofReal h3
            · exact le_iSup₂ (f := fun θ _ => ENNReal.ofReal ‖gradF θ - Ghat s θ‖) (ω s i) (hΩ i)
    calc _ ≤ ∫⁻ s, c + ⨆ θ ∈ Ω, ENNReal.ofReal ‖gradF θ - Ghat s θ‖ ∂μ := lintegral_mono hpt
      _ = c + expSup μ Ω (fun s θ => ‖gradF θ - Ghat s θ‖) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]; rfl
      _ ≤ _ := by gcongr
  · calc _ ≤ ∫⁻ s, ⨆ θ ∈ Ω, ENNReal.ofReal ‖gradF θ - Ghat s θ‖ ∂μ :=
          lintegral_mono fun s => (hgd s).toGDData.population_limsup_le
            (fun k => ((hgd s).mem_and_le k).1)
      _ ≤ _ := hThm41

/-- **Corollary E.8 (projected gradient descent).** -/
theorem cor_E_8 [IsProbabilityMeasure μ] [CompleteSpace E] {C : Set E} (hC : ClosedConvex C)
    (Fhat : S → E → ℝ) (Ghat : S → E → E) (gradF : E → E) (ω : S → ℕ → E)
    {η L D Cg : ℝ} {m n : ℕ} (finf : S → ℝ)
    (hpgd : ∀ s, PGDData (Fhat s) (Ghat s) hC (ω s) η L (finf s))
    (hD : ∀ s, Fhat s (ω s 0) - finf s ≤ D)
    (hThm41 : expSup μ C (fun s θ => ‖gradF θ - Ghat s θ‖) ≤
      ENNReal.ofReal (Cg * (1 / Real.sqrt m + 1 / Real.sqrt n))) (t : ℕ) :
    (∫⁻ s, ENNReal.ofReal ((range (t + 1)).inf' nonempty_range_succ
        (fun i => ‖gradMap hC η gradF (ω s i)‖)) ∂μ ≤
      ENNReal.ofReal (Real.sqrt (2 * D / η) / Real.sqrt (t + 1)) +
        ENNReal.ofReal (Cg * (1 / Real.sqrt m + 1 / Real.sqrt n))) ∧
    (∫⁻ s, Filter.limsup (fun k => ENNReal.ofReal ‖gradMap hC η gradF (ω s k)‖) Filter.atTop ∂μ ≤
      ENNReal.ofReal (Cg * (1 / Real.sqrt m + 1 / Real.sqrt n))) := by
  constructor
  · set c := ENNReal.ofReal (Real.sqrt (2 * D / η) / Real.sqrt (t + 1))
    have hpt : ∀ s, ENNReal.ofReal ((range (t + 1)).inf' nonempty_range_succ
        (fun i => ‖gradMap hC η gradF (ω s i)‖)) ≤
        c + ⨆ θ ∈ C, ENNReal.ofReal ‖gradF θ - Ghat s θ‖ := by
      intro s
      have hp := hpgd s
      have hη := hp.eta_pos
      obtain ⟨i, hi, hieq⟩ := exists_mem_eq_inf' (s := range (t + 1)) nonempty_range_succ
        (fun i => ‖gradMap hC η (Ghat s) (ω s i)‖)
      have h1 := inf'_le (fun i => ‖gradMap hC η gradF (ω s i)‖) hi
      have h2 : ‖gradMap hC η gradF (ω s i)‖ ≤
          ‖gradMap hC η (Ghat s) (ω s i)‖ + ‖gradF (ω s i) - Ghat s (ω s i)‖ := by
        calc ‖gradMap hC η gradF (ω s i)‖
            = ‖gradMap hC η (Ghat s) (ω s i) +
                (gradMap hC η gradF (ω s i) - gradMap hC η (Ghat s) (ω s i))‖ := by
              congr 1; abel
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (gradMap_sub_le hC hη _ _ _) _)
      have h3 : ‖gradMap hC η (Ghat s) (ω s i)‖ ≤
          Real.sqrt (2 * D / η) / Real.sqrt (t + 1) := by
        rw [← hieq]
        refine (hp.minGradMap_le_rate t).trans ?_
        gcongr
        linarith [hD s]
      calc _ ≤ ENNReal.ofReal (‖gradMap hC η (Ghat s) (ω s i)‖ +
              ‖gradF (ω s i) - Ghat s (ω s i)‖) := ENNReal.ofReal_le_ofReal (h1.trans h2)
        _ ≤ ENNReal.ofReal ‖gradMap hC η (Ghat s) (ω s i)‖ +
              ENNReal.ofReal ‖gradF (ω s i) - Ghat s (ω s i)‖ := ENNReal.ofReal_add_le
        _ ≤ _ := by
            gcongr
            · exact ENNReal.ofReal_le_ofReal h3
            · exact le_iSup₂ (f := fun θ _ => ENNReal.ofReal ‖gradF θ - Ghat s θ‖) (ω s i)
                (hp.mem i)
    calc _ ≤ ∫⁻ s, c + ⨆ θ ∈ C, ENNReal.ofReal ‖gradF θ - Ghat s θ‖ ∂μ := lintegral_mono hpt
      _ = c + expSup μ C (fun s θ => ‖gradF θ - Ghat s θ‖) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]; rfl
      _ ≤ _ := by gcongr
  · calc _ ≤ ∫⁻ s, ⨆ θ ∈ C, ENNReal.ofReal ‖gradF θ - Ghat s θ‖ ∂μ :=
          lintegral_mono fun s => (hpgd s).population_limsup_le
      _ ≤ _ := hThm41

end KBO
