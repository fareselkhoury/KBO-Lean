/-
# End-to-end results for i.i.d. samples, with no remaining hypotheses

With Props. E.5–E.6 and the measurability of the suprema proved for i.i.d. sampling
(`maximalInequalities_iid`), Theorem 4.1, Corollary 4.2 and Corollary E.8 hold for the concrete
kernel bilevel problem under the paper's assumptions only:

* `PopulationKBO.thm_4_1_iid`: **Theorem 4.1**;
* `PopulationKBO.cor_4_2_iid`: **Corollary 4.2** (gradient descent);
* `PopulationKBO.cor_E_8_iid`: **Corollary E.8** (projected gradient descent).

The inner and outer samples are i.i.d. and independent (`PopulationKBO.sampleMeasure`), and all
constants are independent of the sample sizes.
-/
import KBO.Uniform56
import KBO.Cor42
import KBO.CorE8

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace ENNReal
open MeasureTheory Filter ContinuousLinearMap Metric Finset

namespace KBO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X Y : Type*} [MeasurableSpace X]
variable [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y]

namespace PopulationKBO

variable (K : PopulationKBO E H X Y) [ProperSpace E] [CompleteSpace H]
variable (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y))

local notation "Smp" n "," m => (Fin n → X × Y) × (Fin m → X × Y)

/-- **Theorem 4.1 for i.i.d. samples** (no hypotheses beyond the paper's assumptions). -/
theorem thm_4_1_iid (hκ0 : 0 ≤ K.κ) {Ω : Set E} (hΩ : IsCompact Ω) :
    ∃ Cin Cout Rout Rin : ℝ, 0 ≤ Cin ∧ 0 ≤ Cout ∧ 0 ≤ Rout ∧ 0 ≤ Rin ∧
    ∀ n m : ℕ, 0 < n → 0 < m →
      expSup (K.sampleMeasure n m) Ω (K.errF hconv (fun s : Smp n, m => s.1) (fun s => s.2)) ≤
          ENNReal.ofReal (Rout / Real.sqrt m) + ENNReal.ofReal (Cout / K.lam) *
            ENNReal.ofReal (Rin / Real.sqrt n) ∧
      expSup (K.sampleMeasure n m) Ω (K.errG hconv (fun s : Smp n, m => s.1) (fun s => s.2)) ≤
          ENNReal.ofReal (Rout / Real.sqrt m) + ENNReal.ofReal (Cin / K.lam) *
            ENNReal.ofReal (Rout / Real.sqrt m)
          + ENNReal.ofReal (Cout * Cin / K.lam ^ 2) * ENNReal.ofReal (Rin / Real.sqrt n)
          + ENNReal.ofReal (Cout / K.lam) * ENNReal.ofReal (Rin / Real.sqrt n)
          + ENNReal.ofReal (Cout / K.lam * (1 + 2 * Cin / K.lam + Cin ^ 2 / K.lam ^ 2)) *
            ENNReal.ofReal (Rin / Real.sqrt n) := by
  obtain ⟨Cin, Cout, hCin, hCout, H⟩ := K.thm_4_1 hconv hκ0 hΩ
  obtain ⟨Rout, Rin, hRout, hRin, HM⟩ := K.maximalInequalities_iid hconv hκ0 hΩ
  refine ⟨Cin, Cout, Rout, Rin, hCin, hCout, hRout, hRin, fun n m hn hm => ?_⟩
  obtain ⟨hmax, hmeas⟩ := HM n m hn hm
  exact H _ (K.sampleMeasure n m) n m _ _ Rout Rin hmax hmeas

/-- **Corollary 4.2 for i.i.d. samples.** -/
theorem cor_4_2_iid (hκ0 : 0 ≤ K.κ) {c C0 : ℝ} (hc : 0 < c)
    (hcoer : ∀ ω v y, c * ‖ω‖ ^ 2 - C0 ≤ K.ℓout.f ω v y) (ω₀ : E) :
    ∃ (Ω : Set E) (Cin Cout η₀ D Rout Rin : ℝ), IsCompact Ω ∧ ω₀ ∈ Ω ∧ 0 < η₀ ∧ 0 ≤ Cin ∧
    0 ≤ Cout ∧ 0 ≤ Rout ∧ 0 ≤ Rin ∧
    ∀ η, 0 < η → η ≤ η₀ → ∀ n m : ℕ, 0 < n → 0 < m →
      ∀ t : ℕ,
      (∫⁻ s, ENNReal.ofReal (GDData.minGrad (K.gradVec hconv)
          (gdIter (K.gradVecHat hconv s.1 s.2) ω₀ η) t) ∂K.sampleMeasure n m ≤
        ENNReal.ofReal (Real.sqrt (2 * D / η) / Real.sqrt (t + 1)) +
        (ENNReal.ofReal (Rout / Real.sqrt m) + ENNReal.ofReal (Cin / K.lam) *
            ENNReal.ofReal (Rout / Real.sqrt m)
          + ENNReal.ofReal (Cout * Cin / K.lam ^ 2) * ENNReal.ofReal (Rin / Real.sqrt n)
          + ENNReal.ofReal (Cout / K.lam) * ENNReal.ofReal (Rin / Real.sqrt n)
          + ENNReal.ofReal (Cout / K.lam * (1 + 2 * Cin / K.lam + Cin ^ 2 / K.lam ^ 2)) *
            ENNReal.ofReal (Rin / Real.sqrt n))) ∧
      (∫⁻ s, Filter.limsup (fun k => ENNReal.ofReal ‖K.gradVec hconv
          (gdIter (K.gradVecHat hconv s.1 s.2) ω₀ η k)‖) Filter.atTop ∂K.sampleMeasure n m ≤
        ENNReal.ofReal (Rout / Real.sqrt m) + ENNReal.ofReal (Cin / K.lam) *
            ENNReal.ofReal (Rout / Real.sqrt m)
          + ENNReal.ofReal (Cout * Cin / K.lam ^ 2) * ENNReal.ofReal (Rin / Real.sqrt n)
          + ENNReal.ofReal (Cout / K.lam) * ENNReal.ofReal (Rin / Real.sqrt n)
          + ENNReal.ofReal (Cout / K.lam * (1 + 2 * Cin / K.lam + Cin ^ 2 / K.lam ^ 2)) *
            ENNReal.ofReal (Rin / Real.sqrt n)) := by
  obtain ⟨Ω, Cin, Cout, η₀, D, hΩ, hω₀, hη₀, hCin, hCout, H⟩ := K.cor_4_2 hconv hκ0 hc hcoer ω₀
  obtain ⟨Rout, Rin, hRout, hRin, HM⟩ := K.maximalInequalities_iid hconv hκ0 hΩ
  refine ⟨Ω, Cin, Cout, η₀, D, Rout, Rin, hΩ, hω₀, hη₀, hCin, hCout, hRout, hRin,
    fun η hη hηle n m hn hm => ?_⟩
  obtain ⟨hmax, hmeas⟩ := HM n m hn hm
  exact H η hη hηle _ (K.sampleMeasure n m) n m hm _ _ Rout Rin hmax hmeas

/-- **Corollary E.8 for i.i.d. samples** (projected gradient descent on a compact convex `C`). -/
theorem cor_E_8_iid (hκ0 : 0 ≤ K.κ) {C : Set E} (hC : ClosedConvex C) (hCc : IsCompact C)
    {ω₀ : E} (hω₀ : ω₀ ∈ C) :
    ∃ (Cin Cout η₀ D Rout Rin : ℝ), 0 < η₀ ∧ 0 ≤ Cin ∧ 0 ≤ Cout ∧ 0 ≤ Rout ∧ 0 ≤ Rin ∧
    ∀ η, 0 < η → η ≤ η₀ → ∀ n m : ℕ, 0 < n → 0 < m →
      ∀ t : ℕ,
      (∫⁻ s, ENNReal.ofReal ((range (t + 1)).inf' nonempty_range_succ (fun i =>
          ‖gradMap hC η (K.gradVec hconv)
            (pgdIter hC (K.gradVecHat hconv s.1 s.2) ω₀ η i)‖)) ∂K.sampleMeasure n m ≤
        ENNReal.ofReal (Real.sqrt (2 * D / η) / Real.sqrt (t + 1)) +
        (ENNReal.ofReal (Rout / Real.sqrt m) + ENNReal.ofReal (Cin / K.lam) *
            ENNReal.ofReal (Rout / Real.sqrt m)
          + ENNReal.ofReal (Cout * Cin / K.lam ^ 2) * ENNReal.ofReal (Rin / Real.sqrt n)
          + ENNReal.ofReal (Cout / K.lam) * ENNReal.ofReal (Rin / Real.sqrt n)
          + ENNReal.ofReal (Cout / K.lam * (1 + 2 * Cin / K.lam + Cin ^ 2 / K.lam ^ 2)) *
            ENNReal.ofReal (Rin / Real.sqrt n))) ∧
      (∫⁻ s, Filter.limsup (fun k => ENNReal.ofReal ‖gradMap hC η (K.gradVec hconv)
          (pgdIter hC (K.gradVecHat hconv s.1 s.2) ω₀ η k)‖) Filter.atTop ∂K.sampleMeasure n m ≤
        ENNReal.ofReal (Rout / Real.sqrt m) + ENNReal.ofReal (Cin / K.lam) *
            ENNReal.ofReal (Rout / Real.sqrt m)
          + ENNReal.ofReal (Cout * Cin / K.lam ^ 2) * ENNReal.ofReal (Rin / Real.sqrt n)
          + ENNReal.ofReal (Cout / K.lam) * ENNReal.ofReal (Rin / Real.sqrt n)
          + ENNReal.ofReal (Cout / K.lam * (1 + 2 * Cin / K.lam + Cin ^ 2 / K.lam ^ 2)) *
            ENNReal.ofReal (Rin / Real.sqrt n)) := by
  obtain ⟨Cin, Cout, η₀, D, hη₀, hCin, hCout, H⟩ := K.cor_E_8 hconv hκ0 hC hCc hω₀
  obtain ⟨Rout, Rin, hRout, hRin, HM⟩ := K.maximalInequalities_iid hconv hκ0 hCc
  refine ⟨Cin, Cout, η₀, D, Rout, Rin, hη₀, hCin, hCout, hRout, hRin,
    fun η hη hηle n m hn hm => ?_⟩
  obtain ⟨hmax, hmeas⟩ := HM n m hn hm
  exact H η hη hηle _ (K.sampleMeasure n m) n m _ _ Rout Rin hmax hmeas

end PopulationKBO

end KBO
