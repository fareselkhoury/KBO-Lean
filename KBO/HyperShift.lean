/-
# Example (Section 2.2): hyperparameter selection under distribution shift

The inner loss is a weighted squared loss on the training distribution and the outer loss a
squared loss on the test distribution. Assumption (E) requires convexity for every weight, so,
in the spirit of Remark 2.1, the weight is replaced by a smooth nonnegative function that agrees
with it away from zero (`hyperWeight`); on such parameter sets the losses are exactly those of
the paper (`hyperShift_inner_eq`). All losses are built from Assumption (D) via `LossC3.lean`,
and the hypothesis-free Theorem 4.1 applies (`hyperShift_thm_4_1`).
-/
import KBO.LossC3
import KBO.IIDMain
import KBO.Examples
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace
open MeasureTheory Real

namespace KBO

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X Y : Type*} [MeasurableSpace X]
variable [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y]

noncomputable def hyperWeight (δ ω : ℝ) : ℝ := ω * smoothTransition (2 * ω / δ - 1)

theorem hyperWeight_nonneg {δ : ℝ} (hδ : 0 < δ) (ω : ℝ) : 0 ≤ hyperWeight δ ω := by
  unfold hyperWeight
  rcases le_or_gt ω 0 with h | h
  · have : 2 * ω / δ - 1 ≤ 0 := by
      have : 2 * ω / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      linarith
    rw [smoothTransition.zero_of_nonpos this, mul_zero]
  · exact mul_nonneg h.le (smoothTransition.nonneg _)

theorem hyperWeight_eq {δ : ℝ} (hδ : 0 < δ) {ω : ℝ} (hω : δ ≤ ω) : hyperWeight δ ω = ω := by
  unfold hyperWeight
  rw [smoothTransition.one_of_one_le, mul_one]
  rw [le_sub_iff_add_le, le_div_iff₀ hδ]; linarith

theorem contDiff_hyperWeight (δ : ℝ) : ContDiff ℝ 3 (hyperWeight δ) := by
  unfold hyperWeight
  have h := (smoothTransition.contDiff (n := 3))
  fun_prop

noncomputable def hyperInnerLoss (δ : ℝ) (r : Y → ℝ) (hr : Continuous r) : CLoss2 ℝ Y :=
  CLoss2.ofC3 (ℓ := fun ω v y => hyperWeight δ ω / 2 * (v - r y) ^ 2)
    (show IsC3Loss (fun ω v y => hyperWeight δ ω / 2 * (v - r y) ^ 2) from
      IsC3Family.ofParam (G := fun p : (ℝ × ℝ) × ℝ => hyperWeight δ p.1.1 / 2 * (p.1.2 - p.2) ^ 2)
        (by have := contDiff_hyperWeight δ; fun_prop) hr)

noncomputable def hyperOuterLoss (r' : Y → ℝ) (hr' : Continuous r') : CLoss1 ℝ Y :=
  CLoss1.ofC3 (ℓ := fun (_ : ℝ) v y => 1 / 2 * (v - r' y) ^ 2)
    (show IsC3Loss (fun (_ : ℝ) v y => 1 / 2 * (v - r' y) ^ 2) from
      IsC3Family.ofParam (G := fun p : (ℝ × ℝ) × ℝ => 1 / 2 * (p.1.2 - p.2) ^ 2) (by fun_prop) hr')

/-- **Hyperparameter selection under distribution shift.** -/
noncomputable def hyperShift (φ : X → H) (hφ : StronglyMeasurable φ) (κ : ℝ)
    (hκ : ∀ x, ‖φ x‖ ^ 2 ≤ κ) (δ : ℝ) (r r' : Y → ℝ) (hr : Continuous r) (hr' : Continuous r')
    (lam : ℝ) (hlam : 0 < lam) (P Q : Measure (X × Y)) [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] : PopulationKBO ℝ H X Y where
  φ := φ
  φ_meas := hφ
  κ := κ
  φ_bound := hκ
  ℓin := hyperInnerLoss δ r hr
  ℓout := hyperOuterLoss r' hr'
  lam := lam
  lam_pos := hlam
  P := P
  Q := Q

section Instance

variable (φ : X → H) (hφ : StronglyMeasurable φ) (κ : ℝ) (hκ : ∀ x, ‖φ x‖ ^ 2 ≤ κ) (δ : ℝ)
  (hδ : 0 < δ) (r r' : Y → ℝ) (hr : Continuous r) (hr' : Continuous r') (lam : ℝ)
  (hlam : 0 < lam) (P Q : Measure (X × Y)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

include hδ in
theorem hyperShift_inner_eq {ω : ℝ} (hω : δ ≤ ω) (v : ℝ) (y : Y) :
    (hyperShift φ hφ κ hκ δ r r' hr hr' lam hlam P Q).ℓin.f ω v y = ω / 2 * (v - r y) ^ 2 := by
  show hyperWeight δ ω / 2 * (v - r y) ^ 2 = ω / 2 * (v - r y) ^ 2
  rw [hyperWeight_eq hδ hω]

theorem hyperShift_outer_eq (ω v : ℝ) (y : Y) :
    (hyperShift φ hφ κ hκ δ r r' hr hr' lam hlam P Q).ℓout.f ω v y = 1 / 2 * (v - r' y) ^ 2 := rfl

include hδ in
/-- Assumption (E) holds. -/
theorem hyperShift_convex :
    ∀ ω y, ConvexOn ℝ Set.univ
      (fun v => (hyperShift φ hφ κ hκ δ r r' hr hr' lam hlam P Q).ℓin.f ω v y) := fun ω y => by
  show ConvexOn ℝ Set.univ (fun v : ℝ => hyperWeight δ ω / 2 * (v - r y) ^ 2)
  have h := (convexOn_half_sq_sub (r y)).smul (hyperWeight_nonneg hδ ω)
  refine h.congr fun v _ => ?_
  simp only [smul_eq_mul]; ring

variable [CompleteSpace H]

include hδ in
/-- **Theorem 4.1 for hyperparameter selection under distribution shift** (i.i.d. samples, no
extra hypotheses). -/
theorem hyperShift_thm_4_1 (hκ0 : 0 ≤ κ) {Ω : Set ℝ} (hΩ : IsCompact Ω) :
    let K := hyperShift φ hφ κ hκ δ r r' hr hr' lam hlam P Q
    let hconv := hyperShift_convex φ hφ κ hκ δ hδ r r' hr hr' lam hlam P Q
    ∃ Cin Cout Rout Rin : ℝ, 0 ≤ Cin ∧ 0 ≤ Cout ∧ 0 ≤ Rout ∧ 0 ≤ Rin ∧
    ∀ n m : ℕ, 0 < n → 0 < m →
      expSup (K.sampleMeasure n m) Ω
          (K.errF hconv (fun s : (Fin n → X × Y) × (Fin m → X × Y) => s.1) (fun s => s.2)) ≤
        ENNReal.ofReal (Rout / Real.sqrt m) + ENNReal.ofReal (Cout / K.lam) *
          ENNReal.ofReal (Rin / Real.sqrt n) := by
  intro K hconv
  obtain ⟨Cin, Cout, Rout, Rin, h1, h2, h3, h4, H⟩ := K.thm_4_1_iid hconv hκ0 hΩ
  exact ⟨Cin, Cout, Rout, Rin, h1, h2, h3, h4, fun n m hn hm => (H n m hn hm).1⟩

end Instance

end KBO
