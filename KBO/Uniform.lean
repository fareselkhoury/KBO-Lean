/-
# Uniform constants from compactness (Appendices D.2 and E.1)

* `exists_bound_on`: a continuous function of the parameter, prediction and label is bounded on
  compact sets (Proposition D.3).
* `joint_lipschitz`: a function with jointly continuous, bounded derivative on a convex set is
  Lipschitz there, uniformly in the label (the source of the constants of Propositions D.4 and
  E.2).
-/
import KBO.Population

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace
open Metric

namespace KBO

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]

/-- **Proposition D.3 (local boundedness).** -/
theorem exists_bound_on {G : Type*} [SeminormedAddCommGroup G] {Φ : E × ℝ × Y → G}
    (hΦ : Continuous Φ) {Ω : Set E} (hΩ : IsCompact Ω) (R : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ ω ∈ Ω, ∀ v : ℝ, |v| ≤ R → ∀ y : Y, ‖Φ (ω, v, y)‖ ≤ M := by
  have hK : IsCompact (Ω ×ˢ (Set.Icc (-R) R ×ˢ (Set.univ : Set Y))) :=
    hΩ.prod ((isCompact_Icc).prod isCompact_univ)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hΦ.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun ω hω v hv y => (hC _ ?_).trans (le_max_left _ _)⟩
  exact ⟨hω, ⟨(abs_le.1 hv).1, (abs_le.1 hv).2⟩, Set.mem_univ _⟩

/-- **Joint Lipschitz bound** from a bounded joint derivative on a convex set. -/
theorem joint_lipschitz {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : E → ℝ → Y → G} {DΦ : E → ℝ → Y → (E × ℝ →L[ℝ] G)}
    (hΦ : ∀ ω v y, HasFDerivAt (fun q : E × ℝ => Φ q.1 q.2 y) (DΦ ω v y) (ω, v))
    {S : Set E} (hS : Convex ℝ S) {V : Set ℝ} (hV : Convex ℝ V) {M : ℝ}
    (hM : ∀ ω ∈ S, ∀ v ∈ V, ∀ y, ‖DΦ ω v y‖ ≤ M) {ω ω' : E} (hω : ω ∈ S) (hω' : ω' ∈ S)
    {v v' : ℝ} (hv : v ∈ V) (hv' : v' ∈ V) (y : Y) :
    ‖Φ ω' v' y - Φ ω v y‖ ≤ M * (‖ω' - ω‖ + |v' - v|) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ω hω v hv y)
  have hSV : Convex ℝ (S ×ˢ V) := hS.prod hV
  have := hSV.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun q : E × ℝ => Φ q.1 q.2 y) (f' := fun q => DΦ q.1 q.2 y)
    (fun q hq => (hΦ q.1 q.2 y).hasFDerivWithinAt)
    (fun q hq => hM q.1 hq.1 q.2 hq.2 y) (x := (ω, v)) (y := (ω', v')) ⟨hω, hv⟩ ⟨hω', hv'⟩
  refine this.trans (mul_le_mul_of_nonneg_left ?_ hM0)
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

theorem joint_lipschitz_v {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : E → ℝ → Y → G} {DΦ : E → ℝ → Y → (E × ℝ →L[ℝ] G)}
    (hΦ : ∀ ω v y, HasFDerivAt (fun q : E × ℝ => Φ q.1 q.2 y) (DΦ ω v y) (ω, v))
    {V : Set ℝ} (hV : Convex ℝ V) {M : ℝ} {ω : E} (hM : ∀ v ∈ V, ∀ y, ‖DΦ ω v y‖ ≤ M)
    {v v' : ℝ} (hv : v ∈ V) (hv' : v' ∈ V) (y : Y) :
    ‖Φ ω v' y - Φ ω v y‖ ≤ M * |v' - v| := by
  have := joint_lipschitz hΦ (convex_singleton ω) hV (M := M)
    (fun ω' hω' v hv y => by rw [Set.mem_singleton_iff.1 hω']; exact hM v hv y)
    (Set.mem_singleton ω) (Set.mem_singleton ω) hv hv' y
  simpa using this

end KBO
