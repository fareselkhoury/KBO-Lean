/-
# Assumption (A): measurability of the kernel vs. of the feature map

For a separable RKHS whose feature vectors span a dense subspace, measurability of the kernel in
each argument implies that the feature map is strongly measurable
(`stronglyMeasurable_of_kernel`, `stronglyMeasurable_of_kernel'`, a Pettis-type argument), and
conversely strong measurability of the feature map gives joint measurability of the kernel
(`measurable_kernel_of_stronglyMeasurable`). So the encoding of (A) as "the feature map is
strongly measurable" is equivalent to the paper's "the kernel is measurable". Also: a Hilbert
basis of a separable space is countable (`countable_of_hilbertBasis`).
-/
import KBO.HilbertSchmidt
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace
open MeasureTheory Filter Topology

namespace KBO

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X : Type*} [MeasurableSpace X]

/-- Weak measurability on the whole space from measurability of the kernel. -/
theorem measurable_inner_of_kernel {φ : X → H} (hK : ∀ x', Measurable fun x => ⟪φ x, φ x'⟫)
    (hdense : Dense (Submodule.span ℝ (Set.range φ) : Set H)) (h : H) :
    Measurable fun x => ⟪φ x, h⟫ := by
  have hspan : ∀ k ∈ Submodule.span ℝ (Set.range φ), Measurable fun x => ⟪φ x, k⟫ := by
    intro k hk
    induction hk using Submodule.span_induction with
    | mem k hk => obtain ⟨x', rfl⟩ := hk; exact hK x'
    | zero => simp
    | add a b _ _ ha hb => simpa [inner_add_right] using ha.add hb
    | smul c a _ ha => simpa [real_inner_smul_right] using ha.const_mul c
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (hdense h)
  refine measurable_of_tendsto_metrizable (fun n => hspan (u n) (hu n)) ?_
  exact tendsto_pi_nhds.2 fun x => ((continuous_const.inner continuous_id).tendsto h).comp hlim

/-- **(A) from kernel measurability** (Pettis-type argument through a countable Hilbert basis). -/
theorem stronglyMeasurable_of_kernel {ι : Type*} [Countable ι] (b : HilbertBasis ι ℝ H)
    {φ : X → H} (hK : ∀ x', Measurable fun x => ⟪φ x, φ x'⟫)
    (hdense : Dense (Submodule.span ℝ (Set.range φ) : Set H)) : StronglyMeasurable φ := by
  have hw := measurable_inner_of_kernel hK hdense
  refine stronglyMeasurable_of_tendsto (atTop : Filter (Finset ι))
    (f := fun s x => ∑ k ∈ s, ⟪φ x, b k⟫ • b k) (fun s => ?_) ?_
  · exact Finset.stronglyMeasurable_fun_sum _ fun k _ =>
      (hw (b k)).stronglyMeasurable.smul_const _
  · refine tendsto_pi_nhds.2 fun x => ?_
    have h2 := b.hasSum_repr (φ x)
    simp only [b.repr_apply_apply] at h2
    simpa [real_inner_comm] using h2

/-- Conversely, a strongly measurable feature map gives a jointly measurable kernel. -/
theorem measurable_kernel_of_stronglyMeasurable {φ : X → H} (hφ : StronglyMeasurable φ) :
    StronglyMeasurable fun p : X × X => ⟪φ p.1, φ p.2⟫ :=
  (hφ.comp_measurable measurable_fst).inner (hφ.comp_measurable measurable_snd)

/-- A Hilbert basis of a separable real inner-product space is countable. -/
theorem countable_of_hilbertBasis {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [TopologicalSpace.SeparableSpace V] {ι : Type*}
    (b : HilbertBasis ι ℝ V) : Countable ι := by
  have hon := b.orthonormal
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i => Metric.ball (b i) (1 / 2))
    (fun i j hij => ?_) (fun i => Metric.isOpen_ball) (fun i => ⟨b i, Metric.mem_ball_self (by norm_num)⟩)
  refine Set.disjoint_left.2 fun z hzi hzj => ?_
  have hd : dist (b i) (b j) < 1 := by
    have := dist_triangle_right (b i) (b j) z
    have h1 : dist (b i) z < 1 / 2 := by rw [dist_comm]; exact hzi
    have h2 : dist (b j) z < 1 / 2 := by rw [dist_comm]; exact hzj
    linarith
  have hsq : ‖b i - b j‖ ^ 2 = 2 := by
    rw [@norm_sub_sq_real, hon.1 i, hon.1 j, hon.2 hij]; norm_num
  rw [dist_eq_norm] at hd
  nlinarith [norm_nonneg (b i - b j)]

/-- **(A) from measurability of `K`, for a separable `H`** (no Hilbert basis needed). -/
theorem stronglyMeasurable_of_kernel' [TopologicalSpace.SeparableSpace H] [CompleteSpace H]
    {φ : X → H} (hK : ∀ x', Measurable fun x => ⟪φ x, φ x'⟫)
    (hdense : Dense (Submodule.span ℝ (Set.range φ) : Set H)) : StronglyMeasurable φ := by
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ H
  haveI := countable_of_hilbertBasis b
  exact stronglyMeasurable_of_kernel b hK hdense

end KBO
