/-
# RKHS from a positive semidefinite kernel (Moore–Aronszajn, feature-map form)

The formalization models the RKHS through a feature map into a real Hilbert space. This file
shows that this is no loss of generality: for every symmetric positive semidefinite kernel there
is a Hilbert space (`rkhs`) and a feature map (`kernelFeature`) reproducing the kernel, whose
feature vectors span a dense subspace (`moore_aronszajn`). The space is the completion of the
finitely supported functions for the kernel semi-inner product.

It is a space of functions (`rkhsEval_injective`, `rkhsEval_kernelFeature`), evaluation is
continuous (`abs_rkhsEval_le`), and it is separable for a continuous kernel on a separable space
(`separableSpace_rkhs`), which gives Assumption (A) from measurability of the kernel
(`stronglyMeasurable_kernelFeature'`).
-/
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import KBO.KernelMeasurable

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace
open Finsupp

namespace KBO

variable {X : Type*}

/-- Symmetric positive semidefinite kernels. -/
structure IsPSDKernel (K : X → X → ℝ) : Prop where
  symm : ∀ x y, K x y = K y x
  psd : ∀ f : X →₀ ℝ, 0 ≤ f.sum fun x a => f.sum fun y b => a * b * K x y

variable (K : X → X → ℝ)

noncomputable def kInner (f g : X →₀ ℝ) : ℝ := f.sum fun x a => g.sum fun y b => a * b * K x y

theorem kInner_add_left (f g h : X →₀ ℝ) : kInner K (f + g) h = kInner K f h + kInner K g h := by
  unfold kInner
  rw [Finsupp.sum_add_index']
  · intro x; simp
  · intro x a b; simp only [add_mul, Finsupp.sum_add]

theorem kInner_smul_left (c : ℝ) (f g : X →₀ ℝ) : kInner K (c • f) g = c * kInner K f g := by
  unfold kInner
  rw [Finsupp.sum_smul_index' (fun x => by simp), Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [smul_eq_mul, Finsupp.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

variable {K}

theorem kInner_comm (hK : IsPSDKernel K) (f g : X →₀ ℝ) : kInner K f g = kInner K g f := by
  unfold kInner Finsupp.sum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp only
  rw [hK.symm x y]; ring

theorem kInner_single (x y : X) :
    kInner K (Finsupp.single x 1) (Finsupp.single y 1) = K x y := by
  simp [kInner]

/-- The pre-RKHS: finitely supported functions (the kernel is part of the type). -/
def KPre (K : X → X → ℝ) (_hK : IsPSDKernel K) : Type _ := X →₀ ℝ

variable (hK : IsPSDKernel K)

noncomputable instance : AddCommGroup (KPre K hK) := inferInstanceAs (AddCommGroup (X →₀ ℝ))
noncomputable instance : Module ℝ (KPre K hK) := inferInstanceAs (Module ℝ (X →₀ ℝ))

/-- The pre-inner-product structure on `KPre`. -/
noncomputable instance kCore : PreInnerProductSpace.Core ℝ (KPre K hK) where
  inner f g := kInner K f g
  conj_inner_symm f g := by simp [kInner_comm hK f g]
  re_inner_nonneg f := by simpa using hK.psd f
  add_left f g h := kInner_add_left K f g h
  smul_left f g c := by simp [kInner_smul_left K c f g]

noncomputable instance : SeminormedAddCommGroup (KPre K hK) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)

noncomputable instance : InnerProductSpace ℝ (KPre K hK) :=
  { InnerProductSpace.Core.toNormedSpace (𝕜 := ℝ) (F := KPre K hK) with
    inner := fun f g => kInner K f g
    norm_sq_eq_re_inner := fun f => by
      show (Real.sqrt (RCLike.re (kInner K f f))) ^ 2 = RCLike.re (kInner K f f)
      exact Real.sq_sqrt (by simpa using hK.psd f)
    conj_inner_symm := fun f g => by simp [kInner_comm hK f g]
    add_left := fun f g h => kInner_add_left K f g h
    smul_left := fun f g c => by simp [kInner_smul_left K c f g] }

/-- The reproducing kernel Hilbert space of the kernel. -/
abbrev rkhs : Type _ := UniformSpace.Completion (KPre K hK)

/-- The embedding of `KPre` into its completion. -/
noncomputable def toRkhs (f : X →₀ ℝ) : rkhs hK :=
  UniformSpace.Completion.coe' (show KPre K hK from f)

/-- The canonical feature map. -/
noncomputable def kernelFeature (x : X) : rkhs hK := toRkhs hK (Finsupp.single x 1)

theorem toRkhs_mem_span (f : X →₀ ℝ) :
    toRkhs hK f ∈ Submodule.span ℝ (Set.range (kernelFeature hK)) := by
  induction f using Finsupp.induction_linear with
  | zero =>
    have : toRkhs hK 0 = 0 := UniformSpace.Completion.coe_zero
    rw [this]; exact Submodule.zero_mem _
  | add f g hf hg =>
    have : toRkhs hK (f + g) = toRkhs hK f + toRkhs hK g :=
      UniformSpace.Completion.coe_add (show KPre K hK from f) (show KPre K hK from g)
    rw [this]; exact Submodule.add_mem _ hf hg
  | single a b =>
    have : toRkhs hK (Finsupp.single a b) = b • kernelFeature hK a := by
      rw [kernelFeature, toRkhs, toRkhs, ← UniformSpace.Completion.coe_smul]
      congr 1
      show Finsupp.single a b = b • Finsupp.single a (1 : ℝ)
      rw [Finsupp.smul_single_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- **Moore–Aronszajn (feature-map form).** For a symmetric positive semidefinite kernel, the
canonical feature map into the RKHS reproduces `K`, and the feature vectors span a dense
subspace. -/
theorem moore_aronszajn :
    (∀ x y, ⟪kernelFeature hK x, kernelFeature hK y⟫ = K x y) ∧
      Dense (Submodule.span ℝ (Set.range (kernelFeature hK)) : Set (rkhs hK)) := by
  refine ⟨fun x y => ?_, ?_⟩
  · rw [kernelFeature, kernelFeature, toRkhs, toRkhs, UniformSpace.Completion.inner_coe]
    exact kInner_single x y
  · refine (UniformSpace.Completion.denseRange_coe).mono ?_
    rintro _ ⟨f, rfl⟩
    exact toRkhs_mem_span hK f

theorem norm_kernelFeature_sq (x : X) : ‖kernelFeature hK x‖ ^ 2 = K x x := by
  rw [← real_inner_self_eq_norm_sq, (moore_aronszajn hK).1]

/-- Assumption (A) for the canonical feature map of a separable RKHS, from measurability of the
kernel. -/
theorem stronglyMeasurable_kernelFeature [MeasurableSpace X] {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℝ (rkhs hK)) (hKm : ∀ x', Measurable fun x => K x x') :
    MeasureTheory.StronglyMeasurable (kernelFeature hK) :=
  stronglyMeasurable_of_kernel b (fun x' => by simpa [(moore_aronszajn hK).1] using hKm x')
    (moore_aronszajn hK).2

noncomputable example : NormedAddCommGroup (rkhs hK) := inferInstance
example : CompleteSpace (rkhs hK) := inferInstance

/-! ### The RKHS as a space of functions -/

noncomputable def rkhsEval : rkhs hK →ₗ[ℝ] (X → ℝ) where
  toFun h x := ⟪kernelFeature hK x, h⟫
  map_add' h h' := by ext x; simp [inner_add_right]
  map_smul' c h := by ext x; simp [inner_smul_right]

/-- Reproducing property of the canonical feature map. -/
theorem rkhsEval_kernelFeature (y : X) : rkhsEval hK (kernelFeature hK y) = fun x => K x y := by
  ext x; exact (moore_aronszajn hK).1 x y

/-- **`H_K` is a space of functions**: an element is determined by its values. -/
theorem rkhsEval_injective : Function.Injective (rkhsEval hK) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro h hh
  have hsub : Submodule.span ℝ (Set.range (kernelFeature hK)) ≤ LinearMap.ker (innerSL ℝ h) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, rfl⟩
    have := congrFun hh x
    simp only [rkhsEval, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    show ⟪h, kernelFeature hK x⟫ = 0
    rw [real_inner_comm]; exact this
  have hall : (LinearMap.ker (innerSL ℝ h) : Set (rkhs hK)) = Set.univ := by
    refine Set.eq_univ_of_univ_subset ?_
    rw [← (moore_aronszajn hK).2.closure_eq]
    exact closure_minimal hsub (ContinuousLinearMap.isClosed_ker _)
  have hh' : h ∈ (LinearMap.ker (innerSL ℝ h) : Set (rkhs hK)) := hall ▸ Set.mem_univ h
  simpa using hh'

theorem abs_rkhsEval_le (h : rkhs hK) (x : X) :
    |rkhsEval hK h x| ≤ Real.sqrt (K x x) * ‖h‖ := by
  have hn : ‖kernelFeature hK x‖ = Real.sqrt (K x x) := by
    rw [← norm_kernelFeature_sq hK x, Real.sqrt_sq (norm_nonneg (kernelFeature hK x))]
  rw [← hn]; exact abs_real_inner_le_norm (kernelFeature hK x) h

/-! ### Separability and Assumption (A) -/

theorem norm_kernelFeature_sub (x y : X) :
    ‖kernelFeature hK x - kernelFeature hK y‖ = Real.sqrt (K x x - 2 * K x y + K y y) := by
  rw [← norm_kernelFeature_sq hK x, ← norm_kernelFeature_sq hK y, ← (moore_aronszajn hK).1 x y,
    ← norm_sub_sq_real (kernelFeature hK x) (kernelFeature hK y), Real.sqrt_sq (norm_nonneg _)]

/-- The canonical feature map is continuous when the kernel is. -/
theorem continuous_kernelFeature [TopologicalSpace X]
    (hKc : Continuous fun p : X × X => K p.1 p.2) : Continuous (kernelFeature hK) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hg : Continuous fun x => Real.sqrt (K x x - 2 * K x x₀ + K x₀ x₀) := by
    have h1 : Continuous fun x : X => K x x := hKc.comp (continuous_id.prodMk continuous_id)
    have h2 : Continuous fun x : X => K x x₀ := hKc.comp (continuous_id.prodMk continuous_const)
    exact ((h1.sub (h2.const_smul (2 : ℝ))).add continuous_const).sqrt
  have h0 : Real.sqrt (K x₀ x₀ - 2 * K x₀ x₀ + K x₀ x₀) = 0 := by ring_nf; simp
  have := hg.tendsto x₀
  rw [h0] at this
  simpa only [norm_kernelFeature_sub] using this

/-- **The RKHS of a continuous kernel on a separable space is separable.** -/
theorem separableSpace_rkhs [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    (hKc : Continuous fun p : X × X => K p.1 p.2) : TopologicalSpace.SeparableSpace (rkhs hK) := by
  have h1 : TopologicalSpace.IsSeparable (Set.range (kernelFeature hK)) :=
    TopologicalSpace.isSeparable_range (continuous_kernelFeature hK hKc)
  have h2 := (h1.span (R := ℝ)).closure
  rw [(moore_aronszajn hK).2.closure_eq] at h2
  exact TopologicalSpace.isSeparable_univ_iff.1 h2

/-- **Assumption (A) for the canonical feature map, from the paper's hypothesis "K measurable"**
(for a continuous kernel on a separable space, which makes `H_K` separable). -/
theorem stronglyMeasurable_kernelFeature' [TopologicalSpace X] [TopologicalSpace.SeparableSpace X]
    [MeasurableSpace X] (hKc : Continuous fun p : X × X => K p.1 p.2)
    (hKm : ∀ x', Measurable fun x => K x x') :
    MeasureTheory.StronglyMeasurable (kernelFeature hK) := by
  haveI := separableSpace_rkhs hK hKc
  exact stronglyMeasurable_of_kernel' (fun x' => by simpa [(moore_aronszajn hK).1] using hKm x')
    (moore_aronszajn hK).2

end KBO
