/-
# Hilbert–Schmidt operators as vectors of `ℓ²(ι, G)`

For a Hilbert basis, rank-one operators are sent to vectors of an `ℓ²` space (`hsEmb`). This
map is continuous and bilinear, preserves norms of rank-one operators, and the operator norm of
any operator is bounded by the `ℓ²` norm of its coordinates (`norm_le_of_coord`). It turns the
operator-valued error terms (Hessian and cross derivative) into Hilbert-space valued empirical
processes, to which the moment and chaining bounds apply (the role of the Hilbert–Schmidt norm
in Appendix H).
-/
import KBO.HilbertSchmidt
import KBO.IID
import Mathlib.Analysis.Normed.Lp.lpSpace

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace ENNReal
open MeasureTheory ContinuousLinearMap

namespace KBO

variable {ι : Type*} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

abbrev L2 (ι G : Type*) [NormedAddCommGroup G] := lp (fun _ : ι => G) 2

theorem two_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num

theorem lp2_norm_sq (f : L2 ι G) : ‖f‖ ^ 2 = ∑' k, ‖f k‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [two_toReal]; norm_num) f
  simpa [two_toReal, Real.rpow_two] using h

theorem lp2_summable (f : L2 ι G) : Summable fun k => ‖f k‖ ^ 2 := by
  have h := (memℓp_gen_iff (p := 2) (by rw [two_toReal]; norm_num)).1 (lp.memℓp f)
  simpa [two_toReal, Real.rpow_two] using h

/-- Evaluation of a coordinate, as a continuous linear map. -/
noncomputable def lpEval (k : ι) : L2 ι G →L[ℝ] G :=
  LinearMap.mkContinuous
    { toFun := fun f => f k
      map_add' := fun f g => by simp
      map_smul' := fun c f => by simp [lp.coeFn_smul] } 1
    (fun f => by simpa using lp.norm_apply_le_norm (p := 2) two_ne_zero f k)

@[simp] theorem lpEval_apply (k : ι) (f : L2 ι G) : lpEval k f = f k := rfl

theorem hsEmb_mem (b : HilbertBasis ι ℝ V) (ℓ : V →L[ℝ] ℝ) (w : G) :
    Memℓp (fun k => ℓ (b k) • w) 2 := by
  refine (memℓp_gen_iff (p := 2) (by rw [two_toReal]; norm_num)).2 ?_
  have h := (hasSum_sq_apply b ℓ).summable.mul_right (‖w‖ ^ 2)
  refine h.congr fun k => ?_
  rw [two_toReal, Real.rpow_two, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

noncomputable def hsEmb (b : HilbertBasis ι ℝ V) (ℓ : V →L[ℝ] ℝ) (w : G) : L2 ι G :=
  ⟨fun k => ℓ (b k) • w, hsEmb_mem b ℓ w⟩

@[simp] theorem hsEmb_apply (b : HilbertBasis ι ℝ V) (ℓ : V →L[ℝ] ℝ) (w : G) (k : ι) :
    hsEmb b ℓ w k = ℓ (b k) • w := rfl

theorem norm_hsEmb (b : HilbertBasis ι ℝ V) (ℓ : V →L[ℝ] ℝ) (w : G) :
    ‖hsEmb b ℓ w‖ = ‖ℓ‖ * ‖w‖ := by
  have h1 := lp2_norm_sq (hsEmb b ℓ w)
  have h2 : ∑' k, ‖hsEmb b ℓ w k‖ ^ 2 = ‖ℓ‖ ^ 2 * ‖w‖ ^ 2 := by
    have := ((hasSum_sq_apply b ℓ).mul_right (‖w‖ ^ 2)).tsum_eq
    rw [← this]
    congr 1; ext k
    rw [hsEmb_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [h2, ← mul_pow] at h1
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

/-- `hsEmb` as a continuous bilinear map. -/
noncomputable def hsEmbL (b : HilbertBasis ι ℝ V) : (V →L[ℝ] ℝ) →L[ℝ] G →L[ℝ] L2 ι G :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (hsEmb b)
      (fun ℓ ℓ' w => lp.ext (funext fun k => by simp [add_smul]))
      (fun c ℓ w => lp.ext (funext fun k => by simp [lp.coeFn_smul, smul_smul]))
      (fun ℓ w w' => lp.ext (funext fun k => by simp [smul_add]))
      (fun c ℓ w => lp.ext (funext fun k => by simp [lp.coeFn_smul, smul_smul, mul_comm])))
    1 (fun ℓ w => by simp [norm_hsEmb])

@[simp] theorem hsEmbL_apply (b : HilbertBasis ι ℝ V) (ℓ : V →L[ℝ] ℝ) (w : G) :
    hsEmbL b ℓ w = hsEmb b ℓ w := rfl

theorem norm_le_of_coord (b : HilbertBasis ι ℝ V) {T : V →L[ℝ] G} {U : L2 ι G}
    (hTU : ∀ k, U k = T (b k)) : ‖T‖ ≤ ‖U‖ := by
  have hS : Summable fun k => ‖T (b k)‖ ^ 2 := by
    simpa [hTU] using lp2_summable U
  have h := opNorm_sq_le_hs b T hS
  have hU := lp2_norm_sq U
  simp only [hTU] at hU
  rw [← hU] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

variable {Z : Type*} [MeasurableSpace Z] (P : Measure Z)

theorem dev_le_hsEmb (b : HilbertBasis ι ℝ V) {ℓ : Z → V →L[ℝ] ℝ} {w : Z → G}
    (hA : Integrable (fun z => (ℓ z).smulRight (w z)) P)
    (hU : Integrable (fun z => hsEmb b (ℓ z) (w z)) P) (c : ℝ) {n : ℕ} (zz : Fin n → Z) :
    ‖c • ∑ i, (ℓ (zz i)).smulRight (w (zz i)) - ∫ z, (ℓ z).smulRight (w z) ∂P‖ ≤
      ‖c • ∑ i, hsEmb b (ℓ (zz i)) (w (zz i)) - ∫ z, hsEmb b (ℓ z) (w z) ∂P‖ := by
  refine norm_le_of_coord b fun k => ?_
  have h1 : (∫ z, hsEmb b (ℓ z) (w z) ∂P) k = ∫ z, ℓ z (b k) • w z ∂P := by
    rw [← lpEval_apply k, ← (lpEval k).integral_comp_comm hU]
    rfl
  rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum, Finset.sum_apply, h1,
    sub_apply, smul_apply, sum_apply, integral_apply hA]
  simp

end KBO
