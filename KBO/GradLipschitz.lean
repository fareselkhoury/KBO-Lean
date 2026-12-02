/-
# Lipschitz continuity of the empirical gradient with sample-independent constants

This makes precise the claim in the proof of Corollary 4.2 that the empirical gradient is
Lipschitz with a deterministic constant, by Proposition D.2 and Assumption (D):

* `eval_comp_lipschitz`: composing a loss with the empirical inner solution is Lipschitz in the
  parameter;
* `dOut_comp_lipschitz`, `hessIn_comp_lipschitz`: Lipschitz bounds for the empirical outer
  gradient and inner Hessian along the inner solution;
* `adjoint_lipschitz`: perturbation bound for the adjoint equation, so the empirical adjoint is
  Lipschitz;
* `gradPlugin_comp_lipschitz`: the empirical gradient is Lipschitz, and `norm_gradPlugin_le`
  bounds it.

All constants depend only on bounds of the losses and their derivatives, the kernel bound, the
regularization parameter and the Lipschitz constant of the inner solution: never on the
samples.
-/
import KBO.EndToEnd

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace
open ContinuousLinearMap Finset

namespace KBO

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X Y : Type*} [TopologicalSpace Y] [CompactSpace Y]

theorem eval_comp_lipschitz {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {Φ : E → ℝ → Y → G} {DΦ : E → ℝ → Y → (E × ℝ →L[ℝ] G)}
    (hΦ : ∀ ω v y, HasFDerivAt (fun q : E × ℝ => Φ q.1 q.2 y) (DΦ ω v y) (ω, v))
    {S : Set E} (hS : Convex ℝ S) {V : Set ℝ} (hVc : Convex ℝ V) {M : ℝ}
    (hM : ∀ ω ∈ S, ∀ v ∈ V, ∀ y, ‖DΦ ω v y‖ ≤ M) {h : E → H} {Lh κ : ℝ}
    (hhl : ∀ ω ∈ S, ∀ ω' ∈ S, ‖h ω' - h ω‖ ≤ Lh * ‖ω' - ω‖) {u : H} (hu : ‖u‖ ≤ Real.sqrt κ)
    (hV : ∀ ω ∈ S, ⟪u, h ω⟫ ∈ V) (y : Y) {ω ω' : E} (hω : ω ∈ S) (hω' : ω' ∈ S) :
    ‖Φ ω' ⟪u, h ω'⟫ y - Φ ω ⟪u, h ω⟫ y‖ ≤ M * (1 + Real.sqrt κ * Lh) * ‖ω' - ω‖ := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ω hω _ (hV ω hω) y)
  have h1 := joint_lipschitz hΦ hS hVc hM hω hω' (hV ω hω) (hV ω' hω') y
  have h2 : |⟪u, h ω'⟫ - ⟪u, h ω⟫| ≤ Real.sqrt κ * Lh * ‖ω' - ω‖ := by
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖u‖ * ‖h ω' - h ω‖ ≤ Real.sqrt κ * (Lh * ‖ω' - ω‖) :=
          mul_le_mul hu (hhl ω hω ω' hω') (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by ring
  calc _ ≤ M * (‖ω' - ω‖ + |⟪u, h ω'⟫ - ⟪u, h ω⟫|) := h1
    _ ≤ M * (‖ω' - ω‖ + Real.sqrt κ * Lh * ‖ω' - ω‖) := by gcongr
    _ = _ := by ring

/-- **Perturbation of the adjoint.** -/
theorem adjoint_lipschitz [CompleteSpace H] {lam : ℝ} (hlam : 0 < lam) {B B' : H →L[ℝ] H}
    {a a' d d' : H} (hB : Coercive B lam) (ha : B a + d = 0) (ha' : B' a' + d' = 0) :
    ‖a' - a‖ ≤ (‖B' - B‖ * ‖a'‖ + ‖d' - d‖) / lam := by
  have h1 : B (a' - a) = (B - B') a' + (d - d') := by
    have e1 : B a = -d := by rw [eq_neg_iff_add_eq_zero]; exact ha
    have e2 : B' a' = -d' := by rw [eq_neg_iff_add_eq_zero]; exact ha'
    rw [map_sub, e1, sub_apply, e2]; abel
  refine (hB.norm_le_of_eq hlam h1).trans (div_le_div_of_nonneg_right ?_ hlam.le)
  refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [norm_sub_rev]))
  rw [norm_sub_rev]; exact le_opNorm _ _

namespace EmpiricalKBO

variable (K : EmpiricalKBO E H X Y)

section Lipschitz

variable {S : Set E} (hS : Convex ℝ S) {V : Set ℝ} (hVc : Convex ℝ V) {κ : ℝ}
  (hκ : ∀ x, ‖K.φ x‖ ^ 2 ≤ κ) {h : E → H} {Lh : ℝ} (hLh : 0 ≤ Lh)
  (hhl : ∀ ω ∈ S, ∀ ω' ∈ S, ‖h ω' - h ω‖ ≤ Lh * ‖ω' - ω‖) (hV : ∀ ω ∈ S, ∀ x, ⟪K.φ x, h ω⟫ ∈ V)
include hS hVc hκ hLh hhl hV

theorem dOut_comp_lipschitz {D : E → ℝ → Y → (E × ℝ →L[ℝ] ℝ)}
    (hD : ∀ ω v y, HasFDerivAt (fun q : E × ℝ => K.ℓout.dv q.1 q.2 y) (D ω v y) (ω, v)) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ ω ∈ S, ∀ v ∈ V, ∀ y, ‖D ω v y‖ ≤ M) {ω ω' : E} (hω : ω ∈ S)
    (hω' : ω' ∈ S) :
    ‖K.dOut ω' (h ω') - K.dOut ω (h ω)‖ ≤ M * (1 + Real.sqrt κ * Lh) * Real.sqrt κ * ‖ω' - ω‖ := by
  have hrepr : K.dOut ω' (h ω') - K.dOut ω (h ω) = (1 / K.m : ℝ) • ∑ j,
      (K.ℓout.dv ω' ⟪K.φ (K.z' j).1, h ω'⟫ (K.z' j).2 - K.ℓout.dv ω ⟪K.φ (K.z' j).1, h ω⟫ (K.z' j).2)
        • K.φ (K.z' j).1 := by
    simp only [dOut, ← smul_sub, ← Finset.sum_sub_distrib, ← sub_smul]
  rw [hrepr]
  have hc : 0 ≤ M * (1 + Real.sqrt κ * Lh) := mul_nonneg hM0 (by positivity)
  refine norm_avg_le _ (mul_nonneg (mul_nonneg hc (Real.sqrt_nonneg _)) (norm_nonneg _))
    fun j => ?_
  rw [norm_smul]
  have h1 := eval_comp_lipschitz (Φ := fun ω v y => K.ℓout.dv ω v y) hD hS hVc hM hhl
    (K.norm_φ_le hκ (K.z' j).1) (fun ω hω => hV ω hω (K.z' j).1) (K.z' j).2 hω hω'
  calc _ ≤ (M * (1 + Real.sqrt κ * Lh) * ‖ω' - ω‖) * Real.sqrt κ :=
        mul_le_mul h1 (K.norm_φ_le hκ _) (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))
    _ = _ := by ring

theorem hessIn_comp_lipschitz {D : E → ℝ → Y → (E × ℝ →L[ℝ] ℝ)}
    (hD : ∀ ω v y, HasFDerivAt (fun q : E × ℝ => K.ℓin.dvv q.1 q.2 y) (D ω v y) (ω, v)) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ ω ∈ S, ∀ v ∈ V, ∀ y, ‖D ω v y‖ ≤ M) (hκ0 : 0 ≤ κ) {ω ω' : E}
    (hω : ω ∈ S) (hω' : ω' ∈ S) :
    ‖K.hessIn ω' (h ω') - K.hessIn ω (h ω)‖ ≤ M * (1 + Real.sqrt κ * Lh) * κ * ‖ω' - ω‖ := by
  have hc : 0 ≤ M * (1 + Real.sqrt κ * Lh) := mul_nonneg hM0 (by positivity)
  refine opNorm_le_bound _ (mul_nonneg (mul_nonneg hc hκ0) (norm_nonneg _)) fun k => ?_
  have hrepr : (K.hessIn ω' (h ω') - K.hessIn ω (h ω)) k = (1 / K.n : ℝ) • ∑ i,
      ((K.ℓin.dvv ω' ⟪K.φ (K.z i).1, h ω'⟫ (K.z i).2 - K.ℓin.dvv ω ⟪K.φ (K.z i).1, h ω⟫ (K.z i).2)
        * ⟪K.φ (K.z i).1, k⟫) • K.φ (K.z i).1 := by
    simp only [hessIn, sub_apply, add_apply, smul_apply, ContinuousLinearMap.sum_apply,
      smulRight_apply, innerSL_apply, id_apply, smul_eq_mul]
    rw [add_sub_add_right_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul, ← sub_mul]
  rw [hrepr]
  refine norm_avg_le _ (mul_nonneg (mul_nonneg (mul_nonneg hc hκ0) (norm_nonneg _))
    (norm_nonneg _)) fun i => ?_
  rw [norm_smul, norm_mul]
  have h1 := eval_comp_lipschitz (Φ := fun ω v y => K.ℓin.dvv ω v y) hD hS hVc hM hhl
    (K.norm_φ_le hκ (K.z i).1) (fun ω hω => hV ω hω (K.z i).1) (K.z i).2 hω hω'
  calc _ ≤ (M * (1 + Real.sqrt κ * Lh) * ‖ω' - ω‖) * (Real.sqrt κ * ‖k‖) * Real.sqrt κ := by
        refine mul_le_mul (mul_le_mul h1 ?_ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)))
          (K.norm_φ_le hκ _) (norm_nonneg _) (by positivity)
        rw [Real.norm_eq_abs]; exact K.abs_eval_le hκ _ _
    _ = M * (1 + Real.sqrt κ * Lh) * (Real.sqrt κ * Real.sqrt κ) * ‖ω' - ω‖ * ‖k‖ := by ring
    _ = _ := by rw [Real.mul_self_sqrt hκ0]

theorem norm_dOut_comp_le {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ ω ∈ S, ∀ v ∈ V, ∀ y, |K.ℓout.dv ω v y| ≤ M) {ω : E} (hω : ω ∈ S) :
    ‖K.dOut ω (h ω)‖ ≤ M * Real.sqrt κ :=
  norm_avg_le _ (by positivity) fun j => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hM ω hω _ (hV ω hω _) _) (K.norm_φ_le hκ _) (norm_nonneg _) hM0

/-- **The empirical gradient is Lipschitz.** -/
theorem gradPlugin_comp_lipschitz {a : E → H} {La Ab : ℝ} (hLa : 0 ≤ La) (hAb : 0 ≤ Ab)
    (hal : ∀ ω ∈ S, ∀ ω' ∈ S, ‖a ω' - a ω‖ ≤ La * ‖ω' - ω‖) (hab : ∀ ω ∈ S, ‖a ω‖ ≤ Ab)
    {D1 D2 : E → ℝ → Y → (E × ℝ →L[ℝ] (E →L[ℝ] ℝ))}
    (hD1 : ∀ ω v y, HasFDerivAt (fun q : E × ℝ => K.ℓout.dω q.1 q.2 y) (D1 ω v y) (ω, v))
    (hD2 : ∀ ω v y, HasFDerivAt (fun q : E × ℝ => K.ℓin.dωv q.1 q.2 y) (D2 ω v y) (ω, v))
    {M1 M2 Min : ℝ} (hM10 : 0 ≤ M1) (hM20 : 0 ≤ M2) (hMin0 : 0 ≤ Min)
    (hM1 : ∀ ω ∈ S, ∀ v ∈ V, ∀ y, ‖D1 ω v y‖ ≤ M1) (hM2 : ∀ ω ∈ S, ∀ v ∈ V, ∀ y, ‖D2 ω v y‖ ≤ M2)
    (hMin : ∀ ω ∈ S, ∀ v ∈ V, ∀ y, ‖K.ℓin.dωv ω v y‖ ≤ Min) {ω ω' : E} (hω : ω ∈ S)
    (hω' : ω' ∈ S) :
    ‖K.gradPlugin ω' (h ω') (a ω') - K.gradPlugin ω (h ω) (a ω)‖ ≤
      (M1 * (1 + Real.sqrt κ * Lh) + (Real.sqrt κ * La * Min
        + Real.sqrt κ * Ab * (M2 * (1 + Real.sqrt κ * Lh)))) * ‖ω' - ω‖ := by
  have hc1 : 0 ≤ M1 * (1 + Real.sqrt κ * Lh) := mul_nonneg hM10 (by positivity)
  have hc2 : 0 ≤ M2 * (1 + Real.sqrt κ * Lh) := mul_nonneg hM20 (by positivity)
  have hsplit : K.gradPlugin ω' (h ω') (a ω') - K.gradPlugin ω (h ω) (a ω) =
      (1 / K.m : ℝ) • ∑ j, (K.ℓout.dω ω' ⟪K.φ (K.z' j).1, h ω'⟫ (K.z' j).2
        - K.ℓout.dω ω ⟪K.φ (K.z' j).1, h ω⟫ (K.z' j).2)
      + (1 / K.n : ℝ) • ∑ i, (⟪K.φ (K.z i).1, a ω'⟫ • K.ℓin.dωv ω' ⟪K.φ (K.z i).1, h ω'⟫ (K.z i).2
        - ⟪K.φ (K.z i).1, a ω⟫ • K.ℓin.dωv ω ⟪K.φ (K.z i).1, h ω⟫ (K.z i).2) := by
    simp only [gradPlugin, smul_sub, Finset.sum_sub_distrib]; abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [add_mul]
  refine add_le_add ?_ ?_
  · refine norm_avg_le _ (mul_nonneg hc1 (norm_nonneg _)) fun j => ?_
    exact eval_comp_lipschitz (Φ := fun ω v y => K.ℓout.dω ω v y) hD1 hS hVc hM1 hhl
      (K.norm_φ_le hκ (K.z' j).1) (fun ω hω => hV ω hω (K.z' j).1) (K.z' j).2 hω hω'
  · refine norm_avg_le _ (mul_nonneg (add_nonneg (by positivity)
      (mul_nonneg (by positivity) hc2)) (norm_nonneg _)) fun i => ?_
    set φi := K.φ (K.z i).1
    set D' := K.ℓin.dωv ω' ⟪φi, h ω'⟫ (K.z i).2
    set D := K.ℓin.dωv ω ⟪φi, h ω⟫ (K.z i).2
    have e : ⟪φi, a ω'⟫ • D' - ⟪φi, a ω⟫ • D = ⟪φi, a ω' - a ω⟫ • D' + ⟪φi, a ω⟫ • (D' - D) := by
      rw [inner_sub_right, sub_smul, smul_sub]; abel
    rw [e]
    have hD' : ‖D'‖ ≤ Min := hMin ω' hω' _ (hV ω' hω' _) _
    have hDD := eval_comp_lipschitz (Φ := fun ω v y => K.ℓin.dωv ω v y) hD2 hS hVc hM2 hhl
      (K.norm_φ_le hκ (K.z i).1) (fun ω hω => hV ω hω (K.z i).1) (K.z i).2 hω hω'
    have i1 : |⟪φi, a ω' - a ω⟫| ≤ Real.sqrt κ * (La * ‖ω' - ω‖) :=
      (K.abs_eval_le hκ _ _).trans (mul_le_mul_of_nonneg_left (hal ω hω ω' hω')
        (Real.sqrt_nonneg _))
    have i2 : |⟪φi, a ω⟫| ≤ Real.sqrt κ * Ab :=
      (K.abs_eval_le hκ _ _).trans (mul_le_mul_of_nonneg_left (hab ω hω) (Real.sqrt_nonneg _))
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc |⟪φi, a ω' - a ω⟫| * ‖D'‖ + |⟪φi, a ω⟫| * ‖D' - D‖
        ≤ (Real.sqrt κ * (La * ‖ω' - ω‖)) * Min
          + (Real.sqrt κ * Ab) * (M2 * (1 + Real.sqrt κ * Lh) * ‖ω' - ω‖) := by
          gcongr
      _ = _ := by ring

theorem norm_gradPlugin_le {a : E → H} {Ab : ℝ} (hAb : 0 ≤ Ab) (hab : ∀ ω ∈ S, ‖a ω‖ ≤ Ab)
    {Mω Min : ℝ} (hMω0 : 0 ≤ Mω) (hMin0 : 0 ≤ Min)
    (hMω : ∀ ω ∈ S, ∀ v ∈ V, ∀ y, ‖K.ℓout.dω ω v y‖ ≤ Mω)
    (hMin : ∀ ω ∈ S, ∀ v ∈ V, ∀ y, ‖K.ℓin.dωv ω v y‖ ≤ Min) {ω : E} (hω : ω ∈ S) :
    ‖K.gradPlugin ω (h ω) (a ω)‖ ≤ Mω + Real.sqrt κ * Ab * Min := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact norm_avg_le _ hMω0 fun j => hMω ω hω _ (hV ω hω _) _
  · refine norm_avg_le _ (by positivity) fun i => ?_
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul ((K.abs_eval_le hκ _ _).trans (mul_le_mul_of_nonneg_left (hab ω hω)
      (Real.sqrt_nonneg _))) (hMin ω hω _ (hV ω hω _) _) (norm_nonneg _) (by positivity)

end Lipschitz

end EmpiricalKBO

end KBO
