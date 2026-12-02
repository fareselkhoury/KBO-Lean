/-
# Boundedness and Lipschitz estimates for the empirical problem (Appendix D.1 and E.1)

* `EmpiricalKBO.norm_hhat_le` (Proposition D.1): bounds on the empirical inner solution, in norm
  and pointwise, using Assumption (B).
* `EmpiricalKBO.Lout_lipschitz`, `EmpiricalKBO.hessIn_lipschitz` (Proposition E.2): Lipschitz
  dependence of the empirical outer objective and of the empirical inner Hessian on `h`, given
  Lipschitz bounds on the losses.
* `EmpiricalKBO.norm_crossIn_le` (Proposition E.3): bound on the empirical cross derivative.
-/
import KBO.Empirical

open scoped RealInnerProductSpace
open ContinuousLinearMap Finset

namespace KBO

/-- Averages of bounded vectors are bounded by the same constant. -/
theorem norm_avg_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {N : ℕ} (v : Fin N → V)
    {c : ℝ} (hc : 0 ≤ c) (hv : ∀ i, ‖v i‖ ≤ c) : ‖(1 / N : ℝ) • ∑ i, v i‖ ≤ c := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN; simp [hc]
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  calc 1 / (N : ℝ) * ‖∑ i, v i‖ ≤ 1 / N * ∑ _i : Fin N, c := by
        gcongr; exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => hv i)
    _ = c := by simp; field_simp

namespace EmpiricalKBO

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X Y : Type*}
variable (K : EmpiricalKBO E H X Y)

theorem norm_φ_le {κ : ℝ} (hκ : ∀ x, ‖K.φ x‖ ^ 2 ≤ κ) (x : X) : ‖K.φ x‖ ≤ Real.sqrt κ :=
  Real.le_sqrt_of_sq_le (hκ x)

theorem abs_eval_le {κ : ℝ} (hκ : ∀ x, ‖K.φ x‖ ^ 2 ≤ κ) (x : X) (h : H) :
    |⟪K.φ x, h⟫| ≤ Real.sqrt κ * ‖h‖ :=
  (abs_real_inner_le_norm _ _).trans (by gcongr; exact K.norm_φ_le hκ x)

/-- **Proposition D.1 (empirical inner solution).** -/
theorem norm_hhat_le (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) {ω : E}
    {h : H} (hmin : IsMinOn (K.Lin ω) Set.univ h) {B κ : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i, |K.ℓin.dv ω 0 (K.z i).2| ≤ B) (hκ : ∀ x, ‖K.φ x‖ ^ 2 ≤ κ) :
    ‖h‖ ≤ B * Real.sqrt κ / K.lam := by
  have h1 := (K.gIn_stronglyMonotone hconv ω).norm_sub_le K.lam_pos
    (K.gIn_eq_zero_of_isMinOn hmin) 0
  rw [zero_sub, norm_neg] at h1
  refine h1.trans ?_
  gcongr
  · exact K.lam_pos.le
  simp only [gIn, inner_zero_right, smul_zero, add_zero]
  refine norm_avg_le _ (by positivity) fun i => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (hB i) (K.norm_φ_le hκ _) (norm_nonneg _) hB0

/-- **Proposition D.1 (values).** -/
theorem abs_hhat_le (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) {ω : E}
    {h : H} (hmin : IsMinOn (K.Lin ω) Set.univ h) {B κ : ℝ} (hB0 : 0 ≤ B) (hκ0 : 0 ≤ κ)
    (hB : ∀ i, |K.ℓin.dv ω 0 (K.z i).2| ≤ B) (hκ : ∀ x, ‖K.φ x‖ ^ 2 ≤ κ) (x : X) :
    |⟪K.φ x, h⟫| ≤ B * κ / K.lam := by
  refine (K.abs_eval_le hκ x h).trans ?_
  calc Real.sqrt κ * ‖h‖ ≤ Real.sqrt κ * (B * Real.sqrt κ / K.lam) := by
        gcongr; exact K.norm_hhat_le hconv hmin hB0 hB hκ
    _ = B * (Real.sqrt κ * Real.sqrt κ) / K.lam := by ring
    _ = B * κ / K.lam := by rw [Real.mul_self_sqrt hκ0]

/-- **Proposition E.2 (value).** -/
theorem Lout_lipschitz {κ Mout : ℝ} (hκ : ∀ x, ‖K.φ x‖ ^ 2 ≤ κ) (hM : 0 ≤ Mout) (ω : E)
    {V : Set ℝ} (hlip : ∀ v ∈ V, ∀ v' ∈ V, ∀ y, |K.ℓout.f ω v y - K.ℓout.f ω v' y| ≤ Mout * |v - v'|)
    {h h' : H} (hV : ∀ x, ⟪K.φ x, h⟫ ∈ V) (hV' : ∀ x, ⟪K.φ x, h'⟫ ∈ V) :
    |K.Lout (ω, h) - K.Lout (ω, h')| ≤ Mout * Real.sqrt κ * ‖h - h'‖ := by
  have hc : 0 ≤ Mout * Real.sqrt κ * ‖h - h'‖ := by positivity
  have := norm_avg_le (V := ℝ) (N := K.m)
    (fun j => K.ℓout.f ω ⟪K.φ (K.z' j).1, h⟫ (K.z' j).2 - K.ℓout.f ω ⟪K.φ (K.z' j).1, h'⟫ (K.z' j).2)
    hc fun j => by
      rw [Real.norm_eq_abs]
      refine (hlip _ (hV _) _ (hV' _) _).trans ?_
      rw [← inner_sub_right, mul_assoc]
      gcongr
      exact K.abs_eval_le hκ _ _
  simpa [Lout, mul_sub, Finset.sum_sub_distrib, Real.norm_eq_abs] using this

/-- **Proposition E.3.** -/
theorem norm_crossIn_le {κ Min : ℝ} (hκ : ∀ x, ‖K.φ x‖ ^ 2 ≤ κ) (hM : 0 ≤ Min) (ω : E) (h : H)
    (hb : ∀ i, ‖K.ℓin.dωv ω ⟪K.φ (K.z i).1, h⟫ (K.z i).2‖ ≤ Min) :
    ‖K.crossIn ω h‖ ≤ Min * Real.sqrt κ := by
  refine norm_avg_le (V := E →L[ℝ] H) _ (by positivity) fun i => ?_
  rw [norm_smulRight_apply]
  exact mul_le_mul (hb i) (K.norm_φ_le hκ _) (norm_nonneg _) hM

/-- **Proposition E.2 (Hessian).** -/
theorem hessIn_lipschitz {κ Mbar : ℝ} (hκ : ∀ x, ‖K.φ x‖ ^ 2 ≤ κ) (hκ0 : 0 ≤ κ) (hM : 0 ≤ Mbar)
    (ω : E) {V : Set ℝ}
    (hlip : ∀ v ∈ V, ∀ v' ∈ V, ∀ y, |K.ℓin.dvv ω v y - K.ℓin.dvv ω v' y| ≤ Mbar * |v - v'|)
    {h h' : H} (hV : ∀ x, ⟪K.φ x, h⟫ ∈ V) (hV' : ∀ x, ⟪K.φ x, h'⟫ ∈ V) :
    ‖K.hessIn ω h - K.hessIn ω h'‖ ≤ Mbar * κ * Real.sqrt κ * ‖h - h'‖ := by
  refine opNorm_le_bound _ (by positivity) fun k => ?_
  have hrepr : (K.hessIn ω h - K.hessIn ω h') k = (1 / K.n : ℝ) • ∑ i,
      ((K.ℓin.dvv ω ⟪K.φ (K.z i).1, h⟫ (K.z i).2 - K.ℓin.dvv ω ⟪K.φ (K.z i).1, h'⟫ (K.z i).2)
        * ⟪K.φ (K.z i).1, k⟫) • K.φ (K.z i).1 := by
    simp only [hessIn, sub_apply, add_apply, smul_apply, ContinuousLinearMap.sum_apply,
      smulRight_apply, innerSL_apply, id_apply, smul_eq_mul]
    rw [add_sub_add_right_eq_sub, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul, ← sub_mul]
  rw [hrepr]
  refine norm_avg_le _ (by positivity) fun i => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_mul]
  have hd : |K.ℓin.dvv ω ⟪K.φ (K.z i).1, h⟫ (K.z i).2 - K.ℓin.dvv ω ⟪K.φ (K.z i).1, h'⟫ (K.z i).2|
      ≤ Mbar * (Real.sqrt κ * ‖h - h'‖) := by
    refine (hlip _ (hV _) _ (hV' _) _).trans ?_
    rw [← inner_sub_right]
    gcongr
    exact K.abs_eval_le hκ _ _
  calc _ ≤ Mbar * (Real.sqrt κ * ‖h - h'‖) * (Real.sqrt κ * ‖k‖) * Real.sqrt κ := by
        gcongr
        · exact K.abs_eval_le hκ _ _
        · exact K.norm_φ_le hκ _
    _ = Mbar * (Real.sqrt κ * Real.sqrt κ) * Real.sqrt κ * ‖h - h'‖ * ‖k‖ := by ring
    _ = _ := by rw [Real.mul_self_sqrt hκ0]

/-- **Proposition E.2 (outer gradient).** -/
theorem dOut_lipschitz {κ Mbar : ℝ} (hκ : ∀ x, ‖K.φ x‖ ^ 2 ≤ κ) (hκ0 : 0 ≤ κ) (hM : 0 ≤ Mbar)
    (ω : E) {V : Set ℝ}
    (hlip : ∀ v ∈ V, ∀ v' ∈ V, ∀ y, |K.ℓout.dv ω v y - K.ℓout.dv ω v' y| ≤ Mbar * |v - v'|)
    {h h' : H} (hV : ∀ x, ⟪K.φ x, h⟫ ∈ V) (hV' : ∀ x, ⟪K.φ x, h'⟫ ∈ V) :
    ‖K.dOut ω h - K.dOut ω h'‖ ≤ Mbar * κ * ‖h - h'‖ := by
  have hrepr : K.dOut ω h - K.dOut ω h' = (1 / K.m : ℝ) • ∑ j,
      (K.ℓout.dv ω ⟪K.φ (K.z' j).1, h⟫ (K.z' j).2 - K.ℓout.dv ω ⟪K.φ (K.z' j).1, h'⟫ (K.z' j).2)
        • K.φ (K.z' j).1 := by
    simp only [dOut, ← smul_sub, ← Finset.sum_sub_distrib, ← sub_smul]
  rw [hrepr]
  refine norm_avg_le _ (by positivity) fun j => ?_
  rw [norm_smul, Real.norm_eq_abs]
  calc _ ≤ Mbar * (Real.sqrt κ * ‖h - h'‖) * Real.sqrt κ := by
        gcongr
        · refine (hlip _ (hV _) _ (hV' _) _).trans ?_
          rw [← inner_sub_right]; gcongr; exact K.abs_eval_le hκ _ _
        · exact K.norm_φ_le hκ _
    _ = Mbar * (Real.sqrt κ * Real.sqrt κ) * ‖h - h'‖ := by ring
    _ = _ := by rw [Real.mul_self_sqrt hκ0]

/-- **Proposition E.2 (outer derivative in the parameter).** -/
theorem dωOut_lipschitz {κ Mbar : ℝ} (hκ : ∀ x, ‖K.φ x‖ ^ 2 ≤ κ) (hM : 0 ≤ Mbar)
    (ω : E) {V : Set ℝ}
    (hlip : ∀ v ∈ V, ∀ v' ∈ V, ∀ y, ‖K.ℓout.dω ω v y - K.ℓout.dω ω v' y‖ ≤ Mbar * |v - v'|)
    {h h' : H} (hV : ∀ x, ⟪K.φ x, h⟫ ∈ V) (hV' : ∀ x, ⟪K.φ x, h'⟫ ∈ V) :
    ‖K.dωOut ω h - K.dωOut ω h'‖ ≤ Mbar * Real.sqrt κ * ‖h - h'‖ := by
  have hrepr : K.dωOut ω h - K.dωOut ω h' = (1 / K.m : ℝ) • ∑ j,
      (K.ℓout.dω ω ⟪K.φ (K.z' j).1, h⟫ (K.z' j).2 - K.ℓout.dω ω ⟪K.φ (K.z' j).1, h'⟫ (K.z' j).2) := by
    simp only [dωOut, ← smul_sub, ← Finset.sum_sub_distrib]
  rw [hrepr]
  refine norm_avg_le _ (by positivity) fun j => ?_
  refine (hlip _ (hV _) _ (hV' _) _).trans ?_
  rw [← inner_sub_right, mul_assoc]
  gcongr
  exact K.abs_eval_le hκ _ _

/-- **Proposition E.2 (cross derivative).** -/
theorem crossIn_lipschitz {κ Mbar : ℝ} (hκ : ∀ x, ‖K.φ x‖ ^ 2 ≤ κ) (hκ0 : 0 ≤ κ) (hM : 0 ≤ Mbar)
    (ω : E) {V : Set ℝ}
    (hlip : ∀ v ∈ V, ∀ v' ∈ V, ∀ y, ‖K.ℓin.dωv ω v y - K.ℓin.dωv ω v' y‖ ≤ Mbar * |v - v'|)
    {h h' : H} (hV : ∀ x, ⟪K.φ x, h⟫ ∈ V) (hV' : ∀ x, ⟪K.φ x, h'⟫ ∈ V) :
    ‖K.crossIn ω h - K.crossIn ω h'‖ ≤ Mbar * κ * ‖h - h'‖ := by
  refine opNorm_le_bound _ (by positivity) fun v => ?_
  have hrepr : (K.crossIn ω h - K.crossIn ω h') v = (1 / K.n : ℝ) • ∑ i,
      ((K.ℓin.dωv ω ⟪K.φ (K.z i).1, h⟫ (K.z i).2 - K.ℓin.dωv ω ⟪K.φ (K.z i).1, h'⟫ (K.z i).2) v)
        • K.φ (K.z i).1 := by
    simp only [crossIn, sub_apply, smul_apply, ContinuousLinearMap.sum_apply, smulRight_apply]
    rw [← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_smul]
  rw [hrepr]
  refine norm_avg_le _ (by positivity) fun i => ?_
  rw [norm_smul, Real.norm_eq_abs]
  calc _ ≤ (Mbar * (Real.sqrt κ * ‖h - h'‖) * ‖v‖) * Real.sqrt κ := by
        gcongr
        · rw [← Real.norm_eq_abs]
          refine (le_opNorm _ _).trans ?_
          gcongr
          refine (hlip _ (hV _) _ (hV' _) _).trans ?_
          rw [← inner_sub_right]; gcongr; exact K.abs_eval_le hκ _ _
        · exact K.norm_φ_le hκ _
    _ = Mbar * (Real.sqrt κ * Real.sqrt κ) * ‖h - h'‖ * ‖v‖ := by ring
    _ = _ := by rw [Real.mul_self_sqrt hκ0]

end EmpiricalKBO

end KBO
