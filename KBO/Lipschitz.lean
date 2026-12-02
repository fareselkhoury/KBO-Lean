/-
# Lipschitz dependence on the parameter (Appendix D: Propositions D.2 and D.4)

* `StronglyMonotone.solution_lipschitz`: abstract form of Proposition D.2 for zeros of strongly
  monotone maps. (The paper uses the implicit function theorem; this argument needs no
  differentiability in the parameter.)
* `Loss1.lipschitz_ω`, `Loss1.lipschitz_v`, `Loss2.dv_lipschitz_ω`, `Loss2.dv_lipschitz_v`:
  derivative bounds on convex sets give Lipschitz bounds (mean value inequality).
* `EmpiricalKBO.hhat_lipschitz` (**Proposition D.2**, empirical): the empirical inner solution
  is Lipschitz in the parameter; `EmpiricalKBO.hhat_lipschitz_of_D1` discharges the range
  hypothesis with Proposition D.1.
* `comp_lipschitz` (**Proposition D.4**, generic form) and `D4_constant` (the paper's constant),
  with instances for the outer loss and the inner loss derivative.
-/
import KBO.Existence
import KBO.Bounds
import Mathlib.Analysis.Calculus.MeanValue

open scoped RealInnerProductSpace
open Finset

namespace KBO

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X Y : Type*}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **Proposition D.2, abstract form.** -/
theorem StronglyMonotone.solution_lipschitz {g : E × H → H} {hstar : E → H} {lam : ℝ}
    (hlam : 0 < lam) (crit : ∀ ω, g (ω, hstar ω) = 0)
    (mono : ∀ ω, StronglyMonotone (fun h => g (ω, h)) lam) (ω ω' : E) :
    ‖hstar ω' - hstar ω‖ ≤ ‖g (ω', hstar ω) - g (ω, hstar ω)‖ / lam := by
  have := (mono ω').norm_sub_le hlam (crit ω') (hstar ω)
  rw [norm_sub_rev] at this
  simpa [crit ω] using this

/-! ### Mean value inequalities for the losses -/

theorem Loss1.hasFDerivAt_ω (ℓ : Loss1 E Y) (ω : E) (v : ℝ) (y : Y) :
    HasFDerivAt (fun ω => ℓ.f ω v y) (ℓ.dω ω v y) ω := by
  have := (ℓ.hasFDerivAt ω v y).comp ω (hasFDerivAt_prodMk_left (𝕜 := ℝ) ω v)
  simpa using this

theorem Loss2.hasFDerivAt_dv_ω (ℓ : Loss2 E Y) (ω : E) (v : ℝ) (y : Y) :
    HasFDerivAt (fun ω => ℓ.dv ω v y) (ℓ.dωv ω v y) ω := by
  have := (ℓ.hasFDerivAt_dv ω v y).comp ω (hasFDerivAt_prodMk_left (𝕜 := ℝ) ω v)
  simpa using this

theorem Loss2.hasDerivAt_dv_v (ℓ : Loss2 E Y) (ω : E) (v : ℝ) (y : Y) :
    HasDerivAt (fun v => ℓ.dv ω v y) (ℓ.dvv ω v y) v := by
  have := (ℓ.hasFDerivAt_dv ω v y).comp v (hasFDerivAt_prodMk_right ω v)
  simpa using this.hasDerivAt

/-- Generic mean value inequality on a convex set. -/
theorem lipschitz_of_fderiv_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {f' : E → E →L[ℝ] F} {S : Set E} (hS : Convex ℝ S) {C : ℝ}
    (hf : ∀ x ∈ S, HasFDerivAt f (f' x) x) (hC : ∀ x ∈ S, ‖f' x‖ ≤ C) {x y : E} (hx : x ∈ S)
    (hy : y ∈ S) : ‖f y - f x‖ ≤ C * ‖y - x‖ :=
  hS.norm_image_sub_le_of_norm_hasFDerivWithin_le (fun z hz => (hf z hz).hasFDerivWithinAt) hC
    hx hy

/-- One-dimensional mean value inequality on a convex set of `ℝ`. -/
theorem lipschitz_of_deriv_bound {f f' : ℝ → ℝ} {V : Set ℝ} (hV : Convex ℝ V) {C : ℝ}
    (hf : ∀ x ∈ V, HasDerivAt f (f' x) x) (hC : ∀ x ∈ V, |f' x| ≤ C) {x y : ℝ} (hx : x ∈ V)
    (hy : y ∈ V) : |f y - f x| ≤ C * |y - x| := by
  have := hV.norm_image_sub_le_of_norm_hasDerivWithin_le (fun z hz => (hf z hz).hasDerivWithinAt)
    (fun z hz => by rw [Real.norm_eq_abs]; exact hC z hz) hx hy
  simpa [Real.norm_eq_abs] using this

theorem Loss1.lipschitz_ω (ℓ : Loss1 E Y) {S : Set E} (hS : Convex ℝ S) {M : ℝ} {v : ℝ} {y : Y}
    (hM : ∀ ω ∈ S, ‖ℓ.dω ω v y‖ ≤ M) {ω ω' : E} (hω : ω ∈ S) (hω' : ω' ∈ S) :
    |ℓ.f ω' v y - ℓ.f ω v y| ≤ M * ‖ω' - ω‖ := by
  have := lipschitz_of_fderiv_bound hS (fun ω _ => ℓ.hasFDerivAt_ω ω v y) hM hω hω'
  simpa [Real.norm_eq_abs] using this

theorem Loss1.lipschitz_v (ℓ : Loss1 E Y) {V : Set ℝ} (hV : Convex ℝ V) {M : ℝ} {ω : E} {y : Y}
    (hM : ∀ v ∈ V, |ℓ.dv ω v y| ≤ M) {v v' : ℝ} (hv : v ∈ V) (hv' : v' ∈ V) :
    |ℓ.f ω v' y - ℓ.f ω v y| ≤ M * |v' - v| :=
  lipschitz_of_deriv_bound hV (fun v _ => ℓ.hasDerivAt_v ω v y) hM hv hv'

theorem Loss2.dv_lipschitz_ω (ℓ : Loss2 E Y) {S : Set E} (hS : Convex ℝ S) {M : ℝ} {v : ℝ}
    {y : Y} (hM : ∀ ω ∈ S, ‖ℓ.dωv ω v y‖ ≤ M) {ω ω' : E} (hω : ω ∈ S) (hω' : ω' ∈ S) :
    |ℓ.dv ω' v y - ℓ.dv ω v y| ≤ M * ‖ω' - ω‖ := by
  have := lipschitz_of_fderiv_bound hS (fun ω _ => ℓ.hasFDerivAt_dv_ω ω v y) hM hω hω'
  simpa [Real.norm_eq_abs] using this

theorem Loss2.dv_lipschitz_v (ℓ : Loss2 E Y) {V : Set ℝ} (hV : Convex ℝ V) {M : ℝ} {ω : E}
    {y : Y} (hM : ∀ v ∈ V, |ℓ.dvv ω v y| ≤ M) {v v' : ℝ} (hv : v ∈ V) (hv' : v' ∈ V) :
    |ℓ.dv ω v' y - ℓ.dv ω v y| ≤ M * |v' - v| :=
  lipschitz_of_deriv_bound hV (fun v _ => ℓ.hasDerivAt_dv_v ω v y) hM hv hv'

/-! ### Proposition D.2 for the empirical problem -/

namespace EmpiricalKBO

variable (K : EmpiricalKBO E H X Y)

theorem gIn_sub_le {S : Set E} (hS : Convex ℝ S) {V : Set ℝ} {L κ : ℝ} (hL0 : 0 ≤ L)
    (hκ : ∀ x, ‖K.φ x‖ ^ 2 ≤ κ) (hL : ∀ ω ∈ S, ∀ v ∈ V, ∀ y, ‖K.ℓin.dωv ω v y‖ ≤ L) {h : H}
    (hV : ∀ x, ⟪K.φ x, h⟫ ∈ V) {ω ω' : E} (hω : ω ∈ S) (hω' : ω' ∈ S) :
    ‖K.gIn (ω', h) - K.gIn (ω, h)‖ ≤ L * Real.sqrt κ * ‖ω' - ω‖ := by
  have hrepr : K.gIn (ω', h) - K.gIn (ω, h) = (1 / K.n : ℝ) • ∑ i,
      (K.ℓin.dv ω' ⟪K.φ (K.z i).1, h⟫ (K.z i).2 - K.ℓin.dv ω ⟪K.φ (K.z i).1, h⟫ (K.z i).2)
        • K.φ (K.z i).1 := by
    simp only [gIn, sub_smul, Finset.sum_sub_distrib, smul_sub]; abel
  rw [hrepr]
  refine norm_avg_le _ (by positivity) fun i => ?_
  rw [norm_smul, Real.norm_eq_abs]
  calc _ ≤ (L * ‖ω' - ω‖) * Real.sqrt κ := by
        gcongr
        · exact K.ℓin.dv_lipschitz_ω hS (fun ω hω => hL ω hω _ (hV _) _) hω hω'
        · exact K.norm_φ_le hκ _
    _ = _ := by ring

/-- **Proposition D.2 (empirical).** -/
theorem hhat_lipschitz (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y))
    {S : Set E} (hS : Convex ℝ S) {V : Set ℝ} {L κ : ℝ} (hL0 : 0 ≤ L)
    (hκ : ∀ x, ‖K.φ x‖ ^ 2 ≤ κ) (hL : ∀ ω ∈ S, ∀ v ∈ V, ∀ y, ‖K.ℓin.dωv ω v y‖ ≤ L)
    {hhat : E → H} (hmin : ∀ ω, IsMinOn (K.Lin ω) Set.univ (hhat ω))
    (hV : ∀ ω ∈ S, ∀ x, ⟪K.φ x, hhat ω⟫ ∈ V) {ω ω' : E} (hω : ω ∈ S) (hω' : ω' ∈ S) :
    ‖hhat ω' - hhat ω‖ ≤ L * Real.sqrt κ / K.lam * ‖ω' - ω‖ := by
  have h1 := StronglyMonotone.solution_lipschitz K.lam_pos
    (fun ω => K.gIn_eq_zero_of_isMinOn (hmin ω)) (K.gIn_stronglyMonotone hconv) ω ω'
  refine h1.trans ?_
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right K.lam_pos]
  exact K.gIn_sub_le hS hL0 hκ hL (hV ω hω) hω hω'

/-- **Proposition D.2 (empirical), with Proposition D.1 discharging the range condition.** -/
theorem hhat_lipschitz_of_D1 (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y))
    {S : Set E} (hS : Convex ℝ S) {B L κ : ℝ} (hB0 : 0 ≤ B) (hκ0 : 0 ≤ κ) (hL0 : 0 ≤ L)
    (hκ : ∀ x, ‖K.φ x‖ ^ 2 ≤ κ) (hB : ∀ ω ∈ S, ∀ i, |K.ℓin.dv ω 0 (K.z i).2| ≤ B)
    (hL : ∀ ω ∈ S, ∀ v ∈ Set.Icc (-(B * κ / K.lam)) (B * κ / K.lam), ∀ y,
      ‖K.ℓin.dωv ω v y‖ ≤ L)
    {hhat : E → H} (hmin : ∀ ω, IsMinOn (K.Lin ω) Set.univ (hhat ω)) {ω ω' : E} (hω : ω ∈ S)
    (hω' : ω' ∈ S) :
    ‖hhat ω' - hhat ω‖ ≤ L * Real.sqrt κ / K.lam * ‖ω' - ω‖ :=
  K.hhat_lipschitz hconv hS hL0 hκ hL hmin
    (fun ω hω x => abs_le.1 (K.abs_hhat_le hconv (hmin ω) hB0 hκ0 (hB ω hω) hκ x)) hω hω'

end EmpiricalKBO

/-! ### Proposition D.4 -/

omit [NormedSpace ℝ E] in
/-- **Proposition D.4, generic form.** -/
theorem comp_lipschitz {F : Type*} [NormedAddCommGroup F] {f : E → ℝ → F} {S : Set E}
    {V : Set ℝ} {A B Lh κ : ℝ} (hB : 0 ≤ B)
    (hfω : ∀ ω ∈ S, ∀ ω' ∈ S, ∀ v ∈ V, ‖f ω' v - f ω v‖ ≤ A * ‖ω' - ω‖)
    (hfv : ∀ ω ∈ S, ∀ v ∈ V, ∀ v' ∈ V, ‖f ω v' - f ω v‖ ≤ B * |v' - v|)
    {h : E → H} (hh : ∀ ω ∈ S, ∀ ω' ∈ S, ‖h ω' - h ω‖ ≤ Lh * ‖ω' - ω‖) {u : H}
    (hu : ‖u‖ ≤ Real.sqrt κ) (hV : ∀ ω ∈ S, ⟪u, h ω⟫ ∈ V) {ω ω' : E} (hω : ω ∈ S)
    (hω' : ω' ∈ S) :
    ‖f ω' ⟪u, h ω'⟫ - f ω ⟪u, h ω⟫‖ ≤ (A + B * Real.sqrt κ * Lh) * ‖ω' - ω‖ := by
  have h1 := hfω ω hω ω' hω' _ (hV ω hω)
  have h2 := hfv ω' hω' _ (hV ω hω) _ (hV ω' hω')
  have h3 : |⟪u, h ω'⟫ - ⟪u, h ω⟫| ≤ Real.sqrt κ * (Lh * ‖ω' - ω‖) := by
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    gcongr
    exact hh ω hω ω' hω'
  calc ‖f ω' ⟪u, h ω'⟫ - f ω ⟪u, h ω⟫‖
      = ‖(f ω' ⟪u, h ω'⟫ - f ω' ⟪u, h ω⟫) + (f ω' ⟪u, h ω⟫ - f ω ⟪u, h ω⟫)‖ := by
        congr 1; abel
    _ ≤ B * |⟪u, h ω'⟫ - ⟪u, h ω⟫| + A * ‖ω' - ω‖ := (norm_add_le _ _).trans (add_le_add h2 h1)
    _ ≤ B * (Real.sqrt κ * (Lh * ‖ω' - ω‖)) + A * ‖ω' - ω‖ := by gcongr
    _ = _ := by ring

theorem D4_constant {A B M L Min κ lam Λ : ℝ} (hlam : 0 < lam) (hlamΛ : lam ≤ Λ) (hκ0 : 0 ≤ κ)
    (hA : A ≤ M) (hB : B ≤ M) (hB0 : 0 ≤ B) (hL : L ≤ Min) (hL0 : 0 ≤ L) :
    A + B * Real.sqrt κ * (L * Real.sqrt κ / lam) ≤ (Λ + Min * κ) * M / lam := by
  have hM : 0 ≤ M := hB0.trans hB
  have hs : Real.sqrt κ * Real.sqrt κ = κ := Real.mul_self_sqrt hκ0
  have e : A + B * Real.sqrt κ * (L * Real.sqrt κ / lam) = A + B * L * κ / lam := by
    calc A + B * Real.sqrt κ * (L * Real.sqrt κ / lam)
        = A + B * L * (Real.sqrt κ * Real.sqrt κ) / lam := by ring
      _ = _ := by rw [hs]
  rw [e, le_div_iff₀ hlam, add_mul, div_mul_cancel₀ _ hlam.ne']
  have h1 : A * lam ≤ M * Λ := by nlinarith
  have h2 : B * L * κ ≤ M * Min * κ := by
    have : B * L ≤ M * Min := mul_le_mul hB hL hL0 hM
    nlinarith
  nlinarith

namespace EmpiricalKBO

variable (K : EmpiricalKBO E H X Y)

/-- **Proposition D.4 (empirical), for the outer loss.** -/
theorem Lout_comp_lipschitz {S : Set E} (hS : Convex ℝ S) {V : Set ℝ} (hVc : Convex ℝ V)
    {Mω Mv Lh κ : ℝ} (hMv : 0 ≤ Mv) (hκ : ∀ x, ‖K.φ x‖ ^ 2 ≤ κ)
    (hdω : ∀ ω ∈ S, ∀ v ∈ V, ∀ y, ‖K.ℓout.dω ω v y‖ ≤ Mω)
    (hdv : ∀ ω ∈ S, ∀ v ∈ V, ∀ y, |K.ℓout.dv ω v y| ≤ Mv)
    {hhat : E → H} (hh : ∀ ω ∈ S, ∀ ω' ∈ S, ‖hhat ω' - hhat ω‖ ≤ Lh * ‖ω' - ω‖)
    (hV : ∀ ω ∈ S, ∀ x, ⟪K.φ x, hhat ω⟫ ∈ V) (x : X) (y : Y) {ω ω' : E} (hω : ω ∈ S)
    (hω' : ω' ∈ S) :
    |K.ℓout.f ω' ⟪K.φ x, hhat ω'⟫ y - K.ℓout.f ω ⟪K.φ x, hhat ω⟫ y| ≤
      (Mω + Mv * Real.sqrt κ * Lh) * ‖ω' - ω‖ := by
  have := comp_lipschitz (f := fun ω v => K.ℓout.f ω v y) hMv
    (fun ω hω ω' hω' v hv => by
      simpa [Real.norm_eq_abs] using
        K.ℓout.lipschitz_ω hS (fun ω hω => hdω ω hω v hv y) hω hω')
    (fun ω hω v hv v' hv' => by
      simpa [Real.norm_eq_abs] using
        K.ℓout.lipschitz_v hVc (fun v hv => hdv ω hω v hv y) hv hv')
    hh (K.norm_φ_le hκ x) (fun ω hω => hV ω hω x) hω hω'
  simpa [Real.norm_eq_abs] using this

/-- **Proposition D.4 (empirical), for the derivative of the inner loss.** -/
theorem dvIn_comp_lipschitz {S : Set E} (hS : Convex ℝ S) {V : Set ℝ} (hVc : Convex ℝ V)
    {Mω Mv Lh κ : ℝ} (hMv : 0 ≤ Mv) (hκ : ∀ x, ‖K.φ x‖ ^ 2 ≤ κ)
    (hdω : ∀ ω ∈ S, ∀ v ∈ V, ∀ y, ‖K.ℓin.dωv ω v y‖ ≤ Mω)
    (hdv : ∀ ω ∈ S, ∀ v ∈ V, ∀ y, |K.ℓin.dvv ω v y| ≤ Mv)
    {hhat : E → H} (hh : ∀ ω ∈ S, ∀ ω' ∈ S, ‖hhat ω' - hhat ω‖ ≤ Lh * ‖ω' - ω‖)
    (hV : ∀ ω ∈ S, ∀ x, ⟪K.φ x, hhat ω⟫ ∈ V) (x : X) (y : Y) {ω ω' : E} (hω : ω ∈ S)
    (hω' : ω' ∈ S) :
    |K.ℓin.dv ω' ⟪K.φ x, hhat ω'⟫ y - K.ℓin.dv ω ⟪K.φ x, hhat ω⟫ y| ≤
      (Mω + Mv * Real.sqrt κ * Lh) * ‖ω' - ω‖ := by
  have := comp_lipschitz (f := fun ω v => K.ℓin.dv ω v y) hMv
    (fun ω hω ω' hω' v hv => by
      simpa [Real.norm_eq_abs] using
        K.ℓin.dv_lipschitz_ω hS (fun ω hω => hdω ω hω v hv y) hω hω')
    (fun ω hω v hv v' hv' => by
      simpa [Real.norm_eq_abs] using
        K.ℓin.dv_lipschitz_v hVc (fun v hv => hdv ω hω v hv y) hv hv')
    hh (K.norm_φ_le hκ x) (fun ω hω => hV ω hω x) hω hω'
  simpa [Real.norm_eq_abs] using this

end EmpiricalKBO

end KBO
