/-
# The kernel-matrix form of the empirical problem (Appendix C)

* **Representer theorem** (`hhat_eq_sum`): the empirical inner solution is a combination of the
  kernel functions at the inner samples; `Lin_span` and `gammaHat_isMin`: its coefficients
  minimize the finite-dimensional objective; `Fhat_eq_gram`: the empirical value function in
  terms of kernel matrices.
* **Lemma C.2** (`ahat_eq_sum`, `system_row1`, `system_row2`, `gradPlugin_eq_gram`): the
  empirical adjoint has the form given in the paper, with coefficients solving the linear
  system (11). **Correction:** the second row of (11) must use the transposed matrix, since the
  quadratic form of the adjoint objective is symmetric. Only the first row is used in the proof
  of Proposition 3.1.
* **Proposition C.1** (`isUnit_M`, `fderiv_Fhat_eq_gram`): the matrix of the paper is always
  invertible (using convexity of the inner loss), and the empirical gradient has the closed form
  of Proposition C.1. This holds without assuming the Gram matrix invertible (cf. footnote 2).
-/
import KBO.Existence
import KBO.Lipschitz
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped RealInnerProductSpace
open Finset Matrix

namespace KBO

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X Y : Type*}

theorem Loss2.dvv_nonneg (ℓ : Loss2 E Y) {ω : E} {y : Y}
    (hconv : ConvexOn ℝ Set.univ (fun v => ℓ.f ω v y)) (v : ℝ) : 0 ≤ ℓ.dvv ω v y := by
  have hd := ℓ.hasDerivAt_dv_v ω v y
  refine ge_of_tendsto hd.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have := ℓ.toLoss1.dv_mono hconv (by linarith : v ≤ v + t)
  rw [smul_eq_mul]
  exact mul_nonneg (inv_nonneg.2 ht.le) (sub_nonneg.2 this)

namespace EmpiricalKBO

variable (K : EmpiricalKBO E H X Y)

noncomputable def gram : Matrix (Fin K.n) (Fin K.n) ℝ := fun i j => ⟪K.φ (K.z i).1, K.φ (K.z j).1⟫

noncomputable def gram' : Matrix (Fin K.m) (Fin K.n) ℝ :=
  fun j i => ⟪K.φ (K.z' j).1, K.φ (K.z i).1⟫

noncomputable def spanFn (γ : Fin K.n → ℝ) : H := ∑ i, γ i • K.φ (K.z i).1

theorem eval_spanFn (γ : Fin K.n → ℝ) (k : Fin K.n) :
    ⟪K.φ (K.z k).1, K.spanFn γ⟫ = (K.gram *ᵥ γ) k := by
  simp [spanFn, gram, inner_sum, inner_smul_right, mulVec, dotProduct, mul_comm]

theorem eval'_spanFn (γ : Fin K.n → ℝ) (j : Fin K.m) :
    ⟪K.φ (K.z' j).1, K.spanFn γ⟫ = (K.gram' *ᵥ γ) j := by
  simp [spanFn, gram', inner_sum, inner_smul_right, mulVec, dotProduct, mul_comm]

theorem norm_spanFn_sq (γ : Fin K.n → ℝ) : ‖K.spanFn γ‖ ^ 2 = γ ⬝ᵥ (K.gram *ᵥ γ) := by
  rw [← real_inner_self_eq_norm_sq]
  show ⟪∑ i, γ i • K.φ (K.z i).1, K.spanFn γ⟫ = _
  rw [sum_inner]
  simp only [real_inner_smul_left, K.eval_spanFn, dotProduct]

/-- **Representer theorem for (KBO-hat).** -/
theorem hhat_eq_sum {ω : E} {h : H} (hmin : IsMinOn (K.Lin ω) Set.univ h) :
    h = K.spanFn (fun i => -(K.ℓin.dv ω ⟪K.φ (K.z i).1, h⟫ (K.z i).2) / (K.n * K.lam)) := by
  have h0 := K.gIn_eq_zero_of_isMinOn hmin
  simp only [gIn] at h0
  have hlam := K.lam_pos
  rcases Nat.eq_zero_or_pos K.n with hn | hn
  · simp only [spanFn]
    have : (Finset.univ : Finset (Fin K.n)) = ∅ := by
      ext i; exact (Fin.elim0 (hn ▸ i))
    rw [this, Finset.sum_empty] at h0 ⊢
    simp only [smul_zero, zero_add] at h0
    exact (smul_eq_zero.1 h0).resolve_left hlam.ne'
  have hn' : (0 : ℝ) < K.n := by exact_mod_cast hn
  have : K.lam • h = -((1 / K.n : ℝ) • ∑ i, K.ℓin.dv ω ⟪K.φ (K.z i).1, h⟫ (K.z i).2 • K.φ (K.z i).1) :=
    eq_neg_of_add_eq_zero_right h0
  calc h = K.lam⁻¹ • (K.lam • h) := by rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
    _ = _ := by
      rw [this, spanFn, smul_neg, smul_smul, ← neg_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]; congr 1; field_simp; exact Or.inl (mul_comm _ _)

theorem Lin_span (ω : E) (γ : Fin K.n → ℝ) :
    K.Lin ω (K.spanFn γ) = (1 / K.n : ℝ) * ∑ i, K.ℓin.f ω ((K.gram *ᵥ γ) i) (K.z i).2
      + K.lam / 2 * (γ ⬝ᵥ (K.gram *ᵥ γ)) := by
  simp only [Lin, K.eval_spanFn, K.norm_spanFn_sq]

noncomputable def gammaHat (ω : E) (h : H) : Fin K.n → ℝ :=
  fun i => -(K.ℓin.dv ω ⟪K.φ (K.z i).1, h⟫ (K.z i).2) / (K.n * K.lam)

theorem gammaHat_isMin {ω : E} {h : H} (hmin : IsMinOn (K.Lin ω) Set.univ h)
    (γ : Fin K.n → ℝ) :
    (1 / K.n : ℝ) * ∑ i, K.ℓin.f ω ((K.gram *ᵥ K.gammaHat ω h) i) (K.z i).2
        + K.lam / 2 * (K.gammaHat ω h ⬝ᵥ (K.gram *ᵥ K.gammaHat ω h)) ≤
      (1 / K.n : ℝ) * ∑ i, K.ℓin.f ω ((K.gram *ᵥ γ) i) (K.z i).2
        + K.lam / 2 * (γ ⬝ᵥ (K.gram *ᵥ γ)) := by
  rw [← K.Lin_span, ← K.Lin_span]
  have e : K.spanFn (K.gammaHat ω h) = h := (K.hhat_eq_sum hmin).symm
  rw [e]
  exact hmin (Set.mem_univ _)

theorem Fhat_eq_gram {ω : E} {h : H} (hmin : IsMinOn (K.Lin ω) Set.univ h) :
    K.Lout (ω, h) = (1 / K.m : ℝ) * ∑ j, K.ℓout.f ω ((K.gram' *ᵥ K.gammaHat ω h) j) (K.z' j).2 := by
  conv_lhs => rw [K.hhat_eq_sum hmin]
  simp only [Lout, K.eval'_spanFn]
  rfl

/-! ### Lemma C.2 -/

variable (ω : E) (h : H)

noncomputable def Dvv : Fin K.n → ℝ := fun i => K.ℓin.dvv ω ⟪K.φ (K.z i).1, h⟫ (K.z i).2
noncomputable def Doutv : Fin K.m → ℝ := fun j => K.ℓout.dv ω ⟪K.φ (K.z' j).1, h⟫ (K.z' j).2
noncomputable def xi : H := ∑ j, K.Doutv ω h j • K.φ (K.z' j).1
noncomputable def uvec : Fin K.n → ℝ := K.gram'ᵀ *ᵥ K.Doutv ω h
noncomputable def Mmat : Matrix (Fin K.n) (Fin K.n) ℝ :=
  K.gram * diagonal (K.Dvv ω h) + (K.n * K.lam) • (1 : Matrix (Fin K.n) (Fin K.n) ℝ)

theorem uvec_eq (k : Fin K.n) : K.uvec ω h k = ⟪K.φ (K.z k).1, K.xi ω h⟫ := by
  simp [uvec, xi, gram', mulVec, dotProduct, inner_sum, inner_smul_right, transpose_apply,
    real_inner_comm, mul_comm]

/-- The coefficients of the empirical adjoint in Lemma C.2. -/
noncomputable def alpha (a : H) : Fin K.n → ℝ :=
  fun i => -(K.Dvv ω h i * ⟪K.φ (K.z i).1, a⟫) / (K.n * K.lam)
noncomputable def beta : ℝ := -1 / (K.m * K.lam)

variable {ω h}

/-- **Lemma C.2, Equation (12).** -/
theorem ahat_eq_sum (hn : 0 < K.n) (hm : 0 < K.m) {a : H}
    (ha : K.hessIn ω h a + K.dOut ω h = 0) :
    a = K.spanFn (K.alpha ω h a) + K.beta • K.xi ω h := by
  have hlam := K.lam_pos
  have hn' : (0 : ℝ) < K.n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < K.m := by exact_mod_cast hm
  simp only [hessIn, dOut, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul] at ha
  set S1 := ∑ i, (K.ℓin.dvv ω ⟪K.φ (K.z i).1, h⟫ (K.z i).2 * ⟪K.φ (K.z i).1, a⟫) • K.φ (K.z i).1
  set S2 := ∑ j, K.ℓout.dv ω ⟪K.φ (K.z' j).1, h⟫ (K.z' j).2 • K.φ (K.z' j).1
  have hla : K.lam • a = -((1 / K.n : ℝ) • S1 + (1 / K.m : ℝ) • S2) := by
    rw [eq_neg_iff_add_eq_zero, ← ha]; abel
  have e1 : K.spanFn (K.alpha ω h a) = (-1 / (K.n * K.lam)) • S1 := by
    rw [spanFn, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]; congr 1; simp only [alpha, Dvv]; field_simp
  have e2 : K.xi ω h = S2 := rfl
  rw [e1, e2, beta]
  calc a = K.lam⁻¹ • (K.lam • a) := by rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]
    _ = _ := by
      rw [hla, smul_neg, smul_add, smul_smul, smul_smul, neg_add, ← neg_smul, ← neg_smul]
      congr 2 <;> field_simp <;> ring

theorem eval_ahat (hn : 0 < K.n) (hm : 0 < K.m) {a : H} (ha : K.hessIn ω h a + K.dOut ω h = 0)
    (k : Fin K.n) :
    ⟪K.φ (K.z k).1, a⟫ = (K.gram *ᵥ K.alpha ω h a) k + K.beta * K.uvec ω h k := by
  conv_lhs => rw [K.ahat_eq_sum hn hm ha]
  rw [inner_add_right, real_inner_smul_right, K.eval_spanFn, K.uvec_eq]

theorem alpha_eq (hn : 0 < K.n) (hm : 0 < K.m) {a : H} (ha : K.hessIn ω h a + K.dOut ω h = 0) :
    (K.n * K.lam) • K.alpha ω h a =
      -(diagonal (K.Dvv ω h) *ᵥ (K.gram *ᵥ K.alpha ω h a + K.beta • K.uvec ω h)) := by
  have hlam := K.lam_pos
  have hn' : (0 : ℝ) < K.n := by exact_mod_cast hn
  ext i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.neg_apply, mulVec_diagonal, Pi.add_apply]
  rw [alpha, ← K.eval_ahat hn hm ha i]
  field_simp
  ring

/-- **Lemma C.2, first row of the linear system (11).** -/
theorem system_row1 (hn : 0 < K.n) (hm : 0 < K.m) {a : H}
    (ha : K.hessIn ω h a + K.dOut ω h = 0) :
    K.Mmat ω h *ᵥ (K.gram *ᵥ K.alpha ω h a + K.beta • K.uvec ω h) =
      -((K.n : ℝ) / K.m) • K.uvec ω h := by
  have hlam := K.lam_pos
  have hm' : (0 : ℝ) < K.m := by exact_mod_cast hm
  have hα := K.alpha_eq hn hm ha
  set w := K.gram *ᵥ K.alpha ω h a + K.beta • K.uvec ω h
  -- `M w = 𝐊 D w + nλ w = 𝐊 D w + nλ 𝐊 α + nλ β u = 𝐊 (D w + nλ α) + nλ β u = nλ β u`
  have e1 : K.Mmat ω h *ᵥ w = K.gram *ᵥ (diagonal (K.Dvv ω h) *ᵥ w) + (K.n * K.lam) • w := by
    simp [Mmat, add_mulVec, ← mulVec_mulVec, smul_mulVec_assoc]
  have hDw : diagonal (K.Dvv ω h) *ᵥ w = -((K.n * K.lam) • K.alpha ω h a) := by
    rw [hα, neg_neg]
  have e2 : K.gram *ᵥ (diagonal (K.Dvv ω h) *ᵥ w) = -(K.n * K.lam) • (K.gram *ᵥ K.alpha ω h a) := by
    rw [hDw, mulVec_neg, mulVec_smul, neg_smul]
  rw [e1, e2]
  simp only [w, smul_add, beta]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- **Lemma C.2, second row of (11), corrected.** -/
theorem system_row2 (hn : 0 < K.n) (hm : 0 < K.m) {a : H}
    (ha : K.hessIn ω h a + K.dOut ω h = 0) :
    K.uvec ω h ⬝ᵥ ((K.Mmat ω h)ᵀ *ᵥ K.alpha ω h a)
      + (K.uvec ω h ⬝ᵥ (diagonal (K.Dvv ω h) *ᵥ K.uvec ω h) + K.n * K.lam * ‖K.xi ω h‖ ^ 2)
        * K.beta = -((K.n : ℝ) / K.m) * ‖K.xi ω h‖ ^ 2 := by
  have hlam := K.lam_pos
  have hm' : (0 : ℝ) < K.m := by exact_mod_cast hm
  have hα := K.alpha_eq hn hm ha
  have hsymm : (K.gram)ᵀ = K.gram := by
    ext i j; simp [gram, transpose_apply, real_inner_comm]
  have eMT : (K.Mmat ω h)ᵀ = diagonal (K.Dvv ω h) * K.gram
      + (K.n * K.lam) • (1 : Matrix (Fin K.n) (Fin K.n) ℝ) := by
    simp [Mmat, transpose_add, transpose_mul, hsymm, diagonal_transpose, transpose_smul]
  rw [eMT, add_mulVec, smul_mulVec_assoc, one_mulVec, ← mulVec_mulVec, hα]
  simp only [dotProduct_add, dotProduct_neg, mulVec_add, mulVec_smul, dotProduct_smul,
    smul_eq_mul, beta]
  field_simp
  ring

/-- **Lemma C.2, gradient formula.** -/
theorem gradPlugin_eq_gram (hn : 0 < K.n) (hm : 0 < K.m) {a : H}
    (ha : K.hessIn ω h a + K.dOut ω h = 0) :
    K.gradPlugin ω h a = (1 / K.m : ℝ) • ∑ j, K.ℓout.dω ω ⟪K.φ (K.z' j).1, h⟫ (K.z' j).2
      + (1 / K.n : ℝ) • ∑ i, ((K.gram *ᵥ K.alpha ω h a) i + K.beta * K.uvec ω h i) •
        K.ℓin.dωv ω ⟪K.φ (K.z i).1, h⟫ (K.z i).2 := by
  simp only [gradPlugin, K.eval_ahat hn hm ha]

/-! ### Proposition C.1 -/

theorem gram_psd (γ : Fin K.n → ℝ) : 0 ≤ γ ⬝ᵥ (K.gram *ᵥ γ) := by
  rw [← K.norm_spanFn_sq]; positivity

/-- **The matrix of Proposition C.1 is invertible.** -/
theorem isUnit_M (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) (hn : 0 < K.n) :
    IsUnit (K.Mmat ω h) := by
  have hlam := K.lam_pos
  have hn' : (0 : ℝ) < K.n := by exact_mod_cast hn
  have hD : ∀ i, 0 ≤ K.Dvv ω h i := fun i => K.ℓin.dvv_nonneg (hconv _ _) _
  rw [← mulVec_injective_iff_isUnit]
  intro x y hxy
  rw [← sub_eq_zero]
  set w := x - y
  have hw : K.Mmat ω h *ᵥ w = 0 := by simp [w, mulVec_sub, hxy]
  -- `𝐊 D w = -nλ w`
  have e : K.gram *ᵥ (diagonal (K.Dvv ω h) *ᵥ w) = -(K.n * K.lam) • w := by
    have : K.gram *ᵥ (diagonal (K.Dvv ω h) *ᵥ w) + (K.n * K.lam) • w = 0 := by
      rw [← hw]; simp [Mmat, add_mulVec, ← mulVec_mulVec, smul_mulVec_assoc]
    rw [neg_smul, eq_neg_iff_add_eq_zero]; exact this
  -- `(Dw)ᵀ 𝐊 (Dw) = -nλ wᵀ D w`, both sides have opposite signs
  have h1 := K.gram_psd (diagonal (K.Dvv ω h) *ᵥ w)
  rw [e] at h1
  have h2 : (diagonal (K.Dvv ω h) *ᵥ w) ⬝ᵥ (-(K.n * K.lam) • w) =
      -(K.n * K.lam) * ∑ i, K.Dvv ω h i * w i ^ 2 := by
    simp only [dotProduct, mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [h2] at h1
  have hsum0 : ∑ i, K.Dvv ω h i * w i ^ 2 = 0 := by
    have : 0 ≤ ∑ i, K.Dvv ω h i * w i ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hD i) (sq_nonneg _)
    nlinarith [mul_pos hn' hlam]
  have hDw : diagonal (K.Dvv ω h) *ᵥ w = 0 := by
    ext i
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hD i) (sq_nonneg (w i)))).1
      hsum0 i (Finset.mem_univ _)
    simp only [mulVec_diagonal, Pi.zero_apply]
    rcases mul_eq_zero.1 this with h | h
    · rw [h, zero_mul]
    · rw [pow_eq_zero_iff two_ne_zero] at h; rw [h, mul_zero]
  rw [hDw, mulVec_zero] at e
  have := congrFun e
  ext i
  have hi := this i
  simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at hi
  have : K.n * K.lam * w i = 0 := by linarith
  exact (mul_eq_zero.1 this).resolve_left (mul_pos hn' hlam).ne'

/-- **Proposition C.1.** -/
theorem fderiv_Fhat_eq_gram [CompleteSpace H]
    (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y)) (hn : 0 < K.n) (hm : 0 < K.m)
    (hhat : E → H) (hmin : ∀ ω, IsMinOn (K.Lin ω) Set.univ (hhat ω)) (ω : E) :
    fderiv ℝ (fun ω => K.Lout (ω, hhat ω)) ω =
      (1 / K.m : ℝ) • ∑ j, K.ℓout.dω ω ⟪K.φ (K.z' j).1, hhat ω⟫ (K.z' j).2
        - (1 / K.m : ℝ) • ∑ i, ((K.Mmat ω (hhat ω))⁻¹ *ᵥ K.uvec ω (hhat ω)) i •
          K.ℓin.dωv ω ⟪K.φ (K.z i).1, hhat ω⟫ (K.z i).2 := by
  obtain ⟨a, ha⟩ := (K.hessIn_coercive hconv ω (hhat ω)).exists_eq K.lam_pos
    (-K.dOut ω (hhat ω))
  have hadj : K.hessIn ω (hhat ω) a + K.dOut ω (hhat ω) = 0 := by rw [ha]; abel
  rw [K.fderiv_Fhat_eq_gradPlugin hconv hhat hmin ω a hadj, K.gradPlugin_eq_gram hn hm hadj]
  have hM := K.isUnit_M (ω := ω) (h := hhat ω) hconv hn
  have hdet := (isUnit_iff_isUnit_det _).1 hM
  have hrow := K.system_row1 hn hm hadj
  have hw : K.gram *ᵥ K.alpha ω (hhat ω) a + K.beta • K.uvec ω (hhat ω) =
      -((K.n : ℝ) / K.m) • ((K.Mmat ω (hhat ω))⁻¹ *ᵥ K.uvec ω (hhat ω)) := by
    have := congrArg (fun v => (K.Mmat ω (hhat ω))⁻¹ *ᵥ v) hrow
    simp only [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, mulVec_smul] at this
    exact this
  rw [sub_eq_add_neg]
  congr 1
  rw [← neg_smul, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := congrFun hw i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
  rw [smul_smul, smul_smul, hi]
  have hn' : (0 : ℝ) < K.n := by exact_mod_cast hn
  congr 1
  field_simp
  ring

end EmpiricalKBO

end KBO
