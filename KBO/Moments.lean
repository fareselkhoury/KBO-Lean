/-
# Higher moments of i.i.d. Hilbert-valued sums

For i.i.d. centred bounded variables in a real Hilbert space, we bound the even moments of
their sum (`iid_sum_moment`), and hence those of the deviation of an empirical mean
(`iid_dev_moment`).

The proof is a one-variable recursion (`pow_step_bound`) in which the linear term vanishes in
expectation. These moment bounds replace the machinery of [67] in the chaining argument
(`Chaining.lean`).
-/
import KBO.IID

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace ENNReal
open MeasureTheory Finset

namespace KBO

theorem monomial_bounds {a X : ℝ} (ha : 0 ≤ a) (hX : 0 ≤ X) (q : ℕ) :
    a ^ q * (X * X) ≤ a ^ q * a * X + X ^ q * X * X ∧
      a * (X ^ q * X) ≤ a ^ q * a * X + X ^ q * X * X := by
  have hAq := pow_nonneg ha q
  have hXq := pow_nonneg hX q
  rcases le_total a X with h | h
  · have hp : a ^ q ≤ X ^ q := pow_le_pow_left₀ ha h q
    constructor
    · nlinarith [mul_le_mul_of_nonneg_right hp (mul_nonneg hX hX), mul_nonneg (mul_nonneg hAq ha) hX]
    · nlinarith [mul_le_mul_of_nonneg_right h (mul_nonneg hXq hX), mul_nonneg (mul_nonneg hAq ha) hX]
  · have hp : X ^ q ≤ a ^ q := pow_le_pow_left₀ hX h q
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg hAq hX), mul_nonneg (mul_nonneg hXq hX) hX]
    · nlinarith [mul_le_mul_of_nonneg_right hp (mul_nonneg ha hX), mul_nonneg (mul_nonneg hXq hX) hX]

/-- The one-step algebraic bound behind the moment recursion. -/
theorem pow_step_bound (q : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ a P X : ℝ, 0 ≤ a → 0 ≤ X → P ^ 2 ≤ a * X →
    (a + 2 * P + X) ^ (q + 1) ≤ a ^ (q + 1) + 2 * (q + 1) * a ^ q * P + K * (a ^ q * X + X ^ (q + 1)) := by
  induction q with
  | zero => exact ⟨1, zero_le_one, fun a P X _ hX _ => by simp; linarith⟩
  | succ q ih =>
    obtain ⟨K, hK0, hK⟩ := ih
    refine ⟨1 + 6 * (q + 1) + 8 * K, by positivity, fun a P X ha hX hP => ?_⟩
    have h2P : 2 * P ≤ a + X := by
      have h1 : (2 * P) ^ 2 ≤ (a + X) ^ 2 := by nlinarith [sq_nonneg (a - X)]
      have := (sq_le_sq.mp h1)
      rw [abs_of_nonneg (by linarith : 0 ≤ a + X)] at this
      exact (le_abs_self _).trans this
    have hm2P : -(2 * P) ≤ a + X := by
      have h1 : (2 * P) ^ 2 ≤ (a + X) ^ 2 := by nlinarith [sq_nonneg (a - X)]
      have := (sq_le_sq.mp h1)
      rw [abs_of_nonneg (by linarith : 0 ≤ a + X)] at this
      exact (neg_le_abs _).trans this
    set N := a + 2 * P + X with hN
    have hN0 : 0 ≤ N := by linarith
    have hNle : N ≤ 2 * (a + X) := by linarith
    have hIH := hK a P X ha hX hP
    set A := a ^ q with hA
    set Y := X ^ q with hY
    have hA0 : 0 ≤ A := pow_nonneg ha q
    have hY0 : 0 ≤ Y := pow_nonneg hX q
    have e1 : a ^ (q + 1) = A * a := pow_succ a q
    have e2 : a ^ (q + 1 + 1) = A * a * a := by rw [pow_succ, pow_succ]
    have e3 : X ^ (q + 1) = Y * X := pow_succ X q
    have e4 : X ^ (q + 1 + 1) = Y * X * X := by rw [pow_succ, pow_succ]
    rw [e1, e3] at hIH
    rw [e1, e2, e4]
    obtain ⟨m1, m2⟩ := monomial_bounds ha hX q
    rw [← hA, ← hY] at m1 m2
    have hstep : N ^ (q + 1 + 1) = N * N ^ (q + 1) := by rw [pow_succ, mul_comm]
    have hmul : N * N ^ (q + 1) ≤ N * (A * a + 2 * (q + 1) * A * P + K * (A * X + Y * X)) :=
      mul_le_mul_of_nonneg_left hIH hN0
    have b1 : A * P ^ 2 ≤ A * (a * X) := mul_le_mul_of_nonneg_left hP hA0
    have b2 : A * X * (2 * P) ≤ A * X * (a + X) :=
      mul_le_mul_of_nonneg_left h2P (mul_nonneg hA0 hX)
    have b3 : K * (A * X + Y * X) * N ≤ K * (A * X + Y * X) * (2 * (a + X)) :=
      mul_le_mul_of_nonneg_left hNle (mul_nonneg hK0 (by positivity))
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have b4 : (q + 1 : ℝ) * (A * X * (2 * P)) ≤ (q + 1) * (A * X * (a + X)) :=
      mul_le_mul_of_nonneg_left b2 (by linarith)
    have b5 : (q + 1 : ℝ) * (A * P ^ 2) ≤ (q + 1) * (A * (a * X)) :=
      mul_le_mul_of_nonneg_left b1 (by linarith)
    have b6 : K * (A * (X * X)) ≤ K * (A * a * X + Y * X * X) := mul_le_mul_of_nonneg_left m1 hK0
    have b7 : K * (a * (Y * X)) ≤ K * (A * a * X + Y * X * X) := mul_le_mul_of_nonneg_left m2 hK0
    have b8 : (q + 1 : ℝ) * (A * (X * X)) ≤ (q + 1) * (A * a * X + Y * X * X) :=
      mul_le_mul_of_nonneg_left m1 (by linarith)
    have b9 : 0 ≤ (q + 1 : ℝ) * (Y * X * X) := by positivity
    have b10 : 0 ≤ K * (A * a * X) := by positivity
    have b11 : 0 ≤ Y * X * X := by positivity
    have b12 : 0 ≤ K * (Y * X * X) := by positivity
    rw [hstep]
    push_cast
    nlinarith [hmul, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12]

/-- The constant of `pow_step_bound`. -/
noncomputable def stepConst (q : ℕ) : ℝ := Classical.choose (pow_step_bound q)

theorem stepConst_nonneg (q : ℕ) : 0 ≤ stepConst q := (Classical.choose_spec (pow_step_bound q)).1

theorem stepConst_spec (q : ℕ) {a P X : ℝ} (ha : 0 ≤ a) (hX : 0 ≤ X) (hP : P ^ 2 ≤ a * X) :
    (a + 2 * P + X) ^ (q + 1) ≤
      a ^ (q + 1) + 2 * (q + 1) * a ^ q * P + stepConst q * (a ^ q * X + X ^ (q + 1)) :=
  (Classical.choose_spec (pow_step_bound q)).2 a P X ha hX hP

noncomputable def momConst : ℕ → ℝ
  | 0 => 1
  | q + 1 => stepConst q * (2 * momConst q + 2)

theorem momConst_nonneg : ∀ q, 0 ≤ momConst q
  | 0 => zero_le_one
  | q + 1 => mul_nonneg (stepConst_nonneg q) (by linarith [momConst_nonneg q])

theorem one_add_pow_ge (x : ℝ) (hx : 0 ≤ x) : ∀ k : ℕ, 0 < k → x ^ k + 1 ≤ (x + 1) ^ k
  | 0, h => absurd h (lt_irrefl 0)
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := one_add_pow_ge x hx (k + 1) (Nat.succ_pos k)
    have hxk : 0 ≤ x ^ (k + 1) := pow_nonneg hx _
    calc x ^ (k + 2) + 1 ≤ (x ^ (k + 1) + 1) * (x + 1) := by rw [pow_succ]; nlinarith
      _ ≤ (x + 1) ^ (k + 1) * (x + 1) := mul_le_mul_of_nonneg_right ih (by linarith)
      _ = (x + 1) ^ (k + 2) := by ring

variable {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

/-- One-sample step of the moment recursion. -/
theorem moment_step {f : Z → G} (hf : StronglyMeasurable f) {B : ℝ} (_hB0 : 0 ≤ B)
    (hB : ∀ z, ‖f z‖ ≤ B) (h0 : ∫ x, f x ∂P = 0) (q : ℕ) (u : G) :
    ∫ x, (‖f x + u‖ ^ 2) ^ (q + 1) ∂P ≤
      (‖u‖ ^ 2) ^ (q + 1) + stepConst q * ((‖u‖ ^ 2) ^ q * B ^ 2 + (B ^ 2) ^ (q + 1)) := by
  set a := ‖u‖ ^ 2
  have ha : 0 ≤ a := by positivity
  have hfi : Integrable f P := integrable_of_bdd hf hB
  have hpt : ∀ x, (‖f x + u‖ ^ 2) ^ (q + 1) ≤
      a ^ (q + 1) + 2 * (q + 1) * a ^ q * ⟪u, f x⟫ + stepConst q * (a ^ q * B ^ 2 + (B ^ 2) ^ (q + 1)) := by
    intro x
    have hX : ‖f x‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hB x) 2
    have hP : ⟪u, f x⟫ ^ 2 ≤ a * ‖f x‖ ^ 2 := by
      have := abs_real_inner_le_norm u (f x)
      have h2 := pow_le_pow_left₀ (abs_nonneg _) this 2
      rw [sq_abs] at h2; simp only [a]; nlinarith
    have e : ‖f x + u‖ ^ 2 = a + 2 * ⟪u, f x⟫ + ‖f x‖ ^ 2 := by
      rw [add_comm, norm_add_sq_real]
    rw [e]
    refine (stepConst_spec q ha (sq_nonneg _) hP).trans ?_
    have h1 : a ^ q * ‖f x‖ ^ 2 ≤ a ^ q * B ^ 2 := mul_le_mul_of_nonneg_left hX (pow_nonneg ha q)
    have h2 : (‖f x‖ ^ 2) ^ (q + 1) ≤ (B ^ 2) ^ (q + 1) :=
      pow_le_pow_left₀ (sq_nonneg _) hX _
    have := stepConst_nonneg q
    nlinarith
  have hli : Integrable (fun x => (‖f x + u‖ ^ 2) ^ (q + 1)) P :=
    integrable_of_bdd (((hf.add stronglyMeasurable_const).norm.pow 2).pow (q + 1))
      (M := ((B + ‖u‖) ^ 2) ^ (q + 1)) fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) _
        exact (norm_add_le _ _).trans (by linarith [hB x])
  have hin : Integrable (fun x => ⟪u, f x⟫) P := hfi.const_inner u
  calc ∫ x, (‖f x + u‖ ^ 2) ^ (q + 1) ∂P
      ≤ ∫ x, (a ^ (q + 1) + 2 * (q + 1) * a ^ q * ⟪u, f x⟫ +
          stepConst q * (a ^ q * B ^ 2 + (B ^ 2) ^ (q + 1))) ∂P :=
        integral_mono hli (((integrable_const _).add (hin.const_mul _)).add (integrable_const _)) hpt
    _ = a ^ (q + 1) + stepConst q * (a ^ q * B ^ 2 + (B ^ 2) ^ (q + 1)) := by
        have i1 : Integrable (fun x => a ^ (q + 1) + 2 * (q + 1) * a ^ q * ⟪u, f x⟫) P :=
          (integrable_const _).add (hin.const_mul _)
        have i2 : Integrable (fun x => 2 * (q + 1) * a ^ q * ⟪u, f x⟫) P := hin.const_mul _
        rw [integral_add i1 (integrable_const _),
          integral_add (integrable_const _) i2, integral_const_mul,
          integral_inner hfi, h0, inner_zero_right]
        simp

noncomputable def sumMom (f : Z → G) (q n : ℕ) : ℝ :=
  ∫ z, (‖∑ i, f (z i)‖ ^ 2) ^ q ∂iidMeasure P n

theorem sum_norm_le {f : Z → G} {B : ℝ} (hB : ∀ z, ‖f z‖ ≤ B) {n : ℕ} (z : Fin n → Z) :
    ‖∑ i, f (z i)‖ ≤ n * B :=
  (norm_sum_le _ _).trans (by
    calc ∑ i, ‖f (z i)‖ ≤ ∑ _i : Fin n, B := Finset.sum_le_sum fun i _ => hB _
      _ = n * B := by simp)

theorem integrable_sumPow {f : Z → G} (hf : StronglyMeasurable f) {B : ℝ} (_hB0 : 0 ≤ B)
    (hB : ∀ z, ‖f z‖ ≤ B) (q n : ℕ) :
    Integrable (fun z : Fin n → Z => (‖∑ i, f (z i)‖ ^ 2) ^ q) (iidMeasure P n) := by
  have hm : StronglyMeasurable fun z : Fin n → Z => ∑ i, f (z i) :=
    Finset.stronglyMeasurable_fun_sum _ fun i _ => hf.comp_measurable (measurable_pi_apply i)
  exact integrable_of_bdd ((hm.norm.pow 2).pow q) (M := ((n * B) ^ 2) ^ q) fun z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (sum_norm_le hB z) 2) _

theorem sumMom_succ {f : Z → G} (hf : StronglyMeasurable f) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z, ‖f z‖ ≤ B) (h0 : ∫ x, f x ∂P = 0) (q n : ℕ) :
    sumMom P f (q + 1) (n + 1) ≤
      sumMom P f (q + 1) n + stepConst q * (B ^ 2 * sumMom P f q n + (B ^ 2) ^ (q + 1)) := by
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => P) 0
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Z) 0
  set F : (Fin (n + 1) → Z) → ℝ := fun z => (‖∑ i, f (z i)‖ ^ 2) ^ (q + 1) with hF
  have h1 : ∫ z, F z ∂iidMeasure P (n + 1) = ∫ y, F (e.symm y) ∂(P.prod (iidMeasure P n)) := by
    rw [← hmp.integral_comp']
    simp
  have hFe : ∀ x (w : Fin n → Z), F (e.symm (x, w)) = (‖f x + ∑ j, f (w j)‖ ^ 2) ^ (q + 1) := by
    intro x w
    simp [hF, e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.sum_univ_succ]
  have hFi : Integrable (fun y => F (e.symm y)) (P.prod (iidMeasure P n)) := by
    have h0' := integrable_sumPow P hf hB0 hB (q + 1) (n + 1)
    have : Integrable F (Measure.map e.symm (P.prod (iidMeasure P n))) := by
      rw [(MeasurePreserving.symm e hmp).map_eq]; exact h0'
    exact (this.comp_measurable e.symm.measurable).congr (Filter.Eventually.of_forall fun y => by
      simp [hF])
  rw [sumMom, h1, integral_prod_symm _ hFi]
  simp only [hFe]
  calc ∫ w, ∫ x, (‖f x + ∑ j, f (w j)‖ ^ 2) ^ (q + 1) ∂P ∂iidMeasure P n
      ≤ ∫ w, ((‖∑ j, f (w j)‖ ^ 2) ^ (q + 1) +
          stepConst q * ((‖∑ j, f (w j)‖ ^ 2) ^ q * B ^ 2 + (B ^ 2) ^ (q + 1))) ∂iidMeasure P n := by
        refine integral_mono ?_ ?_ fun w => moment_step P hf hB0 hB h0 q _
        · have := hFi.integral_prod_right
          refine this.congr (Filter.Eventually.of_forall fun w => ?_)
          simp only [hFe]
        · exact (integrable_sumPow P hf hB0 hB _ _).add
            (((integrable_sumPow P hf hB0 hB _ _).mul_const _).add (integrable_const _) |>.const_mul _)
    _ = sumMom P f (q + 1) n + stepConst q * (B ^ 2 * sumMom P f q n + (B ^ 2) ^ (q + 1)) := by
        have ia : Integrable (fun w : Fin n → Z => (‖∑ j, f (w j)‖ ^ 2) ^ (q + 1)) (iidMeasure P n) :=
          integrable_sumPow P hf hB0 hB _ _
        have ib : Integrable (fun w : Fin n → Z => (‖∑ j, f (w j)‖ ^ 2) ^ q * B ^ 2)
            (iidMeasure P n) := (integrable_sumPow P hf hB0 hB _ _).mul_const _
        have ic : Integrable (fun w : Fin n → Z => (‖∑ j, f (w j)‖ ^ 2) ^ q * B ^ 2 +
            (B ^ 2) ^ (q + 1)) (iidMeasure P n) := ib.add (integrable_const _)
        have id : Integrable (fun w : Fin n → Z => stepConst q * ((‖∑ j, f (w j)‖ ^ 2) ^ q * B ^ 2 +
            (B ^ 2) ^ (q + 1))) (iidMeasure P n) := ic.const_mul _
        rw [integral_add ia id, integral_const_mul, integral_add ib (integrable_const _),
          integral_mul_const, integral_const]
        simp only [sumMom, measureReal_univ_eq_one, one_smul]
        ring

/-- **Moment bound for i.i.d. centred Hilbert-valued sums.** -/
theorem iid_sum_moment {f : Z → G} (hf : StronglyMeasurable f) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z, ‖f z‖ ≤ B) (h0 : ∫ x, f x ∂P = 0) : ∀ q n : ℕ, sumMom P f q n ≤ momConst q * n ^ q * (B ^ 2) ^ q := by
  intro q
  induction q with
  | zero => intro n; simp [sumMom, momConst]
  | succ q ih =>
    intro n
    induction n with
    | zero =>
      simp only [sumMom, Finset.univ_eq_empty, Finset.sum_empty, norm_zero]
      simp
    | succ n ihn =>
      have hK := stepConst_nonneg q
      have hD := momConst_nonneg q
      have hB2 : 0 ≤ B ^ 2 := sq_nonneg B
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hs := sumMom_succ P hf hB0 hB h0 q n
      have h2 := ih n
      -- `(n+1)^{q+1} - n^{q+1} ≥ (n^q + 1) / 2`
      have g1 : (n : ℝ) ^ (q + 1) + n ^ q ≤ ((n : ℝ) + 1) ^ (q + 1) := by
        rw [pow_succ, pow_succ ((n : ℝ) + 1)]
        nlinarith [pow_le_pow_left₀ hn (le_add_of_nonneg_right zero_le_one : (n : ℝ) ≤ n + 1) q,
          pow_nonneg hn q]
      have g2 := one_add_pow_ge (n : ℝ) hn (q + 1) (Nat.succ_pos q)
      have hBq : 0 ≤ (B ^ 2) ^ q := pow_nonneg hB2 q
      have key : stepConst q * (B ^ 2 * sumMom P f q n + (B ^ 2) ^ (q + 1)) ≤
          stepConst q * (momConst q * n ^ q + 1) * (B ^ 2) ^ (q + 1) := by
        have : B ^ 2 * sumMom P f q n ≤ B ^ 2 * (momConst q * n ^ q * (B ^ 2) ^ q) :=
          mul_le_mul_of_nonneg_left h2 hB2
        have := mul_le_mul_of_nonneg_left this hK
        have e : (B ^ 2) ^ (q + 1) = (B ^ 2) ^ q * B ^ 2 := pow_succ _ _
        rw [e]
        linarith
      push_cast
      simp only [momConst] at ihn ⊢
      have hBq1 : 0 ≤ (B ^ 2) ^ (q + 1) := pow_nonneg hB2 _
      have hnq : 0 ≤ (n : ℝ) ^ q := pow_nonneg hn q
      have hdiff : stepConst q * (momConst q * n ^ q + 1) ≤
          stepConst q * (2 * momConst q + 2) * ((n + 1) ^ (q + 1) - n ^ (q + 1)) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hK
        have d1 : (n : ℝ) ^ q ≤ (n + 1) ^ (q + 1) - n ^ (q + 1) := by linarith [g1]
        have d2 : 1 ≤ ((n : ℝ) + 1) ^ (q + 1) - n ^ (q + 1) := by linarith [g2]
        have d3 := mul_le_mul_of_nonneg_left d1 hD
        have d4 := mul_nonneg hD hnq
        nlinarith
      linarith [mul_le_mul_of_nonneg_right hdiff hBq1]

/-- **Moment bound for the deviation of an i.i.d. mean.** -/
theorem iid_dev_moment {g : Z → G} (hg : StronglyMeasurable g) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z, ‖g z‖ ≤ M)
    {n : ℕ} (hn : 0 < n) (q : ℕ) :
    ∫ z, (‖(1 / n : ℝ) • ∑ i, g (z i) - ∫ x, g x ∂P‖ ^ 2) ^ q ∂iidMeasure P n ≤
      momConst q * ((2 * M) ^ 2) ^ q / n ^ q := by
  set μ0 := ∫ x, g x ∂P
  set f : Z → G := fun x => g x - μ0 with hf_def
  have hμM : ‖μ0‖ ≤ M := by
    simpa using norm_integral_le_of_norm_le_const (μ := P) (Filter.Eventually.of_forall hM)
  have hfm : StronglyMeasurable f := hg.sub stronglyMeasurable_const
  have hfM : ∀ x, ‖f x‖ ≤ 2 * M := fun x => by
    have := norm_sub_le (g x) μ0; linarith [hM x]
  have hgi : Integrable g P := integrable_of_bdd hg hM
  have hf0 : ∫ x, f x ∂P = 0 := by
    rw [hf_def]; simp only
    rw [integral_sub hgi (integrable_const _)]
    simp [μ0]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hdev : ∀ z : Fin n → Z,
      (1 / n : ℝ) • ∑ i, g (z i) - μ0 = (1 / n : ℝ) • ∑ i, f (z i) := by
    intro z
    simp only [hf_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_sub]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    field_simp
  have hS := iid_sum_moment P hfm (by linarith) hfM hf0 q n
  have heq : ∀ z : Fin n → Z, (‖(1 / n : ℝ) • ∑ i, g (z i) - μ0‖ ^ 2) ^ q =
      (1 / (n : ℝ) ^ 2) ^ q * (‖∑ i, f (z i)‖ ^ 2) ^ q := by
    intro z
    rw [hdev, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, one_div_pow]
  simp only [heq]
  rw [integral_const_mul]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  calc (1 / (n : ℝ) ^ 2) ^ q * sumMom P f q n
      ≤ (1 / (n : ℝ) ^ 2) ^ q * (momConst q * n ^ q * ((2 * M) ^ 2) ^ q) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = momConst q * ((2 * M) ^ 2) ^ q / n ^ q := by
        field_simp
        ring

end KBO
