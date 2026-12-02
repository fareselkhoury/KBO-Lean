/-
# Moments of degenerate `U`-statistics of order 2

For a bounded kernel that is degenerate with respect to the sampling distribution, the even
moments of the unnormalised `U`-statistic of an i.i.d. sample satisfy the bound used in
Appendix F (`ustat_moment`). This is the moment input for the maximal inequality for degenerate
`U`-processes (Theorem F.2, second order) and Proposition F.4.

The proof is a recursion on the sample size: adding a point changes the statistic by a term that
is centred in the new point; the cross term is handled with a weighted Young inequality, and the
remaining term with the i.i.d. moment bound.
-/
import KBO.Moments

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace
open MeasureTheory Finset Function

namespace KBO

/-- Young's inequality with natural exponents. -/
theorem young_pow {x y ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hε : 0 < ε) (q : ℕ) :
    x ^ q * y ≤ ε * x ^ (q + 1) + (1 / ε) ^ q * y ^ (q + 1) := by
  rcases le_or_gt y (ε * x) with h | h
  · have h1 : x ^ q * y ≤ x ^ q * (ε * x) := mul_le_mul_of_nonneg_left h (pow_nonneg hx q)
    have h2 : 0 ≤ (1 / ε) ^ q * y ^ (q + 1) := by positivity
    calc x ^ q * y ≤ ε * x ^ (q + 1) := by rw [pow_succ]; linarith
      _ ≤ _ := le_add_of_nonneg_right h2
  · have hxy : x ≤ 1 / ε * y := by rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hε]; linarith
    have h1 : x ^ q ≤ (1 / ε * y) ^ q := pow_le_pow_left₀ hx hxy q
    have h2 : 0 ≤ ε * x ^ (q + 1) := by positivity
    calc x ^ q * y ≤ (1 / ε * y) ^ q * y := mul_le_mul_of_nonneg_right h1 hy
      _ = (1 / ε) ^ q * y ^ (q + 1) := by rw [mul_pow, pow_succ]; ring
      _ ≤ _ := le_add_of_nonneg_left h2

variable {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]

theorem moment_step' {f : Z → ℝ} (hf : StronglyMeasurable f) {B : ℝ} (hB : ∀ z, |f z| ≤ B)
    (h0 : ∫ x, f x ∂P = 0) (q : ℕ) (u : ℝ) :
    ∫ x, ((f x + u) ^ 2) ^ (q + 1) ∂P ≤
      (u ^ 2) ^ (q + 1) + stepConst q * ((u ^ 2) ^ q * ∫ x, f x ^ 2 ∂P +
        ∫ x, (f x ^ 2) ^ (q + 1) ∂P) := by
  set a := u ^ 2
  have ha : 0 ≤ a := sq_nonneg u
  have hB' : ∀ z, ‖f z‖ ≤ B := fun z => by rw [Real.norm_eq_abs]; exact hB z
  have hfi : Integrable f P := integrable_of_bdd hf hB'
  have i2 : Integrable (fun x => f x ^ 2) P := integrable_of_bdd (hf.pow 2) (M := B ^ 2)
    fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
  have i3 : Integrable (fun x => (f x ^ 2) ^ (q + 1)) P :=
    integrable_of_bdd ((hf.pow 2).pow (q + 1)) (M := (B ^ 2) ^ (q + 1)) fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      refine pow_le_pow_left₀ (sq_nonneg _) ?_ _
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB x) 2
  have hli : Integrable (fun x => ((f x + u) ^ 2) ^ (q + 1)) P :=
    integrable_of_bdd (((hf.add stronglyMeasurable_const).pow 2).pow (q + 1))
      (M := ((B + |u|) ^ 2) ^ (q + 1)) fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine pow_le_pow_left₀ (sq_nonneg _) ?_ _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans (by linarith [hB x])) 2
  have hpt : ∀ x, ((f x + u) ^ 2) ^ (q + 1) ≤ a ^ (q + 1) + 2 * (q + 1) * a ^ q * (u * f x) +
      stepConst q * (a ^ q * f x ^ 2 + (f x ^ 2) ^ (q + 1)) := by
    intro x
    have e : (f x + u) ^ 2 = a + 2 * (u * f x) + f x ^ 2 := by simp only [a]; ring
    rw [e]
    exact stepConst_spec q ha (sq_nonneg _) (by simp only [a]; nlinarith [sq_nonneg (u * f x)])
  have i4 : Integrable (fun x => a ^ (q + 1) + 2 * (q + 1) * a ^ q * (u * f x)) P :=
    (integrable_const _).add ((hfi.const_mul u).const_mul _)
  have i5 : Integrable (fun x => stepConst q * (a ^ q * f x ^ 2 + (f x ^ 2) ^ (q + 1))) P :=
    ((i2.const_mul _).add i3).const_mul _
  calc ∫ x, ((f x + u) ^ 2) ^ (q + 1) ∂P
      ≤ ∫ x, (a ^ (q + 1) + 2 * (q + 1) * a ^ q * (u * f x) +
          stepConst q * (a ^ q * f x ^ 2 + (f x ^ 2) ^ (q + 1))) ∂P :=
        integral_mono hli (i4.add i5) hpt
    _ = a ^ (q + 1) + stepConst q * (a ^ q * ∫ x, f x ^ 2 ∂P + ∫ x, (f x ^ 2) ^ (q + 1) ∂P) := by
        rw [integral_add i4 i5, integral_add (integrable_const _) ((hfi.const_mul u).const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, h0,
          integral_add (i2.const_mul _) i3, integral_const_mul]
        simp

noncomputable def ustat (s : Z → Z → ℝ) {n : ℕ} (zz : Fin n → Z) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else s (zz i) (zz j)

theorem ustat_cons (s : Z → Z → ℝ) {n : ℕ} (x : Z) (w : Fin n → Z) :
    ustat s (Fin.cons x w : Fin (n + 1) → Z) = ∑ j, (s x (w j) + s (w j) x) + ustat s w := by
  simp [ustat, Fin.sum_univ_succ, Finset.sum_add_distrib, Fin.succ_ne_zero,
    (Fin.succ_ne_zero _).symm]
  ring

theorem abs_ustat_le {s : Z → Z → ℝ} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ x y, |s x y| ≤ B) {n : ℕ}
    (zz : Fin n → Z) : |ustat s zz| ≤ n * n * B := by
  unfold ustat
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |∑ j, if i = j then (0 : ℝ) else s (zz i) (zz j)|
      ≤ ∑ _i : Fin n, ∑ _j : Fin n, B := Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
          split_ifs <;> simp [hB0, hB])
    _ = n * n * B := by simp; ring

theorem stronglyMeasurable_ustat {s : Z → Z → ℝ} (hs : StronglyMeasurable (uncurry s)) (n : ℕ) :
    StronglyMeasurable fun zz : Fin n → Z => ustat s zz := by
  unfold ustat
  refine Finset.stronglyMeasurable_fun_sum _ fun i _ => Finset.stronglyMeasurable_fun_sum _ fun j _ => ?_
  by_cases h : i = j
  · simp only [h, if_true]; exact stronglyMeasurable_const
  · simp only [h, if_false]
    have hm : Measurable fun zz : Fin n → Z => (zz i, zz j) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact hs.comp_measurable hm


/-- The `U`-statistic moment constant. -/
noncomputable def ustatConst (q : ℕ) : ℝ :=
  2 * (stepConst q * momConst (q + 1) * 4 ^ (q + 1) * ((2 * stepConst q + 2) ^ q + 1))

theorem ustatConst_nonneg (q : ℕ) : 0 ≤ ustatConst q := by
  have := stepConst_nonneg q; have := momConst_nonneg (q + 1)
  unfold ustatConst; positivity

/-- **Moment bound for degenerate `U`-statistics of order 2.** -/
theorem ustat_moment {s : Z → Z → ℝ} (hs : StronglyMeasurable (uncurry s)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x y, |s x y| ≤ B) (hd1 : ∀ x, ∫ y, s x y ∂P = 0) (hd2 : ∀ y, ∫ x, s x y ∂P = 0)
    (q : ℕ) : ∀ n : ℕ, ∫ zz, (ustat s zz ^ 2) ^ (q + 1) ∂iidMeasure P n ≤
      ustatConst q * n ^ (2 * q + 2) * (B ^ 2) ^ (q + 1) := by
  intro n
  induction n with
  | zero => simp [ustat]
  | succ n ih =>
    set K := stepConst q
    have hK := stepConst_nonneg q
    set D := momConst (q + 1)
    have hD := momConst_nonneg (q + 1)
    set γ : ℝ := 2 * K + 2
    have hγ : 0 < γ := by positivity
    set N : ℝ := (n : ℝ) with hNdef
    have hN : 0 ≤ N := Nat.cast_nonneg n
    set ε : ℝ := 1 / (γ * (N + 1))
    have hε : 0 < ε := by positivity
    set B' := (B ^ 2) ^ (q + 1)
    have hB' : 0 ≤ B' := by positivity
    set V : Z → (Fin n → Z) → ℝ := fun x w => ∑ j, (s x (w j) + s (w j) x) with hVdef
    have hsm2 : ∀ (f g : Z × (Fin n → Z) → Z), Measurable f → Measurable g →
        StronglyMeasurable fun y => s (f y) (g y) := fun f g hf hg => by
      have : Measurable fun y => (f y, g y) := hf.prodMk hg
      exact hs.comp_measurable this
    have hVm : StronglyMeasurable fun y : Z × (Fin n → Z) => V y.1 y.2 :=
      Finset.stronglyMeasurable_fun_sum _ fun j _ =>
        (hsm2 _ _ measurable_fst ((measurable_pi_apply j).comp measurable_snd)).add
          (hsm2 _ _ ((measurable_pi_apply j).comp measurable_snd) measurable_fst)
    have hVb : ∀ x w, |V x w| ≤ 2 * N * B := fun x w => by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j, |s x (w j) + s (w j) x| ≤ ∑ _j : Fin n, 2 * B :=
            Finset.sum_le_sum fun j _ => (abs_add_le _ _).trans (by linarith [hB x (w j), hB (w j) x])
        _ = 2 * N * B := by simp [N]; ring
    have hUm := stronglyMeasurable_ustat hs n
    have hUb : ∀ w : Fin n → Z, |ustat s w| ≤ N * N * B := abs_ustat_le hB0 hB
    -- splitting the last sample point
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => P) 0
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Z) 0
    have hcons : ∀ x w, e.symm (x, w) = (Fin.cons x w : Fin (n + 1) → Z) := fun x w => by
      simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
    set F : Z × (Fin n → Z) → ℝ := fun y => ((V y.1 y.2 + ustat s y.2) ^ 2) ^ (q + 1) with hF
    have hFm : StronglyMeasurable F :=
      ((hVm.add (hUm.comp_measurable measurable_snd)).pow 2).pow (q + 1)
    have hFi : Integrable F (P.prod (iidMeasure P n)) :=
      integrable_of_bdd hFm (M := ((2 * N * B + N * N * B) ^ 2) ^ (q + 1)) fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine pow_le_pow_left₀ (sq_nonneg _) ?_ _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_add_le _ _).trans (add_le_add (hVb _ _) (hUb _))) 2
    have h1 : ∫ zz, (ustat s zz ^ 2) ^ (q + 1) ∂iidMeasure P (n + 1) =
        ∫ y, F y ∂(P.prod (iidMeasure P n)) := by
      rw [← hmp.integral_comp']
      refine integral_congr_ae (Filter.Eventually.of_forall fun zz => ?_)
      have h := ustat_cons s (e zz).1 (e zz).2
      rw [← hcons, Prod.mk.eta, e.symm_apply_apply] at h
      simp only [hF]; rw [h]
    rw [h1, integral_prod_symm _ hFi]
    -- the pieces
    set W : (Fin n → Z) → ℝ := fun w => ∫ x, V x w ^ 2 ∂P
    set T : (Fin n → Z) → ℝ := fun w => ∫ x, (V x w ^ 2) ^ (q + 1) ∂P
    have is1 : ∀ z, Integrable (fun x => s x z) P := fun z => integrable_of_bdd
      (hs.comp_measurable (measurable_id.prodMk measurable_const)) (M := B)
      (fun x => by rw [Real.norm_eq_abs]; exact hB _ _)
    have is2 : ∀ z, Integrable (fun x => s z x) P := fun z => integrable_of_bdd
      (hs.comp_measurable (measurable_const.prodMk measurable_id)) (M := B)
      (fun x => by rw [Real.norm_eq_abs]; exact hB _ _)
    have hV0 : ∀ w, ∫ x, V x w ∂P = 0 := fun w => by
      simp only [hVdef]
      rw [integral_finset_sum (Finset.univ) (f := fun j x => s x (w j) + s (w j) x)
        (fun j _ => (is1 (w j)).add (is2 (w j)))]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [integral_add (is1 (w j)) (is2 (w j)), hd2, hd1, add_zero]
    have hVwm : ∀ w, StronglyMeasurable fun x => V x w := fun w =>
      hVm.comp_measurable (measurable_id.prodMk measurable_const)
    have hinner : ∀ w, ∫ x, F (x, w) ∂P ≤ (1 + K * ε) * (ustat s w ^ 2) ^ (q + 1) +
        K * ((1 / ε) ^ q + 1) * T w := by
      intro w
      have hstep := moment_step' P (hVwm w) (hVb · w) (hV0 w) q (ustat s w)
      have hW0 : 0 ≤ W w := integral_nonneg fun _ => sq_nonneg _
      have hT0 : 0 ≤ T w := integral_nonneg fun _ => by positivity
      have hyoung := young_pow (sq_nonneg (ustat s w)) hW0 hε q
      have hjensen : W w ^ (q + 1) ≤ T w := by
        have i2 : Integrable (fun x => V x w ^ 2) P := integrable_of_bdd ((hVwm w).pow 2)
          (M := (2 * N * B) ^ 2) fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hVb x w) 2
        have i3 : Integrable (fun x => (V x w ^ 2) ^ (q + 1)) P := integrable_of_bdd
          (((hVwm w).pow 2).pow (q + 1)) (M := ((2 * N * B) ^ 2) ^ (q + 1)) fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            refine pow_le_pow_left₀ (sq_nonneg _) ?_ _
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hVb x w) 2
        exact (convexOn_pow (q + 1)).map_integral_le (continuous_pow _).continuousOn isClosed_Ici
          (Filter.Eventually.of_forall fun x => Set.mem_Ici.2 (sq_nonneg _)) i2 i3
      have hU2 : 0 ≤ (ustat s w ^ 2) ^ (q + 1) := by positivity
      simp only [hF]
      calc ∫ x, ((V x w + ustat s w) ^ 2) ^ (q + 1) ∂P
          ≤ (ustat s w ^ 2) ^ (q + 1) + K * ((ustat s w ^ 2) ^ q * W w + T w) := hstep
        _ ≤ (ustat s w ^ 2) ^ (q + 1) + K * (ε * (ustat s w ^ 2) ^ (q + 1) +
              (1 / ε) ^ q * W w ^ (q + 1) + T w) := by gcongr
        _ ≤ (ustat s w ^ 2) ^ (q + 1) + K * (ε * (ustat s w ^ 2) ^ (q + 1) +
              (1 / ε) ^ q * T w + T w) := by gcongr
        _ = (1 + K * ε) * (ustat s w ^ 2) ^ (q + 1) + K * ((1 / ε) ^ q + 1) * T w := by ring
    -- expectation of `T`
    have hGm : StronglyMeasurable fun y : Z × (Fin n → Z) => (V y.1 y.2 ^ 2) ^ (q + 1) :=
      (hVm.pow 2).pow (q + 1)
    have hGi : Integrable (fun y : Z × (Fin n → Z) => (V y.1 y.2 ^ 2) ^ (q + 1))
        (P.prod (iidMeasure P n)) :=
      integrable_of_bdd hGm (M := ((2 * N * B) ^ 2) ^ (q + 1)) fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine pow_le_pow_left₀ (sq_nonneg _) ?_ _
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hVb _ _) 2
    have hTi : Integrable T (iidMeasure P n) := hGi.integral_prod_right
    have hET : ∫ w, T w ∂iidMeasure P n ≤ D * N ^ (q + 1) * (4 ^ (q + 1) * B') := by
      have hswap : ∫ w, T w ∂iidMeasure P n =
          ∫ x, ∫ w, (V x w ^ 2) ^ (q + 1) ∂iidMeasure P n ∂P := by
        rw [← integral_prod_symm _ hGi, integral_prod _ hGi]
      rw [hswap]
      have hx : ∀ x, ∫ w, (V x w ^ 2) ^ (q + 1) ∂iidMeasure P n ≤
          D * N ^ (q + 1) * (4 ^ (q + 1) * B') := by
        intro x
        set σ : Z → ℝ := fun z => s x z + s z x
        have hσm : StronglyMeasurable σ := by
          have h1 : StronglyMeasurable fun z => s x z :=
            hs.comp_measurable (measurable_const.prodMk measurable_id)
          have h2 : StronglyMeasurable fun z => s z x :=
            hs.comp_measurable (measurable_id.prodMk measurable_const)
          exact h1.add h2
        have hσb : ∀ z, ‖σ z‖ ≤ 2 * B := fun z => by
          rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (by linarith [hB x z, hB z x])
        have hσ0 : ∫ z, σ z ∂P = 0 := by
          have i1 : Integrable (fun z => s x z) P := integrable_of_bdd
            (hs.comp_measurable (measurable_const.prodMk measurable_id)) (M := B)
            fun z => by rw [Real.norm_eq_abs]; exact hB _ _
          have i2 : Integrable (fun z => s z x) P := integrable_of_bdd
            (hs.comp_measurable (measurable_id.prodMk measurable_const)) (M := B)
            fun z => by rw [Real.norm_eq_abs]; exact hB _ _
          simp only [σ]; rw [integral_add i1 i2, hd1, hd2, add_zero]
        have hm := iid_sum_moment P hσm (by linarith) hσb hσ0 (q + 1) n
        simp only [sumMom, Real.norm_eq_abs, sq_abs] at hm
        refine hm.trans (le_of_eq ?_)
        have e4 : ((2 * B) ^ 2) ^ (q + 1) = 4 ^ (q + 1) * (B ^ 2) ^ (q + 1) := by
          rw [mul_pow, mul_pow]; norm_num
        rw [e4]
      calc ∫ x, ∫ w, (V x w ^ 2) ^ (q + 1) ∂iidMeasure P n ∂P
          ≤ ∫ _x, D * N ^ (q + 1) * (4 ^ (q + 1) * B') ∂P := by
            refine integral_mono hGi.integral_prod_left (integrable_const _) hx
        _ = D * N ^ (q + 1) * (4 ^ (q + 1) * B') := by simp
    -- integrate the inner bound
    have hUi : Integrable (fun w : Fin n → Z => (ustat s w ^ 2) ^ (q + 1)) (iidMeasure P n) :=
      integrable_of_bdd ((hUm.pow 2).pow (q + 1)) (M := ((N * N * B) ^ 2) ^ (q + 1)) fun w => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        refine pow_le_pow_left₀ (sq_nonneg _) ?_ _
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hUb w) 2
    have hmain : ∫ w, ∫ x, F (x, w) ∂P ∂iidMeasure P n ≤
        (1 + K * ε) * ∫ w, (ustat s w ^ 2) ^ (q + 1) ∂iidMeasure P n +
          K * ((1 / ε) ^ q + 1) * ∫ w, T w ∂iidMeasure P n := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hUi.const_mul _)
        (hTi.const_mul _)]
      exact integral_mono hFi.integral_prod_right ((hUi.const_mul _).add (hTi.const_mul _)) hinner
    refine hmain.trans ?_
    -- final algebra
    set C := ustatConst q
    set E' := K * D * 4 ^ (q + 1) * (γ ^ q + 1)
    have hCE : C = 2 * E' := rfl
    have hE' : 0 ≤ E' := by positivity
    set a : ℝ := N + 1
    have ha : 1 ≤ a := by simp only [a]; linarith
    have hNa : N ≤ a := by simp only [a]; linarith
    have hcast : ((n + 1 : ℕ) : ℝ) = a := by push_cast; rfl
    rw [hcast]
    have hm0 : 0 ≤ ∫ w, (ustat s w ^ 2) ^ (q + 1) ∂iidMeasure P n :=
      integral_nonneg fun _ => by positivity
    have hih : ∫ w, (ustat s w ^ 2) ^ (q + 1) ∂iidMeasure P n ≤ C * N ^ (2 * q + 2) * B' := ih
    have hKε : K * ε ≤ 1 / (2 * a) := by
      simp only [ε, γ, a]
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hinv : (1 / ε) ^ q = γ ^ q * a ^ q := by
      simp only [ε]; rw [one_div_one_div, mul_pow]
    -- powers
    have p1 : N ^ (2 * q + 2) ≤ a ^ (2 * q + 2) := pow_le_pow_left₀ hN hNa _
    have p2 : a ^ q * N ^ (q + 1) ≤ a ^ (2 * q + 1) := by
      calc a ^ q * N ^ (q + 1) ≤ a ^ q * a ^ (q + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN hNa _) (by positivity)
        _ = a ^ (2 * q + 1) := by rw [← pow_add]; ring_nf
    have p3 : N ^ (q + 1) ≤ a ^ (2 * q + 1) :=
      (pow_le_pow_left₀ hN hNa _).trans (pow_le_pow_right₀ ha (by omega))
    have p4 : N ^ (2 * q + 2) + a ^ (2 * q + 1) ≤ a ^ (2 * q + 2) := by
      have : a ^ (2 * q + 2) = N * a ^ (2 * q + 1) + a ^ (2 * q + 1) := by
        rw [pow_succ]; simp only [a]; ring
      rw [this]
      have : N ^ (2 * q + 2) ≤ N * a ^ (2 * q + 1) := by
        rw [pow_succ, mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hN hNa _) hN
      linarith
    have p5 : N ^ (2 * q + 2) / a ≤ a ^ (2 * q + 1) := by
      rw [div_le_iff₀ (by linarith)]
      calc N ^ (2 * q + 2) ≤ a ^ (2 * q + 2) := p1
        _ = a ^ (2 * q + 1) * a := pow_succ _ _
    -- term bounds
    have t1 : (1 + K * ε) * ∫ w, (ustat s w ^ 2) ^ (q + 1) ∂iidMeasure P n ≤
        C * N ^ (2 * q + 2) * B' + E' * a ^ (2 * q + 1) * B' := by
      have hC0 : 0 ≤ C := ustatConst_nonneg q
      have h1' : (1 + K * ε) * ∫ w, (ustat s w ^ 2) ^ (q + 1) ∂iidMeasure P n ≤
          (1 + 1 / (2 * a)) * (C * N ^ (2 * q + 2) * B') :=
        mul_le_mul (by linarith) hih hm0 (by positivity)
      have h2' : (1 / (2 * a)) * (C * N ^ (2 * q + 2) * B') ≤ E' * a ^ (2 * q + 1) * B' := by
        rw [hCE]
        have : (1 / (2 * a)) * (2 * E' * N ^ (2 * q + 2) * B') = E' * (N ^ (2 * q + 2) / a) * B' := by
          field_simp; ring
        rw [this]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p5 hE') hB'
      have e3 : (1 + 1 / (2 * a)) * (C * N ^ (2 * q + 2) * B') =
          C * N ^ (2 * q + 2) * B' + (1 / (2 * a)) * (C * N ^ (2 * q + 2) * B') := by ring
      linarith
    have t2 : K * ((1 / ε) ^ q + 1) * ∫ w, T w ∂iidMeasure P n ≤ E' * a ^ (2 * q + 1) * B' := by
      rw [hinv]
      have hT := hET
      have h0' : 0 ≤ K * (γ ^ q * a ^ q + 1) := by positivity
      calc K * (γ ^ q * a ^ q + 1) * ∫ w, T w ∂iidMeasure P n
          ≤ K * (γ ^ q * a ^ q + 1) * (D * N ^ (q + 1) * (4 ^ (q + 1) * B')) :=
            mul_le_mul_of_nonneg_left hT h0'
        _ = K * D * 4 ^ (q + 1) * (γ ^ q * (a ^ q * N ^ (q + 1)) + N ^ (q + 1)) * B' := by ring
        _ ≤ K * D * 4 ^ (q + 1) * (γ ^ q * a ^ (2 * q + 1) + a ^ (2 * q + 1)) * B' := by
            gcongr
        _ = E' * a ^ (2 * q + 1) * B' := by ring
    have hC0 : 0 ≤ C := ustatConst_nonneg q
    calc (1 + K * ε) * ∫ w, (ustat s w ^ 2) ^ (q + 1) ∂iidMeasure P n +
          K * ((1 / ε) ^ q + 1) * ∫ w, T w ∂iidMeasure P n
        ≤ C * N ^ (2 * q + 2) * B' + E' * a ^ (2 * q + 1) * B' + E' * a ^ (2 * q + 1) * B' :=
          add_le_add t1 t2
      _ = C * (N ^ (2 * q + 2) + a ^ (2 * q + 1)) * B' := by rw [hCE]; ring
      _ ≤ C * a ^ (2 * q + 2) * B' := by gcongr

end KBO
