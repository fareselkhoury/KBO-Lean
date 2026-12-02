/-
# Theorem F.2 (second order) and Proposition F.4: maximal inequalities for `U`-processes

* `thm_F_2_two`: for a family of degenerate kernels, bounded and Lipschitz in the parameter on
  a compact set, the supremum of the `U`-process satisfies the bound of Theorem F.2 for
  second-order processes;
* `prop_F_4`: for symmetric kernels, the statistic of Proposition F.4 satisfies the bound of
  Proposition F.4.

As in the paper, the statistic is decomposed into a degenerate `U`-statistic plus a small
remainder (`tau_decomp`). The `U`-process bound uses `chaining_on` with the moments of
`UStat.lean`.
-/
import KBO.UStat
import KBO.PropF3

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace ENNReal NNReal
open MeasureTheory Finset Metric Function

namespace KBO

theorem rootOf_pow {x : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : 0 < q) :
    (x ^ (1 / ((2 * q : ℕ) : ℝ))) ^ (2 * q) = x := by
  rw [← Real.rpow_mul_natCast hx]
  have : (1 / ((2 * q : ℕ) : ℝ)) * ((2 * q : ℕ) : ℝ) = 1 := by
    have : ((2 * q : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [this, Real.rpow_one]

variable {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]

theorem ustat_sub (s s' : Z → Z → ℝ) {n : ℕ} (zz : Fin n → Z) :
    ustat (fun x y => s x y - s' x y) zz = ustat s zz - ustat s' zz := by
  simp only [ustat, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

noncomputable def unorm (n : ℕ) : ℝ := 1 / ((n : ℝ) * ((n : ℝ) - 1))

theorem abs_unorm_le (n : ℕ) : |unorm n| ≤ 1 := by
  unfold unorm
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    rw [abs_of_nonneg (by apply div_nonneg <;> nlinarith), div_le_one (by nlinarith)]
    nlinarith

theorem unorm_sq_mul_le {n : ℕ} (hn : 2 ≤ n) : unorm n ^ 2 * (n : ℝ) ^ 2 ≤ 4 / (n : ℝ) ^ 2 := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < n - 1 := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have e : unorm n ^ 2 * (n : ℝ) ^ 2 = 1 / ((n : ℝ) - 1) ^ 2 := by
    unfold unorm; field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem ustat_zero_of_le_one (s : Z → Z → ℝ) {n : ℕ} (hn : n ≤ 1) (zz : Fin n → Z) :
    ustat s zz = 0 := by
  interval_cases n
  · simp [ustat]
  · simp [ustat]

/-- Moments of a normalised degenerate `U`-statistic. -/
theorem ustat_lintegral_moment {s : Z → Z → ℝ} (hs : StronglyMeasurable (uncurry s)) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ x y, |s x y| ≤ B) (hd1 : ∀ x, ∫ y, s x y ∂P = 0)
    (hd2 : ∀ y, ∫ x, s x y ∂P = 0) {q : ℕ} (n : ℕ) :
    ∫⁻ zz, ‖unorm n * ustat s zz‖ₑ ^ ((2 * (q + 1) : ℕ) : ℝ) ∂iidMeasure P n ≤
      ENNReal.ofReal (ustatConst q ^ (1 / ((2 * (q + 1) : ℕ) : ℝ)) * (2 * B) / n) ^
        ((2 * (q + 1) : ℕ) : ℝ) := by
  set Cr := ustatConst q ^ (1 / ((2 * (q + 1) : ℕ) : ℝ))
  have hCr : 0 ≤ Cr := Real.rpow_nonneg (ustatConst_nonneg q) _
  have hUm := stronglyMeasurable_ustat hs n
  refine lintegral_enorm_pow_le (hUm.const_mul _) (C := n * n * B) (fun zz => ?_) (q + 1)
    (by positivity) ?_
  · rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (abs_unorm_le n) (abs_ustat_le hB0 hB zz) (abs_nonneg _) zero_le_one).trans
      (by rw [one_mul])
  · rcases Nat.lt_or_ge n 2 with h | h
    · have : ∀ zz : Fin n → Z, ustat s zz = 0 := ustat_zero_of_le_one s (by omega)
      simp only [this, mul_zero, norm_zero]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_eq_zero,
        one_ne_zero, and_false, integral_const, smul_eq_mul, mul_zero]
      positivity
    · have hm := ustat_moment P hs hB0 hB hd1 hd2 q n
      have e : ∀ zz : Fin n → Z, (‖unorm n * ustat s zz‖ ^ 2) ^ (q + 1) =
          (unorm n ^ 2) ^ (q + 1) * (ustat s zz ^ 2) ^ (q + 1) := fun zz => by
        rw [Real.norm_eq_abs, sq_abs, mul_pow, mul_pow]
      simp only [e]
      rw [integral_const_mul]
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      calc (unorm n ^ 2) ^ (q + 1) * ∫ zz, (ustat s zz ^ 2) ^ (q + 1) ∂iidMeasure P n
          ≤ (unorm n ^ 2) ^ (q + 1) * (ustatConst q * (n : ℝ) ^ (2 * q + 2) * (B ^ 2) ^ (q + 1)) :=
            mul_le_mul_of_nonneg_left hm (by positivity)
        _ = ustatConst q * (unorm n ^ 2 * (n : ℝ) ^ 2) ^ (q + 1) * (B ^ 2) ^ (q + 1) := by
            have : (n : ℝ) ^ (2 * q + 2) = ((n : ℝ) ^ 2) ^ (q + 1) := by rw [← pow_mul]; ring_nf
            rw [this, mul_pow]; ring
        _ ≤ ustatConst q * (4 / (n : ℝ) ^ 2) ^ (q + 1) * (B ^ 2) ^ (q + 1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
              (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (unorm_sq_mul_le h) _)
              (ustatConst_nonneg q)) (by positivity)
        _ = (Cr * (2 * B) / n) ^ (2 * (q + 1)) := by
            have hC : Cr ^ (2 * (q + 1)) = ustatConst q :=
              rootOf_pow (ustatConst_nonneg q) (Nat.succ_pos q)
            rw [div_pow (Cr * (2 * B)), mul_pow Cr, hC, pow_mul (2 * B), pow_mul (n : ℝ)]
            ring


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def F4root (d : ℕ) : ℝ := ustatConst (2 * d + 1) ^ (1 / ((2 * (2 * d + 1 + 1) : ℕ) : ℝ))

theorem F4root_nonneg (d : ℕ) : 0 ≤ F4root d := Real.rpow_nonneg (ustatConst_nonneg _) _

theorem ustat_maximal_Lr (Q : ParamCube E) {Ω : Set E} (hΩ : Ω ⊆ Q.set) (t : E → Z → Z → ℝ)
    (htm : ∀ ω, StronglyMeasurable (uncurry (t ω)))
    (hd1 : ∀ ω ∈ Ω, ∀ x, ∫ y, t ω x y ∂P = 0) (hd2 : ∀ ω ∈ Ω, ∀ y, ∫ x, t ω x y ∂P = 0)
    {M L : ℝ} (hM0 : 0 ≤ M) (hL0 : 0 ≤ L) (hM : ∀ ω ∈ Ω, ∀ x y, |t ω x y| ≤ M)
    (hL : ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ x y, |t ω x y - t ω' x y| ≤ L * ‖ω - ω'‖) (n : ℕ)
    {r : ℝ} (hr1 : 1 ≤ r) (hr2 : r ≤ 2) :
    (∫⁻ zz, (⨆ ω ∈ Ω, ‖unorm n * ustat (t ω) zz‖ₑ) ^ r ∂iidMeasure P n) ^ (1 / r) ≤
      ENNReal.ofReal (F3K0 Q.d * (F4root Q.d * (2 * M) / n) +
        F3K1 Q.d * (F4root Q.d * 2 * Real.sqrt (2 * M * L) / n * Real.sqrt (6 * Q.R * ‖Q.e‖))) := by
  set d := Q.d
  set q := 2 * d + 1
  set p : ℝ := ((2 * (q + 1) : ℕ) : ℝ) with hp
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hpval : p = 4 * d + 4 := by rw [hp]; push_cast [q]; ring
  have hp1 : 1 < p := by rw [hpval]; linarith
  have hrp : r < p := by rw [hpval]; linarith
  have hp4 : 4 * (d : ℝ) < p := by rw [hpval]; linarith
  set Cr := F4root d
  have hCr := F4root_nonneg d
  set X : (Fin n → Z) → E → ℝ := fun zz ω => unorm n * ustat (t ω) zz with hX
  have hmeas : ∀ ω, AEStronglyMeasurable (fun zz => X zz ω) (iidMeasure P n) := fun ω =>
    ((stronglyMeasurable_ustat (htm ω) n).const_mul _).aestronglyMeasurable
  have hdiff : ∀ zz ω ω', X zz ω - X zz ω' = unorm n * ustat (fun x y => t ω x y - t ω' x y) zz :=
    fun zz ω ω' => by simp only [hX]; rw [ustat_sub, mul_sub]
  have hlip : ∀ zz, ∃ Λ, ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ‖X zz ω - X zz ω'‖ ≤ Λ * ‖ω - ω'‖ :=
    fun zz => ⟨n * n * L, fun ω hω ω' hω' => by
      rw [hdiff, Real.norm_eq_abs, abs_mul]
      have h1 := abs_ustat_le (by positivity) (hL ω hω ω' hω') zz
      calc |unorm n| * |ustat (fun x y => t ω x y - t ω' x y) zz|
          ≤ 1 * (n * n * (L * ‖ω - ω'‖)) := mul_le_mul (abs_unorm_le n) h1 (abs_nonneg _) zero_le_one
        _ = n * n * L * ‖ω - ω'‖ := by ring⟩
  have hint1 : ∀ ω ∈ Ω, ∀ x, Integrable (fun y => t ω x y) P := fun ω hω x => integrable_of_bdd
    ((htm ω).comp_measurable (measurable_const.prodMk measurable_id)) (M := M)
    (fun y => by rw [Real.norm_eq_abs]; exact hM ω hω x y)
  have hint2 : ∀ ω ∈ Ω, ∀ y, Integrable (fun x => t ω x y) P := fun ω hω y => integrable_of_bdd
    ((htm ω).comp_measurable (measurable_id.prodMk measurable_const)) (M := M)
    (fun x => by rw [Real.norm_eq_abs]; exact hM ω hω x y)
  have h0 : ∀ ω ∈ Ω, ∫⁻ zz, ‖X zz ω‖ₑ ^ p ∂iidMeasure P n ≤
      ENNReal.ofReal (Cr * (2 * M) / n) ^ p := fun ω hω =>
    ustat_lintegral_moment P (htm ω) hM0 (hM ω hω) (hd1 ω hω) (hd2 ω hω) (q := q) n
  set Γ := Cr * 2 * Real.sqrt (2 * M * L) / n
  have hΓ : 0 ≤ Γ := by positivity
  have h1 : ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∫⁻ zz, ‖X zz ω - X zz ω'‖ₑ ^ p ∂iidMeasure P n ≤
      ENNReal.ofReal (Γ * Real.sqrt ‖ω - ω'‖) ^ p := by
    intro ω hω ω' hω'
    simp only [hdiff]
    set Bω := Real.sqrt (L * ‖ω - ω'‖ * (2 * M))
    have hBω : ∀ x y, |t ω x y - t ω' x y| ≤ Bω := fun x y =>
      le_sqrt_of_le_le (abs_nonneg _) (hL ω hω ω' hω' x y)
        ((abs_sub _ _).trans (by linarith [hM ω hω x y, hM ω' hω' x y]))
    have hsm : StronglyMeasurable (uncurry fun x y => t ω x y - t ω' x y) := (htm ω).sub (htm ω')
    have hm := ustat_lintegral_moment P hsm (Real.sqrt_nonneg _) hBω
      (fun x => by rw [integral_sub (hint1 ω hω x) (hint1 ω' hω' x), hd1 ω hω, hd1 ω' hω', sub_zero])
      (fun y => by rw [integral_sub (hint2 ω hω y) (hint2 ω' hω' y), hd2 ω hω, hd2 ω' hω', sub_zero])
      (q := q) n
    refine hm.trans (le_of_eq ?_)
    congr 2
    simp only [Γ, Cr, F4root, q]
    rw [show L * ‖ω - ω'‖ * (2 * M) = (2 * M * L) * ‖ω - ω'‖ by ring,
      Real.sqrt_mul (by positivity)]
    ring
  have hch := chaining_on Q hΩ X hp1 hr1 hrp hmeas hlip hΓ h0 h1
  refine hch.trans ?_
  set c : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (1 / p)
  have hc : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)
  have hr := chain_ratio_half_lt_one (d := d) hp4
  have hK1 : c ^ (3 * d) * (1 - c ^ (2 * d) * ENNReal.ofReal (1 / Real.sqrt 2))⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top hc) (ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hr).ne')
  have hpq : p = ((2 * (2 * d + 2) : ℕ) : ℝ) := by rw [hpval]; push_cast; ring
  have e0 : c ^ d = ENNReal.ofReal (F3K0 d) := by
    rw [F3K0, ← hpq, ENNReal.ofReal_toReal (ENNReal.pow_ne_top hc)]
  have e1 : c ^ (3 * d) * (1 - c ^ (2 * d) * ENNReal.ofReal (1 / Real.sqrt 2))⁻¹ =
      ENNReal.ofReal (F3K1 d) := by rw [F3K1, ← hpq, ENNReal.ofReal_toReal hK1]
  rw [e0, e1, ← ENNReal.ofReal_mul (F3K0_nonneg d), ← ENNReal.ofReal_mul (F3K1_nonneg d),
    ← ENNReal.ofReal_add (mul_nonneg (F3K0_nonneg d) (by positivity))
      (mul_nonneg (F3K1_nonneg d) (by positivity))]


universe u

/-- **Theorem F.2, second order.** -/
theorem thm_F_2_two [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : IsCompact Ω) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
      (t : E → Z → Z → ℝ), (∀ ω, StronglyMeasurable (uncurry (t ω))) →
      (∀ ω ∈ Ω, ∀ x, ∫ y, t ω x y ∂P = 0) → (∀ ω ∈ Ω, ∀ y, ∫ x, t ω x y ∂P = 0) →
      ∀ M L : ℝ, 0 ≤ M → 0 ≤ L → (∀ ω ∈ Ω, ∀ x y, |t ω x y| ≤ M) →
      (∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ x y, |t ω x y - t ω' x y| ≤ L * ‖ω - ω'‖) →
      ∀ n : ℕ, 0 < n → ∀ r : ℝ, (r = 1 ∨ r = 2) →
      (∫⁻ zz, (⨆ ω ∈ Ω, ‖unorm n * ustat (t ω) zz‖ₑ) ^ r ∂iidMeasure P n) ^ (1 / r) ≤
        ENNReal.ofReal (c / n * Real.sqrt (max (M * L * diam Ω) (M ^ 2))) := by
  obtain ⟨Q, -, hQ⟩ := ParamCube.exists_superset hΩ.isBounded
  set D := diam Ω
  set κΩ := max 1 (12 * Q.R * ‖Q.e‖ / D)
  set Cr := F4root Q.d
  have hCr := F4root_nonneg Q.d
  set c := max 1 (F3K0 Q.d * Cr * 2 + F3K1 Q.d * Cr * 2 * Real.sqrt κΩ)
  refine ⟨c, le_max_left _ _, ?_⟩
  intro Z _ P _ t htm hd1 hd2 M L hM0 hL0 hM hL n hn r hr
  have hr1 : 1 ≤ r := by rcases hr with rfl | rfl <;> norm_num
  have hr2 : r ≤ 2 := by rcases hr with rfl | rfl <;> norm_num
  set S := Real.sqrt (max (M * L * D) (M ^ 2))
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hMS : M ≤ S := by
    rw [← Real.sqrt_sq hM0]; exact Real.sqrt_le_sqrt (le_max_right _ _)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hK0 := F3K0_nonneg Q.d
  have hK1 := F3K1_nonneg Q.d
  have hc1 : F3K0 Q.d * Cr * 2 + F3K1 Q.d * Cr * 2 * Real.sqrt κΩ ≤ c := le_max_right _ _
  by_cases hD : D = 0
  · have hsub : Ω.Subsingleton := by
      by_contra h
      exact (ne_of_gt (diam_pos (Set.not_subsingleton_iff.1 h) hΩ.isBounded)) hD
    have hL' : ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ x y, |t ω x y - t ω' x y| ≤ 0 * ‖ω - ω'‖ := by
      intro ω hω ω' hω' x y; rw [hsub hω hω']; simp
    refine (ustat_maximal_Lr P Q hQ t htm hd1 hd2 hM0 le_rfl hM hL' n hr1 hr2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    simp only [mul_zero, Real.sqrt_zero, zero_div, zero_mul, add_zero]
    calc F3K0 Q.d * (Cr * (2 * M) / n) = (F3K0 Q.d * Cr * 2) * M / n := by ring
      _ ≤ c * S / n := by
          gcongr
          exact (le_add_of_nonneg_right (by positivity)).trans hc1
      _ = c / n * S := by ring
  · have hDpos : 0 < D := lt_of_le_of_ne diam_nonneg (Ne.symm hD)
    refine (ustat_maximal_Lr P Q hQ t htm hd1 hd2 hM0 hL0 hM hL n hr1 hr2).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h12 : Real.sqrt (2 * M * L) * Real.sqrt (6 * Q.R * ‖Q.e‖) ≤ Real.sqrt κΩ * S := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have hκ : 12 * Q.R * ‖Q.e‖ ≤ κΩ * D := by
        have := le_max_right 1 (12 * Q.R * ‖Q.e‖ / D)
        rwa [div_le_iff₀ hDpos] at this
      calc 2 * M * L * (6 * Q.R * ‖Q.e‖) = (12 * Q.R * ‖Q.e‖) * (M * L) := by ring
        _ ≤ (κΩ * D) * (M * L) := mul_le_mul_of_nonneg_right hκ (by positivity)
        _ = κΩ * (M * L * D) := by ring
        _ ≤ κΩ * max (M * L * D) (M ^ 2) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    calc F3K0 Q.d * (Cr * (2 * M) / n) + F3K1 Q.d * (Cr * 2 * Real.sqrt (2 * M * L) / n *
          Real.sqrt (6 * Q.R * ‖Q.e‖))
        = (F3K0 Q.d * Cr * 2 * M + F3K1 Q.d * Cr * 2 *
            (Real.sqrt (2 * M * L) * Real.sqrt (6 * Q.R * ‖Q.e‖))) / n := by ring
      _ ≤ (F3K0 Q.d * Cr * 2 * S + F3K1 Q.d * Cr * 2 * (Real.sqrt κΩ * S)) / n := by gcongr
      _ = (F3K0 Q.d * Cr * 2 + F3K1 Q.d * Cr * 2 * Real.sqrt κΩ) * S / n := by ring
      _ ≤ c * S / n := by gcongr
      _ = c / n * S := by ring

/-! ### Proposition F.4 -/

theorem ustat_add (s s' : Z → Z → ℝ) {n : ℕ} (zz : Fin n → Z) :
    ustat (fun x y => s x y + s' x y) zz = ustat s zz + ustat s' zz := by
  simp only [ustat, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem ustat_left (f : Z → ℝ) {n : ℕ} (zz : Fin n → Z) :
    ustat (fun x _ => f x) zz = ((n : ℝ) - 1) * ∑ i, f (zz i) := by
  simp only [ustat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∀ j : Fin n, (if i = j then (0 : ℝ) else f (zz i)) =
      f (zz i) - if i = j then f (zz i) else 0 := fun j => by split_ifs <;> simp
  simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, nsmul_eq_mul]
  ring

theorem ustat_right (f : Z → ℝ) {n : ℕ} (zz : Fin n → Z) :
    ustat (fun _ y => f y) zz = ((n : ℝ) - 1) * ∑ i, f (zz i) := by
  have : ustat (fun _ y => f y) zz = ustat (fun x _ => f x) zz := by
    simp only [ustat]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  rw [this, ustat_left]

theorem ustat_const (T : ℝ) {n : ℕ} (zz : Fin n → Z) :
    ustat (fun (_ _ : Z) => T) zz = (n : ℝ) * ((n : ℝ) - 1) * T := by
  have := ustat_left (fun _ : Z => T) zz
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [this]; ring

theorem sum_sum_eq_ustat_add (t : Z → Z → ℝ) {n : ℕ} (zz : Fin n → Z) :
    ∑ i, ∑ j, t (zz i) (zz j) = ustat t zz + ∑ i, t (zz i) (zz i) := by
  simp only [ustat, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∀ j : Fin n, t (zz i) (zz j) =
      (if i = j then 0 else t (zz i) (zz j)) + if i = j then t (zz i) (zz j) else 0 :=
    fun j => by split_ifs <;> simp
  rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_add_distrib]
  simp

/-- **Decomposition of the statistic of Proposition F.4.** -/
theorem tau_decomp (t : Z → Z → ℝ) (a : Z → ℝ) (T : ℝ) {n : ℕ} (hn : 2 ≤ n) (zz : Fin n → Z) :
    T + (1 / (n : ℝ) ^ 2) * ∑ i, ∑ j, t (zz i) (zz j) - (2 / n) * ∑ i, a (zz i) -
        unorm n * ustat (fun x y => t x y - a x - a y + T) zz =
      (1 / (n : ℝ) ^ 2) * ∑ i, t (zz i) (zz i) -
        (1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) * ustat t zz := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have e : ustat (fun x y => t x y - a x - a y + T) zz =
      ustat t zz - ((n : ℝ) - 1) * ∑ i, a (zz i) - ((n : ℝ) - 1) * ∑ i, a (zz i) +
        (n : ℝ) * ((n : ℝ) - 1) * T := by
    rw [ustat_add (fun x y => t x y - a x - a y) (fun _ _ => T),
      ustat_sub (fun x y => t x y - a x) (fun _ y => a y),
      ustat_sub t (fun x _ => a x), ustat_left, ustat_right, ustat_const]
  rw [e, sum_sum_eq_ustat_add, unorm]
  field_simp
  ring

/-- **Proposition F.4** (maximal inequality for `U`-processes of order 2). -/
theorem prop_F_4 [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : IsCompact Ω) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (Z : Type u) [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
      (t : E → Z → Z → ℝ), (∀ ω, StronglyMeasurable (uncurry (t ω))) →
      (∀ ω ∈ Ω, ∀ x y, t ω x y = t ω y x) →
      ∀ M L : ℝ, 0 ≤ M → 0 ≤ L → (∀ ω ∈ Ω, ∀ x y, |t ω x y| ≤ M) →
      (∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ x y, |t ω x y - t ω' x y| ≤ L * ‖ω - ω'‖) →
      ∀ n : ℕ, 0 < n →
      ∫⁻ zz, ⨆ ω ∈ Ω, ‖(∫ x, ∫ y, t ω x y ∂P ∂P) +
          (1 / (n : ℝ) ^ 2) * ∑ i, ∑ j, t ω (zz i) (zz j) -
          (2 / n) * ∑ i, ∫ x, t ω x (zz i) ∂P‖ₑ ∂iidMeasure P n ≤
        ENNReal.ofReal (c / n * Real.sqrt (max (M * L * diam Ω) (M ^ 2))) := by
  obtain ⟨c0, hc0, H⟩ := thm_F_2_two.{u} hΩ
  refine ⟨4 * c0 + 4, by linarith, ?_⟩
  intro Z _ P _ t htm hsym M L hM0 hL0 hM hL n hn
  set S := Real.sqrt (max (M * L * diam Ω) (M ^ 2))
  have hMS : M ≤ S := by
    rw [← Real.sqrt_sq hM0]; exact Real.sqrt_le_sqrt (le_max_right _ _)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- the centred kernels
  set a : E → Z → ℝ := fun ω x => ∫ y, t ω x y ∂P
  set T : E → ℝ := fun ω => ∫ x, a ω x ∂P
  set s : E → Z → Z → ℝ := fun ω x y => t ω x y - a ω x - a ω y + T ω
  have hint1 : ∀ ω ∈ Ω, ∀ x, Integrable (fun y => t ω x y) P := fun ω hω x => integrable_of_bdd
    ((htm ω).comp_measurable (measurable_const.prodMk measurable_id)) (M := M)
    (fun y => by rw [Real.norm_eq_abs]; exact hM ω hω x y)
  have ham : ∀ ω, StronglyMeasurable (a ω) := fun ω => (htm ω).integral_prod_right
  have haM : ∀ ω ∈ Ω, ∀ x, |a ω x| ≤ M := fun ω hω x => by
    have := norm_integral_le_of_norm_le_const (μ := P) (f := fun y => t ω x y) (C := M)
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hM ω hω x y)
    simpa [Real.norm_eq_abs] using this
  have haint : ∀ ω ∈ Ω, Integrable (a ω) P := fun ω hω => integrable_of_bdd (ham ω) (M := M)
    (fun x => by rw [Real.norm_eq_abs]; exact haM ω hω x)
  have hTM : ∀ ω ∈ Ω, |T ω| ≤ M := fun ω hω => by
    have := norm_integral_le_of_norm_le_const (μ := P) (f := a ω) (C := M)
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact haM ω hω x)
    simpa [Real.norm_eq_abs] using this
  have haL : ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ x, |a ω x - a ω' x| ≤ L * ‖ω - ω'‖ := fun ω hω ω' hω' x => by
    rw [← integral_sub (hint1 ω hω x) (hint1 ω' hω' x)]
    have := norm_integral_le_of_norm_le_const (μ := P) (f := fun y => t ω x y - t ω' x y)
      (C := L * ‖ω - ω'‖) (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs]; exact hL ω hω ω' hω' x y)
    simpa [Real.norm_eq_abs] using this
  have hTL : ∀ ω ∈ Ω, ∀ ω' ∈ Ω, |T ω - T ω'| ≤ L * ‖ω - ω'‖ := fun ω hω ω' hω' => by
    simp only [T]
    rw [← integral_sub (haint ω hω) (haint ω' hω')]
    have := norm_integral_le_of_norm_le_const (μ := P) (f := fun x => a ω x - a ω' x)
      (C := L * ‖ω - ω'‖) (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact haL ω hω ω' hω' x)
    simpa [Real.norm_eq_abs] using this
  have hsm : ∀ ω, StronglyMeasurable (uncurry (s ω)) := fun ω =>
    (((htm ω).sub ((ham ω).comp_measurable measurable_fst)).sub
      ((ham ω).comp_measurable measurable_snd)).add stronglyMeasurable_const
  have hsM : ∀ ω ∈ Ω, ∀ x y, |s ω x y| ≤ 4 * M := fun ω hω x y => by
    simp only [s]
    have := hM ω hω x y; have := haM ω hω x; have := haM ω hω y; have := hTM ω hω
    calc |t ω x y - a ω x - a ω y + T ω| ≤ |t ω x y| + |a ω x| + |a ω y| + |T ω| := by
          refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
          refine (abs_sub _ _).trans (add_le_add_right ?_ _)
          exact abs_sub _ _
      _ ≤ 4 * M := by linarith
  have hsL : ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ x y, |s ω x y - s ω' x y| ≤ (4 * L) * ‖ω - ω'‖ :=
    fun ω hω ω' hω' x y => by
      simp only [s]
      have h1 := hL ω hω ω' hω' x y; have h2 := haL ω hω ω' hω' x
      have h3 := haL ω hω ω' hω' y; have h4 := hTL ω hω ω' hω'
      have e : t ω x y - a ω x - a ω y + T ω - (t ω' x y - a ω' x - a ω' y + T ω') =
          (t ω x y - t ω' x y) - (a ω x - a ω' x) - (a ω y - a ω' y) + (T ω - T ω') := by ring
      rw [e]
      calc _ ≤ |t ω x y - t ω' x y| + |a ω x - a ω' x| + |a ω y - a ω' y| + |T ω - T ω'| := by
            refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
            refine (abs_sub _ _).trans (add_le_add_right ?_ _)
            exact abs_sub _ _
        _ ≤ 4 * L * ‖ω - ω'‖ := by linarith
  have hsd1 : ∀ ω ∈ Ω, ∀ x, ∫ y, s ω x y ∂P = 0 := fun ω hω x => by
    have i1 : Integrable (fun y => t ω x y - a ω x) P := (hint1 ω hω x).sub (integrable_const _)
    have i2 : Integrable (fun y => t ω x y - a ω x - a ω y) P := i1.sub (haint ω hω)
    simp only [s]
    rw [integral_add i2 (integrable_const _), integral_sub i1 (haint ω hω),
      integral_sub (hint1 ω hω x) (integrable_const _)]
    simp [a, T]
  have hsd2 : ∀ ω ∈ Ω, ∀ y, ∫ x, s ω x y ∂P = 0 := fun ω hω y => by
    have hsym' : ∀ x, t ω x y = t ω y x := fun x => hsym ω hω x y
    have hi : Integrable (fun x => t ω x y) P := by
      simpa only [hsym'] using hint1 ω hω y
    have hia : ∫ x, t ω x y ∂P = a ω y := by simp only [a, hsym']
    have i1 : Integrable (fun x => t ω x y - a ω x) P := hi.sub (haint ω hω)
    have i2 : Integrable (fun x => t ω x y - a ω x - a ω y) P := i1.sub (integrable_const _)
    simp only [s]
    rw [integral_add i2 (integrable_const _), integral_sub i1 (integrable_const _),
      integral_sub hi (haint ω hω), hia]
    simp [T]
  -- the `U`-process bound for `s`
  have hU := H Z P s hsm hsd1 hsd2 (4 * M) (4 * L) (by positivity) (by positivity) hsM hsL n hn 1
    (Or.inl rfl)
  simp only [ENNReal.rpow_one, div_one] at hU
  have hS4 : Real.sqrt (max (4 * M * (4 * L) * diam Ω) ((4 * M) ^ 2)) = 4 * S := by
    rw [show 4 * M * (4 * L) * diam Ω = 16 * (M * L * diam Ω) by ring,
      show (4 * M) ^ 2 = 16 * M ^ 2 by ring, ← mul_max_of_nonneg _ _ (by norm_num),
      Real.sqrt_mul (by norm_num)]
    rw [show Real.sqrt 16 = 4 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [hS4] at hU
  -- pointwise comparison
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · -- `n = 1`
    have hn1 : n = 1 := by omega
    subst hn1
    have hpt : ∀ zz : Fin 1 → Z, (⨆ ω ∈ Ω, ‖(∫ x, ∫ y, t ω x y ∂P ∂P) +
        (1 / ((1 : ℕ) : ℝ) ^ 2) * ∑ i, ∑ j, t ω (zz i) (zz j) -
        (2 / ((1 : ℕ) : ℝ)) * ∑ i, ∫ x, t ω x (zz i) ∂P‖ₑ) ≤ ENNReal.ofReal (4 * M) := by
      intro zz
      refine iSup₂_le fun ω hω => ?_
      rw [← ofReal_norm_eq_enorm]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [Nat.cast_one, one_pow, div_one, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, one_mul]
      rw [Real.norm_eq_abs]
      have h1 := hM ω hω (zz 0) (zz 0)
      have hT0 : |∫ x, ∫ y, t ω x y ∂P ∂P| ≤ M := hTM ω hω
      have ha0 : |∫ x, t ω x (zz 0) ∂P| ≤ M := by
        have := haM ω hω (zz 0); simpa [a, hsym ω hω] using this
      calc _ ≤ |∫ x, ∫ y, t ω x y ∂P ∂P| + |t ω (zz 0) (zz 0)| + |2 * ∫ x, t ω x (zz 0) ∂P| :=
            (abs_sub _ _).trans (add_le_add_right (abs_add_le _ _) _)
        _ ≤ 4 * M := by rw [abs_mul]; norm_num; linarith
    calc _ ≤ ∫⁻ _zz, ENNReal.ofReal (4 * M) ∂iidMeasure P 1 := lintegral_mono hpt
      _ = ENNReal.ofReal (4 * M) := by simp
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [Nat.cast_one, div_one]
          nlinarith [hMS, Real.sqrt_nonneg (max (M * L * diam Ω) (M ^ 2))]
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast h2
    have hpt : ∀ zz : Fin n → Z, ∀ ω ∈ Ω, ‖(∫ x, ∫ y, t ω x y ∂P ∂P) +
        (1 / (n : ℝ) ^ 2) * ∑ i, ∑ j, t ω (zz i) (zz j) -
        (2 / n) * ∑ i, ∫ x, t ω x (zz i) ∂P‖ ≤ ‖unorm n * ustat (s ω) zz‖ + 3 * M / n := by
      intro zz ω hω
      have hia : ∀ i, ∫ x, t ω x (zz i) ∂P = a ω (zz i) := fun i => by
        simp only [a, hsym ω hω _ (zz i)]
      simp only [hia]
      have hdec := tau_decomp (t ω) (a ω) (T ω) h2 zz
      have hR : |(1 / (n : ℝ) ^ 2) * ∑ i, t ω (zz i) (zz i) -
          (1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) * ustat (t ω) zz| ≤ 3 * M / n := by
        have hn1 : (0 : ℝ) < n - 1 := by linarith
        have b1 : |∑ i, t ω (zz i) (zz i)| ≤ n * M := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ i, |t ω (zz i) (zz i)| ≤ ∑ _i : Fin n, M :=
                Finset.sum_le_sum fun i _ => hM ω hω _ _
            _ = n * M := by simp
        have b2 := abs_ustat_le hM0 (hM ω hω) zz
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ) ^ 2),
          abs_of_pos (by positivity : (0 : ℝ) < 1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)))]
        have t1 : 1 / (n : ℝ) ^ 2 * |∑ i, t ω (zz i) (zz i)| ≤ M / n := by
          calc _ ≤ 1 / (n : ℝ) ^ 2 * (n * M) := mul_le_mul_of_nonneg_left b1 (by positivity)
            _ = M / n := by field_simp; ring
        have t2 : 1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) * |ustat (t ω) zz| ≤ 2 * M / n := by
          calc _ ≤ 1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) * (n * n * M) :=
                mul_le_mul_of_nonneg_left b2 (by positivity)
            _ = M / ((n : ℝ) - 1) := by field_simp; ring
            _ ≤ 2 * M / n := by
                rw [div_le_div_iff₀ hn1 (by positivity)]; nlinarith
        have : M / n + 2 * M / n = 3 * M / n := by ring
        linarith
      have e : (∫ x, ∫ y, t ω x y ∂P ∂P) + (1 / (n : ℝ) ^ 2) * ∑ i, ∑ j, t ω (zz i) (zz j) -
          (2 / n) * ∑ i, a ω (zz i) = unorm n * ustat (s ω) zz +
          ((1 / (n : ℝ) ^ 2) * ∑ i, t ω (zz i) (zz i) -
            (1 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) * ustat (t ω) zz) := by
        rw [← hdec]; simp only [s, T, a]; ring
      rw [e]
      exact (norm_add_le _ _).trans (add_le_add_left (by rw [Real.norm_eq_abs]; exact hR) _)
    have hsup : ∀ zz : Fin n → Z, (⨆ ω ∈ Ω, ‖(∫ x, ∫ y, t ω x y ∂P ∂P) +
        (1 / (n : ℝ) ^ 2) * ∑ i, ∑ j, t ω (zz i) (zz j) -
        (2 / n) * ∑ i, ∫ x, t ω x (zz i) ∂P‖ₑ) ≤
        (⨆ ω ∈ Ω, ‖unorm n * ustat (s ω) zz‖ₑ) + ENNReal.ofReal (3 * M / n) := by
      intro zz
      refine iSup₂_le fun ω hω => ?_
      rw [← ofReal_norm_eq_enorm]
      refine (ENNReal.ofReal_le_ofReal (hpt zz ω hω)).trans ?_
      rw [ENNReal.ofReal_add (norm_nonneg _) (by positivity), ofReal_norm_eq_enorm]
      gcongr
      exact le_iSup₂_of_le (f := fun ω _ => ‖unorm n * ustat (s ω) zz‖ₑ) ω hω le_rfl
    calc _ ≤ ∫⁻ zz, ((⨆ ω ∈ Ω, ‖unorm n * ustat (s ω) zz‖ₑ) + ENNReal.ofReal (3 * M / n))
          ∂iidMeasure P n := lintegral_mono hsup
      _ = (∫⁻ zz, ⨆ ω ∈ Ω, ‖unorm n * ustat (s ω) zz‖ₑ ∂iidMeasure P n) +
          ENNReal.ofReal (3 * M / n) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ ≤ ENNReal.ofReal (c0 / n * (4 * S)) + ENNReal.ofReal (3 * M / n) := by
          gcongr
      _ ≤ _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : 3 * M / n ≤ 4 * S / n := by gcongr; linarith
          calc c0 / n * (4 * S) + 3 * M / n ≤ c0 / n * (4 * S) + 4 * S / n := by linarith
            _ = (4 * c0 + 4) / n * S := by ring
end KBO
