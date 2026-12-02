/-
# Chaining on a cube (the maximal-inequality engine of Appendix F)

For a random field indexed by a cube that is pathwise Lipschitz and has controlled moments at
each point and on each increment, we bound the expected supremum over the cube by constants
depending only on the dimension and the moment order (`chaining`).

The proof is a dyadic chaining argument (Kolmogorov–Chentsov type): each point is approximated
by points of finer and finer dyadic grids, and the maximum over the finitely many grid pairs at
each level is controlled through moments (`lintegral_rpow_sum_le`). Combined with the i.i.d.
moment bounds of `Moments.lean`, this gives the rates of Appendix F without using [67].
-/
import KBO.Moments
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecificLimits.Basic

set_option linter.unusedSectionVars false

open scoped ENNReal NNReal
open MeasureTheory Finset Metric

namespace KBO

section Jensen

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]

theorem lintegral_le_rpow {g : S → ℝ≥0∞} (hg : AEMeasurable g μ) {p : ℝ} (hp : 1 < p) :
    ∫⁻ s, g s ∂μ ≤ (∫⁻ s, g s ^ p ∂μ) ^ (1 / p) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.conjExponent hp) hg
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  simpa using h

theorem single_le_rpow_sum {ι : Type*} {T : Finset ι} {i : ι} (hi : i ∈ T) (F : ι → ℝ≥0∞)
    {p : ℝ} (hp : 0 < p) : F i ≤ (∑ j ∈ T, F j ^ p) ^ (1 / p) := by
  have h1 : F i = (F i ^ p) ^ (1 / p) := by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
  rw [h1]
  exact ENNReal.rpow_le_rpow (Finset.single_le_sum (f := fun j => F j ^ p)
    (fun _ _ => zero_le _) hi) (by positivity)

/-- Expected maximum over a finite family through moments. -/
theorem lintegral_rpow_sum_le {ι : Type*} (T : Finset ι) (F : ι → S → ℝ≥0∞)
    (hF : ∀ i, AEMeasurable (F i) μ) {p : ℝ} (hp : 1 < p) {c : ℝ≥0∞}
    (hc : ∀ i ∈ T, ∫⁻ s, F i s ^ p ∂μ ≤ c ^ p) :
    ∫⁻ s, (∑ i ∈ T, F i s ^ p) ^ (1 / p) ∂μ ≤ (T.card : ℝ≥0∞) ^ (1 / p) * c := by
  have hp0 : 0 < p := by linarith
  have hm : AEMeasurable (fun s => ∑ i ∈ T, F i s ^ p) μ :=
    Finset.aemeasurable_fun_sum _ fun i _ => (hF i).pow_const p
  calc ∫⁻ s, (∑ i ∈ T, F i s ^ p) ^ (1 / p) ∂μ
      ≤ (∫⁻ s, ((∑ i ∈ T, F i s ^ p) ^ (1 / p)) ^ p ∂μ) ^ (1 / p) :=
        lintegral_le_rpow (hm.pow_const _) hp
    _ = (∫⁻ s, ∑ i ∈ T, F i s ^ p ∂μ) ^ (1 / p) := by
        congr 1
        refine lintegral_congr fun s => ?_
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    _ = (∑ i ∈ T, ∫⁻ s, F i s ^ p ∂μ) ^ (1 / p) := by
        rw [lintegral_finset_sum' _ fun i _ => (hF i).pow_const p]
    _ ≤ (∑ _i ∈ T, c ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (Finset.sum_le_sum hc) (by positivity)
    _ = (T.card : ℝ≥0∞) ^ (1 / p) * c := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

end Jensen

section Grid

variable {d : ℕ}

noncomputable def gridPt (R : ℝ) (j : ℕ) (k : Fin d → Fin (2 ^ j + 1)) : Fin d → ℝ :=
  fun i => R * (2 * (k i : ℝ) / 2 ^ j - 1)

/-- The dyadic grid. -/
noncomputable def grid (d : ℕ) (R : ℝ) (j : ℕ) : Finset (Fin d → ℝ) :=
  Finset.univ.image (gridPt R j)

theorem card_grid_le (R : ℝ) (j : ℕ) : (grid d R j).card ≤ 2 ^ ((j + 1) * d) := by
  refine (Finset.card_image_le).trans ?_
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]
  refine Nat.pow_le_pow_left ?_ d
  rw [pow_succ]
  have := Nat.one_le_two_pow (n := j)
  omega

noncomputable def gridIdx (R : ℝ) (j : ℕ) (ω : Fin d → ℝ) : Fin d → Fin (2 ^ j + 1) :=
  fun i => ⟨min ⌊(ω i + R) * 2 ^ j / (2 * R)⌋₊ (2 ^ j), Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The projection onto the dyadic grid of a given level. -/
noncomputable def gridProj (R : ℝ) (j : ℕ) (ω : Fin d → ℝ) : Fin d → ℝ := gridPt R j (gridIdx R j ω)

theorem gridProj_mem_grid (R : ℝ) (j : ℕ) (ω : Fin d → ℝ) : gridProj R j ω ∈ grid d R j :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem norm_gridPt_le {R : ℝ} (hR : 0 < R) (j : ℕ) (k : Fin d → Fin (2 ^ j + 1)) :
    ‖gridPt R j k‖ ≤ R := by
  refine (pi_norm_le_iff_of_nonneg hR.le).2 fun i => ?_
  have hk : (k i : ℝ) ≤ 2 ^ j := by
    have := Nat.lt_succ_iff.1 (k i).2
    exact_mod_cast this
  have hk0 : (0 : ℝ) ≤ k i := Nat.cast_nonneg _
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  rw [gridPt, Real.norm_eq_abs, abs_le]
  constructor
  · have : 0 ≤ 2 * (k i : ℝ) / 2 ^ j := by positivity
    nlinarith
  · have : 2 * (k i : ℝ) / 2 ^ j ≤ 2 := by rw [div_le_iff₀ h2]; linarith
    nlinarith

theorem mem_grid_norm_le {R : ℝ} (hR : 0 < R) {j : ℕ} {a : Fin d → ℝ} (ha : a ∈ grid d R j) :
    ‖a‖ ≤ R := by
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha
  exact norm_gridPt_le hR j k

theorem norm_gridProj_sub_le {R : ℝ} (hR : 0 < R) (j : ℕ) {ω : Fin d → ℝ} (hω : ‖ω‖ ≤ R) :
    ‖gridProj R j ω - ω‖ ≤ 2 * R / 2 ^ j := by
  have h2 : (0 : ℝ) < 2 ^ j := by positivity
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have hωi : |ω i| ≤ R := by
    have := (pi_norm_le_iff_of_nonneg hR.le).1 hω i
    rwa [Real.norm_eq_abs] at this
  set t := (ω i + R) * 2 ^ j / (2 * R) with ht
  have ht0 : 0 ≤ t := by
    have : 0 ≤ ω i + R := by linarith [(abs_le.1 hωi).1]
    positivity
  have htle : t ≤ 2 ^ j := by
    rw [ht, div_le_iff₀ (by positivity)]
    have : ω i + R ≤ 2 * R := by linarith [(abs_le.1 hωi).2]
    nlinarith
  have hfl : ⌊t⌋₊ ≤ 2 ^ j := by
    have := Nat.floor_mono htle
    rwa [show ((2 : ℝ) ^ j) = ((2 ^ j : ℕ) : ℝ) by push_cast; ring, Nat.floor_natCast] at this
  have hk : ((gridIdx R j ω i : ℕ) : ℝ) = ⌊t⌋₊ := by
    simp only [gridIdx]
    rw [min_eq_left hfl]
  have hlo : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht0
  have hhi : t < ⌊t⌋₊ + 1 := Nat.lt_floor_add_one t
  have hωt : ω i = 2 * R * t / 2 ^ j - R := by
    rw [ht]; field_simp
  rw [Real.norm_eq_abs, Pi.sub_apply, gridProj, gridPt, hk, hωt]
  have e : R * (2 * (⌊t⌋₊ : ℝ) / 2 ^ j - 1) - (2 * R * t / 2 ^ j - R) =
      -(2 * R / 2 ^ j) * (t - ⌊t⌋₊) := by field_simp; ring
  rw [e, abs_mul, abs_neg, abs_of_pos (by positivity), abs_of_nonneg (by linarith)]
  have : t - ⌊t⌋₊ ≤ 1 := by linarith
  calc 2 * R / 2 ^ j * (t - ⌊t⌋₊) ≤ 2 * R / 2 ^ j * 1 :=
        mul_le_mul_of_nonneg_left this (by positivity)
    _ = 2 * R / 2 ^ j := mul_one _

noncomputable def gridPairs (d : ℕ) (R : ℝ) (j : ℕ) : Finset ((Fin d → ℝ) × (Fin d → ℝ)) :=
  (grid d R j ×ˢ grid d R (j + 1)).filter fun ab => ‖ab.2 - ab.1‖ ≤ 3 * R / 2 ^ j

theorem card_gridPairs_le (R : ℝ) (j : ℕ) : (gridPairs d R j).card ≤ 2 ^ ((2 * j + 3) * d) := by
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product]
  calc (grid d R j).card * (grid d R (j + 1)).card ≤ 2 ^ ((j + 1) * d) * 2 ^ ((j + 1 + 1) * d) :=
        Nat.mul_le_mul (card_grid_le R j) (card_grid_le R (j + 1))
    _ = 2 ^ ((2 * j + 3) * d) := by rw [← pow_add]; ring_nf

theorem gridProj_pair_mem {R : ℝ} (hR : 0 < R) (j : ℕ) {ω : Fin d → ℝ} (hω : ‖ω‖ ≤ R) :
    (gridProj R j ω, gridProj R (j + 1) ω) ∈ gridPairs d R j := by
  refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨gridProj_mem_grid _ _ _, gridProj_mem_grid _ _ _⟩, ?_⟩
  have h1 := norm_gridProj_sub_le hR (j + 1) hω
  have h2 := norm_gridProj_sub_le hR j hω
  have : gridProj R (j + 1) ω - gridProj R j ω = (gridProj R (j + 1) ω - ω) - (gridProj R j ω - ω) := by abel
  rw [this]
  refine (norm_sub_le _ _).trans ?_
  rw [pow_succ] at h1
  have e : 2 * R / (2 ^ j * 2) + 2 * R / 2 ^ j = 3 * R / 2 ^ j := by field_simp; ring
  linarith

theorem rpow_card_le (N : ℕ) {M : ℕ} (hN : N ≤ 2 ^ M) {p : ℝ} (hp : 0 < p) :
    (N : ℝ≥0∞) ^ (1 / p) ≤ ((2 : ℝ≥0∞) ^ (1 / p)) ^ M := by
  have h1 : (N : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ M := by exact_mod_cast hN
  calc (N : ℝ≥0∞) ^ (1 / p) ≤ ((2 : ℝ≥0∞) ^ M) ^ (1 / p) :=
        ENNReal.rpow_le_rpow h1 (by positivity)
    _ = ((2 : ℝ≥0∞) ^ (1 / p)) ^ M := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul, mul_comm]

end Grid

section Chaining

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
variable {G : Type*} [NormedAddCommGroup G] {d : ℕ}

theorem chain_ratio_lt_one {p : ℝ} (hp : 2 * (d : ℝ) < p) :
    ((2 : ℝ≥0∞) ^ (1 / p)) ^ (2 * d) * 2⁻¹ < 1 := by
  have hp0 : 0 < p := by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith
  have h1 : ((2 : ℝ≥0∞) ^ (1 / p)) ^ (2 * d) = (2 : ℝ≥0∞) ^ ((2 * d : ℕ) / p) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; congr 1; field_simp
  have h2 : (2 : ℝ≥0∞) ^ ((2 * d : ℕ) / p) < 2 := by
    conv_rhs => rw [← ENNReal.rpow_one 2]
    refine ENNReal.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num) ?_
    rw [div_lt_one hp0]; push_cast; exact hp
  rw [h1]
  calc (2 : ℝ≥0∞) ^ ((2 * d : ℕ) / p) * 2⁻¹ < 2 * 2⁻¹ :=
        ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) |>.2 h2
    _ = 1 := ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

set_option maxHeartbeats 1000000 in
/-- **Chaining maximal inequality on a cube.** -/
theorem chaining (X : S → (Fin d → ℝ) → G) {R : ℝ} (hR : 0 < R) {p : ℝ}
    (hp1 : 1 < p) (hmeas : ∀ ω, AEStronglyMeasurable (fun s => X s ω) μ)
    (hlip : ∀ s, ∃ Λ, ∀ ω, ‖ω‖ ≤ R → ∀ ω', ‖ω'‖ ≤ R → ‖X s ω - X s ω'‖ ≤ Λ * ‖ω - ω'‖)
    {A B : ℝ} (hB : 0 ≤ B)
    (h0 : ∀ ω, ‖ω‖ ≤ R → ∫⁻ s, ‖X s ω‖ₑ ^ p ∂μ ≤ ENNReal.ofReal A ^ p)
    (h1 : ∀ ω, ‖ω‖ ≤ R → ∀ ω', ‖ω'‖ ≤ R →
      ∫⁻ s, ‖X s ω - X s ω'‖ₑ ^ p ∂μ ≤ ENNReal.ofReal (B * ‖ω - ω'‖) ^ p) :
    ∫⁻ s, ⨆ ω ∈ closedBall (0 : Fin d → ℝ) R, ‖X s ω‖ₑ ∂μ ≤
      ((2 : ℝ≥0∞) ^ (1 / p)) ^ d * ENNReal.ofReal A +
        ((2 : ℝ≥0∞) ^ (1 / p)) ^ (3 * d) * (1 - ((2 : ℝ≥0∞) ^ (1 / p)) ^ (2 * d) * 2⁻¹)⁻¹ *
          ENNReal.ofReal (3 * R * B) := by
  have hp0 : 0 < p := by linarith
  set c : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (1 / p) with hc
  -- the chaining functionals
  set X0 : S → ℝ≥0∞ := fun s => (∑ a ∈ grid d R 0, ‖X s a‖ₑ ^ p) ^ (1 / p) with hX0
  set Y : ℕ → S → ℝ≥0∞ := fun j s =>
    (∑ ab ∈ gridPairs d R j, ‖X s ab.2 - X s ab.1‖ₑ ^ p) ^ (1 / p) with hY
  -- pathwise bound
  have hpath : ∀ s, ∀ ω ∈ closedBall (0 : Fin d → ℝ) R, ‖X s ω‖ₑ ≤ X0 s + ∑' j, Y j s := by
    intro s ω hω
    rw [mem_closedBall_zero_iff] at hω
    obtain ⟨Λ, hΛ⟩ := hlip s
    set Λ' := max Λ 0
    have hJ : ∀ J : ℕ, ‖X s ω‖ₑ ≤ X0 s + ∑' j, Y j s + ENNReal.ofReal (Λ' * (2 * R / 2 ^ J)) := by
      intro J
      have hdec : X s ω = X s (gridProj R 0 ω) +
          ∑ j ∈ Finset.range J, (X s (gridProj R (j + 1) ω) - X s (gridProj R j ω)) +
          (X s ω - X s (gridProj R J ω)) := by
        rw [Finset.sum_range_sub (fun j => X s (gridProj R j ω))]
        abel
      have hlast : ‖X s ω - X s (gridProj R J ω)‖ₑ ≤ ENNReal.ofReal (Λ' * (2 * R / 2 ^ J)) := by
        rw [← ofReal_norm_eq_enorm]
        refine ENNReal.ofReal_le_ofReal ?_
        have hpn : ‖gridProj R J ω‖ ≤ R := mem_grid_norm_le hR (gridProj_mem_grid R J ω)
        refine (hΛ ω hω _ hpn).trans ?_
        rw [norm_sub_rev]
        calc Λ * ‖gridProj R J ω - ω‖ ≤ Λ' * ‖gridProj R J ω - ω‖ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
          _ ≤ Λ' * (2 * R / 2 ^ J) :=
              mul_le_mul_of_nonneg_left (norm_gridProj_sub_le hR J hω) (le_max_right _ _)
      have hfirst : ‖X s (gridProj R 0 ω)‖ₑ ≤ X0 s :=
        single_le_rpow_sum (gridProj_mem_grid R 0 ω) (fun a => ‖X s a‖ₑ) hp0
      have hmid : ∀ j, ‖X s (gridProj R (j + 1) ω) - X s (gridProj R j ω)‖ₑ ≤ Y j s := fun j =>
        single_le_rpow_sum (gridProj_pair_mem hR j hω) (fun ab => ‖X s ab.2 - X s ab.1‖ₑ) hp0
      calc ‖X s ω‖ₑ ≤ ‖X s (gridProj R 0 ω)‖ₑ +
            ∑ j ∈ Finset.range J, ‖X s (gridProj R (j + 1) ω) - X s (gridProj R j ω)‖ₑ +
            ‖X s ω - X s (gridProj R J ω)‖ₑ := by
            conv_lhs => rw [hdec]
            refine (enorm_add_le _ _).trans (add_le_add_right ((enorm_add_le _ _).trans
              (add_le_add_left (enorm_sum_le _ _) _)) _)
        _ ≤ X0 s + ∑ j ∈ Finset.range J, Y j s + ENNReal.ofReal (Λ' * (2 * R / 2 ^ J)) := by
            gcongr with j
            exact hmid j
        _ ≤ X0 s + ∑' j, Y j s + ENNReal.ofReal (Λ' * (2 * R / 2 ^ J)) := by
            gcongr
            exact ENNReal.sum_le_tsum _
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨J, hJlt⟩ := pow_unbounded_of_one_lt (Λ' * (2 * R) / ε) (by norm_num : (1 : ℝ) < 2)
    refine (hJ J).trans (add_le_add_left ?_ _)
    have hεpos : (0 : ℝ) < ε := hε
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2J : (0 : ℝ) < 2 ^ J := by positivity
    rw [div_lt_iff₀ hεpos] at hJlt
    rw [← mul_div_assoc, div_le_iff₀ h2J]
    linarith
  -- measurability
  have hmX : ∀ a, AEMeasurable (fun s => ‖X s a‖ₑ) μ := fun a => (hmeas a).enorm
  have hmD : ∀ ab : (Fin d → ℝ) × (Fin d → ℝ), AEMeasurable (fun s => ‖X s ab.2 - X s ab.1‖ₑ) μ :=
    fun ab => ((hmeas ab.2).sub (hmeas ab.1)).enorm
  have hmX0 : AEMeasurable X0 μ :=
    (Finset.aemeasurable_fun_sum _ fun a _ => (hmX a).pow_const p).pow_const _
  have hmY : ∀ j, AEMeasurable (Y j) μ := fun j =>
    (Finset.aemeasurable_fun_sum _ fun ab _ => (hmD ab).pow_const p).pow_const _
  -- level bounds
  have hb0 : ∫⁻ s, X0 s ∂μ ≤ c ^ d * ENNReal.ofReal A := by
    refine (lintegral_rpow_sum_le (grid d R 0) (fun a s => ‖X s a‖ₑ) hmX hp1
      (fun a ha => h0 a (mem_grid_norm_le hR ha))).trans ?_
    gcongr
    have := card_grid_le (d := d) R 0
    simp only [zero_add, one_mul] at this
    exact rpow_card_le _ this hp0
  have hbj : ∀ j, ∫⁻ s, Y j s ∂μ ≤
      c ^ (3 * d) * ENNReal.ofReal (3 * R * B) * (c ^ (2 * d) * 2⁻¹) ^ j := by
    intro j
    have hlev : ∀ ab ∈ gridPairs d R j,
        ∫⁻ s, ‖X s ab.2 - X s ab.1‖ₑ ^ p ∂μ ≤ ENNReal.ofReal (B * (3 * R / 2 ^ j)) ^ p := by
      intro ab hab
      obtain ⟨hprod, hdist⟩ := Finset.mem_filter.1 hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.1 hprod
      refine (h1 ab.2 (mem_grid_norm_le hR hb) ab.1 (mem_grid_norm_le hR ha)).trans ?_
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hdist hB)) hp0.le
    refine (lintegral_rpow_sum_le (gridPairs d R j) (fun ab s => ‖X s ab.2 - X s ab.1‖ₑ) hmD hp1
      hlev).trans ?_
    have hcard := rpow_card_le _ (card_gridPairs_le (d := d) R j) hp0
    have e1 : ENNReal.ofReal (B * (3 * R / 2 ^ j)) = ENNReal.ofReal (3 * R * B) * 2⁻¹ ^ j := by
      rw [show B * (3 * R / 2 ^ j) = 3 * R * B * (2⁻¹) ^ j by field_simp; ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    have e2 : c ^ ((2 * j + 3) * d) = c ^ (3 * d) * (c ^ (2 * d)) ^ j := by
      rw [← pow_mul, ← pow_add]; ring_nf
    calc ((gridPairs d R j).card : ℝ≥0∞) ^ (1 / p) * ENNReal.ofReal (B * (3 * R / 2 ^ j))
        ≤ c ^ ((2 * j + 3) * d) * (ENNReal.ofReal (3 * R * B) * 2⁻¹ ^ j) := by
          rw [e1]; gcongr
      _ = c ^ (3 * d) * ENNReal.ofReal (3 * R * B) * (c ^ (2 * d) * 2⁻¹) ^ j := by
          rw [e2, mul_pow]; ring
  calc ∫⁻ s, ⨆ ω ∈ closedBall (0 : Fin d → ℝ) R, ‖X s ω‖ₑ ∂μ
      ≤ ∫⁻ s, (X0 s + ∑' j, Y j s) ∂μ := lintegral_mono fun s => iSup₂_le (hpath s)
    _ = ∫⁻ s, X0 s ∂μ + ∑' j, ∫⁻ s, Y j s ∂μ := by
        rw [lintegral_add_left' hmX0, lintegral_tsum hmY]
    _ ≤ c ^ d * ENNReal.ofReal A +
          ∑' j, c ^ (3 * d) * ENNReal.ofReal (3 * R * B) * (c ^ (2 * d) * 2⁻¹) ^ j :=
        add_le_add hb0 (ENNReal.tsum_le_tsum hbj)
    _ = c ^ d * ENNReal.ofReal A +
          c ^ (3 * d) * (1 - c ^ (2 * d) * 2⁻¹)⁻¹ * ENNReal.ofReal (3 * R * B) := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]; ring

end Chaining

end KBO
