/-
# Chaining over an arbitrary subset of a parametrised cube, in `Lʳ`

Generalisation of `Chaining.lean` used for Theorem F.2 and Propositions F.3–F.4 in the exact
form of the paper:

* the index set is an arbitrary subset of a parametrised cube, and all hypotheses are only
  required on that subset (nets are chosen inside it, one point per dyadic cell);
* increments are only assumed ½-Hölder in moments, which yields the constants of the paper;
* the conclusion bounds the `Lʳ` norm of the supremum (in particular the two cases used in
  Props. F.3 and Thm. F.2).

Also: Minkowski's inequality for countable sums (`Lr_tsum_le`) and comparison of `Lʳ` norms
(`Lr_le_Lp`).
-/
import KBO.MaxIneq

set_option linter.unusedSectionVars false

open scoped ENNReal NNReal
open MeasureTheory Finset Metric

namespace KBO

section Norms

variable {S : Type*} [MeasurableSpace S] {μ : Measure S}

theorem iSup_rpow_eq {ι : Type*} (f : ι → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    (⨆ i, f i) ^ r = ⨆ i, f i ^ r :=
  (ENNReal.orderIsoRpow r hr).map_iSup f

theorem Lr_finset_sum_le (f : ℕ → S → ℝ≥0∞) (hf : ∀ j, AEMeasurable (f j) μ) {r : ℝ}
    (hr : 1 ≤ r) (N : ℕ) :
    (∫⁻ s, (∑ j ∈ range N, f j s) ^ r ∂μ) ^ (1 / r) ≤
      ∑ j ∈ range N, (∫⁻ s, f j s ^ r ∂μ) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  induction N with
  | zero => simp [ENNReal.zero_rpow_of_pos hr0, hr0]
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    refine (ENNReal.lintegral_Lp_add_le (f := fun s => ∑ j ∈ range N, f j s) (g := f N)
      (Finset.aemeasurable_fun_sum _ fun j _ => hf j) (hf N) hr).trans ?_
    exact add_le_add_right ih _

/-- **Minkowski's inequality for countable sums.** -/
theorem Lr_tsum_le (f : ℕ → S → ℝ≥0∞) (hf : ∀ j, AEMeasurable (f j) μ) {r : ℝ} (hr : 1 ≤ r) :
    (∫⁻ s, (∑' j, f j s) ^ r ∂μ) ^ (1 / r) ≤ ∑' j, (∫⁻ s, f j s ^ r ∂μ) ^ (1 / r) := by
  have hr0 : 0 < r := by linarith
  have e1 : ∀ s, (∑' j, f j s) ^ r = ⨆ N, (∑ j ∈ range N, f j s) ^ r := fun s => by
    rw [ENNReal.tsum_eq_iSup_nat, iSup_rpow_eq _ hr0]
  simp only [e1]
  rw [lintegral_iSup' (fun N => (Finset.aemeasurable_fun_sum _ fun j _ => hf j).pow_const r)
    (Filter.Eventually.of_forall fun s N M hNM => ENNReal.rpow_le_rpow
      (Finset.sum_le_sum_of_subset (Finset.range_mono hNM)) hr0.le),
    iSup_rpow_eq _ (by positivity)]
  exact iSup_le fun N => (Lr_finset_sum_le f hf hr N).trans (ENNReal.sum_le_tsum _)

variable [IsProbabilityMeasure μ]

theorem Lr_le_Lp {g : S → ℝ≥0∞} (hg : AEMeasurable g μ) {r p : ℝ} (hr : 0 < r) (hrp : r < p) :
    (∫⁻ s, g s ^ r ∂μ) ^ (1 / r) ≤ (∫⁻ s, g s ^ p ∂μ) ^ (1 / p) := by
  have hp : 0 < p := hr.trans hrp
  have h1 := lintegral_le_rpow (hg.pow_const r) (p := p / r) (by rw [one_lt_div hr]; exact hrp)
  have e : ∀ s, (g s ^ r) ^ (p / r) = g s ^ p := fun s => by
    rw [← ENNReal.rpow_mul]; congr 1; field_simp
  simp only [e] at h1
  calc (∫⁻ s, g s ^ r ∂μ) ^ (1 / r) ≤ ((∫⁻ s, g s ^ p ∂μ) ^ (1 / (p / r))) ^ (1 / r) :=
        ENNReal.rpow_le_rpow h1 (by positivity)
    _ = (∫⁻ s, g s ^ p ∂μ) ^ (1 / p) := by
        rw [← ENNReal.rpow_mul]; congr 1; field_simp; ring

/-- Expected maximum over a finite family, in Lebesgue norms. -/
theorem Lr_rpow_sum_le {ι : Type*} (T : Finset ι) (F : ι → S → ℝ≥0∞)
    (hF : ∀ i, AEMeasurable (F i) μ) {p r : ℝ} (hp : 1 < p) (hr : 0 < r) (hrp : r < p)
    {c : ℝ≥0∞} (hc : ∀ i ∈ T, ∫⁻ s, F i s ^ p ∂μ ≤ c ^ p) :
    (∫⁻ s, ((∑ i ∈ T, F i s ^ p) ^ (1 / p)) ^ r ∂μ) ^ (1 / r) ≤
      (T.card : ℝ≥0∞) ^ (1 / p) * c := by
  have hp0 : 0 < p := by linarith
  have hm : AEMeasurable (fun s => (∑ i ∈ T, F i s ^ p) ^ (1 / p)) μ :=
    (Finset.aemeasurable_fun_sum _ fun i _ => (hF i).pow_const p).pow_const _
  refine (Lr_le_Lp hm hr hrp).trans ?_
  calc (∫⁻ s, ((∑ i ∈ T, F i s ^ p) ^ (1 / p)) ^ p ∂μ) ^ (1 / p)
      = (∑ i ∈ T, ∫⁻ s, F i s ^ p ∂μ) ^ (1 / p) := by
        congr 1
        rw [← lintegral_finset_sum' _ fun i _ => (hF i).pow_const p]
        refine lintegral_congr fun s => ?_
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    _ ≤ (∑ _i ∈ T, c ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow (Finset.sum_le_sum hc) (by positivity)
    _ = (T.card : ℝ≥0∞) ^ (1 / p) * c := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

end Norms

section ChainingOn

variable {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
variable {G : Type*} [NormedAddCommGroup G]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem chain_ratio_half_lt_one {d : ℕ} {p : ℝ} (hp : 4 * (d : ℝ) < p) :
    ((2 : ℝ≥0∞) ^ (1 / p)) ^ (2 * d) * ENNReal.ofReal (1 / Real.sqrt 2) < 1 := by
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hp0 : 0 < p := by linarith
  have h1 : ((2 : ℝ≥0∞) ^ (1 / p)) ^ (2 * d) = ENNReal.ofReal ((2 : ℝ) ^ ((2 * d : ℕ) / p)) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.ofReal_rpow_of_pos (by norm_num)]
    simp only [ENNReal.ofReal_ofNat]; congr 1; field_simp
  have h2 : (2 : ℝ) ^ ((2 * d : ℕ) / p) < Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]
    refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
    rw [div_lt_iff₀ hp0]; push_cast; linarith
  rw [h1, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_one]
  have hs : 0 < Real.sqrt 2 := by positivity
  rw [mul_one_div, div_lt_one hs]; exact h2

/-- **Chaining over a subset of a parametrised cube, in `Lʳ`, with `½`-Hölder increments.** -/
theorem chaining_on (Q : ParamCube E) {Ω : Set E} (hΩ : Ω ⊆ Q.set) (X : S → E → G) {p r : ℝ}
    (hp1 : 1 < p) (hr1 : 1 ≤ r) (hrp : r < p)
    (hmeas : ∀ ω, AEStronglyMeasurable (fun s => X s ω) μ)
    (hlip : ∀ s, ∃ Λ, ∀ ω ∈ Ω, ∀ ω' ∈ Ω, ‖X s ω - X s ω'‖ ≤ Λ * ‖ω - ω'‖)
    {A Γ : ℝ} (hΓ : 0 ≤ Γ)
    (h0 : ∀ ω ∈ Ω, ∫⁻ s, ‖X s ω‖ₑ ^ p ∂μ ≤ ENNReal.ofReal A ^ p)
    (h1 : ∀ ω ∈ Ω, ∀ ω' ∈ Ω,
      ∫⁻ s, ‖X s ω - X s ω'‖ₑ ^ p ∂μ ≤ ENNReal.ofReal (Γ * Real.sqrt ‖ω - ω'‖) ^ p) :
    (∫⁻ s, (⨆ ω ∈ Ω, ‖X s ω‖ₑ) ^ r ∂μ) ^ (1 / r) ≤
      ((2 : ℝ≥0∞) ^ (1 / p)) ^ Q.d * ENNReal.ofReal A +
        ((2 : ℝ≥0∞) ^ (1 / p)) ^ (3 * Q.d) *
          (1 - ((2 : ℝ≥0∞) ^ (1 / p)) ^ (2 * Q.d) * ENNReal.ofReal (1 / Real.sqrt 2))⁻¹ *
          ENNReal.ofReal (Γ * Real.sqrt (6 * Q.R * ‖Q.e‖)) := by
  classical
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  set c : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (1 / p) with hc
  set d := Q.d
  set R := Q.R
  have hR := Q.hR
  rcases Ω.eq_empty_or_nonempty with hemp | ⟨ω0, hω0⟩
  · subst hemp; simp [ENNReal.zero_rpow_of_pos hr0, hr0]
  -- cube coordinates of points of `Ω`
  have hpre : ∀ ω ∈ Ω, ∃ θ : Fin d → ℝ, ‖θ‖ ≤ R ∧ Q.e θ = ω := fun ω hω => by
    obtain ⟨θ, hθ, he⟩ := hΩ hω
    exact ⟨θ, mem_closedBall_zero_iff.1 hθ, he⟩
  choose! θ hθR hθe using hpre
  -- representatives of the dyadic cells inside `Ω`
  set rep : (j : ℕ) → (Fin d → Fin (2 ^ j + 1)) → E := fun j k =>
    if h : ∃ ω ∈ Ω, gridIdx R j (θ ω) = k then h.choose else ω0 with hrep
  have rep_mem : ∀ j k, rep j k ∈ Ω := fun j k => by
    simp only [hrep]; split_ifs with h
    · exact h.choose_spec.1
    · exact hω0
  set π : ℕ → E → E := fun j ω => rep j (gridIdx R j (θ ω)) with hπ
  have π_mem : ∀ j ω, π j ω ∈ Ω := fun j ω => rep_mem _ _
  have π_cell : ∀ j, ∀ ω ∈ Ω, gridIdx R j (θ (π j ω)) = gridIdx R j (θ ω) := fun j ω hω => by
    have h : ∃ ω' ∈ Ω, gridIdx R j (θ ω') = gridIdx R j (θ ω) := ⟨ω, hω, rfl⟩
    simp only [hπ, hrep, dif_pos h]
    exact h.choose_spec.2
  have same_cell : ∀ j, ∀ a ∈ Ω, ∀ b ∈ Ω, gridIdx R j (θ a) = gridIdx R j (θ b) →
      ‖a - b‖ ≤ ‖Q.e‖ * (4 * R / 2 ^ j) := by
    intro j a ha b hb hab
    have h1 := norm_gridProj_sub_le hR j (hθR a ha)
    have h2 := norm_gridProj_sub_le hR j (hθR b hb)
    have hgp : gridProj R j (θ a) = gridProj R j (θ b) := by
      simp only [gridProj]; exact congrArg _ hab
    have h3 : ‖θ a - θ b‖ ≤ 4 * R / 2 ^ j := by
      have : θ a - θ b = (gridProj R j (θ b) - θ b) - (gridProj R j (θ a) - θ a) := by
        rw [hgp]; abel
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      have e : 2 * R / 2 ^ j + 2 * R / 2 ^ j = 4 * R / 2 ^ j := by ring
      linarith
    rw [← hθe a ha, ← hθe b hb, ← map_sub]
    exact (Q.e.le_opNorm _).trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
  have π_dist : ∀ j, ∀ ω ∈ Ω, ‖π j ω - ω‖ ≤ ‖Q.e‖ * (4 * R / 2 ^ j) := fun j ω hω =>
    same_cell j _ (π_mem j ω) ω hω (π_cell j ω hω)
  set N : (j : ℕ) → Finset E := fun j => Finset.univ.image (rep j) with hN
  have N_sub : ∀ j, ∀ a ∈ N j, a ∈ Ω := fun j a ha => by
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 ha; exact rep_mem j k
  have π_memN : ∀ j ω, π j ω ∈ N j := fun j ω => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have card_N : ∀ j, (N j).card ≤ 2 ^ ((j + 1) * d) := fun j => by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    rw [pow_succ]; have := Nat.one_le_two_pow (n := j); omega
  set Pr : (j : ℕ) → Finset (E × E) := fun j =>
    (N j ×ˢ N (j + 1)).filter fun ab => ‖ab.2 - ab.1‖ ≤ 6 * R * ‖Q.e‖ / 2 ^ j with hPr
  have card_Pr : ∀ j, (Pr j).card ≤ 2 ^ ((2 * j + 3) * d) := fun j => by
    refine (Finset.card_filter_le _ _).trans ?_
    rw [Finset.card_product]
    calc (N j).card * (N (j + 1)).card ≤ 2 ^ ((j + 1) * d) * 2 ^ ((j + 1 + 1) * d) :=
          Nat.mul_le_mul (card_N j) (card_N (j + 1))
      _ = 2 ^ ((2 * j + 3) * d) := by rw [← pow_add]; ring_nf
  have π_pair : ∀ j, ∀ ω ∈ Ω, (π j ω, π (j + 1) ω) ∈ Pr j := fun j ω hω => by
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨π_memN _ _, π_memN _ _⟩, ?_⟩
    have h1 := π_dist (j + 1) ω hω
    have h2 := π_dist j ω hω
    have : π (j + 1) ω - π j ω = (π (j + 1) ω - ω) - (π j ω - ω) := by abel
    simp only
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [pow_succ] at h1
    have e : ‖Q.e‖ * (4 * R / (2 ^ j * 2)) + ‖Q.e‖ * (4 * R / 2 ^ j) = 6 * R * ‖Q.e‖ / 2 ^ j := by
      field_simp; ring
    linarith
  -- chaining functionals
  set X0 : S → ℝ≥0∞ := fun s => (∑ a ∈ N 0, ‖X s a‖ₑ ^ p) ^ (1 / p) with hX0
  set Y : ℕ → S → ℝ≥0∞ := fun j s =>
    (∑ ab ∈ Pr j, ‖X s ab.2 - X s ab.1‖ₑ ^ p) ^ (1 / p) with hY
  have hpath : ∀ s, ∀ ω ∈ Ω, ‖X s ω‖ₑ ≤ X0 s + ∑' j, Y j s := by
    intro s ω hω
    obtain ⟨Λ, hΛ⟩ := hlip s
    set Λ' := max Λ 0
    have hJ : ∀ J : ℕ, ‖X s ω‖ₑ ≤ X0 s + ∑' j, Y j s +
        ENNReal.ofReal (Λ' * (‖Q.e‖ * (4 * R / 2 ^ J))) := by
      intro J
      have hdec : X s ω = X s (π 0 ω) +
          ∑ j ∈ Finset.range J, (X s (π (j + 1) ω) - X s (π j ω)) + (X s ω - X s (π J ω)) := by
        rw [Finset.sum_range_sub (fun j => X s (π j ω))]
        abel
      have hlast : ‖X s ω - X s (π J ω)‖ₑ ≤ ENNReal.ofReal (Λ' * (‖Q.e‖ * (4 * R / 2 ^ J))) := by
        rw [← ofReal_norm_eq_enorm]
        refine ENNReal.ofReal_le_ofReal ?_
        refine (hΛ ω hω _ (π_mem J ω)).trans ?_
        rw [norm_sub_rev]
        calc Λ * ‖π J ω - ω‖ ≤ Λ' * ‖π J ω - ω‖ :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
          _ ≤ Λ' * (‖Q.e‖ * (4 * R / 2 ^ J)) :=
              mul_le_mul_of_nonneg_left (π_dist J ω hω) (le_max_right _ _)
      have hfirst : ‖X s (π 0 ω)‖ₑ ≤ X0 s :=
        single_le_rpow_sum (π_memN 0 ω) (fun a => ‖X s a‖ₑ) hp0
      have hmid : ∀ j, ‖X s (π (j + 1) ω) - X s (π j ω)‖ₑ ≤ Y j s := fun j =>
        single_le_rpow_sum (π_pair j ω hω) (fun ab => ‖X s ab.2 - X s ab.1‖ₑ) hp0
      calc ‖X s ω‖ₑ ≤ ‖X s (π 0 ω)‖ₑ +
            ∑ j ∈ Finset.range J, ‖X s (π (j + 1) ω) - X s (π j ω)‖ₑ +
            ‖X s ω - X s (π J ω)‖ₑ := by
            conv_lhs => rw [hdec]
            refine (enorm_add_le _ _).trans (add_le_add_right ((enorm_add_le _ _).trans
              (add_le_add_left (enorm_sum_le _ _) _)) _)
        _ ≤ X0 s + ∑ j ∈ Finset.range J, Y j s +
            ENNReal.ofReal (Λ' * (‖Q.e‖ * (4 * R / 2 ^ J))) := by
            gcongr with j
            exact hmid j
        _ ≤ X0 s + ∑' j, Y j s + ENNReal.ofReal (Λ' * (‖Q.e‖ * (4 * R / 2 ^ J))) := by
            gcongr
            exact ENNReal.sum_le_tsum _
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨J, hJlt⟩ := pow_unbounded_of_one_lt (Λ' * (‖Q.e‖ * (4 * R)) / ε)
      (by norm_num : (1 : ℝ) < 2)
    refine (hJ J).trans (add_le_add_left ?_ _)
    have hεpos : (0 : ℝ) < ε := hε
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2J : (0 : ℝ) < 2 ^ J := by positivity
    rw [div_lt_iff₀ hεpos] at hJlt
    have : Λ' * (‖Q.e‖ * (4 * R / 2 ^ J)) = Λ' * (‖Q.e‖ * (4 * R)) / 2 ^ J := by ring
    rw [this, div_le_iff₀ h2J]
    linarith
  -- measurability
  have hmX : ∀ a, AEMeasurable (fun s => ‖X s a‖ₑ) μ := fun a => (hmeas a).enorm
  have hmD : ∀ ab : E × E, AEMeasurable (fun s => ‖X s ab.2 - X s ab.1‖ₑ) μ :=
    fun ab => ((hmeas ab.2).sub (hmeas ab.1)).enorm
  have hmX0 : AEMeasurable X0 μ :=
    (Finset.aemeasurable_fun_sum _ fun a _ => (hmX a).pow_const p).pow_const _
  have hmY : ∀ j, AEMeasurable (Y j) μ := fun j =>
    (Finset.aemeasurable_fun_sum _ fun ab _ => (hmD ab).pow_const p).pow_const _
  -- level bounds
  have hb0 : (∫⁻ s, X0 s ^ r ∂μ) ^ (1 / r) ≤ c ^ d * ENNReal.ofReal A := by
    refine (Lr_rpow_sum_le (N 0) (fun a s => ‖X s a‖ₑ) hmX hp1 hr0 hrp
      (fun a ha => h0 a (N_sub 0 a ha))).trans ?_
    gcongr
    have := card_N 0
    simp only [zero_add, one_mul] at this
    exact rpow_card_le _ this hp0
  have hbj : ∀ j, (∫⁻ s, Y j s ^ r ∂μ) ^ (1 / r) ≤
      c ^ (3 * d) * ENNReal.ofReal (Γ * Real.sqrt (6 * R * ‖Q.e‖)) *
        (c ^ (2 * d) * ENNReal.ofReal (1 / Real.sqrt 2)) ^ j := by
    intro j
    have hlev : ∀ ab ∈ Pr j, ∫⁻ s, ‖X s ab.2 - X s ab.1‖ₑ ^ p ∂μ ≤
        ENNReal.ofReal (Γ * Real.sqrt (6 * R * ‖Q.e‖ / 2 ^ j)) ^ p := by
      intro ab hab
      obtain ⟨hprod, hdist⟩ := Finset.mem_filter.1 hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.1 hprod
      refine (h1 ab.2 (N_sub _ _ hb) ab.1 (N_sub _ _ ha)).trans ?_
      exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdist) hΓ)) hp0.le
    refine (Lr_rpow_sum_le (Pr j) (fun ab s => ‖X s ab.2 - X s ab.1‖ₑ) hmD hp1 hr0 hrp
      hlev).trans ?_
    have hcard := rpow_card_le _ (card_Pr j) hp0
    have e1 : ENNReal.ofReal (Γ * Real.sqrt (6 * R * ‖Q.e‖ / 2 ^ j)) =
        ENNReal.ofReal (Γ * Real.sqrt (6 * R * ‖Q.e‖)) * ENNReal.ofReal (1 / Real.sqrt 2) ^ j := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_eq_rpow (2 ^ j : ℝ), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), div_pow, one_pow, Real.sqrt_eq_rpow 2,
        ← Real.rpow_natCast (2 ^ (1 / 2 : ℝ)), ← Real.rpow_mul (by norm_num)]
      ring_nf
    have e2 : c ^ ((2 * j + 3) * d) = c ^ (3 * d) * (c ^ (2 * d)) ^ j := by
      rw [← pow_mul, ← pow_add]; ring_nf
    calc ((Pr j).card : ℝ≥0∞) ^ (1 / p) *
          ENNReal.ofReal (Γ * Real.sqrt (6 * R * ‖Q.e‖ / 2 ^ j))
        ≤ c ^ ((2 * j + 3) * d) * (ENNReal.ofReal (Γ * Real.sqrt (6 * R * ‖Q.e‖)) *
            ENNReal.ofReal (1 / Real.sqrt 2) ^ j) := by rw [e1]; gcongr
      _ = c ^ (3 * d) * ENNReal.ofReal (Γ * Real.sqrt (6 * R * ‖Q.e‖)) *
            (c ^ (2 * d) * ENNReal.ofReal (1 / Real.sqrt 2)) ^ j := by
          rw [e2, mul_pow]; ring
  have hsumY : AEMeasurable (fun s => ∑' j, Y j s) μ := AEMeasurable.ennreal_tsum hmY
  calc (∫⁻ s, (⨆ ω ∈ Ω, ‖X s ω‖ₑ) ^ r ∂μ) ^ (1 / r)
      ≤ (∫⁻ s, (X0 s + ∑' j, Y j s) ^ r ∂μ) ^ (1 / r) := by
        gcongr with s
        exact iSup₂_le (hpath s)
    _ ≤ (∫⁻ s, X0 s ^ r ∂μ) ^ (1 / r) + (∫⁻ s, (∑' j, Y j s) ^ r ∂μ) ^ (1 / r) :=
        ENNReal.lintegral_Lp_add_le (f := X0) (g := fun s => ∑' j, Y j s) hmX0 hsumY hr1
    _ ≤ c ^ d * ENNReal.ofReal A + ∑' j, (∫⁻ s, Y j s ^ r ∂μ) ^ (1 / r) :=
        add_le_add hb0 (Lr_tsum_le Y hmY hr1)
    _ ≤ c ^ d * ENNReal.ofReal A + ∑' j, c ^ (3 * d) *
          ENNReal.ofReal (Γ * Real.sqrt (6 * R * ‖Q.e‖)) *
          (c ^ (2 * d) * ENNReal.ofReal (1 / Real.sqrt 2)) ^ j :=
        add_le_add_left (ENNReal.tsum_le_tsum hbj) _
    _ = _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]; ring

end ChainingOn

end KBO
