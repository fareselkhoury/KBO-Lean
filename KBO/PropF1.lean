/-
# Proposition F.1 (control of the packing number)

For a parametric family of functions indexed by a compact subset of the parameter space,
uniformly bounded and Lipschitz in the parameter, the packing number in `L²(μ)` satisfies the
bound of Proposition F.1, with a constant depending only on the parameter set (`prop_F_1`).
A packing is a finite set of parameters whose functions are pairwise far apart in `L²(μ)`
(`IsL2Packing`).

The proof maps a packing to a separated set of parameters and counts cells of the dyadic grid
of `Chaining.lean` (`card_separated_le`).
-/
import KBO.MaxIneq

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace ENNReal
open MeasureTheory Metric Finset

namespace KBO

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem card_separated_le (Q : ParamCube E) {S : Finset E} (hS : (S : Set E) ⊆ Q.set) {r : ℝ}
    (hsep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r < ‖a - b‖) {j : ℕ}
    (hj : 4 * Q.R * ‖Q.e‖ ≤ r * 2 ^ j) : S.card ≤ 2 ^ ((j + 1) * Q.d) := by
  classical
  have hpre : ∀ a ∈ S, ∃ θ : Fin Q.d → ℝ, ‖θ‖ ≤ Q.R ∧ Q.e θ = a := fun a ha => by
    obtain ⟨θ, hθ, he⟩ := hS ha
    exact ⟨θ, mem_closedBall_zero_iff.1 hθ, he⟩
  choose! θ hθR hθe using hpre
  have hinj : Set.InjOn (fun a => gridIdx Q.R j (θ a)) S := by
    intro a ha b hb hab
    by_contra hne
    have h1 := norm_gridProj_sub_le Q.hR j (hθR a ha)
    have h2 := norm_gridProj_sub_le Q.hR j (hθR b hb)
    have hgp : gridProj Q.R j (θ a) = gridProj Q.R j (θ b) := by
      simp only [gridProj]; exact congrArg _ hab
    have h3 : ‖θ a - θ b‖ ≤ 4 * Q.R / 2 ^ j := by
      have : θ a - θ b = (gridProj Q.R j (θ b) - θ b) - (gridProj Q.R j (θ a) - θ a) := by
        rw [hgp]; abel
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      have e : 2 * Q.R / 2 ^ j + 2 * Q.R / 2 ^ j = 4 * Q.R / 2 ^ j := by ring
      linarith
    have h4 : ‖a - b‖ ≤ r := by
      rw [← hθe a ha, ← hθe b hb, ← map_sub]
      refine (Q.e.le_opNorm _).trans ?_
      have h2j : (0 : ℝ) < 2 ^ j := by positivity
      calc ‖Q.e‖ * ‖θ a - θ b‖ ≤ ‖Q.e‖ * (4 * Q.R / 2 ^ j) :=
            mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
        _ ≤ r := by rw [mul_div_assoc', div_le_iff₀ h2j]; linarith
    exact absurd (hsep a ha b hb hne) (not_lt.2 h4)
  calc S.card ≤ (Finset.univ : Finset (Fin Q.d → Fin (2 ^ j + 1))).card :=
        Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
    _ ≤ 2 ^ ((j + 1) * Q.d) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_mul]
        refine Nat.pow_le_pow_left ?_ _
        rw [pow_succ]; have := Nat.one_le_two_pow (n := j); omega

theorem exists_level (x : ℝ) : ∃ j : ℕ, x ≤ 2 ^ j ∧ (2 : ℝ) ^ j ≤ 2 * max 1 x := by
  classical
  have hex : ∃ j : ℕ, x ≤ 2 ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
    exact ⟨j, hj.le⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h]; norm_num; linarith [le_max_left 1 x]
  · have hmin := Nat.find_min hex (Nat.sub_lt h one_pos)
    push_neg at hmin
    have e : (2 : ℝ) ^ Nat.find hex = 2 * 2 ^ (Nat.find hex - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [e]
    linarith [le_max_right 1 x]

noncomputable def l2dist {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (t : E → Z → ℝ)
    (ω ω' : E) : ℝ :=
  Real.sqrt (∫ z, (t ω z - t ω' z) ^ 2 ∂μ)

def IsL2Packing {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) (t : E → Z → ℝ) (Ω : Set E)
    (ε : ℝ) (S : Finset E) : Prop :=
  (S : Set E) ⊆ Ω ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ε < l2dist μ t a b

theorem l2dist_le {Z : Type*} [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
    {t : E → Z → ℝ} {ω ω' : E} {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ z, |t ω z - t ω' z| ≤ c) :
    l2dist μ t ω ω' ≤ c := by
  rw [l2dist, Real.sqrt_le_left hc0]
  have hb : ∀ z, (t ω z - t ω' z) ^ 2 ≤ c ^ 2 := fun z => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hc z) 2
  calc ∫ z, (t ω z - t ω' z) ^ 2 ∂μ ≤ ∫ _z, c ^ 2 ∂μ := by
        by_cases hi : Integrable (fun z => (t ω z - t ω' z) ^ 2) μ
        · exact integral_mono hi (integrable_const _) hb
        · rw [integral_undef hi]; simp [sq_nonneg]
    _ = c ^ 2 := by simp

variable [FiniteDimensional ℝ E]

universe u in
/-- **Proposition F.1** (packing numbers of bounded Lipschitz parametric families). -/
theorem prop_F_1 {Ω : Set E} (hΩ : IsCompact Ω) :
    ∃ c : ℝ, 1 ≤ c ∧ ∀ (Z : Type u) [MeasurableSpace Z] (μ : Measure Z) [IsProbabilityMeasure μ]
      (t : E → Z → ℝ) (M L : ℝ), 0 < M → 0 ≤ L →
      (∀ ω ∈ Ω, ∀ z, |t ω z| ≤ M) →
      (∀ ω ∈ Ω, ∀ ω' ∈ Ω, ∀ z, |t ω z - t ω' z| ≤ L * ‖ω - ω'‖) →
      ∀ ε, 0 < ε → ε ≤ M → ∀ S : Finset E, IsL2Packing μ t Ω ε S →
        (S.card : ℝ) ≤ c * (max (L * diam Ω) M / ε) ^ Module.finrank ℝ E := by
  obtain ⟨Q, hdQ, hQ⟩ := ParamCube.exists_superset hΩ.isBounded
  set D := diam Ω
  have hD0 : 0 ≤ D := diam_nonneg
  set d := Module.finrank ℝ E
  set κΩ := max 1 (4 * Q.R * ‖Q.e‖ / D)
  have hκΩ : 1 ≤ κΩ := le_max_left _ _
  refine ⟨(4 * κΩ) ^ d, one_le_pow₀ (by linarith), ?_⟩
  intro Z _ μ _ t M L hM hL0 _ hLip ε hε hεM S ⟨hSΩ, hsep⟩
  have hratio : 1 ≤ max (L * D) M / ε := by
    rw [le_div_iff₀ hε, one_mul]; exact hεM.trans (le_max_right _ _)
  have hpow1 : 1 ≤ (max (L * D) M / ε) ^ d := one_le_pow₀ hratio
  by_cases hcard : S.card ≤ 1
  · have : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard
    calc (S.card : ℝ) ≤ 1 := this
      _ ≤ (4 * κΩ) ^ d * (max (L * D) M / ε) ^ d := by
          have := one_le_pow₀ (n := d) (by linarith : (1 : ℝ) ≤ 4 * κΩ)
          nlinarith
  push_neg at hcard
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hcard
  -- separation in parameter space
  have hsepL : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ε < L * ‖a - b‖ := fun a ha b hb hne =>
    (hsep a ha b hb hne).trans_le (l2dist_le μ (by positivity) (hLip a (hSΩ ha) b (hSΩ hb)))
  have hLpos : 0 < L := by
    by_contra h
    have hL : L = 0 := le_antisymm (not_lt.1 h) hL0
    have := hsepL a ha b hb hab
    rw [hL, zero_mul] at this; linarith
  have hDpos : 0 < D := by
    have h1 := hsepL a ha b hb hab
    have h2 : ‖a - b‖ ≤ D := by
      rw [← dist_eq_norm]; exact dist_le_diam_of_mem hΩ.isBounded (hSΩ ha) (hSΩ hb)
    have h3 : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
    linarith
  set r := ε / L
  have hr : 0 < r := div_pos hε hLpos
  have hsep' : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → r < ‖a - b‖ := fun a ha b hb hne => by
    rw [div_lt_iff₀ hLpos, mul_comm]; exact hsepL a ha b hb hne
  obtain ⟨j, hj1, hj2⟩ := exists_level (4 * Q.R * ‖Q.e‖ / r)
  have hj : 4 * Q.R * ‖Q.e‖ ≤ r * 2 ^ j := by
    rw [div_le_iff₀ hr] at hj1; linarith
  have hc := card_separated_le Q (hSΩ.trans hQ) hsep' hj
  rw [hdQ] at hc
  have hc' : (S.card : ℝ) ≤ (2 * 2 ^ j) ^ d := by
    have : ((2 ^ ((j + 1) * d) : ℕ) : ℝ) = (2 * 2 ^ j) ^ d := by
      push_cast; rw [pow_mul, pow_succ, mul_comm]
    rw [← this]; exact_mod_cast hc
  refine hc'.trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ d
  have hx : 4 * Q.R * ‖Q.e‖ / r = (4 * Q.R * ‖Q.e‖ / D) * (L * D) / ε := by
    simp only [r]; field_simp; ring
  have hm : max 1 (4 * Q.R * ‖Q.e‖ / r) ≤ κΩ * (max (L * D) M / ε) := by
    refine max_le ?_ ?_
    · nlinarith [hratio, hκΩ]
    · rw [hx, mul_div_assoc']
      refine div_le_div_of_nonneg_right ?_ hε.le
      exact mul_le_mul (le_max_right _ _) (le_max_left _ _) (by positivity) (by positivity)
  calc 2 * 2 ^ j ≤ 2 * (2 * max 1 (4 * Q.R * ‖Q.e‖ / r)) := by linarith
    _ ≤ 4 * (κΩ * (max (L * D) M / ε)) := by linarith
    _ = 4 * κΩ * (max (L * D) M / ε) := by ring

end KBO
