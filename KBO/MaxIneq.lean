/-
# Maximal inequalities for bounded, Lipschitz, Hilbert-valued empirical processes

For an i.i.d. sample and a Hilbert-valued family that is bounded and Lipschitz in the parameter
on a parametrised cube, the expected supremum of the deviation of the empirical mean decays at
the parametric rate, uniformly over any subset of the cube (`iid_maximal`). The constant depends
only on the dimension.

Ingredients: the moment bounds of `Moments.lean` and the chaining inequality of
`Chaining.lean`. Working directly with Hilbert-valued processes avoids `U`-statistics here.

Also: `aemeasurable_iSup_ofReal` (measurability of suprema of pathwise-Lipschitz fields) and
`dev_lipschitz` (deviations of Lipschitz families are Lipschitz).
-/
import KBO.Chaining
import KBO.HSEmbed

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace ENNReal NNReal
open MeasureTheory Finset Metric

namespace KBO

section Deviation

variable {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Deviations of a pointwise Lipschitz family are Lipschitz. -/
theorem dev_lipschitz {g g' : Z → F} (hg : Integrable g P) (hg' : Integrable g' P) {c : ℝ}
    (hc : ∀ z, ‖g z - g' z‖ ≤ c) {n : ℕ} (hn : 0 < n) (zz : Fin n → Z) :
    ‖((1 / n : ℝ) • ∑ i, g (zz i) - ∫ x, g x ∂P) - ((1 / n : ℝ) • ∑ i, g' (zz i) - ∫ x, g' x ∂P)‖
      ≤ 2 * c := by
  have e : ((1 / n : ℝ) • ∑ i, g (zz i) - ∫ x, g x ∂P) -
      ((1 / n : ℝ) • ∑ i, g' (zz i) - ∫ x, g' x ∂P) =
      (1 / n : ℝ) • ∑ i, (g (zz i) - g' (zz i)) - ∫ x, (g x - g' x) ∂P := by
    rw [integral_sub hg hg', Finset.sum_sub_distrib, smul_sub]; abel
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h1 := norm_avg_le_of_card (by simp) hn (fun i => g (zz i) - g' (zz i)) (fun i => hc _)
  have h2 : ‖∫ x, (g x - g' x) ∂P‖ ≤ c := by
    simpa using norm_integral_le_of_norm_le_const (μ := P) (Filter.Eventually.of_forall hc)
  linarith

end Deviation

section MomentLintegral

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

theorem lintegral_enorm_pow_le {G' : Type*} [NormedAddCommGroup G'] {Y : α → G'}
    (hY : StronglyMeasurable Y) {C : ℝ} (hC : ∀ a, ‖Y a‖ ≤ C) (q : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hm : ∫ x, (‖Y x‖ ^ 2) ^ q ∂μ ≤ a ^ (2 * q)) :
    ∫⁻ x, ‖Y x‖ₑ ^ ((2 * q : ℕ) : ℝ) ∂μ ≤ ENNReal.ofReal a ^ ((2 * q : ℕ) : ℝ) := by
  have hC0 : ∀ x, 0 ≤ (‖Y x‖ ^ 2) ^ q := fun x => by positivity
  have hint : Integrable (fun x => (‖Y x‖ ^ 2) ^ q) μ :=
    integrable_of_bdd ((hY.norm.pow 2).pow q) (M := (C ^ 2) ^ q) fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hC0 x)]
      exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hC x) 2) q
  have e : ∀ x, ‖Y x‖ₑ ^ ((2 * q : ℕ) : ℝ) = ENNReal.ofReal ((‖Y x‖ ^ 2) ^ q) := fun x => by
    rw [ENNReal.rpow_natCast, ← ofReal_norm_eq_enorm, ← ENNReal.ofReal_pow (norm_nonneg _),
      pow_mul]
  simp only [e]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hC0),
    ENNReal.rpow_natCast, ← ENNReal.ofReal_pow ha]
  exact ENNReal.ofReal_le_ofReal hm

end MomentLintegral

section CubeMaximal

variable {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

noncomputable def momRoot (q : ℕ) : ℝ := momConst q ^ (1 / ((2 * q : ℕ) : ℝ))

theorem momRoot_nonneg (q : ℕ) : 0 ≤ momRoot q := Real.rpow_nonneg (momConst_nonneg q) _

theorem momRoot_pow {q : ℕ} (hq : 0 < q) : momRoot q ^ (2 * q) = momConst q := by
  rw [momRoot, ← Real.rpow_mul_natCast (momConst_nonneg q)]
  have : (1 / ((2 * q : ℕ) : ℝ)) * ((2 * q : ℕ) : ℝ) = 1 := by
    have : ((2 * q : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [this, Real.rpow_one]

/-- Moments of a deviation, in the form required by `chaining`. -/
theorem dev_lintegral_moment {g : Z → G} (hg : StronglyMeasurable g) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z, ‖g z‖ ≤ M) {n : ℕ} (hn : 0 < n) {q : ℕ} (hq : 0 < q) :
    ∫⁻ zz, ‖(1 / n : ℝ) • ∑ i, g (zz i) - ∫ x, g x ∂P‖ₑ ^ ((2 * q : ℕ) : ℝ) ∂iidMeasure P n ≤
      ENNReal.ofReal (momRoot q * (2 * M) / Real.sqrt n) ^ ((2 * q : ℕ) : ℝ) := by
  have hμM : ‖∫ x, g x ∂P‖ ≤ M := by
    simpa using norm_integral_le_of_norm_le_const (μ := P) (Filter.Eventually.of_forall hM)
  have hDm : StronglyMeasurable fun zz : Fin n → Z => (1 / n : ℝ) • ∑ i, g (zz i) - ∫ x, g x ∂P := by
    have hs : StronglyMeasurable (fun z : Fin n → Z => ∑ i, g (z i)) :=
      Finset.stronglyMeasurable_fun_sum _ fun i _ => hg.comp_measurable (measurable_pi_apply i)
    exact (hs.const_smul (1 / n : ℝ)).sub stronglyMeasurable_const
  refine lintegral_enorm_pow_le hDm (C := 2 * M) (fun zz => ?_) q
    (by have := momRoot_nonneg q; positivity) ?_
  · have h1 := norm_avg_le_of_card (by simp) hn (fun i => g (zz i)) (fun i => hM (zz i))
    exact (norm_sub_le _ _).trans (by linarith)
  · refine (iid_dev_moment P hg hM0 hM hn q).trans (le_of_eq ?_)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have e1 : (momRoot q * (2 * M)) ^ (2 * q) = momConst q * ((2 * M) ^ 2) ^ q := by
      rw [mul_pow, momRoot_pow hq, pow_mul]
    have e2 : Real.sqrt n ^ (2 * q) = (n : ℝ) ^ q := by rw [pow_mul, Real.sq_sqrt hn'.le]
    rw [div_pow, e1, e2]

/-- The cube maximal constant (depends only on `d`). -/
noncomputable def cubeK0 (d : ℕ) : ℝ := (((2 : ℝ≥0∞) ^ (1 / ((2 * (d + 1) : ℕ) : ℝ))) ^ d).toReal

noncomputable def cubeK1 (d : ℕ) : ℝ :=
  (((2 : ℝ≥0∞) ^ (1 / ((2 * (d + 1) : ℕ) : ℝ))) ^ (3 * d) *
    (1 - ((2 : ℝ≥0∞) ^ (1 / ((2 * (d + 1) : ℕ) : ℝ))) ^ (2 * d) * 2⁻¹)⁻¹).toReal

/-- The maximal-inequality constant. -/
noncomputable def maxConst (d : ℕ) : ℝ := 6 * momRoot (d + 1) * (cubeK0 d + cubeK1 d)

theorem maxConst_nonneg (d : ℕ) : 0 ≤ maxConst d := by
  have := momRoot_nonneg (d + 1)
  unfold maxConst cubeK0 cubeK1
  positivity

/-- **Maximal inequality on a cube** (Hilbert-valued, i.i.d., bounded and Lipschitz family). -/
theorem iid_maximal_cube {d : ℕ} {R : ℝ} (hR : 0 < R) (g : (Fin d → ℝ) → Z → G)
    (hgm : ∀ θ, StronglyMeasurable (g θ)) {M L : ℝ} (hM0 : 0 ≤ M) (hL0 : 0 ≤ L)
    (hM : ∀ θ, ‖θ‖ ≤ R → ∀ z, ‖g θ z‖ ≤ M)
    (hL : ∀ θ, ‖θ‖ ≤ R → ∀ θ', ‖θ'‖ ≤ R → ∀ z, ‖g θ z - g θ' z‖ ≤ L * ‖θ - θ'‖)
    {n : ℕ} (hn : 0 < n) :
    ∫⁻ zz, ⨆ θ ∈ closedBall (0 : Fin d → ℝ) R,
        ‖(1 / n : ℝ) • ∑ i, g θ (zz i) - ∫ x, g θ x ∂P‖ₑ ∂iidMeasure P n ≤
      ENNReal.ofReal (maxConst d * (M + R * L) / Real.sqrt n) := by
  set q := d + 1
  have hq : 0 < q := Nat.succ_pos d
  set p : ℝ := ((2 * q : ℕ) : ℝ) with hp
  have hqd : (q : ℝ) = d + 1 := by simp [q]
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hp1 : 1 < p := by rw [hp]; push_cast; linarith
  have hp2 : 2 * (d : ℝ) < p := by rw [hp]; push_cast; linarith
  set X : (Fin n → Z) → (Fin d → ℝ) → G :=
    fun zz θ => (1 / n : ℝ) • ∑ i, g θ (zz i) - ∫ x, g θ x ∂P with hX
  -- the moment bounds
  set Dp := momRoot q
  have hDp := momRoot_nonneg q
  have hmeas : ∀ θ, AEStronglyMeasurable (fun zz => X zz θ) (iidMeasure P n) := fun θ => by
    have hs : StronglyMeasurable (fun z : Fin n → Z => ∑ i, g θ (z i)) :=
      Finset.stronglyMeasurable_fun_sum _ fun i _ => (hgm θ).comp_measurable (measurable_pi_apply i)
    exact ((hs.const_smul (1 / n : ℝ)).sub stronglyMeasurable_const).aestronglyMeasurable
  have hint : ∀ θ, ‖θ‖ ≤ R → Integrable (g θ) P := fun θ hθ => integrable_of_bdd (hgm θ) (hM θ hθ)
  have hlip : ∀ zz, ∃ Λ, ∀ θ, ‖θ‖ ≤ R → ∀ θ', ‖θ'‖ ≤ R → ‖X zz θ - X zz θ'‖ ≤ Λ * ‖θ - θ'‖ :=
    fun zz => ⟨2 * L, fun θ hθ θ' hθ' => by
      have := dev_lipschitz P (hint θ hθ) (hint θ' hθ') (hL θ hθ θ' hθ') hn zz
      simp only [hX]; linarith⟩
  have h0 : ∀ θ, ‖θ‖ ≤ R → ∫⁻ zz, ‖X zz θ‖ₑ ^ p ∂iidMeasure P n ≤
      ENNReal.ofReal (Dp * (2 * M) / Real.sqrt n) ^ p := fun θ hθ =>
    dev_lintegral_moment P (hgm θ) hM0 (hM θ hθ) hn hq
  have h1 : ∀ θ, ‖θ‖ ≤ R → ∀ θ', ‖θ'‖ ≤ R → ∫⁻ zz, ‖X zz θ - X zz θ'‖ₑ ^ p ∂iidMeasure P n ≤
      ENNReal.ofReal (Dp * (2 * L) / Real.sqrt n * ‖θ - θ'‖) ^ p := by
    intro θ hθ θ' hθ'
    have e : ∀ zz, X zz θ - X zz θ' =
        (1 / n : ℝ) • ∑ i, (g θ - g θ') (zz i) - ∫ x, (g θ - g θ') x ∂P := fun zz => by
      simp only [hX, Pi.sub_apply]
      rw [integral_sub (hint θ hθ) (hint θ' hθ'), Finset.sum_sub_distrib, smul_sub]; abel
    simp only [e]
    have := dev_lintegral_moment P ((hgm θ).sub (hgm θ')) (M := L * ‖θ - θ'‖) (by positivity)
      (fun z => hL θ hθ θ' hθ' z) hn hq
    refine this.trans (le_of_eq ?_)
    congr 2; ring
  have hch := chaining X hR hp1 hmeas hlip (A := Dp * (2 * M) / Real.sqrt n)
    (B := Dp * (2 * L) / Real.sqrt n) (by positivity) h0 h1
  refine hch.trans ?_
  -- constants
  set c : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (1 / p)
  have hc : c ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)
  have hr := chain_ratio_lt_one (d := d) hp2
  have hK1 : c ^ (3 * d) * (1 - c ^ (2 * d) * 2⁻¹)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top hc)
      (ENNReal.inv_ne_top.2 (tsub_pos_iff_lt.2 hr).ne')
  have e0 : c ^ d = ENNReal.ofReal (cubeK0 d) := (ENNReal.ofReal_toReal (ENNReal.pow_ne_top hc)).symm
  have e1 : c ^ (3 * d) * (1 - c ^ (2 * d) * 2⁻¹)⁻¹ = ENNReal.ofReal (cubeK1 d) :=
    (ENNReal.ofReal_toReal hK1).symm
  rw [e0, e1, ← ENNReal.ofReal_mul (by unfold cubeK0; positivity),
    ← ENNReal.ofReal_mul (by unfold cubeK1; positivity), ← ENNReal.ofReal_add (by
      unfold cubeK0; positivity) (by unfold cubeK1; positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hK0 : 0 ≤ cubeK0 d := by unfold cubeK0; positivity
  have hK1' : 0 ≤ cubeK1 d := by unfold cubeK1; positivity
  have hsn : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  rw [maxConst]
  have hRL : 0 ≤ R * L := by positivity
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  have hinv : 0 ≤ (Real.sqrt n)⁻¹ := inv_nonneg.2 hsn
  have t1 : cubeK0 d * (Dp * (2 * M) * (Real.sqrt n)⁻¹) ≤
      6 * Dp * (cubeK0 d + cubeK1 d) * M * (Real.sqrt n)⁻¹ := by
    have := mul_nonneg (mul_nonneg hDp hK1') (mul_nonneg hM0 hinv)
    nlinarith [mul_nonneg (mul_nonneg hDp hK0) (mul_nonneg hM0 hinv)]
  have t2 : cubeK1 d * (3 * R * (Dp * (2 * L) * (Real.sqrt n)⁻¹)) ≤
      6 * Dp * (cubeK0 d + cubeK1 d) * (R * L) * (Real.sqrt n)⁻¹ := by
    have := mul_nonneg (mul_nonneg hDp hK0) (mul_nonneg hRL hinv)
    nlinarith [mul_nonneg (mul_nonneg hDp hK1') (mul_nonneg hRL hinv)]
  nlinarith [t1, t2]

end CubeMaximal

/-! ### Parametrised cubes in a finite-dimensional space -/

structure ParamCube (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  d : ℕ
  e : (Fin d → ℝ) →L[ℝ] E
  R : ℝ
  hR : 0 < R

namespace ParamCube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Q : ParamCube E)

/-- The underlying set. -/
def set : Set E := Q.e '' closedBall 0 Q.R

theorem isCompact : IsCompact Q.set := (isCompact_closedBall 0 Q.R).image Q.e.continuous

theorem convex : Convex ℝ Q.set := (convex_closedBall 0 Q.R).linear_image Q.e.toLinearMap

theorem exists_superset [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : Bornology.IsBounded Ω) :
    ∃ Q : ParamCube E, Q.d = Module.finrank ℝ E ∧ Ω ⊆ Q.set := by
  obtain ⟨eL, -⟩ : ∃ eL : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] E, True :=
    ⟨(Module.finBasis ℝ E).equivFun.symm.toContinuousLinearEquiv, trivial⟩
  have hb : Bornology.IsBounded (eL.symm '' Ω) :=
    eL.symm.lipschitz.isBounded_image hΩ
  obtain ⟨r, hr⟩ := (isBounded_iff_subset_closedBall 0).1 hb
  refine ⟨⟨Module.finrank ℝ E, eL.toContinuousLinearMap, max r 1, by positivity⟩, rfl,
    fun ω hω => ?_⟩
  refine ⟨eL.symm ω, ?_, eL.apply_symm_apply ω⟩
  exact closedBall_subset_closedBall (le_max_left _ _) (hr ⟨ω, hω, rfl⟩)

end ParamCube

section EMaximal

variable {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]
variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Maximal inequality (Props. F.3–F.4, Hilbert-valued form).** -/
theorem iid_maximal (Q : ParamCube E) {Ω : Set E} (hΩ : Ω ⊆ Q.set) (g : E → Z → G)
    (hgm : ∀ ω, StronglyMeasurable (g ω)) {M L : ℝ} (hM0 : 0 ≤ M) (hL0 : 0 ≤ L)
    (hM : ∀ ω ∈ Q.set, ∀ z, ‖g ω z‖ ≤ M)
    (hL : ∀ ω ∈ Q.set, ∀ ω' ∈ Q.set, ∀ z, ‖g ω z - g ω' z‖ ≤ L * ‖ω - ω'‖)
    {n : ℕ} (hn : 0 < n) :
    ∫⁻ zz, ⨆ ω ∈ Ω, ‖(1 / n : ℝ) • ∑ i, g ω (zz i) - ∫ x, g ω x ∂P‖ₑ ∂iidMeasure P n ≤
      ENNReal.ofReal (maxConst Q.d * (M + Q.R * (‖Q.e‖ * L)) / Real.sqrt n) := by
  have hmem : ∀ θ, ‖θ‖ ≤ Q.R → Q.e θ ∈ Q.set := fun θ hθ =>
    ⟨θ, mem_closedBall_zero_iff.2 hθ, rfl⟩
  have key := iid_maximal_cube P Q.hR (fun θ => g (Q.e θ)) (fun θ => hgm _) hM0
    (mul_nonneg (norm_nonneg _) hL0) (fun θ hθ z => hM _ (hmem θ hθ) z)
    (fun θ hθ θ' hθ' z => by
      refine (hL _ (hmem θ hθ) _ (hmem θ' hθ') z).trans ?_
      rw [← map_sub]
      calc L * ‖Q.e (θ - θ')‖ ≤ L * (‖Q.e‖ * ‖θ - θ'‖) :=
            mul_le_mul_of_nonneg_left (Q.e.le_opNorm _) hL0
        _ = ‖Q.e‖ * L * ‖θ - θ'‖ := by ring) hn
  refine le_trans (lintegral_mono fun zz => ?_) key
  refine iSup₂_le fun ω hω => ?_
  obtain ⟨θ, hθ, rfl⟩ := hΩ hω
  exact le_iSup₂_of_le (f := fun θ _ => ‖(1 / n : ℝ) • ∑ i, g (Q.e θ) (zz i) -
    ∫ x, g (Q.e θ) x ∂P‖ₑ) θ hθ le_rfl

end EMaximal

/-! ### Measurability of suprema -/

theorem aemeasurable_iSup_ofReal {S : Type*} [MeasurableSpace S] {μ : Measure S} {Θ : Type*}
    [PseudoMetricSpace Θ] [SecondCountableTopology Θ] {Ω : Set Θ}
    {f : S → Θ → ℝ} (hm : ∀ θ, AEMeasurable (fun s => f s θ) μ)
    (hlip : ∀ s, ∃ Λ, ∀ θ ∈ Ω, ∀ θ' ∈ Ω, |f s θ - f s θ'| ≤ Λ * dist θ θ') :
    AEMeasurable (fun s => ⨆ θ ∈ Ω, ENNReal.ofReal (f s θ)) μ := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense Ω
  haveI : Countable D := hDc.to_subtype
  have heq : ∀ s, (⨆ θ ∈ Ω, ENNReal.ofReal (f s θ)) = ⨆ x : D, ENNReal.ofReal (f s (x : Ω)) := by
    intro s
    refine le_antisymm (iSup₂_le fun θ hθ => ?_) (iSup_le fun x => le_iSup₂_of_le
      (f := fun θ _ => ENNReal.ofReal (f s θ)) _ (x : Ω).2 le_rfl)
    obtain ⟨Λ, hΛ⟩ := hlip s
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : (0 : ℝ) < ε := hε
    obtain ⟨x, hxD, hx⟩ := hDd.exists_dist_lt ⟨θ, hθ⟩ (ε := ε / (max Λ 0 + 1)) (by positivity)
    have hfx : f s θ ≤ f s (x : Θ) + ε := by
      have h1 := hΛ θ hθ x x.2
      have h2 : dist θ (x : Θ) < ε / (max Λ 0 + 1) := hx
      have h3 : Λ * dist θ (x : Θ) ≤ max Λ 0 * (ε / (max Λ 0 + 1)) := by
        calc Λ * dist θ (x : Θ) ≤ max Λ 0 * dist θ (x : Θ) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg
          _ ≤ max Λ 0 * (ε / (max Λ 0 + 1)) :=
              mul_le_mul_of_nonneg_left h2.le (le_max_right _ _)
      have h4 : max Λ 0 * (ε / (max Λ 0 + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [le_max_right Λ 0]
      linarith [(abs_le.1 h1).2]
    calc ENNReal.ofReal (f s θ) ≤ ENNReal.ofReal (f s (x : Θ)) + ENNReal.ofReal ε :=
          (ENNReal.ofReal_le_ofReal hfx).trans ENNReal.ofReal_add_le
      _ ≤ (⨆ x : D, ENNReal.ofReal (f s (x : Ω))) + ε := by
          rw [ENNReal.ofReal_coe_nnreal]
          gcongr
          exact le_iSup (fun x : D => ENNReal.ofReal (f s (x : Ω))) ⟨x, hxD⟩
  simp only [heq]
  exact AEMeasurable.iSup fun x => (hm _).ennreal_ofReal

end KBO
