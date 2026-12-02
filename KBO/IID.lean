/-
# I.i.d. sampling: a variance identity and parametric rates for means

The sample is modelled as a point drawn from the product measure (`iidMeasure`). Main results:

* `iid_pair_law`: two distinct coordinates are independent;
* `iid_variance_identity`: the variance identity for i.i.d. Hilbert-valued variables;
* `iid_mean_dev_le`: the parametric rate for the deviation of an empirical mean of bounded
  Hilbert-valued variables;
* `iid_op_mean_dev_le`: the same rate for operator-valued variables with bounded
  Hilbert–Schmidt norm (via `HilbertSchmidt.lean`).
-/
import KBO.HilbertSchmidt
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.Prod

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace ENNReal
open MeasureTheory ProbabilityTheory Finset

namespace KBO

variable {Z : Type*} [MeasurableSpace Z] (P : Measure Z) [IsProbabilityMeasure P]

/-- The i.i.d. sample measure. -/
noncomputable abbrev iidMeasure (n : ℕ) : Measure (Fin n → Z) := Measure.pi fun _ => P

/-- Two distinct coordinates of an i.i.d. sample are independent. -/
theorem iid_pair_law {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    (iidMeasure P n).map (fun z => (z i, z j)) = P.prod P := by
  have hind := iIndepFun_pi (μ := fun _ : Fin n => P) (X := fun _ => (id : Z → Z))
    (fun _ => aemeasurable_id)
  have h2 : IndepFun (fun z : Fin n → Z => z i) (fun z => z j) (iidMeasure P n) :=
    hind.indepFun hij
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable).1 h2]
  rw [(measurePreserving_eval (fun _ : Fin n => P) i).map_eq,
    (measurePreserving_eval (fun _ : Fin n => P) j).map_eq]

theorem iid_integral_pair {n : ℕ} {i j : Fin n} (hij : i ≠ j) {F : Z × Z → ℝ}
    (hF : StronglyMeasurable F) :
    ∫ z, F (z i, z j) ∂iidMeasure P n = ∫ p, F p ∂P.prod P := by
  rw [← iid_pair_law P hij, integral_map]
  · exact ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable
  · exact hF.aestronglyMeasurable

theorem iid_integral_single {n : ℕ} (i : Fin n) {F : Z → ℝ} (hF : StronglyMeasurable F) :
    ∫ z, F (z i) ∂iidMeasure P n = ∫ x, F x ∂P := by
  have hmp : MeasurePreserving (fun z : Fin n → Z => z i) (iidMeasure P n) P :=
    measurePreserving_eval (fun _ : Fin n => P) i
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact hF.aestronglyMeasurable)]

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]

theorem integrable_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {G' : Type*} [NormedAddCommGroup G'] {f : α → G'} (hf : StronglyMeasurable f) {M : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M (Filter.Eventually.of_forall hM)

/-- **Variance identity** ( for i.i.d. Hilbert-space valued random variables). -/
theorem iid_variance_identity {g : Z → G} (hg : StronglyMeasurable g) {M : ℝ} (hM : ∀ z, ‖g z‖ ≤ M)
    {n : ℕ} (hn : 0 < n) :
    ∫ z, ‖(1 / n : ℝ) • ∑ i, g (z i) - ∫ x, g x ∂P‖ ^ 2 ∂iidMeasure P n
      = (1 / n : ℝ) * (∫ x, ‖g x‖ ^ 2 ∂P - ‖∫ x, g x ∂P‖ ^ 2) := by
  set μ0 := ∫ x, g x ∂P with hμ0
  set f : Z → G := fun x => g x - μ0 with hf_def
  have hfm : StronglyMeasurable f := hg.sub stronglyMeasurable_const
  have hμM : ‖μ0‖ ≤ M := by
    have := norm_integral_le_of_norm_le_const (μ := P) (Filter.Eventually.of_forall hM)
    simpa using this
  have hfM : ∀ x, ‖f x‖ ≤ 2 * M := fun x => by
    have := norm_sub_le (g x) μ0; linarith [hM x]
  have hgi : Integrable g P := integrable_of_bdd hg hM
  have hfi : Integrable f P := integrable_of_bdd hfm hfM
  have hf0 : ∫ x, f x ∂P = 0 := by
    rw [hf_def]; simp only
    rw [integral_sub hgi (integrable_const _)]
    simp [hμ0]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  -- rewrite the deviation as an average of centred variables
  have hdev : ∀ z : Fin n → Z,
      (1 / n : ℝ) • ∑ i, g (z i) - μ0 = (1 / n : ℝ) • ∑ i, f (z i) := by
    intro z
    simp only [hf_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_sub]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    field_simp
  have hexp : ∀ z : Fin n → Z, ‖(1 / n : ℝ) • ∑ i, f (z i)‖ ^ 2
      = (1 / n : ℝ) ^ 2 * ∑ i, ∑ j, ⟪f (z i), f (z j)⟫ := by
    intro z
    rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right,
      sum_inner]
    simp only [inner_sum]
    ring
  -- integrability of the pair terms
  have hpm : ∀ i j : Fin n, StronglyMeasurable (fun z : Fin n → Z => ⟪f (z i), f (z j)⟫) :=
    fun i j => (hfm.comp_measurable (measurable_pi_apply i)).inner
      (hfm.comp_measurable (measurable_pi_apply j))
  have hpi : ∀ i j : Fin n, Integrable (fun z : Fin n → Z => ⟪f (z i), f (z j)⟫)
      (iidMeasure P n) := fun i j =>
    integrable_of_bdd (hpm i j) (M := 2 * M * (2 * M)) fun z => by
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      exact mul_le_mul (hfM _) (hfM _) (norm_nonneg _) (by linarith [hfM (z i), norm_nonneg (f (z i))])
  -- the integral of each pair term
  have hpair : ∀ i j : Fin n, ∫ z, ⟪f (z i), f (z j)⟫ ∂iidMeasure P n
      = if i = j then ∫ x, ‖f x‖ ^ 2 ∂P else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      have := iid_integral_single P i (F := fun x => ‖f x‖ ^ 2) (hfm.norm.pow 2)
      simpa [real_inner_self_eq_norm_sq] using this
    · have hF : StronglyMeasurable (fun p : Z × Z => ⟪f p.1, f p.2⟫) :=
        (hfm.comp_measurable measurable_fst).inner (hfm.comp_measurable measurable_snd)
      rw [iid_integral_pair P hij hF]
      have hFi : Integrable (fun p : Z × Z => ⟪f p.1, f p.2⟫) (P.prod P) :=
        integrable_of_bdd hF (M := 2 * M * (2 * M)) fun p => by
          rw [Real.norm_eq_abs]
          refine (abs_real_inner_le_norm _ _).trans ?_
          exact mul_le_mul (hfM _) (hfM _) (norm_nonneg _)
            (by linarith [hfM p.1, norm_nonneg (f p.1)])
      rw [MeasureTheory.integral_prod _ hFi]
      simp only
      have : ∀ x, ∫ y, ⟪f x, f y⟫ ∂P = 0 := fun x => by
        rw [integral_inner hfi, hf0, inner_zero_right]
      simp [this]
  calc ∫ z, ‖(1 / n : ℝ) • ∑ i, g (z i) - μ0‖ ^ 2 ∂iidMeasure P n
      = ∫ z, (1 / n : ℝ) ^ 2 * ∑ i, ∑ j, ⟪f (z i), f (z j)⟫ ∂iidMeasure P n := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        simp only [hdev, hexp]
    _ = (1 / n : ℝ) ^ 2 * ∑ i, ∑ j, ∫ z, ⟪f (z i), f (z j)⟫ ∂iidMeasure P n := by
        rw [integral_const_mul, integral_finset_sum _ (fun i _ => integrable_finset_sum _
          (fun j _ => hpi i j))]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [integral_finset_sum _ (fun j _ => hpi i j)]
    _ = (1 / n : ℝ) ^ 2 * (n * ∫ x, ‖f x‖ ^ 2 ∂P) := by
        simp only [hpair, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (1 / n : ℝ) * (∫ x, ‖g x‖ ^ 2 ∂P - ‖μ0‖ ^ 2) := by
        have hvar : ∫ x, ‖f x‖ ^ 2 ∂P = ∫ x, ‖g x‖ ^ 2 ∂P - ‖μ0‖ ^ 2 := by
          have hexp2 : ∀ x, ‖f x‖ ^ 2 = ‖g x‖ ^ 2 - 2 * ⟪μ0, g x⟫ + ‖μ0‖ ^ 2 := fun x => by
            simp only [hf_def]
            rw [norm_sub_sq_real, real_inner_comm]
          simp only [hexp2]
          have hg2 : Integrable (fun x => ‖g x‖ ^ 2) P :=
            integrable_of_bdd (hg.norm.pow 2) (M := M ^ 2) fun x => by
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              exact pow_le_pow_left₀ (norm_nonneg _) (hM x) 2
          have hgi2 : Integrable (fun x => 2 * ⟪μ0, g x⟫) P :=
            (hgi.const_inner μ0).const_mul 2
          have h1 : Integrable (fun x => ‖g x‖ ^ 2 - 2 * ⟪μ0, g x⟫) P := hg2.sub hgi2
          rw [integral_add h1 (integrable_const _), integral_sub hg2 hgi2,
            integral_const_mul, integral_inner hgi, real_inner_self_eq_norm_sq]
          simp
          ring
        rw [hvar]
        field_simp
        ring

theorem integral_le_sqrt_of_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) {c : ℝ} (hc : ∫ x, f x ^ 2 ∂μ ≤ c) :
    ∫ x, f x ∂μ ≤ Real.sqrt c := by
  have hJ : (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ :=
    (Even.convexOn_pow (𝕜 := ℝ) even_two).map_integral_le (continuous_pow 2).continuousOn
      isClosed_univ (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hf hf2
  exact (le_abs_self _).trans (Real.abs_le_sqrt (hJ.trans hc))

theorem sqrt_sq_div {M : ℝ} (hM0 : 0 ≤ M) (n : ℕ) :
    Real.sqrt (M ^ 2 / n) = M / Real.sqrt n := by
  rw [Real.sqrt_div (sq_nonneg M), Real.sqrt_sq hM0]

theorem norm_avg_le_of_card {ι' : Type*} [Fintype ι'] {E' : Type*} [SeminormedAddCommGroup E']
    [NormedSpace ℝ E'] {n : ℕ} (hn : Fintype.card ι' = n) (hn0 : 0 < n) (v : ι' → E') {M : ℝ}
    (hM : ∀ i, ‖v i‖ ≤ M) : ‖(1 / n : ℝ) • ∑ i, v i‖ ≤ M := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have h1 : ‖∑ i, v i‖ ≤ n * M := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ i, ‖v i‖ ≤ ∑ _i : ι', M := Finset.sum_le_sum fun i _ => hM i
      _ = n * M := by simp [hn]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  calc 1 / (n : ℝ) * ‖∑ i, v i‖ ≤ 1 / n * (n * M) := by gcongr
    _ = M := by field_simp

/-- **Parametric rate for i.i.d. Hilbert-valued means.** -/
theorem iid_mean_dev_le {g : Z → G} (hg : StronglyMeasurable g) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z, ‖g z‖ ≤ M) {n : ℕ} (hn : 0 < n) :
    Integrable (fun z => ‖(1 / n : ℝ) • ∑ i, g (z i) - ∫ x, g x ∂P‖) (iidMeasure P n) ∧
    ∫ z, ‖(1 / n : ℝ) • ∑ i, g (z i) - ∫ x, g x ∂P‖ ∂iidMeasure P n ≤ M / Real.sqrt n := by
  set D : (Fin n → Z) → G := fun z => (1 / n : ℝ) • ∑ i, g (z i) - ∫ x, g x ∂P with hD
  have hDm : StronglyMeasurable D :=
    (Finset.stronglyMeasurable_fun_sum _ fun i _ => hg.comp_measurable (measurable_pi_apply i)).const_smul
      _ |>.sub stronglyMeasurable_const
  have hμM : ‖∫ x, g x ∂P‖ ≤ M := by
    simpa using norm_integral_le_of_norm_le_const (μ := P) (Filter.Eventually.of_forall hM)
  have hDM : ∀ z, ‖D z‖ ≤ 2 * M := fun z => by
    have h1 := norm_avg_le_of_card (by simp) hn (fun i => g (z i)) (fun i => hM (z i))
    have := norm_sub_le ((1 / n : ℝ) • ∑ i, g (z i)) (∫ x, g x ∂P)
    simp only [hD]; linarith
  have hi1 : Integrable (fun z => ‖D z‖) (iidMeasure P n) :=
    integrable_of_bdd hDm.norm (M := 2 * M) fun z => by simpa using hDM z
  have hi2 : Integrable (fun z => ‖D z‖ ^ 2) (iidMeasure P n) :=
    integrable_of_bdd (hDm.norm.pow 2) (M := (2 * M) ^ 2) fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hDM z) 2
  refine ⟨hi1, ?_⟩
  rw [← sqrt_sq_div hM0 n]
  refine integral_le_sqrt_of_sq_le hi1 hi2 ?_
  rw [iid_variance_identity P hg hM hn]
  have hg2 : ∫ x, ‖g x‖ ^ 2 ∂P ≤ M ^ 2 := by
    have := norm_integral_le_of_norm_le_const (μ := P) (f := fun x => ‖g x‖ ^ 2) (C := M ^ 2)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hM x) 2)
    simp only [measureReal_univ_eq_one, mul_one, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  calc 1 / (n : ℝ) * (∫ x, ‖g x‖ ^ 2 ∂P - ‖∫ x, g x ∂P‖ ^ 2) ≤ 1 / n * M ^ 2 := by
        gcongr; nlinarith [sq_nonneg ‖∫ x, g x ∂P‖]
    _ = M ^ 2 / n := by ring

/-- **Parametric rate for i.i.d. operator-valued means with bounded Hilbert–Schmidt norm.** -/
theorem iid_op_mean_dev_le {ι V : Type*} [Countable ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] (b : HilbertBasis ι ℝ V) {A : Z → V →L[ℝ] G}
    (hA : StronglyMeasurable A) {M : ℝ} (hM0 : 0 ≤ M)
    (hHS : ∀ z, ∑' k, ENNReal.ofReal (‖A z (b k)‖ ^ 2) ≤ ENNReal.ofReal (M ^ 2))
    {n : ℕ} (hn : 0 < n) :
    Integrable (fun z => ‖(1 / n : ℝ) • ∑ i, A (z i) - ∫ x, A x ∂P‖) (iidMeasure P n) ∧
    ∫ z, ‖(1 / n : ℝ) • ∑ i, A (z i) - ∫ x, A x ∂P‖ ∂iidMeasure P n ≤ M / Real.sqrt n := by
  have hAM : ∀ z, ‖A z‖ ≤ M := fun z => by
    have h := (ofReal_opNorm_sq_le_hs b (A z)).trans (hHS z)
    rw [ENNReal.ofReal_le_ofReal_iff (sq_nonneg M)] at h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hM0 two_ne_zero).1 h
  have hAi : Integrable A P := integrable_of_bdd hA hAM
  set D : (Fin n → Z) → V →L[ℝ] G := fun z => (1 / n : ℝ) • ∑ i, A (z i) - ∫ x, A x ∂P with hD
  have hDm : StronglyMeasurable D := by
    have hs : StronglyMeasurable (fun z : Fin n → Z => ∑ i, A (z i)) :=
      Finset.stronglyMeasurable_fun_sum _ fun i _ => hA.comp_measurable (measurable_pi_apply i)
    exact (hs.const_smul (1 / n : ℝ)).sub stronglyMeasurable_const
  have hμM : ‖∫ x, A x ∂P‖ ≤ M := by
    simpa using norm_integral_le_of_norm_le_const (μ := P) (Filter.Eventually.of_forall hAM)
  have hDM : ∀ z, ‖D z‖ ≤ 2 * M := fun z => by
    have h1 := norm_avg_le_of_card (by simp) hn (fun i => A (z i)) (fun i => hAM (z i))
    have := norm_sub_le ((1 / n : ℝ) • ∑ i, A (z i)) (∫ x, A x ∂P)
    simp only [hD]; linarith
  have hi1 : Integrable (fun z => ‖D z‖) (iidMeasure P n) :=
    integrable_of_bdd hDm.norm (M := 2 * M) fun z => by simpa using hDM z
  have hi2 : Integrable (fun z => ‖D z‖ ^ 2) (iidMeasure P n) :=
    integrable_of_bdd (hDm.norm.pow 2) (M := (2 * M) ^ 2) fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hDM z) 2
  refine ⟨hi1, ?_⟩
  rw [← sqrt_sq_div hM0 n]
  refine integral_le_sqrt_of_sq_le hi1 hi2 ?_
  -- columns
  set gk : ι → Z → G := fun k x => A x (b k) with hgk
  have hgkm : ∀ k, StronglyMeasurable (gk k) := fun k =>
    (ContinuousLinearMap.apply ℝ G (b k)).continuous.comp_stronglyMeasurable hA
  have hbk : ∀ k, ‖b k‖ = 1 := fun k => b.orthonormal.1 k
  have hgkM : ∀ k x, ‖gk k x‖ ≤ M := fun k x => by
    simpa [hgk, hbk] using (A x).le_opNorm (b k) |>.trans (by rw [hbk, mul_one]; exact hAM x)
  have hDk : ∀ k z, D z (b k) = (1 / n : ℝ) • ∑ i, gk k (z i) - ∫ x, gk k x ∂P := fun k z => by
    simp only [hD, hgk, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.integral_apply hAi]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcol : ∀ k, ∫⁻ z, ENNReal.ofReal (‖D z (b k)‖ ^ 2) ∂iidMeasure P n
      ≤ ENNReal.ofReal (1 / n) * ∫⁻ x, ENNReal.ofReal (‖gk k x‖ ^ 2) ∂P := by
    intro k
    have hgk2 : Integrable (fun x => ‖gk k x‖ ^ 2) P :=
      integrable_of_bdd ((hgkm k).norm.pow 2) (M := M ^ 2) fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hgkM k x) 2
    have hDk2 : Integrable (fun z => ‖D z (b k)‖ ^ 2) (iidMeasure P n) :=
      integrable_of_bdd (((ContinuousLinearMap.apply ℝ G (b k)).continuous.comp_stronglyMeasurable
        hDm).norm.pow 2) (M := (2 * M) ^ 2) fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          exact ((D z).le_opNorm (b k)).trans (by rw [hbk, mul_one]; exact hDM z)
    rw [← ofReal_integral_eq_lintegral_ofReal hDk2 (Filter.Eventually.of_forall fun _ => by
        positivity),
      ← ofReal_integral_eq_lintegral_ofReal hgk2 (Filter.Eventually.of_forall fun _ => by
        positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [hDk]
    rw [iid_variance_identity P (hgkm k) (hgkM k) hn]
    gcongr
    nlinarith [sq_nonneg ‖∫ x, gk k x ∂P‖]
  have hkey : ENNReal.ofReal (∫ z, ‖D z‖ ^ 2 ∂iidMeasure P n) ≤ ENNReal.ofReal (M ^ 2 / n) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi2 (Filter.Eventually.of_forall fun _ => by
      positivity)]
    calc ∫⁻ z, ENNReal.ofReal (‖D z‖ ^ 2) ∂iidMeasure P n
        ≤ ∫⁻ z, ∑' k, ENNReal.ofReal (‖D z (b k)‖ ^ 2) ∂iidMeasure P n :=
          lintegral_mono fun z => ofReal_opNorm_sq_le_hs b (D z)
      _ = ∑' k, ∫⁻ z, ENNReal.ofReal (‖D z (b k)‖ ^ 2) ∂iidMeasure P n :=
          lintegral_tsum fun k => (((ContinuousLinearMap.apply ℝ G (b k)).continuous.comp_stronglyMeasurable
            hDm).norm.pow 2).measurable.ennreal_ofReal.aemeasurable
      _ ≤ ∑' k, ENNReal.ofReal (1 / n) * ∫⁻ x, ENNReal.ofReal (‖gk k x‖ ^ 2) ∂P :=
          ENNReal.tsum_le_tsum hcol
      _ = ENNReal.ofReal (1 / n) * ∫⁻ x, ∑' k, ENNReal.ofReal (‖gk k x‖ ^ 2) ∂P := by
          rw [ENNReal.tsum_mul_left]
          congr 1
          exact (lintegral_tsum fun k =>
            ((hgkm k).norm.pow 2).measurable.ennreal_ofReal.aemeasurable).symm
      _ ≤ ENNReal.ofReal (1 / n) * ∫⁻ _x, ENNReal.ofReal (M ^ 2) ∂P := by
          gcongr with x; exact hHS x
      _ = ENNReal.ofReal (M ^ 2 / n) := by
          rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hkey

end KBO
