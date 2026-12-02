/-
# Corollary 4.2 for the concrete kernel bilevel problem, with no extra hypotheses

Under the coercivity assumption on the outer loss of Corollary 4.2, `PopulationKBO.cor_4_2`
constructs a compact ball containing the starting point, the constants of Theorem 4.1 on it, a
maximal step size and an optimization constant, all independent of the samples. For every
admissible step size and every sampling scheme satisfying the maximal inequalities E.5–E.6,
gradient descent on the empirical value function satisfies the two bounds of Corollary 4.2
(on the minimum and on the limit superior of the population gradient norms).

All a-priori facts used in the paper's proof are proved here: the iterates stay in the ball
(`GDSetup.mem_and_le`, closing the gap in the paper's argument), the empirical gradient is
Lipschitz on an enlargement of the ball with a deterministic constant
(`gradPlugin_comp_lipschitz`, from Propositions D.1, D.2 and Assumption (D)), and the empirical
gradient and value function are bounded.
-/
import KBO.GradLipschitz
import KBO.APriori
import Mathlib.Analysis.InnerProductSpace.Dual

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace ENNReal
open MeasureTheory Filter Topology ContinuousLinearMap Metric Finset

universe u

namespace KBO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gdIter (G : E → E) (ω₀ : E) (η : ℝ) : ℕ → E
  | 0 => ω₀
  | k + 1 => gdIter G ω₀ η k - η • G (gdIter G ω₀ η k)

section Dual

variable [CompleteSpace E]

theorem innerSL_toDual_symm (f : E →L[ℝ] ℝ) :
    innerSL ℝ ((InnerProductSpace.toDual ℝ E).symm f) = f := by
  ext x; simp [InnerProductSpace.toDual_symm_apply]

theorem norm_toDual_symm_sub (f g : E →L[ℝ] ℝ) :
    ‖(InnerProductSpace.toDual ℝ E).symm f - (InnerProductSpace.toDual ℝ E).symm g‖ = ‖f - g‖ := by
  rw [← map_sub, LinearIsometryEquiv.norm_map]

theorem norm_toDual_symm (f : E →L[ℝ] ℝ) :
    ‖(InnerProductSpace.toDual ℝ E).symm f‖ = ‖f‖ := LinearIsometryEquiv.norm_map _ _

end Dual

theorem cor_4_2_core {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {Ω Sset : Set E} (Fhat : S → E → ℝ) (Ghat : S → E → E) (gradF : E → E) (ω : S → ℕ → E)
    {η L D Gmax : ℝ} (finf : S → ℝ)
    (hgd : ∀ s, GDSetup (Fhat s) (Ghat s) (ω s) η L (finf s) Gmax Ω Sset)
    (hD : ∀ s, Fhat s (ω s 0) - finf s ≤ D) (t : ℕ) :
    (∫⁻ s, ENNReal.ofReal (GDData.minGrad gradF (ω s) t) ∂μ ≤
      ENNReal.ofReal (Real.sqrt (2 * D / η) / Real.sqrt (t + 1)) +
        expSup μ Ω (fun s θ => ‖gradF θ - Ghat s θ‖)) ∧
    (∫⁻ s, Filter.limsup (fun k => ENNReal.ofReal ‖gradF (ω s k)‖) Filter.atTop ∂μ ≤
      expSup μ Ω (fun s θ => ‖gradF θ - Ghat s θ‖)) := by
  constructor
  · set c := ENNReal.ofReal (Real.sqrt (2 * D / η) / Real.sqrt (t + 1))
    have hpt : ∀ s, ENNReal.ofReal (GDData.minGrad gradF (ω s) t) ≤
        c + ⨆ θ ∈ Ω, ENNReal.ofReal ‖gradF θ - Ghat s θ‖ := by
      intro s
      have hdat := (hgd s).toGDData
      have hη := hdat.eta_pos
      have hΩ : ∀ k, ω s k ∈ Ω := fun k => ((hgd s).mem_and_le k).1
      obtain ⟨i, hi, hieq⟩ := exists_mem_eq_inf' (s := range (t + 1)) nonempty_range_succ
        (fun i => ‖Ghat s (ω s i)‖)
      have h1 : GDData.minGrad gradF (ω s) t ≤ ‖gradF (ω s i)‖ :=
        GDData.minGrad_le t (mem_range_succ_iff.1 hi)
      have h2 : ‖gradF (ω s i)‖ ≤ ‖Ghat s (ω s i)‖ + ‖gradF (ω s i) - Ghat s (ω s i)‖ := by
        calc ‖gradF (ω s i)‖ = ‖Ghat s (ω s i) + (gradF (ω s i) - Ghat s (ω s i))‖ := by
              congr 1; abel
          _ ≤ _ := norm_add_le _ _
      have h3 : ‖Ghat s (ω s i)‖ ≤ Real.sqrt (2 * D / η) / Real.sqrt (t + 1) := by
        rw [← hieq]
        refine (hdat.minGrad_le_rate t).trans ?_
        gcongr
        linarith [hD s]
      calc ENNReal.ofReal (GDData.minGrad gradF (ω s) t)
          ≤ ENNReal.ofReal (‖Ghat s (ω s i)‖ + ‖gradF (ω s i) - Ghat s (ω s i)‖) :=
            ENNReal.ofReal_le_ofReal (h1.trans h2)
        _ ≤ ENNReal.ofReal ‖Ghat s (ω s i)‖ + ENNReal.ofReal ‖gradF (ω s i) - Ghat s (ω s i)‖ :=
            ENNReal.ofReal_add_le
        _ ≤ _ := by
            gcongr
            · exact ENNReal.ofReal_le_ofReal h3
            · exact le_iSup₂ (f := fun θ _ => ENNReal.ofReal ‖gradF θ - Ghat s θ‖) (ω s i) (hΩ i)
    calc _ ≤ ∫⁻ s, c + ⨆ θ ∈ Ω, ENNReal.ofReal ‖gradF θ - Ghat s θ‖ ∂μ := lintegral_mono hpt
      _ = c + expSup μ Ω (fun s θ => ‖gradF θ - Ghat s θ‖) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]; rfl
  · exact lintegral_mono fun s => (hgd s).toGDData.population_limsup_le
      (fun k => ((hgd s).mem_and_le k).1)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X Y : Type*} [MeasurableSpace X]
variable [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y]

namespace EmpiricalKBO

variable (K : EmpiricalKBO E H X Y)

/-- A pointwise lower bound on the outer loss passes to the empirical outer objective. -/
theorem Lout_ge_of (hm : 0 < K.m) {g : E → ℝ} (hg : ∀ ω v y, g ω ≤ K.ℓout.f ω v y)
    (ω : E) (h : H) : g ω ≤ K.Lout (ω, h) := by
  have hs : ∑ _j : Fin K.m, g ω ≤ ∑ j, K.ℓout.f ω ⟪K.φ (K.z' j).1, h⟫ (K.z' j).2 :=
    Finset.sum_le_sum fun j _ => hg _ _ _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have hm' : (0 : ℝ) < K.m := by exact_mod_cast hm
  simp only [Lout]
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hm']
  linarith

end EmpiricalKBO

namespace PopulationKBO

variable (K : PopulationKBO E H X Y) [ProperSpace E] [CompleteSpace H]
variable (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y))

noncomputable def gradVec (ω : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm (K.gradPop ω (K.hstar hconv ω) (K.astar hconv ω))

noncomputable def gradVecHat {n m : ℕ} (zz : Fin n → X × Y) (zz' : Fin m → X × Y) (ω : E) : E :=
  (InnerProductSpace.toDual ℝ E).symm ((K.emp zz zz').gradPlugin ω ((K.emp zz zz').hhat hconv ω)
    ((K.emp zz zz').ahat hconv ω))

/-- **Corollary 4.2 for the concrete kernel bilevel problem.** -/
theorem cor_4_2 (hκ0 : 0 ≤ K.κ) {c C0 : ℝ} (hc : 0 < c)
    (hcoer : ∀ ω v y, c * ‖ω‖ ^ 2 - C0 ≤ K.ℓout.f ω v y) (ω₀ : E) :
    ∃ (Ω : Set E) (Cin Cout η₀ D : ℝ), IsCompact Ω ∧ ω₀ ∈ Ω ∧ 0 < η₀ ∧ 0 ≤ Cin ∧ 0 ≤ Cout ∧
    ∀ η, 0 < η → η ≤ η₀ →
    ∀ (S : Type u) [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ] (n m : ℕ),
      0 < m → ∀ (z : S → Fin n → X × Y) (z' : S → Fin m → X × Y) (Rout Rin : ℝ),
      MaximalInequalities μ Ω (K.errorTerms hconv z z') Rout Rin m n →
      SupMeasurable μ Ω (K.errorTerms hconv z z') →
      ∀ t : ℕ,
      (∫⁻ s, ENNReal.ofReal (GDData.minGrad (K.gradVec hconv)
          (gdIter (K.gradVecHat hconv (z s) (z' s)) ω₀ η) t) ∂μ ≤
        ENNReal.ofReal (Real.sqrt (2 * D / η) / Real.sqrt (t + 1)) +
        (ENNReal.ofReal (Rout / Real.sqrt m) + ENNReal.ofReal (Cin / K.lam) *
            ENNReal.ofReal (Rout / Real.sqrt m)
          + ENNReal.ofReal (Cout * Cin / K.lam ^ 2) * ENNReal.ofReal (Rin / Real.sqrt n)
          + ENNReal.ofReal (Cout / K.lam) * ENNReal.ofReal (Rin / Real.sqrt n)
          + ENNReal.ofReal (Cout / K.lam * (1 + 2 * Cin / K.lam + Cin ^ 2 / K.lam ^ 2)) *
            ENNReal.ofReal (Rin / Real.sqrt n))) ∧
      (∫⁻ s, Filter.limsup (fun k => ENNReal.ofReal ‖K.gradVec hconv
          (gdIter (K.gradVecHat hconv (z s) (z' s)) ω₀ η k)‖) Filter.atTop ∂μ ≤
        ENNReal.ofReal (Rout / Real.sqrt m) + ENNReal.ofReal (Cin / K.lam) *
            ENNReal.ofReal (Rout / Real.sqrt m)
          + ENNReal.ofReal (Cout * Cin / K.lam ^ 2) * ENNReal.ofReal (Rin / Real.sqrt n)
          + ENNReal.ofReal (Cout / K.lam) * ENNReal.ofReal (Rin / Real.sqrt n)
          + ENNReal.ofReal (Cout / K.lam * (1 + 2 * Cin / K.lam + Cin ^ 2 / K.lam ^ 2)) *
            ENNReal.ofReal (Rin / Real.sqrt n)) := by
  have hlam := K.lam_pos
  have hsκ : 0 ≤ Real.sqrt K.κ := Real.sqrt_nonneg _
  -- the ball `Ω` containing the sublevel set
  obtain ⟨B₀, hB₀0, hB₀⟩ := exists_bound_on (G := ℝ) K.ℓin.cont_dv (isCompact_singleton (x := ω₀)) 0
  obtain ⟨lbar, hlbar0, hlbar⟩ := exists_bound_on (G := ℝ) K.ℓout.cont_f
    (isCompact_singleton (x := ω₀)) (B₀ * K.κ / K.lam)
  obtain ⟨r, hr⟩ : ∃ r, r = max (Real.sqrt ((lbar + C0) / c)) ‖ω₀‖ := ⟨_, rfl⟩
  have hΩc : IsCompact (closedBall (0 : E) r) := isCompact_closedBall _ _
  have hω₀ : ω₀ ∈ closedBall (0 : E) r := by
    rw [mem_closedBall, dist_zero_right, hr]; exact le_max_right _ _
  -- Theorem 4.1 on `Ω`
  obtain ⟨Cin, Cout, hCin0, hCout0, hThm⟩ := K.thm_4_1 hconv hκ0 hΩc
  -- bounds on `Ω` (for `G_max`)
  obtain ⟨BΩ, hBΩ0, hBΩ⟩ := exists_bound_on (G := ℝ) K.ℓin.cont_dv hΩc 0
  obtain ⟨MoutΩ, hMoutΩ0, hMoutΩ⟩ := exists_bound_on (G := ℝ) K.ℓout.cont_dv hΩc
    (BΩ * K.κ / K.lam)
  obtain ⟨MωΩ, hMωΩ0, hMωΩ⟩ := exists_bound_on (G := E →L[ℝ] ℝ) K.ℓout.cont_dω hΩc
    (BΩ * K.κ / K.lam)
  obtain ⟨MinΩ, hMinΩ0, hMinΩ⟩ := exists_bound_on (G := E →L[ℝ] ℝ) K.ℓin.cont_dωv hΩc
    (BΩ * K.κ / K.lam)
  obtain ⟨Gmax, hGmax⟩ : ∃ G, G = MωΩ + Real.sqrt K.κ * (MoutΩ * Real.sqrt K.κ / K.lam) * MinΩ :=
    ⟨_, rfl⟩
  have hGmax0 : 0 ≤ Gmax := by rw [hGmax]; positivity
  -- the enlarged convex set `S`
  have hSc : IsCompact (closedBall (0 : E) (r + Gmax)) := isCompact_closedBall _ _
  have hSconv : Convex ℝ (closedBall (0 : E) (r + Gmax)) := convex_closedBall _ _
  have hΩS : closedBall (0 : E) r ⊆ closedBall (0 : E) (r + Gmax) :=
    closedBall_subset_closedBall (by linarith)
  obtain ⟨BS, hBS0, hBS⟩ := exists_bound_on (G := ℝ) K.ℓin.cont_dv hSc 0
  obtain ⟨MoutS, hMoutS0, hMoutS⟩ := exists_bound_on (G := ℝ) K.ℓout.cont_dv hSc
    (BS * K.κ / K.lam)
  obtain ⟨MinS, hMinS0, hMinS⟩ := exists_bound_on (G := E →L[ℝ] ℝ) K.ℓin.cont_dωv hSc
    (BS * K.κ / K.lam)
  obtain ⟨M1, hM10, hM1⟩ :=
    exists_bound_on (G := E × ℝ →L[ℝ] (E →L[ℝ] ℝ)) K.ℓout.cont_D_dω hSc (BS * K.κ / K.lam)
  obtain ⟨M2, hM20, hM2⟩ :=
    exists_bound_on (G := E × ℝ →L[ℝ] (E →L[ℝ] ℝ)) K.ℓin.cont_D_dωv hSc (BS * K.κ / K.lam)
  obtain ⟨Mdv, hMdv0, hMdv⟩ := exists_bound_on (G := E × ℝ →L[ℝ] ℝ) K.ℓout.cont_D_dv hSc
    (BS * K.κ / K.lam)
  obtain ⟨Mdvv, hMdvv0, hMdvv⟩ := exists_bound_on (G := E × ℝ →L[ℝ] ℝ) K.ℓin.cont_D_dvv hSc
    (BS * K.κ / K.lam)
  obtain ⟨Lh, hLh⟩ : ∃ x, x = MinS * Real.sqrt K.κ / K.lam := ⟨_, rfl⟩
  obtain ⟨Ab, hAb⟩ : ∃ x, x = MoutS * Real.sqrt K.κ / K.lam := ⟨_, rfl⟩
  have hLh0 : 0 ≤ Lh := by rw [hLh]; positivity
  have hAb0 : 0 ≤ Ab := by rw [hAb]; positivity
  obtain ⟨Ld, hLd⟩ : ∃ x, x = Mdv * (1 + Real.sqrt K.κ * Lh) * Real.sqrt K.κ := ⟨_, rfl⟩
  obtain ⟨LB, hLB⟩ : ∃ x, x = Mdvv * (1 + Real.sqrt K.κ * Lh) * K.κ := ⟨_, rfl⟩
  have hLd0 : 0 ≤ Ld := by rw [hLd]; positivity
  have hLB0 : 0 ≤ LB := by rw [hLB]; positivity
  obtain ⟨La, hLa⟩ : ∃ x, x = (LB * Ab + Ld) / K.lam := ⟨_, rfl⟩
  have hLa0 : 0 ≤ La := by rw [hLa]; positivity
  obtain ⟨L, hL⟩ : ∃ x, x = M1 * (1 + Real.sqrt K.κ * Lh) + (Real.sqrt K.κ * La * MinS
      + Real.sqrt K.κ * Ab * (M2 * (1 + Real.sqrt K.κ * Lh))) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by rw [hL]; positivity
  refine ⟨closedBall (0 : E) r, Cin, Cout, 1 / (2 * (L + 1)), lbar + C0, hΩc, hω₀,
    by positivity, hCin0, hCout0, ?_⟩
  intro η hη hηη₀ S _ μ _ n m hm z z' Rout Rin hmax hmeas t
  have hη1 : η ≤ 1 := hηη₀.trans (by rw [div_le_one (by positivity)]; linarith)
  have hηL : 2 * L * η ≤ 1 := by
    calc 2 * L * η ≤ 2 * L * (1 / (2 * (L + 1))) := by gcongr
      _ = L / (L + 1) := by field_simp; ring
      _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  -- the gradient-descent setup for each draw
  have hsetup : ∀ s, GDSetup (fun ω => (K.emp (z s) (z' s)).Lout (ω, (K.emp (z s) (z' s)).hhat hconv ω))
      (K.gradVecHat hconv (z s) (z' s)) (gdIter (K.gradVecHat hconv (z s) (z' s)) ω₀ η)
      η L (-C0) Gmax (closedBall (0 : E) r) (closedBall (0 : E) (r + Gmax)) := by
    intro s
    set Ks := K.emp (z s) (z' s)
    have hconv' : ∀ ω y, ConvexOn ℝ Set.univ (fun v => Ks.ℓin.f ω v y) := hconv
    have hmK : 0 < Ks.m := hm
    -- ranges (Proposition D.1)
    have rangeOn : ∀ {T : Set E} {BT : ℝ}, 0 ≤ BT →
        (∀ ω ∈ T, ∀ v : ℝ, |v| ≤ 0 → ∀ y, ‖K.ℓin.dv (ω, v, y).1 (ω, v, y).2.1 (ω, v, y).2.2‖ ≤ BT) →
        ∀ ω ∈ T, ∀ x, ⟪Ks.φ x, Ks.hhat hconv' ω⟫ ∈ Set.Icc (-(BT * K.κ / K.lam)) (BT * K.κ / K.lam) := by
      intro T BT hBT0 hBT ω hω x
      exact abs_le.1 (Ks.abs_hhat_le hconv' (Ks.hhat_isMinOn hconv' ω) hBT0 hκ0
        (fun i => by simpa [Real.norm_eq_abs] using hBT ω hω 0 (by simp) _) K.φ_bound x)
    have hVΩ := rangeOn (T := closedBall (0 : E) r) hBΩ0 hBΩ
    have hVS := rangeOn (T := closedBall (0 : E) (r + Gmax)) hBS0 hBS
    have memIcc : ∀ {R v : ℝ}, v ∈ Set.Icc (-R) R → |v| ≤ R := fun hv => abs_le.2 hv
    -- `ĥ` Lipschitz on `S` (Proposition D.2)
    have hhl : ∀ ω ∈ closedBall (0 : E) (r + Gmax), ∀ ω' ∈ closedBall (0 : E) (r + Gmax),
        ‖Ks.hhat hconv' ω' - Ks.hhat hconv' ω‖ ≤ Lh * ‖ω' - ω‖ := fun ω hω ω' hω' => by
      rw [hLh]
      exact Ks.hhat_lipschitz hconv' hSconv hMinS0 K.φ_bound
        (fun ω hω v hv y => hMinS ω hω v (memIcc hv) y) (Ks.hhat_isMinOn hconv') hVS hω hω'
    -- adjoint bounds
    have hab : ∀ T : Set E, ∀ (Mo : ℝ), 0 ≤ Mo → ∀ R : ℝ,
        (∀ ω ∈ T, ∀ v, |v| ≤ R → ∀ y, ‖K.ℓout.dv (ω, v, y).1 (ω, v, y).2.1 (ω, v, y).2.2‖ ≤ Mo) →
        (∀ ω ∈ T, ∀ x, ⟪Ks.φ x, Ks.hhat hconv' ω⟫ ∈ Set.Icc (-R) R) →
        ∀ ω ∈ T, ‖Ks.ahat hconv' ω‖ ≤ Mo * Real.sqrt K.κ / K.lam := by
      intro T Mo hMo R hMoT hVT ω hω
      have e : Ks.hessIn ω (Ks.hhat hconv' ω) (Ks.ahat hconv' ω) = -Ks.dOut ω (Ks.hhat hconv' ω) := by
        rw [eq_neg_iff_add_eq_zero]; exact Ks.ahat_adj hconv' ω
      refine ((Ks.hessIn_coercive hconv' ω _).norm_le_of_eq hlam e).trans ?_
      rw [norm_neg]
      refine div_le_div_of_nonneg_right ?_ hlam.le
      refine norm_avg_le _ (by positivity) fun j => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hMoT ω hω _ (memIcc (hVT ω hω _)) _)
        (Ks.norm_φ_le K.φ_bound _) (norm_nonneg _) hMo
    have habS : ∀ ω ∈ closedBall (0 : E) (r + Gmax), ‖Ks.ahat hconv' ω‖ ≤ Ab := by
      rw [hAb]; exact hab _ MoutS hMoutS0 _ hMoutS hVS
    have habΩ := hab _ MoutΩ hMoutΩ0 _ hMoutΩ hVΩ
    -- `â` Lipschitz on `S`
    have hal : ∀ ω ∈ closedBall (0 : E) (r + Gmax), ∀ ω' ∈ closedBall (0 : E) (r + Gmax),
        ‖Ks.ahat hconv' ω' - Ks.ahat hconv' ω‖ ≤ La * ‖ω' - ω‖ := by
      intro ω hω ω' hω'
      have h1 := adjoint_lipschitz hlam (Ks.hessIn_coercive hconv' ω (Ks.hhat hconv' ω))
        (Ks.ahat_adj hconv' ω) (Ks.ahat_adj hconv' ω')
      have hB := Ks.hessIn_comp_lipschitz hSconv (convex_Icc _ _) K.φ_bound hLh0 hhl hVS
        K.ℓin.hasFDerivAt_dvv hMdvv0 (fun ω hω v hv y => hMdvv ω hω v (memIcc hv) y) hκ0 hω hω'
      have hd := Ks.dOut_comp_lipschitz hSconv (convex_Icc _ _) K.φ_bound hLh0 hhl hVS
        K.ℓout.hasFDerivAt_dvO hMdv0 (fun ω hω v hv y => hMdv ω hω v (memIcc hv) y) hω hω'
      refine h1.trans ?_
      rw [div_le_iff₀ hlam]
      have : La * ‖ω' - ω‖ * K.lam = LB * ‖ω' - ω‖ * Ab + Ld * ‖ω' - ω‖ := by
        rw [hLa]; field_simp; ring
      rw [this, hLB, hLd]
      exact add_le_add (mul_le_mul hB (habS ω' hω') (norm_nonneg _) (by positivity)) hd
    refine
      { convex := hSconv
        step := fun k => rfl
        start := hω₀
        sublevel := ?_
        thick := ?_
        gbound := ?_
        hasFDerivAt := ?_
        lip := ?_
        L_nonneg := hL0
        eta_pos := hη
        eta_le := hηL
        lower := ?_ }
    · -- sublevel set inside `Ω`
      intro x _ hx
      have hstart : Ks.Lout (ω₀, Ks.hhat hconv' ω₀) ≤ lbar :=
        Ks.Fhat_start_le hmK hconv' (Ks.hhat_isMinOn hconv' ω₀) hB₀0 hκ0
          (fun i => by simpa [Real.norm_eq_abs] using hB₀ ω₀ rfl 0 (by simp) _) K.φ_bound
          (fun v hv y => le_trans (le_abs_self _) (by
            simpa [Real.norm_eq_abs] using hlbar ω₀ rfl v (memIcc hv) y))
      have hlow := Ks.Lout_ge_of hmK (g := fun ω => c * ‖ω‖ ^ 2 - C0) hcoer x (Ks.hhat hconv' x)
      have hx2 : Ks.Lout (x, Ks.hhat hconv' x) ≤ Ks.Lout (ω₀, Ks.hhat hconv' ω₀) := hx
      have hx' : c * ‖x‖ ^ 2 ≤ lbar + C0 := by linarith
      rw [mem_closedBall, dist_zero_right, hr]
      refine le_trans ?_ (le_max_left _ _)
      apply Real.le_sqrt_of_sq_le
      rw [le_div_iff₀ hc]; linarith
    · -- `S` contains `Ω + B(0, η G_max)`
      intro x hx y hy
      rw [mem_closedBall, dist_zero_right] at hx ⊢
      calc ‖y‖ = ‖x + (y - x)‖ := by congr 1; abel
        _ ≤ ‖x‖ + ‖y - x‖ := norm_add_le _ _
        _ ≤ r + η * Gmax := add_le_add hx hy
        _ ≤ r + Gmax := by
            have : η * Gmax ≤ 1 * Gmax := mul_le_mul_of_nonneg_right hη1 hGmax0
            linarith
    · -- `‖∇F̂‖ ≤ G_max` on `Ω`
      intro x hx
      rw [gradVecHat, norm_toDual_symm, hGmax]
      have hhlΩ : ∀ ω ∈ closedBall (0 : E) r, ∀ ω' ∈ closedBall (0 : E) r,
          ‖Ks.hhat hconv' ω' - Ks.hhat hconv' ω‖ ≤ Lh * ‖ω' - ω‖ :=
        fun ω hω ω' hω' => hhl ω (hΩS hω) ω' (hΩS hω')
      exact Ks.norm_gradPlugin_le (convex_closedBall _ _) (convex_Icc _ _) K.φ_bound hLh0 hhlΩ hVΩ
        (by positivity) habΩ hMωΩ0 hMinΩ0 (fun ω hω v hv y => hMωΩ ω hω v (memIcc hv) y)
        (fun ω hω v hv y => hMinΩ ω hω v (memIcc hv) y) hx
    · -- `∇F̂` is the gradient of `F̂` (Proposition 3.1)
      intro x _
      rw [gradVecHat, innerSL_toDual_symm]
      exact Ks.hasFDerivAt_Fhat hconv' x
    · -- `∇F̂` is `L`-Lipschitz on `S`
      intro x hx y hy
      rw [gradVecHat, gradVecHat, norm_toDual_symm_sub, hL]
      exact Ks.gradPlugin_comp_lipschitz hSconv (convex_Icc _ _) K.φ_bound hLh0 hhl hVS hLa0
        hAb0 hal habS K.ℓout.hasFDerivAt_dωO K.ℓin.hasFDerivAt_dωv hM10 hM20 hMinS0
        (fun ω hω v hv y => hM1 ω hω v (memIcc hv) y) (fun ω hω v hv y => hM2 ω hω v (memIcc hv) y)
        (fun ω hω v hv y => hMinS ω hω v (memIcc hv) y) hy hx
    · -- `F̂ ≥ -C₀`
      intro x _
      have hlow := Ks.Lout_ge_of hmK (g := fun ω => c * ‖ω‖ ^ 2 - C0) hcoer x (Ks.hhat hconv' x)
      have : 0 ≤ c * ‖x‖ ^ 2 := by positivity
      simp only at hlow ⊢
      linarith
  have hD : ∀ s, (K.emp (z s) (z' s)).Lout (gdIter (K.gradVecHat hconv (z s) (z' s)) ω₀ η 0,
      (K.emp (z s) (z' s)).hhat hconv (gdIter (K.gradVecHat hconv (z s) (z' s)) ω₀ η 0)) - -C0
        ≤ lbar + C0 := by
    intro s
    set Ks := K.emp (z s) (z' s)
    have hconv' : ∀ ω y, ConvexOn ℝ Set.univ (fun v => Ks.ℓin.f ω v y) := hconv
    have hstart : Ks.Lout (ω₀, Ks.hhat hconv' ω₀) ≤ lbar :=
      Ks.Fhat_start_le hm hconv' (Ks.hhat_isMinOn hconv' ω₀) hB₀0 hκ0
        (fun i => by simpa [Real.norm_eq_abs] using hB₀ ω₀ rfl 0 (by simp) _) K.φ_bound
        (fun v hv y => le_trans (le_abs_self _) (by
          simpa [Real.norm_eq_abs] using hlbar ω₀ rfl v (abs_le.2 hv) y))
    show Ks.Lout (ω₀, Ks.hhat hconv' ω₀) - -C0 ≤ lbar + C0
    linarith
  obtain ⟨hmin, hlim⟩ := cor_4_2_core (μ := μ) _ _ (K.gradVec hconv) _ _ hsetup hD t
  have hexp : expSup μ (closedBall (0 : E) r) (fun s θ => ‖K.gradVec hconv θ - K.gradVecHat hconv (z s) (z' s) θ‖) =
      expSup μ (closedBall (0 : E) r) (K.errG hconv z z') := by
    simp only [expSup, gradVec, gradVecHat, norm_toDual_symm_sub, errG]
  have hbound := (hThm S μ n m z z' Rout Rin hmax hmeas).2
  rw [hexp] at hmin hlim
  exact ⟨hmin.trans (add_le_add_left hbound _), hlim.trans hbound⟩

end PopulationKBO

end KBO
