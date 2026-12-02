/-
# Corollary E.8 (projected gradient descent) for the concrete kernel bilevel problem

For a nonempty compact convex constraint set containing the starting point,
`PopulationKBO.cor_E_8` produces the constants of Theorem 4.1 on that set, a maximal step size
and an optimization constant, all independent of the samples. For every admissible step size and
every sampling scheme satisfying the maximal inequalities E.5–E.6, projected gradient descent
satisfies the two bounds of Corollary E.8 for the population gradient mapping.

The Lipschitz constant of the empirical gradient on the constraint set and the bound on the
empirical value function are proved, with deterministic constants, as in the paper's proof.
-/
import KBO.Cor42

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace ENNReal
open MeasureTheory Filter Topology ContinuousLinearMap Metric Finset

universe u

namespace KBO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def pgdIter [CompleteSpace E] {C : Set E} (hC : ClosedConvex C) (G : E → E)
    (ω₀ : E) (η : ℝ) : ℕ → E
  | 0 => ω₀
  | k + 1 => proj hC (pgdIter hC G ω₀ η k - η • G (pgdIter hC G ω₀ η k))

theorem cor_E_8_core [CompleteSpace E] {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsProbabilityMeasure μ] {C : Set E} (hC : ClosedConvex C)
    (Fhat : S → E → ℝ) (Ghat : S → E → E) (gradF : E → E) (ω : S → ℕ → E)
    {η L D : ℝ} (finf : S → ℝ)
    (hpgd : ∀ s, PGDData (Fhat s) (Ghat s) hC (ω s) η L (finf s))
    (hD : ∀ s, Fhat s (ω s 0) - finf s ≤ D) (t : ℕ) :
    (∫⁻ s, ENNReal.ofReal ((range (t + 1)).inf' nonempty_range_succ
        (fun i => ‖gradMap hC η gradF (ω s i)‖)) ∂μ ≤
      ENNReal.ofReal (Real.sqrt (2 * D / η) / Real.sqrt (t + 1)) +
        expSup μ C (fun s θ => ‖gradF θ - Ghat s θ‖)) ∧
    (∫⁻ s, Filter.limsup (fun k => ENNReal.ofReal ‖gradMap hC η gradF (ω s k)‖) Filter.atTop ∂μ ≤
      expSup μ C (fun s θ => ‖gradF θ - Ghat s θ‖)) := by
  constructor
  · set c := ENNReal.ofReal (Real.sqrt (2 * D / η) / Real.sqrt (t + 1))
    have hpt : ∀ s, ENNReal.ofReal ((range (t + 1)).inf' nonempty_range_succ
        (fun i => ‖gradMap hC η gradF (ω s i)‖)) ≤
        c + ⨆ θ ∈ C, ENNReal.ofReal ‖gradF θ - Ghat s θ‖ := by
      intro s
      have hp := hpgd s
      have hη := hp.eta_pos
      obtain ⟨i, hi, hieq⟩ := exists_mem_eq_inf' (s := range (t + 1)) nonempty_range_succ
        (fun i => ‖gradMap hC η (Ghat s) (ω s i)‖)
      have h1 := inf'_le (fun i => ‖gradMap hC η gradF (ω s i)‖) hi
      have h2 : ‖gradMap hC η gradF (ω s i)‖ ≤
          ‖gradMap hC η (Ghat s) (ω s i)‖ + ‖gradF (ω s i) - Ghat s (ω s i)‖ := by
        calc ‖gradMap hC η gradF (ω s i)‖
            = ‖gradMap hC η (Ghat s) (ω s i) +
                (gradMap hC η gradF (ω s i) - gradMap hC η (Ghat s) (ω s i))‖ := by
              congr 1; abel
          _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left (gradMap_sub_le hC hη _ _ _) _)
      have h3 : ‖gradMap hC η (Ghat s) (ω s i)‖ ≤
          Real.sqrt (2 * D / η) / Real.sqrt (t + 1) := by
        rw [← hieq]
        refine (hp.minGradMap_le_rate t).trans ?_
        gcongr
        linarith [hD s]
      calc _ ≤ ENNReal.ofReal (‖gradMap hC η (Ghat s) (ω s i)‖ +
              ‖gradF (ω s i) - Ghat s (ω s i)‖) := ENNReal.ofReal_le_ofReal (h1.trans h2)
        _ ≤ ENNReal.ofReal ‖gradMap hC η (Ghat s) (ω s i)‖ +
              ENNReal.ofReal ‖gradF (ω s i) - Ghat s (ω s i)‖ := ENNReal.ofReal_add_le
        _ ≤ _ := by
            gcongr
            · exact ENNReal.ofReal_le_ofReal h3
            · exact le_iSup₂ (f := fun θ _ => ENNReal.ofReal ‖gradF θ - Ghat s θ‖) (ω s i)
                (hp.mem i)
    calc _ ≤ ∫⁻ s, c + ⨆ θ ∈ C, ENNReal.ofReal ‖gradF θ - Ghat s θ‖ ∂μ := lintegral_mono hpt
      _ = c + expSup μ C (fun s θ => ‖gradF θ - Ghat s θ‖) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]; rfl
  · exact lintegral_mono fun s => (hpgd s).population_limsup_le

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X Y : Type*} [MeasurableSpace X]
variable [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y]

namespace PopulationKBO

variable (K : PopulationKBO E H X Y) [ProperSpace E] [CompleteSpace H]
variable (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y))

/-- **Corollary E.8 for the concrete kernel bilevel problem.** -/
theorem cor_E_8 (hκ0 : 0 ≤ K.κ) {C : Set E} (hC : ClosedConvex C) (hCc : IsCompact C) {ω₀ : E}
    (hω₀ : ω₀ ∈ C) :
    ∃ (Cin Cout η₀ D : ℝ), 0 < η₀ ∧ 0 ≤ Cin ∧ 0 ≤ Cout ∧
    ∀ η, 0 < η → η ≤ η₀ →
    ∀ (S : Type u) [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ] (n m : ℕ)
      (z : S → Fin n → X × Y) (z' : S → Fin m → X × Y) (Rout Rin : ℝ),
      MaximalInequalities μ C (K.errorTerms hconv z z') Rout Rin m n →
      SupMeasurable μ C (K.errorTerms hconv z z') →
      ∀ t : ℕ,
      (∫⁻ s, ENNReal.ofReal ((range (t + 1)).inf' nonempty_range_succ (fun i =>
          ‖gradMap hC η (K.gradVec hconv)
            (pgdIter hC (K.gradVecHat hconv (z s) (z' s)) ω₀ η i)‖)) ∂μ ≤
        ENNReal.ofReal (Real.sqrt (2 * D / η) / Real.sqrt (t + 1)) +
        (ENNReal.ofReal (Rout / Real.sqrt m) + ENNReal.ofReal (Cin / K.lam) *
            ENNReal.ofReal (Rout / Real.sqrt m)
          + ENNReal.ofReal (Cout * Cin / K.lam ^ 2) * ENNReal.ofReal (Rin / Real.sqrt n)
          + ENNReal.ofReal (Cout / K.lam) * ENNReal.ofReal (Rin / Real.sqrt n)
          + ENNReal.ofReal (Cout / K.lam * (1 + 2 * Cin / K.lam + Cin ^ 2 / K.lam ^ 2)) *
            ENNReal.ofReal (Rin / Real.sqrt n))) ∧
      (∫⁻ s, Filter.limsup (fun k => ENNReal.ofReal ‖gradMap hC η (K.gradVec hconv)
          (pgdIter hC (K.gradVecHat hconv (z s) (z' s)) ω₀ η k)‖) Filter.atTop ∂μ ≤
        ENNReal.ofReal (Rout / Real.sqrt m) + ENNReal.ofReal (Cin / K.lam) *
            ENNReal.ofReal (Rout / Real.sqrt m)
          + ENNReal.ofReal (Cout * Cin / K.lam ^ 2) * ENNReal.ofReal (Rin / Real.sqrt n)
          + ENNReal.ofReal (Cout / K.lam) * ENNReal.ofReal (Rin / Real.sqrt n)
          + ENNReal.ofReal (Cout / K.lam * (1 + 2 * Cin / K.lam + Cin ^ 2 / K.lam ^ 2)) *
            ENNReal.ofReal (Rin / Real.sqrt n)) := by
  have hlam := K.lam_pos
  obtain ⟨Cin, Cout, hCin0, hCout0, hThm⟩ := K.thm_4_1 hconv hκ0 hCc
  obtain ⟨BS, hBS0, hBS⟩ := exists_bound_on (G := ℝ) K.ℓin.cont_dv hCc 0
  obtain ⟨Mℓ, hMℓ0, hMℓ⟩ := exists_bound_on (G := ℝ) K.ℓout.cont_f hCc (BS * K.κ / K.lam)
  obtain ⟨MoutS, hMoutS0, hMoutS⟩ := exists_bound_on (G := ℝ) K.ℓout.cont_dv hCc
    (BS * K.κ / K.lam)
  obtain ⟨MinS, hMinS0, hMinS⟩ := exists_bound_on (G := E →L[ℝ] ℝ) K.ℓin.cont_dωv hCc
    (BS * K.κ / K.lam)
  obtain ⟨M1, hM10, hM1⟩ :=
    exists_bound_on (G := E × ℝ →L[ℝ] (E →L[ℝ] ℝ)) K.ℓout.cont_D_dω hCc (BS * K.κ / K.lam)
  obtain ⟨M2, hM20, hM2⟩ :=
    exists_bound_on (G := E × ℝ →L[ℝ] (E →L[ℝ] ℝ)) K.ℓin.cont_D_dωv hCc (BS * K.κ / K.lam)
  obtain ⟨Mdv, hMdv0, hMdv⟩ := exists_bound_on (G := E × ℝ →L[ℝ] ℝ) K.ℓout.cont_D_dv hCc
    (BS * K.κ / K.lam)
  obtain ⟨Mdvv, hMdvv0, hMdvv⟩ := exists_bound_on (G := E × ℝ →L[ℝ] ℝ) K.ℓin.cont_D_dvv hCc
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
  refine ⟨Cin, Cout, 1 / (2 * (L + 1)), 2 * Mℓ, by positivity, hCin0, hCout0, ?_⟩
  intro η hη hηη₀ S _ μ _ n m z z' Rout Rin hmax hmeas t
  have hηL : 2 * L * η ≤ 1 := by
    calc 2 * L * η ≤ 2 * L * (1 / (2 * (L + 1))) := by gcongr
      _ = L / (L + 1) := by field_simp; ring
      _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have memIcc : ∀ {R v : ℝ}, v ∈ Set.Icc (-R) R → |v| ≤ R := fun hv => abs_le.2 hv
  have hFbound : ∀ s, ∀ x ∈ C, |(K.emp (z s) (z' s)).Lout (x, (K.emp (z s) (z' s)).hhat hconv x)|
      ≤ Mℓ := by
    intro s x hx
    set Ks := K.emp (z s) (z' s)
    have hconv' : ∀ ω y, ConvexOn ℝ Set.univ (fun v => Ks.ℓin.f ω v y) := hconv
    have hV : ∀ x', ⟪Ks.φ x', Ks.hhat hconv' x⟫ ∈ Set.Icc (-(BS * K.κ / K.lam)) (BS * K.κ / K.lam) :=
      fun x' => abs_le.1 (Ks.abs_hhat_le hconv' (Ks.hhat_isMinOn hconv' x) hBS0 hκ0
        (fun i => by simpa [Real.norm_eq_abs] using hBS x hx 0 (by simp) _) K.φ_bound x')
    have := norm_avg_le (V := ℝ) (N := Ks.m)
      (fun j => Ks.ℓout.f x ⟪Ks.φ (Ks.z' j).1, Ks.hhat hconv' x⟫ (Ks.z' j).2) hMℓ0
      (fun j => hMℓ x hx _ (memIcc (hV _)) _)
    show |(1 / Ks.m : ℝ) * ∑ j, Ks.ℓout.f x ⟪Ks.φ (Ks.z' j).1, Ks.hhat hconv' x⟫ (Ks.z' j).2| ≤ Mℓ
    rw [← smul_eq_mul, ← Real.norm_eq_abs]
    exact this
  have hpgd : ∀ s, PGDData (fun ω => (K.emp (z s) (z' s)).Lout (ω, (K.emp (z s) (z' s)).hhat hconv ω))
      (K.gradVecHat hconv (z s) (z' s)) hC (pgdIter hC (K.gradVecHat hconv (z s) (z' s)) ω₀ η)
      η L (-Mℓ) := by
    intro s
    set Ks := K.emp (z s) (z' s)
    have hconv' : ∀ ω y, ConvexOn ℝ Set.univ (fun v => Ks.ℓin.f ω v y) := hconv
    have hVS : ∀ ω ∈ C, ∀ x,
        ⟪Ks.φ x, Ks.hhat hconv' ω⟫ ∈ Set.Icc (-(BS * K.κ / K.lam)) (BS * K.κ / K.lam) :=
      fun ω hω x => abs_le.1 (Ks.abs_hhat_le hconv' (Ks.hhat_isMinOn hconv' ω) hBS0 hκ0
        (fun i => by simpa [Real.norm_eq_abs] using hBS ω hω 0 (by simp) _) K.φ_bound x)
    have hhl : ∀ ω ∈ C, ∀ ω' ∈ C, ‖Ks.hhat hconv' ω' - Ks.hhat hconv' ω‖ ≤ Lh * ‖ω' - ω‖ :=
      fun ω hω ω' hω' => by
        rw [hLh]
        exact Ks.hhat_lipschitz hconv' hC.convex hMinS0 K.φ_bound
          (fun ω hω v hv y => hMinS ω hω v (memIcc hv) y) (Ks.hhat_isMinOn hconv') hVS hω hω'
    have habS : ∀ ω ∈ C, ‖Ks.ahat hconv' ω‖ ≤ Ab := by
      intro ω hω
      rw [hAb]
      have e : Ks.hessIn ω (Ks.hhat hconv' ω) (Ks.ahat hconv' ω) =
          -Ks.dOut ω (Ks.hhat hconv' ω) := by
        rw [eq_neg_iff_add_eq_zero]; exact Ks.ahat_adj hconv' ω
      refine ((Ks.hessIn_coercive hconv' ω _).norm_le_of_eq hlam e).trans ?_
      rw [norm_neg]
      refine div_le_div_of_nonneg_right ?_ hlam.le
      refine norm_avg_le _ (by positivity) fun j => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (by simpa [Real.norm_eq_abs] using hMoutS ω hω _ (memIcc (hVS ω hω _)) _)
        (Ks.norm_φ_le K.φ_bound _) (norm_nonneg _) hMoutS0
    have hal : ∀ ω ∈ C, ∀ ω' ∈ C, ‖Ks.ahat hconv' ω' - Ks.ahat hconv' ω‖ ≤ La * ‖ω' - ω‖ := by
      intro ω hω ω' hω'
      have h1 := adjoint_lipschitz hlam (Ks.hessIn_coercive hconv' ω (Ks.hhat hconv' ω))
        (Ks.ahat_adj hconv' ω) (Ks.ahat_adj hconv' ω')
      have hB := Ks.hessIn_comp_lipschitz hC.convex (convex_Icc _ _) K.φ_bound hLh0 hhl hVS
        K.ℓin.hasFDerivAt_dvv hMdvv0 (fun ω hω v hv y => hMdvv ω hω v (memIcc hv) y) hκ0 hω hω'
      have hd := Ks.dOut_comp_lipschitz hC.convex (convex_Icc _ _) K.φ_bound hLh0 hhl hVS
        K.ℓout.hasFDerivAt_dvO hMdv0 (fun ω hω v hv y => hMdv ω hω v (memIcc hv) y) hω hω'
      refine h1.trans ?_
      rw [div_le_iff₀ hlam]
      have : La * ‖ω' - ω‖ * K.lam = LB * ‖ω' - ω‖ * Ab + Ld * ‖ω' - ω‖ := by
        rw [hLa]; field_simp; ring
      rw [this, hLB, hLd]
      exact add_le_add (mul_le_mul hB (habS ω' hω') (norm_nonneg _) (by positivity)) hd
    exact
      { start := hω₀
        step := fun k => rfl
        hasFDerivAt := fun x _ => by
          rw [gradVecHat, innerSL_toDual_symm]
          exact Ks.hasFDerivAt_Fhat hconv' x
        lip := fun x hx y hy => by
          rw [gradVecHat, gradVecHat, norm_toDual_symm_sub, hL]
          exact Ks.gradPlugin_comp_lipschitz hC.convex (convex_Icc _ _) K.φ_bound hLh0 hhl hVS
            hLa0 hAb0 hal habS K.ℓout.hasFDerivAt_dωO K.ℓin.hasFDerivAt_dωv hM10 hM20 hMinS0
            (fun ω hω v hv y => hM1 ω hω v (memIcc hv) y)
            (fun ω hω v hv y => hM2 ω hω v (memIcc hv) y)
            (fun ω hω v hv y => hMinS ω hω v (memIcc hv) y) hy hx
        L_nonneg := hL0
        eta_pos := hη
        eta_le := hηL
        lower := fun x hx => by
          have := hFbound s x hx
          linarith [neg_abs_le ((K.emp (z s) (z' s)).Lout (x, (K.emp (z s) (z' s)).hhat hconv x))] }
  have hD : ∀ s, (K.emp (z s) (z' s)).Lout (pgdIter hC (K.gradVecHat hconv (z s) (z' s)) ω₀ η 0,
      (K.emp (z s) (z' s)).hhat hconv (pgdIter hC (K.gradVecHat hconv (z s) (z' s)) ω₀ η 0))
        - -Mℓ ≤ 2 * Mℓ := by
    intro s
    have := hFbound s ω₀ hω₀
    show (K.emp (z s) (z' s)).Lout (ω₀, (K.emp (z s) (z' s)).hhat hconv ω₀) - -Mℓ ≤ 2 * Mℓ
    linarith [le_abs_self ((K.emp (z s) (z' s)).Lout (ω₀, (K.emp (z s) (z' s)).hhat hconv ω₀))]
  obtain ⟨hmin, hlim⟩ := cor_E_8_core (μ := μ) hC _ _ (K.gradVec hconv) _ _ hpgd hD t
  have hexp : expSup μ C (fun s θ => ‖K.gradVec hconv θ - K.gradVecHat hconv (z s) (z' s) θ‖) =
      expSup μ C (K.errG hconv z z') := by
    simp only [expSup, gradVec, gradVecHat, norm_toDual_symm_sub, errG]
  have hbound := (hThm S μ n m z z' Rout Rin hmax hmeas).2
  rw [hexp] at hmin hlim
  exact ⟨hmin.trans (add_le_add_left hbound _), hlim.trans hbound⟩

end PopulationKBO

end KBO
