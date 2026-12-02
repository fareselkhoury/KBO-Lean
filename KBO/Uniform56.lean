/-
# Propositions E.5–E.6 (uniform over the compact set) for i.i.d. samples

For the concrete kernel bilevel problem with i.i.d. inner and outer samples, we prove the six
maximal inequalities of Props. E.5–E.6 and the measurability of the suprema
(`PopulationKBO.maximalInequalities_iid`).

Each error term is (or is dominated by) the norm of the deviation of an i.i.d. mean of a family
that is bounded and Lipschitz in the parameter (by Props. D.1–D.4: `comp_bounds`), so the
chaining bounds of `LiftedMaximal.lean` apply.
-/
import KBO.LiftedMaximal
import KBO.FixedOmega

set_option linter.unusedSectionVars false

open scoped RealInnerProductSpace ENNReal NNReal
open MeasureTheory Filter ContinuousLinearMap Metric

namespace KBO

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X Y : Type*} [MeasurableSpace X]
variable [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y]

theorem norm_coprod_le' {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G']
    (a : E →L[ℝ] G') (b : ℝ →L[ℝ] G') : ‖a.coprod b‖ ≤ ‖a‖ + ‖b‖ := by
  refine opNorm_le_bound _ (by positivity) fun x => ?_
  rw [coprod_apply]
  refine (norm_add_le _ _).trans ?_
  have h1 := (a.le_opNorm x.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le x) (norm_nonneg a))
  have h2 := (b.le_opNorm x.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le x) (norm_nonneg b))
  linarith

theorem norm_smul_id_le (c : ℝ) : ‖c • ContinuousLinearMap.id ℝ ℝ‖ ≤ |c| := by
  refine (norm_smul_le c (ContinuousLinearMap.id ℝ ℝ)).trans ?_
  rw [Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg c) norm_id_le

theorem comp_bounds {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G'] {Φ : E → ℝ → Y → G'}
    {DΦ : E → ℝ → Y → (E × ℝ →L[ℝ] G')}
    (hΦ : ∀ ω v y, HasFDerivAt (fun q : E × ℝ => Φ q.1 q.2 y) (DΦ ω v y) (ω, v))
    {C : Set E} (hC : Convex ℝ C) {R MΦ MD : ℝ}
    (hMΦ : ∀ ω ∈ C, ∀ v, |v| ≤ R → ∀ y, ‖Φ ω v y‖ ≤ MΦ)
    (hMD : ∀ ω ∈ C, ∀ v, |v| ≤ R → ∀ y, ‖DΦ ω v y‖ ≤ MD) (hMD0 : 0 ≤ MD)
    {v : E → X → ℝ} (hv : ∀ ω ∈ C, ∀ x, |v ω x| ≤ R) {Lv : ℝ}
    (hLv : ∀ ω ∈ C, ∀ ω' ∈ C, ∀ x, |v ω x - v ω' x| ≤ Lv * ‖ω - ω'‖) :
    (∀ ω ∈ C, ∀ x y, ‖Φ ω (v ω x) y‖ ≤ MΦ) ∧
      ∀ ω ∈ C, ∀ ω' ∈ C, ∀ x y,
        ‖Φ ω (v ω x) y - Φ ω' (v ω' x) y‖ ≤ MD * (1 + Lv) * ‖ω - ω'‖ := by
  refine ⟨fun ω hω x y => hMΦ ω hω _ (hv ω hω x) y, fun ω hω ω' hω' x y => ?_⟩
  have hI : ∀ ω ∈ C, ∀ x, v ω x ∈ Set.Icc (-R) R := fun ω hω x => abs_le.1 (hv ω hω x)
  have h := joint_lipschitz hΦ hC (convex_Icc (-R) R) (M := MD)
    (fun ω hω v hv y => hMD ω hω v (abs_le.2 hv) y) hω' hω (hI ω' hω' x) (hI ω hω x) y
  refine h.trans ?_
  have := hLv ω hω ω' hω' x
  calc MD * (‖ω - ω'‖ + |v ω x - v ω' x|) ≤ MD * (‖ω - ω'‖ + Lv * ‖ω - ω'‖) := by gcongr
    _ = MD * (1 + Lv) * ‖ω - ω'‖ := by ring

namespace PopulationKBO

variable (K : PopulationKBO E H X Y) [ProperSpace E] [CompleteSpace H]
variable (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y))

local notation "Smp" n "," m => (Fin n → X × Y) × (Fin m → X × Y)

/-! ### The error terms as deviations of i.i.d. means -/

section Eqs

variable {S : Type*} {n m : ℕ} (z : S → Fin n → X × Y) (z' : S → Fin m → X × Y) (s : S) (ω : E)

theorem errorTerms_δout_eq : (K.errorTerms hconv z z').δout s ω =
    ‖(1 / m : ℝ) • ∑ j, K.ℓout.f ω ⟪K.φ (z' s j).1, K.hstar hconv ω⟫ (z' s j).2 -
      ∫ x, K.ℓout.f ω ⟪K.φ x.1, K.hstar hconv ω⟫ x.2 ∂K.Q‖ := by
  simp only [errorTerms, Lout, EmpiricalKBO.Lout, emp, Real.norm_eq_abs, smul_eq_mul]
  rw [abs_sub_comm]

theorem errorTerms_dω_δout_eq : (K.errorTerms hconv z z').dω_δout s ω =
    ‖(1 / m : ℝ) • ∑ j, (K.ℓout.dω ω ⟪K.φ (z' s j).1, K.hstar hconv ω⟫ (z' s j).2).smulRight
        (1 : ℝ) -
      ∫ x, (K.ℓout.dω ω ⟪K.φ x.1, K.hstar hconv ω⟫ x.2).smulRight (1 : ℝ) ∂K.Q‖ := by
  have hsr : ∀ ℓ : E →L[ℝ] ℝ, ℓ.smulRight (1 : ℝ) = ℓ := fun ℓ => by ext v; simp
  simp only [hsr, errorTerms, dωOut, EmpiricalKBO.dωOut, emp]
  rw [norm_sub_rev]

theorem errorTerms_dh_δout_eq : (K.errorTerms hconv z z').dh_δout s ω =
    ‖(1 / m : ℝ) • ∑ j, K.ℓout.dv ω ⟪K.φ (z' s j).1, K.hstar hconv ω⟫ (z' s j).2 • K.φ (z' s j).1 -
      ∫ x, K.ℓout.dv ω ⟪K.φ x.1, K.hstar hconv ω⟫ x.2 • K.φ x.1 ∂K.Q‖ := by
  simp only [errorTerms, dOut, EmpiricalKBO.dOut, emp]
  rw [norm_sub_rev]

theorem errorTerms_dh_δin_eq : (K.errorTerms hconv z z').dh_δin s ω =
    ‖(1 / n : ℝ) • ∑ i, K.ℓin.dv ω ⟪K.φ (z s i).1, K.hstar hconv ω⟫ (z s i).2 • K.φ (z s i).1 -
      ∫ x, K.ℓin.dv ω ⟪K.φ x.1, K.hstar hconv ω⟫ x.2 • K.φ x.1 ∂K.P‖ := by
  simp only [errorTerms, gIn, EmpiricalKBO.gIn, emp]
  rw [add_sub_add_right_eq_sub, norm_sub_rev]

theorem errorTerms_dh2_δin_eq : (K.errorTerms hconv z z').dh2_δin s ω =
    ‖(1 / n : ℝ) • ∑ i, (K.ℓin.dvv ω ⟪K.φ (z s i).1, K.hstar hconv ω⟫ (z s i).2 •
        innerSL ℝ (K.φ (z s i).1)).smulRight (K.φ (z s i).1) -
      ∫ x, (K.ℓin.dvv ω ⟪K.φ x.1, K.hstar hconv ω⟫ x.2 • innerSL ℝ (K.φ x.1)).smulRight
        (K.φ x.1) ∂K.P‖ := by
  simp only [errorTerms]
  rw [K.hessIn_eq]
  simp only [EmpiricalKBO.hessIn, emp]
  rw [add_sub_add_right_eq_sub, norm_sub_rev]
  rfl

theorem errorTerms_dωh_δin_eq : (K.errorTerms hconv z z').dωh_δin s ω =
    ‖(1 / n : ℝ) • ∑ i, (K.ℓin.dωv ω ⟪K.φ (z s i).1, K.hstar hconv ω⟫ (z s i).2).smulRight
        (K.φ (z s i).1) -
      ∫ x, (K.ℓin.dωv ω ⟪K.φ x.1, K.hstar hconv ω⟫ x.2).smulRight (K.φ x.1) ∂K.P‖ := by
  simp only [errorTerms]
  rw [K.crossIn_eq]
  simp only [EmpiricalKBO.crossIn, emp]
  rw [norm_sub_rev]
  rfl

end Eqs

/-! ### Uniform maximal inequalities -/

theorem le_div_sqrt_max {a : ℝ≥0∞} {C C' : ℝ} {k : ℕ} (h : a ≤ ENNReal.ofReal (C / Real.sqrt k))
    (hC : C ≤ C') : a ≤ ENNReal.ofReal (C' / Real.sqrt k) :=
  h.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hC (Real.sqrt_nonneg _)))

set_option maxHeartbeats 4000000 in
/-- **Propositions E.5–E.6 for i.i.d. samples.** -/
theorem maximalInequalities_iid (hκ0 : 0 ≤ K.κ) {Ω : Set E} (hΩ : IsCompact Ω) :
    ∃ Rout Rin : ℝ, 0 ≤ Rout ∧ 0 ≤ Rin ∧ ∀ n m : ℕ, 0 < n → 0 < m →
      MaximalInequalities (K.sampleMeasure n m) Ω
        (K.errorTerms hconv (fun s : Smp n, m => s.1) (fun s => s.2)) Rout Rin m n ∧
      SupMeasurable (K.sampleMeasure n m) Ω
        (K.errorTerms hconv (fun s : Smp n, m => s.1) (fun s => s.2)) := by
  haveI : FiniteDimensional ℝ E :=
    FiniteDimensional.of_isCompact_closedBall₀ ℝ zero_lt_one (isCompact_closedBall 0 1)
  obtain ⟨Q, -, hQ⟩ := ParamCube.exists_superset hΩ.isBounded
  have hCc := Q.isCompact
  have hCv := Q.convex
  -- Proposition D.1 on the cube
  obtain ⟨B, hB0, hB⟩ := exists_bound_on (G := ℝ) K.ℓin.cont_dv hCc 0
  have hBω : ∀ ω ∈ Q.set, ∀ y, |K.ℓin.dv ω 0 y| ≤ B := fun ω hω y => by
    simpa [Real.norm_eq_abs] using hB ω hω 0 (by simp) y
  set RV := B * K.κ / K.lam
  have hv : ∀ ω ∈ Q.set, ∀ x, |⟪K.φ x, K.hstar hconv ω⟫| ≤ RV := fun ω hω x =>
    K.abs_hstar_le hconv hB0 hκ0 (hBω ω hω) x
  -- Proposition D.2 on the cube
  obtain ⟨Mωv, hMωv0, hMωv⟩ := exists_bound_on (G := E →L[ℝ] ℝ) K.ℓin.cont_dωv hCc RV
  set sκ := Real.sqrt K.κ
  have hsκ : 0 ≤ sκ := Real.sqrt_nonneg _
  set Lv := sκ * (Mωv * sκ / K.lam)
  have hLv0 : 0 ≤ Lv := mul_nonneg hsκ (div_nonneg (by positivity) K.lam_pos.le)
  have hLv : ∀ ω ∈ Q.set, ∀ ω' ∈ Q.set, ∀ x,
      |⟪K.φ x, K.hstar hconv ω⟫ - ⟪K.φ x, K.hstar hconv ω'⟫| ≤ Lv * ‖ω - ω'‖ := by
    intro ω hω ω' hω' x
    have h1 := K.hstar_lipschitz hconv hCv hMωv0 (V := Set.Icc (-RV) RV)
      (fun ω hω v hv y => hMωv ω hω v (abs_le.2 hv) y) (fun ω hω x => abs_le.1 (hv ω hω x))
      hω' hω
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    calc ‖K.φ x‖ * ‖K.hstar hconv ω - K.hstar hconv ω'‖
        ≤ sκ * (Mωv * sκ / K.lam * ‖ω - ω'‖) :=
          mul_le_mul (K.norm_φ_le x) h1 (norm_nonneg _) hsκ
      _ = Lv * ‖ω - ω'‖ := by ring
  -- Proposition D.3 / D.4: local bounds on the losses and their derivatives
  obtain ⟨Mf, hMf0, hMf⟩ := exists_bound_on (G := ℝ) K.ℓout.cont_f hCc RV
  obtain ⟨Mdω, hMdω0, hMdω⟩ := exists_bound_on (G := E →L[ℝ] ℝ) K.ℓout.cont_dω hCc RV
  obtain ⟨Mdv, hMdv0, hMdv⟩ := exists_bound_on (G := ℝ) K.ℓout.cont_dv hCc RV
  obtain ⟨MDdω, hMDdω0, hMDdω⟩ :=
    exists_bound_on (G := E × ℝ →L[ℝ] (E →L[ℝ] ℝ)) K.ℓout.cont_D_dω hCc RV
  obtain ⟨MDdv, hMDdv0, hMDdv⟩ := exists_bound_on (G := E × ℝ →L[ℝ] ℝ) K.ℓout.cont_D_dv hCc RV
  obtain ⟨Mid, hMid0, hMid⟩ := exists_bound_on (G := ℝ) K.ℓin.cont_dv hCc RV
  obtain ⟨Mvv, hMvv0, hMvv⟩ := exists_bound_on (G := ℝ) K.ℓin.cont_dvv hCc RV
  obtain ⟨MDvv, hMDvv0, hMDvv⟩ := exists_bound_on (G := E × ℝ →L[ℝ] ℝ) K.ℓin.cont_D_dvv hCc RV
  obtain ⟨MDωv, hMDωv0, hMDωv⟩ :=
    exists_bound_on (G := E × ℝ →L[ℝ] (E →L[ℝ] ℝ)) K.ℓin.cont_D_dωv hCc RV
  set v : E → X → ℝ := fun ω x => ⟪K.φ x, K.hstar hconv ω⟫ with hvdef
  have cb1 := comp_bounds (Φ := K.ℓout.f)
    (DΦ := fun ω v y => (K.ℓout.dω ω v y).coprod (K.ℓout.dv ω v y • ContinuousLinearMap.id ℝ ℝ))
    K.ℓout.hasFDerivAt hCv (R := RV) (MΦ := Mf) (MD := Mdω + Mdv) (v := v) hMf
    (fun ω hω w hw y => (norm_coprod_le' _ _).trans (add_le_add (hMdω ω hω w hw y)
      ((norm_smul_id_le _).trans (by simpa [Real.norm_eq_abs] using hMdv ω hω w hw y))))
    (by positivity) hv hLv
  have cb2 := comp_bounds (Φ := K.ℓout.dω) (DΦ := K.ℓout.D_dω) K.ℓout.hasFDerivAt_dωO hCv
    (R := RV) (v := v) hMdω hMDdω hMDdω0 hv hLv
  have cb3 := comp_bounds (Φ := K.ℓout.dv) (DΦ := K.ℓout.D_dv) K.ℓout.hasFDerivAt_dvO hCv
    (R := RV) (v := v) hMdv hMDdv hMDdv0 hv hLv
  have cb4 := comp_bounds (Φ := K.ℓin.dv)
    (DΦ := fun ω v y => (K.ℓin.dωv ω v y).coprod (K.ℓin.dvv ω v y • ContinuousLinearMap.id ℝ ℝ))
    K.ℓin.hasFDerivAt_dv hCv (R := RV) (MΦ := Mid) (MD := Mωv + Mvv) (v := v) hMid
    (fun ω hω w hw y => (norm_coprod_le' _ _).trans (add_le_add (hMωv ω hω w hw y)
      ((norm_smul_id_le _).trans (by simpa [Real.norm_eq_abs] using hMvv ω hω w hw y))))
    (by positivity) hv hLv
  have cb5 := comp_bounds (Φ := K.ℓin.dvv) (DΦ := K.ℓin.D_dvv) K.ℓin.hasFDerivAt_dvv hCv
    (R := RV) (v := v) hMvv hMDvv hMDvv0 hv hLv
  have cb6 := comp_bounds (Φ := K.ℓin.dωv) (DΦ := K.ℓin.D_dωv) K.ℓin.hasFDerivAt_dωv hCv
    (R := RV) (v := v) hMωv hMDωv hMDωv0 hv hLv
  have hw : ∀ z : X × Y, ‖K.φ z.1‖ ≤ sκ := fun z => K.norm_φ_le z.1
  have hwm : StronglyMeasurable fun z : X × Y => K.φ z.1 := K.φ_meas.comp_measurable measurable_fst
  -- the constants
  set c1 := maxConst Q.d * (Mf + Q.R * (‖Q.e‖ * ((Mdω + Mdv) * (1 + Lv))))
  set c2 := maxConst Q.d * (Mdω * 1 + Q.R * (‖Q.e‖ * (MDdω * (1 + Lv) * 1)))
  set c3 := maxConst Q.d * (Mdv * sκ + Q.R * (‖Q.e‖ * (MDdv * (1 + Lv) * sκ)))
  set c4 := maxConst Q.d * (Mid * sκ + Q.R * (‖Q.e‖ * ((Mωv + Mvv) * (1 + Lv) * sκ)))
  set c5 := maxConst Q.d * (Mvv * sκ * sκ + Q.R * (‖Q.e‖ * (MDvv * (1 + Lv) * sκ * sκ)))
  set c6 := maxConst Q.d * (Mωv * sκ + Q.R * (‖Q.e‖ * (MDωv * (1 + Lv) * sκ)))
  have hmc := maxConst_nonneg Q.d
  have hR0 := Q.hR.le
  refine ⟨max c1 (max c2 c3), max c4 (max c5 c6), le_max_of_le_left (by positivity),
    le_max_of_le_left (by positivity), fun n m hn hm => ?_⟩
  have hπ1 : MeasurePreserving (fun s : Smp n, m => s.1) (K.sampleMeasure n m)
      (iidMeasure K.P n) := measurePreserving_fst
  have hπ2 : MeasurePreserving (fun s : Smp n, m => s.2) (K.sampleMeasure n m)
      (iidMeasure K.Q m) := measurePreserving_snd
  -- (1) `δ_out`
  have L1 := lifted_maximal K.Q hπ2 Q hQ
    (fun ω (z : X × Y) => K.ℓout.f ω ⟪K.φ z.1, K.hstar hconv ω⟫ z.2)
    (fun ω => stronglyMeasurable_comp_eval K.φ K.φ_meas (cont_slice2 K.ℓout.cont_f ω) _)
    (L := (Mdω + Mdv) * (1 + Lv)) hMf0 (by positivity) (fun ω hω z => cb1.1 ω hω z.1 z.2)
    (fun ω hω ω' hω' z => cb1.2 ω hω ω' hω' z.1 z.2) hm
  -- (2) `∂_ω δ_out`
  have L2 := lifted_maximal_rankOne K.Q hπ2 Q hQ
    (fun ω (z : X × Y) => K.ℓout.dω ω ⟪K.φ z.1, K.hstar hconv ω⟫ z.2) (fun _ => (1 : ℝ))
    (fun ω => stronglyMeasurable_comp_eval K.φ K.φ_meas (cont_slice2 K.ℓout.cont_dω ω) _)
    stronglyMeasurable_const (Lℓ := MDdω * (1 + Lv)) hMdω0 (by positivity) zero_le_one
    (fun _ => by simp)
    (fun ω hω z => cb2.1 ω hω z.1 z.2) (fun ω hω ω' hω' z => cb2.2 ω hω ω' hω' z.1 z.2) hm
  -- (3) `∂_h δ_out`
  have L3 := lifted_maximal K.Q hπ2 Q hQ
    (fun ω (z : X × Y) => K.ℓout.dv ω ⟪K.φ z.1, K.hstar hconv ω⟫ z.2 • K.φ z.1)
    (fun ω => (stronglyMeasurable_comp_eval K.φ K.φ_meas (cont_slice2 K.ℓout.cont_dv ω) _).smul hwm)
    (L := MDdv * (1 + Lv) * sκ) (mul_nonneg hMdv0 hsκ) (by positivity)
    (fun ω hω z => by
      rw [norm_smul]; exact mul_le_mul (cb3.1 ω hω z.1 z.2) (hw z) (norm_nonneg _) hMdv0)
    (fun ω hω ω' hω' z => by
      rw [← sub_smul, norm_smul]
      calc ‖_‖ * ‖K.φ z.1‖ ≤ (MDdv * (1 + Lv) * ‖ω - ω'‖) * sκ :=
            mul_le_mul (cb3.2 ω hω ω' hω' z.1 z.2) (hw z) (norm_nonneg _) (by positivity)
        _ = MDdv * (1 + Lv) * sκ * ‖ω - ω'‖ := by ring) hm
  -- (4) `∂_h δ_in`
  have L4 := lifted_maximal K.P hπ1 Q hQ
    (fun ω (z : X × Y) => K.ℓin.dv ω ⟪K.φ z.1, K.hstar hconv ω⟫ z.2 • K.φ z.1)
    (fun ω => (stronglyMeasurable_comp_eval K.φ K.φ_meas (cont_slice2 K.ℓin.cont_dv ω) _).smul hwm)
    (L := (Mωv + Mvv) * (1 + Lv) * sκ) (mul_nonneg hMid0 hsκ) (by positivity)
    (fun ω hω z => by
      rw [norm_smul]; exact mul_le_mul (cb4.1 ω hω z.1 z.2) (hw z) (norm_nonneg _) hMid0)
    (fun ω hω ω' hω' z => by
      rw [← sub_smul, norm_smul]
      calc ‖_‖ * ‖K.φ z.1‖ ≤ ((Mωv + Mvv) * (1 + Lv) * ‖ω - ω'‖) * sκ :=
            mul_le_mul (cb4.2 ω hω ω' hω' z.1 z.2) (hw z) (norm_nonneg _) (by positivity)
        _ = (Mωv + Mvv) * (1 + Lv) * sκ * ‖ω - ω'‖ := by ring) hn
  -- (5) `∂²_h δ_in`
  have hi : StronglyMeasurable fun z : X × Y => innerSL ℝ (K.φ z.1) :=
    (innerSL ℝ (E := H)).continuous.comp_stronglyMeasurable hwm
  have L5 := lifted_maximal_rankOne K.P hπ1 Q hQ
    (fun ω (z : X × Y) => K.ℓin.dvv ω ⟪K.φ z.1, K.hstar hconv ω⟫ z.2 • innerSL ℝ (K.φ z.1))
    (fun z : X × Y => K.φ z.1)
    (fun ω => (stronglyMeasurable_comp_eval K.φ K.φ_meas (cont_slice2 K.ℓin.cont_dvv ω) _).smul hi)
    hwm (Lℓ := MDvv * (1 + Lv) * sκ) (mul_nonneg hMvv0 hsκ) (by positivity) hsκ hw
    (fun ω hω z => by
      rw [norm_smul, innerSL_apply_norm]
      exact mul_le_mul (cb5.1 ω hω z.1 z.2) (hw z) (norm_nonneg _) hMvv0)
    (fun ω hω ω' hω' z => by
      rw [← sub_smul, norm_smul, innerSL_apply_norm]
      calc ‖_‖ * ‖K.φ z.1‖ ≤ (MDvv * (1 + Lv) * ‖ω - ω'‖) * sκ :=
            mul_le_mul (cb5.2 ω hω ω' hω' z.1 z.2) (hw z) (norm_nonneg _) (by positivity)
        _ = MDvv * (1 + Lv) * sκ * ‖ω - ω'‖ := by ring) hn
  -- (6) `∂²_{ω,h} δ_in`
  have L6 := lifted_maximal_rankOne K.P hπ1 Q hQ
    (fun ω (z : X × Y) => K.ℓin.dωv ω ⟪K.φ z.1, K.hstar hconv ω⟫ z.2) (fun z : X × Y => K.φ z.1)
    (fun ω => stronglyMeasurable_comp_eval K.φ K.φ_meas (cont_slice2 K.ℓin.cont_dωv ω) _)
    hwm (Lℓ := MDωv * (1 + Lv)) hMωv0 (by positivity) hsκ hw
    (fun ω hω z => cb6.1 ω hω z.1 z.2) (fun ω hω ω' hω' z => cb6.2 ω hω ω' hω' z.1 z.2) hn
  -- rewrite the error terms
  have E1 := K.errorTerms_δout_eq hconv (fun s : Smp n, m => s.1) (fun s => s.2)
  have E2 := K.errorTerms_dω_δout_eq hconv (fun s : Smp n, m => s.1) (fun s => s.2)
  have E3 := K.errorTerms_dh_δout_eq hconv (fun s : Smp n, m => s.1) (fun s => s.2)
  have E4 := K.errorTerms_dh_δin_eq hconv (fun s : Smp n, m => s.1) (fun s => s.2)
  have E5 := K.errorTerms_dh2_δin_eq hconv (fun s : Smp n, m => s.1) (fun s => s.2)
  have E6 := K.errorTerms_dωh_δin_eq hconv (fun s : Smp n, m => s.1) (fun s => s.2)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · unfold expSup; simp only [E1]
    exact le_div_sqrt_max L1.2 (le_max_left _ _)
  · unfold expSup; simp only [E2]
    exact le_div_sqrt_max L2.2 (le_max_of_le_right (le_max_left _ _))
  · unfold expSup; simp only [E3]
    exact le_div_sqrt_max L3.2 (le_max_of_le_right (le_max_right _ _))
  · unfold expSup; simp only [E4]
    exact le_div_sqrt_max L4.2 (le_max_left _ _)
  · unfold expSup; simp only [E5]
    exact le_div_sqrt_max L5.2 (le_max_of_le_right (le_max_left _ _))
  · unfold expSup; simp only [E6]
    exact le_div_sqrt_max L6.2 (le_max_of_le_right (le_max_right _ _))
  · simp only [E1]; exact L1.1
  · simp only [E2]; exact L2.1
  · simp only [E3]; exact L3.1
  · simp only [E4]; exact L4.1
  · simp only [E5]; exact L5.1
  · simp only [E6]; exact L6.1

end PopulationKBO

end KBO
