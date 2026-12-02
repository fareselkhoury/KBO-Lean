/-
# Point-wise error decomposition (Appendix E.1: Lemma H.1, Propositions E.1 and E.4)

For a fixed parameter, we compare the population quantities (at the population inner solution)
with the empirical ones (at the empirical inner solution). The total gradient of
Proposition B.4 / Equation (4) is encoded as `totalGrad`.

The results are stated for abstract objects so that they apply verbatim to the population
problem and its plug-in estimator; the hypotheses are exactly the conclusions of
Propositions B.3, D.1–D.4, E.2 and E.3 of the paper.
-/
import KBO.Coercive

open scoped RealInnerProductSpace
open ContinuousLinearMap

namespace KBO

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def totalGrad (gω : E →L[ℝ] ℝ) (A : E →L[ℝ] H) (a : H) : E →L[ℝ] ℝ :=
  gω + (innerSL ℝ a).comp A

theorem norm_innerSL_comp_le (u : H) (T : E →L[ℝ] H) : ‖(innerSL ℝ u).comp T‖ ≤ ‖u‖ * ‖T‖ :=
  (opNorm_comp_le _ _).trans (by rw [innerSL_apply_norm])

/-- **Lemma H.1, in solution form.** -/
theorem totalGrad_sub_le [CompleteSpace H] {lam Cin Cout : ℝ} (hlam : 0 < lam)
    {gω gωhat : E →L[ℝ] ℝ} {A Ahat : E →L[ℝ] H} {B Bhat : H →L[ℝ] H} {d dhat a ahat : H}
    (hB : Coercive B lam) (hBhat : Coercive Bhat lam) (ha : B a + d = 0) (hahat : Bhat ahat + dhat = 0)
    (hA : ‖A‖ ≤ Cin) (hAhat : ‖Ahat‖ ≤ Cin) (hd : ‖d‖ ≤ Cout) :
    ‖totalGrad gω A a - totalGrad gωhat Ahat ahat‖ ≤
      ‖gω - gωhat‖ + Cin / lam * ‖d - dhat‖ + Cout * Cin / lam ^ 2 * ‖B - Bhat‖
        + Cout / lam * ‖A - Ahat‖ := by
  -- auxiliary solution `B̂ a' + d = 0`
  obtain ⟨a', ha'⟩ := hBhat.exists_eq hlam (-d)
  have hCin : 0 ≤ Cin := (norm_nonneg _).trans hA
  have hCout : 0 ≤ Cout := (norm_nonneg _).trans hd
  -- bounds on the solutions
  have h_a : ‖a‖ ≤ ‖d‖ / lam := by
    have : B a = -d := by rw [eq_neg_iff_add_eq_zero]; exact ha
    simpa using hB.norm_le_of_eq hlam this
  have h_a' : ‖a'‖ ≤ ‖d‖ / lam := by simpa using hBhat.norm_le_of_eq hlam ha'
  have h_aa' : ‖a - a'‖ ≤ ‖B - Bhat‖ * ‖a‖ / lam := by
    have h1 : Bhat (a - a') = (Bhat - B) a := by
      have : B a = -d := by rw [eq_neg_iff_add_eq_zero]; exact ha
      rw [map_sub, ha', sub_apply, this]
    have h2 := hBhat.norm_le_of_eq hlam h1
    calc ‖a - a'‖ ≤ ‖(Bhat - B) a‖ / lam := h2
      _ ≤ ‖Bhat - B‖ * ‖a‖ / lam := by gcongr; exact le_opNorm _ _
      _ = ‖B - Bhat‖ * ‖a‖ / lam := by rw [norm_sub_rev]
  have h_a'ahat : ‖a' - ahat‖ ≤ ‖d - dhat‖ / lam := by
    have h1 : Bhat (a' - ahat) = dhat - d := by
      have : Bhat ahat = -dhat := by rw [eq_neg_iff_add_eq_zero]; exact hahat
      rw [map_sub, ha', this]; abel
    have := hBhat.norm_le_of_eq hlam h1
    rwa [norm_sub_rev dhat d] at this
  -- decomposition
  have hdecomp : totalGrad gω A a - totalGrad gωhat Ahat ahat =
      (gω - gωhat) + ((innerSL ℝ (a - a')).comp A + (innerSL ℝ a').comp (A - Ahat)
        + (innerSL ℝ (a' - ahat)).comp Ahat) := by
    simp only [totalGrad, map_sub, sub_comp, comp_sub]
    abel
  rw [hdecomp]
  have t1 := norm_innerSL_comp_le (a - a') A
  have t2 := norm_innerSL_comp_le a' (A - Ahat)
  have t3 := norm_innerSL_comp_le (a' - ahat) Ahat
  calc _ ≤ ‖gω - gωhat‖ + (‖(innerSL ℝ (a - a')).comp A‖ + ‖(innerSL ℝ a').comp (A - Ahat)‖
          + ‖(innerSL ℝ (a' - ahat)).comp Ahat‖) := by
        refine (norm_add_le _ _).trans (add_le_add_left ?_ _)
        exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ ‖gω - gωhat‖ + (‖B - Bhat‖ * (Cout / lam) / lam * Cin + Cout / lam * ‖A - Ahat‖
          + ‖d - dhat‖ / lam * Cin) := by
        gcongr
        · refine t1.trans ?_
          gcongr
          refine h_aa'.trans ?_
          gcongr
          exact h_a.trans (by gcongr)
        · exact t2.trans (by gcongr; exact h_a'.trans (by gcongr))
        · exact t3.trans (by gcongr)
    _ = _ := by field_simp; ring

/-- **Proposition E.1.** -/
theorem inner_solution_error {lam : ℝ} (hlam : 0 < lam) {g ghat : H → H} {hstar hhat : H}
    (hmono : StronglyMonotone ghat lam) (hhat0 : ghat hhat = 0) (hstar0 : g hstar = 0) :
    ‖hstar - hhat‖ ≤ ‖g hstar - ghat hstar‖ / lam := by
  rw [hstar0, zero_sub, norm_neg]
  exact hmono.norm_sub_le hlam hhat0 hstar

/-- **Proposition E.4 (value function).** -/
theorem value_error_bound {lam Cout : ℝ} (hlam : 0 < lam) {g ghat : H → H} {Lout Louthat : H → ℝ}
    {hstar hhat : H} (hmono : StronglyMonotone ghat lam) (hhat0 : ghat hhat = 0)
    (hstar0 : g hstar = 0) (hCout : 0 ≤ Cout)
    (hLip : |Louthat hstar - Louthat hhat| ≤ Cout * ‖hstar - hhat‖) :
    |Lout hstar - Louthat hhat| ≤ |Lout hstar - Louthat hstar| + Cout / lam * ‖g hstar - ghat hstar‖ := by
  have h1 := inner_solution_error hlam hmono hhat0 hstar0
  calc |Lout hstar - Louthat hhat|
      = |(Lout hstar - Louthat hstar) + (Louthat hstar - Louthat hhat)| := by ring_nf
    _ ≤ |Lout hstar - Louthat hstar| + |Louthat hstar - Louthat hhat| := abs_add _ _
    _ ≤ |Lout hstar - Louthat hstar| + Cout * (‖g hstar - ghat hstar‖ / lam) := by
        gcongr; exact hLip.trans (by gcongr)
    _ = _ := by ring

structure GradErrorData (E H : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (lam Cin Cout : ℝ) where
  /-- population inner/outer solutions -/
  hstar : H
  hhat : H
  g : H → H                  -- `∂_h L_in(ω, ·)`
  gω : E →L[ℝ] ℝ             -- `∂_ω L_out(ω, h⋆)`
  A : E →L[ℝ] H              -- `∂²_{ω,h} L_in(ω, h⋆)`
  B : H →L[ℝ] H              -- `∂²_h L_in(ω, h⋆)`
  d : H                      -- `∂_h L_out(ω, h⋆)`
  a : H                      -- population adjoint `a⋆_ω`
  /-- empirical objects, as functions of the inner variable -/
  ghat : H → H                  -- `∂_h L̂_in(ω, ·)`
  gωhat : H → E →L[ℝ] ℝ         -- `∂_ω L̂_out(ω, ·)`
  Ahat : H → E →L[ℝ] H          -- `∂²_{ω,h} L̂_in(ω, ·)`
  Bhat : H → H →L[ℝ] H          -- `∂²_h L̂_in(ω, ·)`
  dhat : H → H                  -- `∂_h L̂_out(ω, ·)`
  ahat : H                      -- empirical adjoint `â_ω`
  /-- optimality conditions -/
  g_hstar : g hstar = 0
  ghat_hhat : ghat hhat = 0
  adj : B a + d = 0
  adj_hat : Bhat hhat ahat + dhat hhat = 0
  /-- Proposition B.3 -/
  mono : StronglyMonotone ghat lam
  coercive : Coercive B lam
  coercive_hat : Coercive (Bhat hhat) lam
  /-- Proposition E.2 (Lipschitz estimates) -/
  lip_gω : ‖gωhat hstar - gωhat hhat‖ ≤ Cout * ‖hstar - hhat‖
  lip_d : ‖dhat hstar - dhat hhat‖ ≤ Cout * ‖hstar - hhat‖
  lip_B : ‖Bhat hstar - Bhat hhat‖ ≤ Cin * ‖hstar - hhat‖
  lip_A : ‖Ahat hstar - Ahat hhat‖ ≤ Cin * ‖hstar - hhat‖
  /-- Proposition E.3 (bounds) -/
  bd_d : ‖d‖ ≤ Cout
  bd_A : ‖A‖ ≤ Cin
  bd_Ahat : ‖Ahat hhat‖ ≤ Cin

namespace GradErrorData

variable {lam Cin Cout : ℝ} (D : GradErrorData E H lam Cin Cout)

noncomputable def dω_δout : ℝ := ‖D.gω - D.gωhat D.hstar‖
noncomputable def dh_δout : ℝ := ‖D.d - D.dhat D.hstar‖
noncomputable def dh_δin : ℝ := ‖D.g D.hstar - D.ghat D.hstar‖
noncomputable def dh2_δin : ℝ := ‖D.B - D.Bhat D.hstar‖
noncomputable def dωh_δin : ℝ := ‖D.A - D.Ahat D.hstar‖

/-- **Proposition E.4 (gradient).** -/
theorem grad_error_bound [CompleteSpace H] (hlam : 0 < lam) :
    ‖totalGrad D.gω D.A D.a - totalGrad (D.gωhat D.hhat) (D.Ahat D.hhat) D.ahat‖ ≤
      D.dω_δout + Cin / lam * D.dh_δout + Cout * Cin / lam ^ 2 * D.dh2_δin
        + Cout / lam * D.dωh_δin
        + Cout / lam * (1 + 2 * Cin / lam + Cin ^ 2 / lam ^ 2) * D.dh_δin := by
  have hCin : 0 ≤ Cin := (norm_nonneg _).trans D.bd_A
  have hCout : 0 ≤ Cout := (norm_nonneg _).trans D.bd_d
  have hh : ‖D.hstar - D.hhat‖ ≤ D.dh_δin / lam :=
    inner_solution_error hlam D.mono D.ghat_hhat D.g_hstar
  have key := totalGrad_sub_le (gω := D.gω) (gωhat := D.gωhat D.hhat) hlam D.coercive D.coercive_hat
    D.adj D.adj_hat D.bd_A D.bd_Ahat D.bd_d
  -- triangle inequalities through `h⋆`
  have e1 : ‖D.gω - D.gωhat D.hhat‖ ≤ D.dω_δout + Cout * ‖D.hstar - D.hhat‖ := by
    calc _ = ‖(D.gω - D.gωhat D.hstar) + (D.gωhat D.hstar - D.gωhat D.hhat)‖ := by abel_nf
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left D.lip_gω _)
  have e2 : ‖D.d - D.dhat D.hhat‖ ≤ D.dh_δout + Cout * ‖D.hstar - D.hhat‖ := by
    calc _ = ‖(D.d - D.dhat D.hstar) + (D.dhat D.hstar - D.dhat D.hhat)‖ := by abel_nf
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left D.lip_d _)
  have e3 : ‖D.B - D.Bhat D.hhat‖ ≤ D.dh2_δin + Cin * ‖D.hstar - D.hhat‖ := by
    calc _ = ‖(D.B - D.Bhat D.hstar) + (D.Bhat D.hstar - D.Bhat D.hhat)‖ := by abel_nf
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left D.lip_B _)
  have e4 : ‖D.A - D.Ahat D.hhat‖ ≤ D.dωh_δin + Cin * ‖D.hstar - D.hhat‖ := by
    calc _ = ‖(D.A - D.Ahat D.hstar) + (D.Ahat D.hstar - D.Ahat D.hhat)‖ := by abel_nf
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left D.lip_A _)
  refine key.trans ?_
  have hlam2 : 0 < lam ^ 2 := by positivity
  calc _ ≤ (D.dω_δout + Cout * (D.dh_δin / lam))
        + Cin / lam * (D.dh_δout + Cout * (D.dh_δin / lam))
        + Cout * Cin / lam ^ 2 * (D.dh2_δin + Cin * (D.dh_δin / lam))
        + Cout / lam * (D.dωh_δin + Cin * (D.dh_δin / lam)) := by
        gcongr
        · exact e1.trans (by gcongr)
        · exact e2.trans (by gcongr)
        · exact e3.trans (by gcongr)
        · exact e4.trans (by gcongr)
    _ = _ := by field_simp; ring

end GradErrorData

end KBO
