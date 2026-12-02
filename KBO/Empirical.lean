/-
# The empirical kernel bilevel problem and Proposition 3.1

## RKHS model
Following the paper's Assumptions (A)–(B), the RKHS is modelled through a *feature map* into a
real Hilbert space, and functions are evaluated through the reproducing property. Every RKHS is
of this form, and conversely.

## Losses
Assumption (D) is encoded by explicit partial derivatives with joint Fréchet differentiability:
* `Loss1`: a loss with its first partial derivatives (used for the outer loss);
* `Loss2`: additionally its second partial derivatives (used for the inner loss).
Assumption (E) (convexity of the inner loss in its second argument) is the hypothesis `hconv`.

## Empirical problem
Given inner and outer samples, we define the empirical inner and outer objectives, the empirical
inner solution and the empirical value function.

## Main result
`EmpiricalKBO.prop_3_1`: the gradient of the empirical value function equals the plug-in
estimator of the total gradient (Equation (4)), where the empirical adjoint is the unique
minimizer of the empirical adjoint objective (Equation (5)). Hence implicit differentiation of
the empirical value function and plug-in estimation of the gradient commute (Figure 1).
-/
import KBO.ImplicitDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Deriv

open scoped RealInnerProductSpace
open Filter Topology ContinuousLinearMap Finset

namespace KBO

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {X Y : Type*}

structure Loss1 (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : E → ℝ → Y → ℝ
  dω : E → ℝ → Y → E →L[ℝ] ℝ
  dv : E → ℝ → Y → ℝ
  hasFDerivAt : ∀ ω v y, HasFDerivAt (fun q : E × ℝ => f q.1 q.2 y)
    ((dω ω v y).coprod (dv ω v y • ContinuousLinearMap.id ℝ ℝ)) (ω, v)

/-- A point-wise loss with second-order partial derivatives (Assumption (D)). -/
structure Loss2 (E Y : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] extends Loss1 E Y where
  dωv : E → ℝ → Y → E →L[ℝ] ℝ
  dvv : E → ℝ → Y → ℝ
  hasFDerivAt_dv : ∀ ω v y, HasFDerivAt (fun q : E × ℝ => dv q.1 q.2 y)
    ((dωv ω v y).coprod (dvv ω v y • ContinuousLinearMap.id ℝ ℝ)) (ω, v)

theorem hasFDerivAt_comp_eval {f : E → ℝ → Y → ℝ} {df : E → ℝ → Y → E →L[ℝ] ℝ}
    {dfv : E → ℝ → Y → ℝ}
    (hf : ∀ ω v y, HasFDerivAt (fun q : E × ℝ => f q.1 q.2 y)
      ((df ω v y).coprod (dfv ω v y • ContinuousLinearMap.id ℝ ℝ)) (ω, v))
    (u : H) (y : Y) (p : E × H) :
    HasFDerivAt (fun p : E × H => f p.1 ⟪u, p.2⟫ y)
      ((df p.1 ⟪u, p.2⟫ y).comp (fst ℝ E H)
        + dfv p.1 ⟪u, p.2⟫ y • (innerSL ℝ u).comp (snd ℝ E H)) p := by
  set Q : E × H →L[ℝ] E × ℝ := (fst ℝ E H).prod ((innerSL ℝ u).comp (snd ℝ E H)) with hQ
  have hQp : Q p = (p.1, ⟪u, p.2⟫) := by simp [Q]
  have hD := hf p.1 ⟪u, p.2⟫ y
  rw [← hQp] at hD
  have := hD.comp p Q.hasFDerivAt
  convert this using 1

namespace Loss1

variable (ℓ : Loss1 E Y)

theorem hasDerivAt_v (ω : E) (v : ℝ) (y : Y) :
    HasDerivAt (fun v => ℓ.f ω v y) (ℓ.dv ω v y) v := by
  have := (ℓ.hasFDerivAt ω v y).comp v (hasFDerivAt_prodMk_right ω v)
  simpa using this.hasDerivAt

theorem dv_mono {ω : E} {y : Y} (hconv : ConvexOn ℝ Set.univ (fun v => ℓ.f ω v y)) {a b : ℝ}
    (hab : a ≤ b) : ℓ.dv ω a y ≤ ℓ.dv ω b y := by
  have hm := hconv.monotoneOn_deriv (fun x _ => (ℓ.hasDerivAt_v ω x y).differentiableAt)
  have := hm (Set.mem_univ a) (Set.mem_univ b) hab
  rwa [(ℓ.hasDerivAt_v ω a y).deriv, (ℓ.hasDerivAt_v ω b y).deriv] at this

theorem dv_sub_mul_sub_nonneg {ω : E} {y : Y}
    (hconv : ConvexOn ℝ Set.univ (fun v => ℓ.f ω v y)) (a b : ℝ) :
    0 ≤ (ℓ.dv ω a y - ℓ.dv ω b y) * (a - b) := by
  rcases le_total a b with h | h
  · have := ℓ.dv_mono hconv h; nlinarith
  · have := ℓ.dv_mono hconv h; nlinarith

end Loss1

/-- An instance of the empirical kernel bilevel problem (KBO-hat). -/
structure EmpiricalKBO (E H X Y : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  φ : X → H
  /-- inner and outer point-wise losses -/
  ℓin : Loss2 E Y
  ℓout : Loss1 E Y
  lam : ℝ
  lam_pos : 0 < lam
  /-- sample sizes and samples -/
  n : ℕ
  m : ℕ
  z : Fin n → X × Y
  z' : Fin m → X × Y

namespace EmpiricalKBO

variable (K : EmpiricalKBO E H X Y)

noncomputable def Lin (ω : E) (h : H) : ℝ :=
  (1 / K.n : ℝ) * ∑ i, K.ℓin.f ω ⟪K.φ (K.z i).1, h⟫ (K.z i).2 + K.lam / 2 * ‖h‖ ^ 2

noncomputable def gIn (p : E × H) : H :=
  (1 / K.n : ℝ) • ∑ i, K.ℓin.dv p.1 ⟪K.φ (K.z i).1, p.2⟫ (K.z i).2 • K.φ (K.z i).1 + K.lam • p.2

noncomputable def Lout (p : E × H) : ℝ :=
  (1 / K.m : ℝ) * ∑ j, K.ℓout.f p.1 ⟪K.φ (K.z' j).1, p.2⟫ (K.z' j).2

noncomputable def dOut (ω : E) (h : H) : H :=
  (1 / K.m : ℝ) • ∑ j, K.ℓout.dv ω ⟪K.φ (K.z' j).1, h⟫ (K.z' j).2 • K.φ (K.z' j).1

noncomputable def dωOut (ω : E) (h : H) : E →L[ℝ] ℝ :=
  (1 / K.m : ℝ) • ∑ j, K.ℓout.dω ω ⟪K.φ (K.z' j).1, h⟫ (K.z' j).2

noncomputable def crossIn (ω : E) (h : H) : E →L[ℝ] H :=
  (1 / K.n : ℝ) • ∑ i, (K.ℓin.dωv ω ⟪K.φ (K.z i).1, h⟫ (K.z i).2).smulRight (K.φ (K.z i).1)

noncomputable def hessIn (ω : E) (h : H) : H →L[ℝ] H :=
  (1 / K.n : ℝ) • ∑ i, (K.ℓin.dvv ω ⟪K.φ (K.z i).1, h⟫ (K.z i).2 • innerSL ℝ (K.φ (K.z i).1)).smulRight
      (K.φ (K.z i).1) + K.lam • ContinuousLinearMap.id ℝ H

noncomputable def Ladj (ω : E) (h : H) (a : H) : ℝ :=
  (1 / 2 : ℝ) * ((1 / K.n : ℝ) * ∑ i, K.ℓin.dvv ω ⟪K.φ (K.z i).1, h⟫ (K.z i).2 *
      ⟪K.φ (K.z i).1, a⟫ ^ 2)
    + (1 / K.m : ℝ) * ∑ j, K.ℓout.dv ω ⟪K.φ (K.z' j).1, h⟫ (K.z' j).2 * ⟪K.φ (K.z' j).1, a⟫
    + K.lam / 2 * ‖a‖ ^ 2

noncomputable def gradPlugin (ω : E) (h : H) (a : H) : E →L[ℝ] ℝ :=
  (1 / K.m : ℝ) • ∑ j, K.ℓout.dω ω ⟪K.φ (K.z' j).1, h⟫ (K.z' j).2
    + (1 / K.n : ℝ) • ∑ i, ⟪K.φ (K.z i).1, a⟫ • K.ℓin.dωv ω ⟪K.φ (K.z i).1, h⟫ (K.z i).2

/-! ### Derivatives (Propositions B.1 and B.2 for the empirical objectives) -/

/-- The joint derivative of the empirical inner gradient. -/
noncomputable def gIn' (p : E × H) : E × H →L[ℝ] H :=
  (1 / K.n : ℝ) • ∑ i, ((K.ℓin.dωv p.1 ⟪K.φ (K.z i).1, p.2⟫ (K.z i).2).comp (fst ℝ E H)
      + K.ℓin.dvv p.1 ⟪K.φ (K.z i).1, p.2⟫ (K.z i).2 • (innerSL ℝ (K.φ (K.z i).1)).comp
        (snd ℝ E H)).smulRight (K.φ (K.z i).1)
    + K.lam • snd ℝ E H

theorem hasFDerivAt_gIn (p : E × H) : HasFDerivAt K.gIn (K.gIn' p) p := by
  have hs : HasFDerivAt (fun q : E × H => ∑ i, K.ℓin.dv q.1 ⟪K.φ (K.z i).1, q.2⟫ (K.z i).2
      • K.φ (K.z i).1) (∑ i, ((K.ℓin.dωv p.1 ⟪K.φ (K.z i).1, p.2⟫ (K.z i).2).comp (fst ℝ E H)
      + K.ℓin.dvv p.1 ⟪K.φ (K.z i).1, p.2⟫ (K.z i).2 • (innerSL ℝ (K.φ (K.z i).1)).comp
        (snd ℝ E H)).smulRight (K.φ (K.z i).1)) p :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (hasFDerivAt_comp_eval K.ℓin.hasFDerivAt_dv (K.φ (K.z i).1) (K.z i).2 p).smul_const _
  have := (hs.const_smul (1 / K.n : ℝ)).add ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).const_smul K.lam)
  exact this

theorem gIn'_inl (p : E × H) (v : E) : K.gIn' p (v, 0) = K.crossIn p.1 p.2 v := by
  simp [gIn', crossIn]

theorem gIn'_inr (p : E × H) (k : H) : K.gIn' p (0, k) = K.hessIn p.1 p.2 k := by
  simp [gIn', hessIn]

/-- The joint derivative of the empirical outer objective. -/
noncomputable def Lout' (p : E × H) : E × H →L[ℝ] ℝ :=
  (1 / K.m : ℝ) • ∑ j, ((K.ℓout.dω p.1 ⟪K.φ (K.z' j).1, p.2⟫ (K.z' j).2).comp (fst ℝ E H)
      + K.ℓout.dv p.1 ⟪K.φ (K.z' j).1, p.2⟫ (K.z' j).2 • (innerSL ℝ (K.φ (K.z' j).1)).comp
        (snd ℝ E H))

theorem hasFDerivAt_Lout (p : E × H) : HasFDerivAt K.Lout (K.Lout' p) p := by
  unfold Lout Lout'
  have := (HasFDerivAt.fun_sum (u := Finset.univ)
    fun j _ => hasFDerivAt_comp_eval K.ℓout.hasFDerivAt (K.φ (K.z' j).1) (K.z' j).2 p).const_mul
      (1 / K.m : ℝ)
  simpa using this

theorem Lout'_inr (p : E × H) (k : H) : K.Lout' p (0, k) = ⟪K.dOut p.1 p.2, k⟫ := by
  simp [Lout', dOut, sum_inner, inner_smul_left, Finset.mul_sum]

theorem Lout'_inl (p : E × H) : (K.Lout' p).comp (inl ℝ E H) = K.dωOut p.1 p.2 := by
  ext v; simp [Lout', dωOut]

theorem hasFDerivAt_Lin (ω : E) (h : H) :
    HasFDerivAt (K.Lin ω) (innerSL ℝ (K.gIn (ω, h))) h := by
  have h1 : ∀ i, HasFDerivAt (fun h : H => K.ℓin.f ω ⟪K.φ (K.z i).1, h⟫ (K.z i).2)
      (K.ℓin.dv ω ⟪K.φ (K.z i).1, h⟫ (K.z i).2 • innerSL ℝ (K.φ (K.z i).1)) h := fun i =>
    (K.ℓin.hasDerivAt_v ω _ _).comp_hasFDerivAt h (innerSL ℝ (K.φ (K.z i).1)).hasFDerivAt
  have h2 := ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => h1 i).const_mul (1 / K.n : ℝ)).add
    (((hasStrictFDerivAt_norm_sq h).hasFDerivAt).const_mul (K.lam / 2))
  convert h2 using 1
  · ext k
    simp [gIn, Finset.mul_sum]
    ring

/-- **Assumption (E) implies strong monotonicity.** -/
theorem gIn_stronglyMonotone (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y))
    (ω : E) : StronglyMonotone (fun h => K.gIn (ω, h)) K.lam := by
  intro h h'
  have hsum : 0 ≤ ∑ i, (K.ℓin.dv ω ⟪K.φ (K.z i).1, h⟫ (K.z i).2
      - K.ℓin.dv ω ⟪K.φ (K.z i).1, h'⟫ (K.z i).2) * (⟪K.φ (K.z i).1, h⟫ - ⟪K.φ (K.z i).1, h'⟫) :=
    Finset.sum_nonneg fun i _ => K.ℓin.toLoss1.dv_sub_mul_sub_nonneg (hconv ω _) _ _
  have hdiff : K.gIn (ω, h) - K.gIn (ω, h') = (1 / K.n : ℝ) • ∑ i,
      (K.ℓin.dv ω ⟪K.φ (K.z i).1, h⟫ (K.z i).2 - K.ℓin.dv ω ⟪K.φ (K.z i).1, h'⟫ (K.z i).2)
        • K.φ (K.z i).1 + K.lam • (h - h') := by
    simp only [gIn, sub_smul, Finset.sum_sub_distrib, smul_sub]; abel
  have key : ⟪K.gIn (ω, h) - K.gIn (ω, h'), h - h'⟫ = (1 / K.n : ℝ) * ∑ i,
      (K.ℓin.dv ω ⟪K.φ (K.z i).1, h⟫ (K.z i).2 - K.ℓin.dv ω ⟪K.φ (K.z i).1, h'⟫ (K.z i).2)
        * (⟪K.φ (K.z i).1, h⟫ - ⟪K.φ (K.z i).1, h'⟫) + K.lam * ‖h - h'‖ ^ 2 := by
    simp only [hdiff, inner_add_left, real_inner_smul_left, sum_inner]
    rw [real_inner_self_eq_norm_sq]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sub_right]
  rw [key]
  have hn : (0 : ℝ) ≤ 1 / K.n := by positivity
  nlinarith [mul_nonneg hn hsum]

theorem gIn_eq_zero_of_isMinOn {ω : E} {h : H} (hmin : IsMinOn (K.Lin ω) Set.univ h) :
    K.gIn (ω, h) = 0 := by
  have := (hmin.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero (K.hasFDerivAt_Lin ω h)
  have h0 : ⟪K.gIn (ω, h), K.gIn (ω, h)⟫ = 0 := by
    have := congrArg (fun T : H →L[ℝ] ℝ => T (K.gIn (ω, h))) this
    simpa [innerSL_apply] using this
  exact inner_self_eq_zero.1 h0

theorem hessIn_symm (ω : E) (h : H) : Symm (K.hessIn ω h) := by
  intro x y
  simp only [hessIn, add_apply, smul_apply, ContinuousLinearMap.sum_apply, smulRight_apply,
    innerSL_apply, id_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    sum_inner, inner_sum, RCLike.conj_to_real, smul_eq_mul]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (K.φ (K.z i).1) x]; ring

theorem Ladj_eq (ω : E) (h a : H) :
    K.Ladj ω h a = (1 / 2 : ℝ) * ⟪a, K.hessIn ω h a⟫ + ⟪a, K.dOut ω h⟫ := by
  simp only [Ladj, hessIn, dOut, add_apply, smul_apply, ContinuousLinearMap.sum_apply,
    smulRight_apply, innerSL_apply, id_apply, inner_add_right, inner_smul_right, inner_sum,
    smul_eq_mul, ← real_inner_self_eq_norm_sq, Finset.mul_sum]
  simp only [real_inner_comm a (K.φ _)]
  ring_nf
  simp only [Finset.sum_mul]
  ring_nf

theorem hasFDerivAt_gIn_right (ω : E) (h : H) :
    HasFDerivAt (fun h => K.gIn (ω, h)) (K.hessIn ω h) h := by
  have := (K.hasFDerivAt_gIn (ω, h)).comp h (hasFDerivAt_prodMk_right ω h)
  convert this using 1
  ext k; simp [gIn'_inr]

/-- **Proposition B.3.** -/
theorem hessIn_coercive (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y))
    (ω : E) (h : H) : Coercive (K.hessIn ω h) K.lam :=
  Coercive.of_hasFDerivAt (K.gIn_stronglyMonotone hconv ω) (K.hasFDerivAt_gIn_right ω h)

/-! ### Proposition 3.1 -/

variable [CompleteSpace H]

/-- The data of the implicit-differentiation theorem for the empirical problem. -/
noncomputable def implicitData (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y))
    (hhat : E → H) (hmin : ∀ ω, IsMinOn (K.Lin ω) Set.univ (hhat ω)) (ω₀ : E) :
    ImplicitDiffData K.gIn hhat K.lam ω₀ where
  lam_pos := K.lam_pos
  crit ω := K.gIn_eq_zero_of_isMinOn (hmin ω)
  mono := K.gIn_stronglyMonotone hconv
  G' := K.gIn' (ω₀, hhat ω₀)
  hasFDerivAt := K.hasFDerivAt_gIn _

/-- **Proposition 3.1.** -/
theorem prop_3_1 (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y))
    (hhat : E → H) (hmin : ∀ ω, IsMinOn (K.Lin ω) Set.univ (hhat ω)) (ω₀ : E) :
    ∃! ahat : H, K.hessIn ω₀ (hhat ω₀) ahat + K.dOut ω₀ (hhat ω₀) = 0 ∧
      IsMinOn (K.Ladj ω₀ (hhat ω₀)) Set.univ ahat ∧
      HasFDerivAt (fun ω => K.Lout (ω, hhat ω)) (K.gradPlugin ω₀ (hhat ω₀) ahat) ω₀ := by
  set D := K.implicitData hconv hhat hmin ω₀
  have hB : D.B = K.hessIn ω₀ (hhat ω₀) := by
    ext k; simp [ImplicitDiffData.B, D, implicitData, gIn'_inr]
  have hA : D.A = K.crossIn ω₀ (hhat ω₀) := by
    ext v; simp [ImplicitDiffData.A, D, implicitData, gIn'_inl]
  have hcoer : Coercive (K.hessIn ω₀ (hhat ω₀)) K.lam := K.hessIn_coercive hconv _ _
  obtain ⟨a, ha⟩ := hcoer.exists_eq K.lam_pos (-K.dOut ω₀ (hhat ω₀))
  have hadj : K.hessIn ω₀ (hhat ω₀) a + K.dOut ω₀ (hhat ω₀) = 0 := by rw [ha]; abel
  refine ⟨a, ⟨hadj, ?_, ?_⟩, ?_⟩
  · -- `â` minimizes the adjoint objective
    have hmin' := adjoint_isMinOn (K.hessIn_symm ω₀ (hhat ω₀))
      (fun k => (mul_nonneg K.lam_pos.le (sq_nonneg _)).trans (hcoer k)) hadj
    have hL : K.Ladj ω₀ (hhat ω₀) = fun x => (1 / 2 : ℝ) * ⟪x, K.hessIn ω₀ (hhat ω₀) x⟫
        + ⟪x, K.dOut ω₀ (hhat ω₀)⟫ := funext (K.Ladj_eq _ _)
    rw [hL]; exact hmin'
  · -- the gradient of `F̂` is the plug-in estimator
    have := D.hasFDerivAt_value (K.hasFDerivAt_Lout _) (K.Lout'_inr _) (hB ▸ K.hessIn_symm _ _)
      (astar := a) (hB ▸ hadj)
    convert this using 1
    rw [K.Lout'_inl, hA]
    ext v
    simp [gradPlugin, dωOut, crossIn, inner_sum, inner_smul_right, Finset.mul_sum, real_inner_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  · -- uniqueness of the adjoint solution
    rintro b ⟨hb, -, -⟩
    have h1 : K.hessIn ω₀ (hhat ω₀) (b - a) = 0 := by
      rw [map_sub]; exact sub_eq_zero.2 (add_right_cancel (hb.trans hadj.symm))
    have h0 := hcoer.norm_le_of_eq K.lam_pos h1
    rw [norm_zero, zero_div] at h0
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-- **Proposition 3.1, equality form.** -/
theorem fderiv_Fhat_eq_gradPlugin (hconv : ∀ ω y, ConvexOn ℝ Set.univ (fun v => K.ℓin.f ω v y))
    (hhat : E → H) (hmin : ∀ ω, IsMinOn (K.Lin ω) Set.univ (hhat ω)) (ω₀ : E) (ahat : H)
    (hadj : K.hessIn ω₀ (hhat ω₀) ahat + K.dOut ω₀ (hhat ω₀) = 0) :
    fderiv ℝ (fun ω => K.Lout (ω, hhat ω)) ω₀ = K.gradPlugin ω₀ (hhat ω₀) ahat := by
  obtain ⟨a, ⟨ha, -, hF⟩, huniq⟩ := K.prop_3_1 hconv hhat hmin ω₀
  have : ahat = a := by
    have hcoer : Coercive (K.hessIn ω₀ (hhat ω₀)) K.lam := K.hessIn_coercive hconv _ _
    have h1 : K.hessIn ω₀ (hhat ω₀) (ahat - a) = 0 := by
      rw [map_sub]; exact sub_eq_zero.2 (add_right_cancel (hadj.trans ha.symm))
    have h0 := hcoer.norm_le_of_eq K.lam_pos h1
    rw [norm_zero, zero_div] at h0
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
  rw [this]; exact hF.fderiv

end EmpiricalKBO

end KBO
