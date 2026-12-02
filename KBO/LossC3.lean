/-
# Assumption (D) from a `C³` hypothesis

The losses of the formalization (`CLoss1`, `CLoss2`) carry explicit partial-derivative fields.
Here they are *constructed* from the paper's Assumption (D) itself: the loss is three times
continuously differentiable in the parameter and the prediction, with derivatives jointly
continuous in all variables (`IsC3Loss`, `CLoss1.ofC3`, `CLoss2.ofC3`). Every derivative field
is defined from `fderiv`, and all required differentiability and continuity properties are
proved. `IsC3Family.ofParam` covers losses obtained by composing a jointly `C³` function with a
continuous function of the label.

The constructions are carried out for a general normed space (instantiated at the product of the
parameter space and the reals).
-/
import KBO.Population
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Mul

set_option linter.unusedSectionVars false

open ContinuousLinearMap

namespace KBO

section Generic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Y : Type*} [TopologicalSpace Y]

structure IsC3Family (F : Y → V → ℝ) : Prop where
  contDiff : ∀ y, ContDiff ℝ 3 (F y)
  cont0 : Continuous fun p : V × Y => F p.2 p.1
  cont1 : Continuous fun p : V × Y => fderiv ℝ (F p.2) p.1
  cont2 : Continuous fun p : V × Y => fderiv ℝ (fderiv ℝ (F p.2)) p.1
  cont3 : Continuous fun p : V × Y => fderiv ℝ (fderiv ℝ (fderiv ℝ (F p.2))) p.1

/-- Derivatives of a family and the derived partial-derivative fields. -/
noncomputable def gD2 (F : Y → V → ℝ) (y : Y) (q : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (F y)) q
noncomputable def gD3 (F : Y → V → ℝ) (y : Y) (q : V) : V →L[ℝ] V →L[ℝ] V →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ (fderiv ℝ (F y))) q

/-- Precomposition with a continuous linear map. -/
noncomputable def preJ (j : E →L[ℝ] V) : (V →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := (compL ℝ E V ℝ).flip j

/-- Evaluation of a bilinear map at a fixed vector. -/
noncomputable def evIn (u : V) : (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) :=
  compL ℝ V (V →L[ℝ] ℝ) ℝ (apply ℝ ℝ u)

@[simp] theorem preJ_apply (j : E →L[ℝ] V) (L : V →L[ℝ] ℝ) (x : E) : preJ j L x = L (j x) := rfl
@[simp] theorem evIn_apply (u : V) (A : V →L[ℝ] V →L[ℝ] ℝ) (x : V) : evIn u A x = A x u := rfl

noncomputable def gdE (F : Y → V → ℝ) (j : E →L[ℝ] V) (y : Y) (q : V) : E →L[ℝ] ℝ :=
  preJ j (fderiv ℝ (F y) q)
noncomputable def gdu (F : Y → V → ℝ) (u : V) (y : Y) (q : V) : ℝ := fderiv ℝ (F y) q u
noncomputable def gDdE (F : Y → V → ℝ) (j : E →L[ℝ] V) (y : Y) (q : V) : V →L[ℝ] (E →L[ℝ] ℝ) :=
  (preJ j).comp (gD2 F y q)
noncomputable def gDdu (F : Y → V → ℝ) (u : V) (y : Y) (q : V) : V →L[ℝ] ℝ := evIn u (gD2 F y q)
noncomputable def gdEu (F : Y → V → ℝ) (j : E →L[ℝ] V) (u : V) (y : Y) (q : V) : E →L[ℝ] ℝ :=
  preJ j (gDdu F u y q)
noncomputable def gduu (F : Y → V → ℝ) (u : V) (y : Y) (q : V) : ℝ := gDdu F u y q u
noncomputable def gD3u (F : Y → V → ℝ) (u : V) (y : Y) (q : V) : V →L[ℝ] (V →L[ℝ] ℝ) :=
  (gD3 F y q).flip u
noncomputable def gdEu' (F : Y → V → ℝ) (j : E →L[ℝ] V) (u : V) (y : Y) (q : V) : E →L[ℝ] ℝ :=
  preJ j (gD2 F y q u)
noncomputable def gDdEu (F : Y → V → ℝ) (j : E →L[ℝ] V) (u : V) (y : Y) (q : V) :
    V →L[ℝ] (E →L[ℝ] ℝ) :=
  (preJ j).comp (gD3u F u y q)
noncomputable def gDduu (F : Y → V → ℝ) (u : V) (y : Y) (q : V) : V →L[ℝ] ℝ :=
  (gD3u F u y q).flip u

variable {F : Y → V → ℝ} (h : IsC3Family F) (j : E →L[ℝ] V) (u : V)
include h

theorem IsC3Family.hd1 (y : Y) (q : V) : HasFDerivAt (F y) (fderiv ℝ (F y) q) q :=
  ((h.contDiff y).differentiable (by norm_num) q).hasFDerivAt

theorem IsC3Family.hd2 (y : Y) (q : V) : HasFDerivAt (fderiv ℝ (F y)) (gD2 F y q) q :=
  ((((h.contDiff y).fderiv_right (m := 2) (by norm_num)).differentiable (by norm_num)) q).hasFDerivAt

theorem IsC3Family.hd3 (y : Y) (q : V) :
    HasFDerivAt (fun q => gD2 F y q) (gD3 F y q) q :=
  (((((h.contDiff y).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
    (by norm_num)).differentiable (by norm_num)) q).hasFDerivAt

theorem IsC3Family.hdE (y : Y) (q : V) : HasFDerivAt (fun q => gdE F j y q) (gDdE F j y q) q :=
  HasFDerivAt.comp (f := fderiv ℝ (F y)) q (preJ j).hasFDerivAt (h.hd2 y q)

theorem IsC3Family.hdu (y : Y) (q : V) : HasFDerivAt (fun q => gdu F u y q) (gDdu F u y q) q :=
  HasFDerivAt.comp (f := fderiv ℝ (F y)) q (apply ℝ ℝ u).hasFDerivAt (h.hd2 y q)

theorem IsC3Family.c_dE : Continuous fun p : V × Y => gdE F j p.2 p.1 :=
  Continuous.comp (f := fun p : V × Y => fderiv ℝ (F p.2) p.1) (preJ j).continuous h.cont1
theorem IsC3Family.c_du : Continuous fun p : V × Y => gdu F u p.2 p.1 :=
  Continuous.comp (f := fun p : V × Y => fderiv ℝ (F p.2) p.1) (apply ℝ ℝ u).continuous h.cont1
theorem IsC3Family.c_DdE : Continuous fun p : V × Y => gDdE F j p.2 p.1 :=
  Continuous.comp (f := fun p : V × Y => gD2 F p.2 p.1)
    (compL ℝ V (V →L[ℝ] ℝ) (E →L[ℝ] ℝ) (preJ j)).continuous h.cont2
theorem IsC3Family.c_Ddu : Continuous fun p : V × Y => gDdu F u p.2 p.1 :=
  Continuous.comp (f := fun p : V × Y => gD2 F p.2 p.1) (evIn u).continuous h.cont2
theorem IsC3Family.c_dEu : Continuous fun p : V × Y => gdEu F j u p.2 p.1 :=
  Continuous.comp (f := fun p : V × Y => gDdu F u p.2 p.1) (preJ j).continuous (h.c_Ddu u)
theorem IsC3Family.c_D2uu : Continuous fun p : V × Y => gD2 F p.2 p.1 u u :=
  (apply ℝ ℝ u).continuous.comp ((apply ℝ (V →L[ℝ] ℝ) u).continuous.comp h.cont2)
theorem IsC3Family.c_duu : Continuous fun p : V × Y => gduu F u p.2 p.1 :=
  Continuous.comp (f := fun p : V × Y => gDdu F u p.2 p.1) (apply ℝ ℝ u).continuous (h.c_Ddu u)
theorem gD3u_eq (u : V) (y : Y) (q : V) :
    gD3u F u y q = (compL ℝ V (V →L[ℝ] V →L[ℝ] ℝ) (V →L[ℝ] ℝ) (apply ℝ (V →L[ℝ] ℝ) u)) (gD3 F y q) := by
  ext a b; rfl

theorem gDduu_eq (u : V) (y : Y) (q : V) :
    gDduu F u y q = (compL ℝ V (V →L[ℝ] ℝ) ℝ (apply ℝ ℝ u)) (gD3u F u y q) := by
  ext a; rfl

theorem IsC3Family.c_D3u : Continuous fun p : V × Y => gD3u F u p.2 p.1 := by
  rw [show (fun p : V × Y => gD3u F u p.2 p.1) = fun p =>
    (compL ℝ V (V →L[ℝ] V →L[ℝ] ℝ) (V →L[ℝ] ℝ) (apply ℝ (V →L[ℝ] ℝ) u)) (gD3 F p.2 p.1) from
    funext fun p => gD3u_eq h u p.2 p.1]
  exact Continuous.comp (f := fun p : V × Y => gD3 F p.2 p.1)
    (compL ℝ V (V →L[ℝ] V →L[ℝ] ℝ) (V →L[ℝ] ℝ) (apply ℝ (V →L[ℝ] ℝ) u)).continuous h.cont3

theorem IsC3Family.c_dEu' : Continuous fun p : V × Y => gdEu' F j u p.2 p.1 :=
  Continuous.comp (f := fun p : V × Y => gD2 F p.2 p.1 u) (preJ j).continuous
    ((apply ℝ (V →L[ℝ] ℝ) u).continuous.comp h.cont2)

theorem IsC3Family.hD2a (y : Y) (q : V) :
    HasFDerivAt (fun q => gD2 F y q u) (gD3u F u y q) q := by
  have := (h.hd3 y q).clm_apply (hasFDerivAt_const u q)
  simpa [gD3u] using this

theorem IsC3Family.hD2ab (y : Y) (q : V) :
    HasFDerivAt (fun q => gD2 F y q u u) (gDduu F u y q) q := by
  have := (h.hD2a u y q).clm_apply (hasFDerivAt_const u q)
  simpa [gDduu] using this

theorem IsC3Family.hdEu' (y : Y) (q : V) :
    HasFDerivAt (fun q => gdEu' F j u y q) (gDdEu F j u y q) q :=
  HasFDerivAt.comp (f := fun q => gD2 F y q u) q (preJ j).hasFDerivAt (h.hD2a u y q)

theorem IsC3Family.symm (y : Y) (q : V) (a b : V) : gD2 F y q a b = gD2 F y q b a :=
  ((h.contDiff y).contDiffAt.isSymmSndFDerivAt (by simp; norm_num)) a b
theorem IsC3Family.c_DdEu : Continuous fun p : V × Y => gDdEu F j u p.2 p.1 :=
  Continuous.comp (f := fun p : V × Y => gD3u F u p.2 p.1)
    (compL ℝ V (V →L[ℝ] ℝ) (E →L[ℝ] ℝ) (preJ j)).continuous (h.c_D3u u)
theorem IsC3Family.c_Dduu : Continuous fun p : V × Y => gDduu F u p.2 p.1 := by
  rw [show (fun p : V × Y => gDduu F u p.2 p.1) = fun p =>
    (compL ℝ V (V →L[ℝ] ℝ) ℝ (apply ℝ ℝ u)) (gD3u F u p.2 p.1) from
    funext fun p => gDduu_eq h u p.2 p.1]
  exact Continuous.comp (f := fun p : V × Y => gD3u F u p.2 p.1)
    (compL ℝ V (V →L[ℝ] ℝ) ℝ (apply ℝ ℝ u)).continuous (h.c_D3u u)

end Generic

section Param

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {Y : Type*} [TopologicalSpace Y]

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
theorem IsC3Family.ofParam {G : V × W → ℝ} (hG : ContDiff ℝ 3 G) {κ : Y → W}
    (hκ : Continuous κ) : IsC3Family (fun y q => G (q, κ y)) := by
  have hf0 : ContDiff ℝ 3 (Function.uncurry fun (x : W × V) (q : V) => G (q, x.1)) :=
    hG.comp (contDiff_snd.prodMk (contDiff_fst.comp contDiff_fst))
  have H1 : ContDiff ℝ 2 (fun x : W × V => fderiv ℝ (fun q => G (q, x.1)) x.2) :=
    ContDiff.fderiv hf0 contDiff_snd (by norm_num)
  have hf1 : ContDiff ℝ 2 (Function.uncurry fun (x : W × V) (q : V) =>
      fderiv ℝ (fun q' => G (q', x.1)) q) :=
    H1.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have H2 : ContDiff ℝ 1 (fun x : W × V =>
      fderiv ℝ (fun q => fderiv ℝ (fun q' => G (q', x.1)) q) x.2) :=
    ContDiff.fderiv hf1 contDiff_snd (by norm_num)
  have hf2 : ContDiff ℝ 1 (Function.uncurry fun (x : W × V) (q : V) =>
      fderiv ℝ (fun q' => fderiv ℝ (fun q'' => G (q'', x.1)) q') q) :=
    H2.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have H3 : Continuous (fun x : W × V => fderiv ℝ (fun q =>
      fderiv ℝ (fun q' => fderiv ℝ (fun q'' => G (q'', x.1)) q') q) x.2) :=
    Continuous.fderiv hf2 continuous_snd (by norm_num)
  have hm : Continuous fun p : V × Y => (κ p.2, p.1) :=
    (hκ.comp continuous_snd).prodMk continuous_fst
  refine ⟨fun y => hG.comp (contDiff_id.prodMk contDiff_const), ?_, ?_, ?_, ?_⟩
  · exact hG.continuous.comp (continuous_fst.prodMk (hκ.comp continuous_snd))
  · exact H1.continuous.comp hm
  · exact H2.continuous.comp hm
  · exact H3.comp hm

end Param

section Loss

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {Y : Type*} [TopologicalSpace Y]

abbrev lossFam (ℓ : E → ℝ → Y → ℝ) : Y → E × ℝ → ℝ := fun y q => ℓ q.1 q.2 y

def IsC3Loss (ℓ : E → ℝ → Y → ℝ) : Prop := IsC3Family (lossFam ℓ)

theorem continuous_reassoc : Continuous fun q : E × ℝ × Y => ((q.1, q.2.1), q.2.2) :=
  (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
    (continuous_snd.comp continuous_snd)

theorem eq_coprod (L : E × ℝ →L[ℝ] ℝ) :
    L = (preJ (inl ℝ E ℝ) L).coprod (L ((0 : E), (1 : ℝ)) • ContinuousLinearMap.id ℝ ℝ) := by
  ext x
  · simp
  · simp

variable {ℓ : E → ℝ → Y → ℝ} (h : IsC3Loss ℓ)


abbrev e₂ : E × ℝ := ((0 : E), (1 : ℝ))

/-- **Outer loss from Assumption (D).** -/
noncomputable def CLoss1.ofC3 : CLoss1 E Y where
  f := ℓ
  dω ω v y := gdE (lossFam ℓ) (inl ℝ E ℝ) y (ω, v)
  dv ω v y := gdu (lossFam ℓ) (e₂ (E := E)) y (ω, v)
  hasFDerivAt ω v y := by
    have := IsC3Family.hd1 h y (ω, v)
    rwa [eq_coprod (fderiv ℝ (lossFam ℓ y) (ω, v))] at this
  cont_f := h.cont0.comp continuous_reassoc
  cont_dω := (IsC3Family.c_dE h (inl ℝ E ℝ)).comp continuous_reassoc
  cont_dv := (IsC3Family.c_du h (e₂ (E := E))).comp continuous_reassoc
  D_dω ω v y := gDdE (lossFam ℓ) (inl ℝ E ℝ) y (ω, v)
  hasFDerivAt_dωO ω v y := by
    simpa only [Prod.mk.eta] using IsC3Family.hdE h (inl ℝ E ℝ) y (ω, v)
  cont_D_dω := (IsC3Family.c_DdE h (inl ℝ E ℝ)).comp continuous_reassoc
  D_dv ω v y := gDdu (lossFam ℓ) (e₂ (E := E)) y (ω, v)
  hasFDerivAt_dvO ω v y := by
    simpa only [Prod.mk.eta] using IsC3Family.hdu h (e₂ (E := E)) y (ω, v)
  cont_D_dv := (IsC3Family.c_Ddu h (e₂ (E := E))).comp continuous_reassoc

set_option maxHeartbeats 2000000 in
/-- **Inner loss from Assumption (D).** -/
noncomputable def CLoss2.ofC3 : CLoss2 E Y where
  f := ℓ
  dω ω v y := gdE (lossFam ℓ) (inl ℝ E ℝ) y (ω, v)
  dv ω v y := gdu (lossFam ℓ) (e₂ (E := E)) y (ω, v)
  hasFDerivAt ω v y := by
    have := IsC3Family.hd1 h y (ω, v)
    rwa [eq_coprod (fderiv ℝ (lossFam ℓ y) (ω, v))] at this
  dωv ω v y := gdEu' (lossFam ℓ) (inl ℝ E ℝ) (e₂ (E := E)) y (ω, v)
  dvv ω v y := gD2 (lossFam ℓ) y (ω, v) (e₂ (E := E)) (e₂ (E := E))
  hasFDerivAt_dv ω v y := by
    have := IsC3Family.hdu h (e₂ (E := E)) y (ω, v)
    rw [eq_coprod (gDdu (lossFam ℓ) (e₂ (E := E)) y (ω, v))] at this
    have e : preJ (inl ℝ E ℝ) (gDdu (lossFam ℓ) (e₂ (E := E)) y (ω, v)) =
        gdEu' (lossFam ℓ) (inl ℝ E ℝ) (e₂ (E := E)) y (ω, v) := by
      ext x; simp only [preJ_apply, gDdu, evIn_apply, gdEu']; exact IsC3Family.symm h y _ _ _
    rw [e] at this
    simpa only [Prod.mk.eta] using this
  cont_f := h.cont0.comp continuous_reassoc
  cont_dω := (IsC3Family.c_dE h (inl ℝ E ℝ)).comp continuous_reassoc
  cont_dv := (IsC3Family.c_du h (e₂ (E := E))).comp continuous_reassoc
  cont_dωv := (IsC3Family.c_dEu' h (inl ℝ E ℝ) (e₂ (E := E))).comp continuous_reassoc
  cont_dvv := (IsC3Family.c_D2uu h (e₂ (E := E))).comp continuous_reassoc
  D_dωv ω v y := gDdEu (lossFam ℓ) (inl ℝ E ℝ) (e₂ (E := E)) y (ω, v)
  hasFDerivAt_dωv ω v y := by
    simpa only [Prod.mk.eta] using IsC3Family.hdEu' h (inl ℝ E ℝ) (e₂ (E := E)) y (ω, v)
  cont_D_dωv := Continuous.comp
    (g := fun p : (E × ℝ) × Y => gDdEu (lossFam ℓ) (inl ℝ E ℝ) (e₂ (E := E)) p.2 p.1)
    (f := fun q : E × ℝ × Y => ((q.1, q.2.1), q.2.2))
    (IsC3Family.c_DdEu h (inl ℝ E ℝ) (e₂ (E := E))) continuous_reassoc
  D_dvv ω v y := gDduu (lossFam ℓ) (e₂ (E := E)) y (ω, v)
  hasFDerivAt_dvv ω v y := by
    simpa only [Prod.mk.eta] using IsC3Family.hD2ab h (e₂ (E := E)) y (ω, v)
  cont_D_dvv := Continuous.comp
    (g := fun p : (E × ℝ) × Y => gDduu (lossFam ℓ) (e₂ (E := E)) p.2 p.1)
    (f := fun q : E × ℝ × Y => ((q.1, q.2.1), q.2.2))
    (IsC3Family.c_Dduu h (e₂ (E := E))) continuous_reassoc

end Loss

end KBO
