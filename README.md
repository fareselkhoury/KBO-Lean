# Lean 4 formalization of generalization bounds for kernel bilevel optimization (NeurIPS 2025)

El Khoury, Pauwels, Vaiter, Arbel. *Learning Theory for Kernel Bilevel Optimization*. NeurIPS 2025.

Paper: [arXiv:2502.08457](https://arxiv.org/abs/2502.08457)

This repository contains a complete Lean 4 / Mathlib formalization of the paper. Every numbered
result is **machine-checked**: there is no `sorry` and no added `axiom`, and the 179 main
theorems listed in `Audit.lean` depend only on Lean's three standard axioms.

## Main results

| Paper | Lean | File |
|---|---|---|
| Theorem 4.1 | `thm_4_1_iid`, `thm_4_1_explicit` (explicit constants) | `IIDMain.lean`, `ExplicitConstants.lean` |
| Theorem E.7 (powers of λ) | `thm_E_7` | `TheoremE7.lean` |
| Corollary 4.2 (gradient descent) | `cor_4_2_iid` | `IIDMain.lean` |
| Corollary E.8 (projected gradient descent) | `cor_E_8_iid` | `IIDMain.lean` |
| Proposition 2.2 (total gradient) | `PopulationKBO.prop_2_2` | `Population.lean` |
| Proposition 3.1 | `EmpiricalKBO.prop_3_1'` | `Empirical.lean` |
| Proposition C.1 (closed form with kernel matrices) | `EmpiricalKBO.fderiv_Fhat_eq_gram` | `KernelMatrix.lean` |
| Propositions E.5–E.6 (maximal inequalities) | `PopulationKBO.maximalInequalities_iid` | `Uniform56.lean` |
| Proposition F.1, Theorem F.2, Propositions F.3–F.4 | `prop_F_1`, `thm_F_2_one`, `thm_F_2_two`, `prop_F_3`, `prop_F_4` | `PropF1.lean`, `PropF3.lean`, `PropF4.lean` |
| Proposition G.1 | `prop_G_1` | `PropG1.lean` |
| Lemma H.3 | `lemma_H_3` | `LemmaH3.lean` |

## Setting

* The RKHS is modelled by a real Hilbert space $H$ with a feature map $\varphi : X \to H$, so that
  $K(x, x') = \langle \varphi(x), \varphi(x') \rangle$. The Moore–Aronszajn theorem
  (`MooreAronszajn.lean`) shows this loses no generality.
* Assumptions (A)–(E) are the paper's; (A) and (D) can be stated exactly as in the paper
  (`KernelMeasurable.lean`, `LossC3.lean`).
* The main definitions are `PopulationKBO` (`Population.lean`), the error quantities `errF`,
  `errG` (`EndToEnd.lean`) and the expected supremum `expSup` (`Generalization.lean`).

## Checking the proofs

Requires [Lean](https://lean-lang.org) (installed through `elan`). From the project folder:

```
lake exe cache get          # download the compiled Mathlib
lake build                  # check all proofs
lake env lean Audit.lean    # list the axioms used by each main theorem
```

The build succeeds with no errors, and every line printed by the audit ends with
`[propext, Classical.choice, Quot.sound]`.

## Project structure

* `KBO/`: the formalization (43 Lean files, about 11,600 lines).
* `KBO.lean`: imports every file in `KBO/`.
* `Audit.lean`: axiom check of the main theorems.
* `lakefile.lean`, `lean-toolchain`: build configuration (Lean and Mathlib v4.22.0).
