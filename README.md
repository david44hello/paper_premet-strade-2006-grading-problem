# Premet and Strade's (2006) Grading Problem Has an Affirmative Answer: Reductive Quotients of First-Kind Hamiltonian Automorphism Groups

**Author:** Dave Goel  
**First version:** v1.01 (December 6, 2026; 28 pages)  
**Lean 4 formalization & Palomar registration:** `v2.00` (December 7, 2026; `PALOMAR-2026-12-07-000050` v1)

## Overview

This repository accompanies the standalone preprint:

> **Premet and Strade's (2006) Grading Problem Has an Affirmative Answer: Reductive Quotients of First-Kind Hamiltonian Automorphism Groups**  
> Dave Goel

Over an algebraically closed field $F$ of prime characteristic $p > 3$, we resolve the twenty-year-old grading and non-unipotence question of Alexander Premet and Helmut Strade (Problem 4 of their 2006 classification survey) completely in the affirmative:

- **Main Theorem 1:** Every finite-dimensional simple Lie algebra $L$ over $F$ admits a nontrivial $\mathbb{Z}$-grading $L = \bigoplus_{i \in \mathbb{Z}} L_i$ with $L_0 \neq L$ (equivalently, $\operatorname{Aut}(L)^\circ$ contains a nontrivial one-dimensional algebraic torus $\mathbb{G}_m$ and is never unipotent), with explicit closed-form primitive integer weights across all classification families and all Skryabin normal forms.
- **Main Theorem 2:** For every first-kind Hamiltonian simple Lie algebra $L = H(2r;\underline{n};\omega)^{(2)}$, we determine the exact linear algebraic group isomorphism type (not merely up to isogeny) of the connected reductive quotient $\operatorname{Aut}(L)^\circ / R_u(\operatorname{Aut}(L)^\circ)$, the exact maximal toral rank, and the exact solvability criterion, proving that the diagonal stabilizer torus in Skryabin normal coordinates is always maximal.
- **Parametric Regular Moser Lift:** We upgrade Skryabin's pointwise Moser conjugacy to a regular variety lift avoiding $p$-th roots, whose failure to be a homomorphism lies strictly in the unipotent radical.

## Persistent Identifiers

- **Zenodo (all versions):** https://doi.org/10.5281/zenodo.24912412
- **Zenodo (v1.01):** https://doi.org/10.5281/zenodo.24912413
- **Hexagon Math:** https://hexagonmath.org/2612.00636

## Lean 4 Formalization and Palomar Registry

- **Palomar entry:** [`PALOMAR-2026-12-07-000050` (version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000050&version=1) — registered on commit `86a8aba8` (tag `v2.03`), comparing 4 selected unconditional Section 4 / Theorem 1.3 declarations (`prop_4_1_pi_tilde`, `thm_4_2_moser_lift`, `thm_4_4_reductive_bridge`, and `thm_1_3_moser_intro`) directly in `lean/RegistryChallenge.lean` vs. `lean/RegistrySolution.lean` via `lake comparator` using `nanoda 0.4.32` (and `con-ron`). In particular, `thm_4_2_moser_lift` proves the Pointwise (A) and Parametric Regular Moser Lift (B) over arbitrary commutative $F$-algebras $R$ in the stated universe (including algebras with nilpotents), avoiding the extraction of $p$-th roots; `thm_4_4_reductive_bridge` and the corresponding clause of `thm_1_3_moser_intro` are partial formalizations establishing the height-block-diagonal $F$-point section $\sigma$, compatibility after applying $\widetilde{\Pi}$, and (in Theorem 4.4) two matrix identities used in the separability argument, leaving the abstract separable isomorphism of connected reductive quotients outside the formalized scope. The `lean/` and `comparator/` trees on `main` (tag `v2.00`) are byte-identical to registered tag `v2.03`.
- **[lean/](lean/)** — Lean 4.35.0 formalization (library `PremetStrade`, Mathlib `v4.35.0`): maps all 23 numbered results of the paper to 24 mapped declarations in `PremetStrade.Paper.Statements` (including partial formalizations and 6 companion classification/algebraic-group bridges taking explicit project-specific `Prop` hypotheses in `PremetStrade/Defs/ExternalInputs.lean` — 18 unconditional declarations with zero external hypotheses plus 6 companion bridges), all proved from Lean's three standard kernel axioms alone (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero `native_decide`, and zero `sorry` in `lean/PremetStrade/` and `lean/RegistrySolution.lean`. Start with [lean/README.md](lean/README.md) and [lean/WHAT_TO_READ.md](lean/WHAT_TO_READ.md).
- **[comparator/](comparator/)** — 24-target full-library `lake comparator` challenge and configuration for `PremetStrade.Paper.Statements`. See [comparator/README.md](comparator/README.md).

## Contents

- `paper/premet_strade_grading_v1.01.pdf` — Standalone focused preprint (version 1.01, 28 pages; Zenodo https://doi.org/10.5281/zenodo.24912413).
- `paper/premet_strade_grading_v1.01.tex` — Single-source LaTeX file compiling identically to the PDF above.
- `lean/` — Lean 4 formalization, Palomar registry challenge/solution pair (`RegistryChallenge.lean`, `RegistrySolution.lean`, `formalization.yaml`), and verification scripts.
- `comparator/` — Full 24-target `lake comparator` challenge and configuration.
- `LICENSE` and `NOTICE` — Apache License 2.0 (applies to repository code, Lean 4 formalization, and comparator infrastructure).

## Rights

- **Paper PDF and LaTeX source (`paper/premet_strade_grading_v1.01.pdf`, `paper/premet_strade_grading_v1.01.tex`):** All rights reserved.
- **Lean 4 formalization, comparator, and repository code (`lean/`, `comparator/`):** Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE) and [NOTICE](NOTICE).
