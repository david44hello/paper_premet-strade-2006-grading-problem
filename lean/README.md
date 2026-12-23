# Premet and Strade's (2006) Grading Problem Has an Affirmative Answer

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_premet-strade-2006-grading-problem).

This directory maps all 23 numbered results of the paper to `24` mapped declarations in `PremetStrade.Paper.Statements` (including partial formalizations and `6` companion bridge declarations, splitting Main Theorem 1.2 into its unconditional algebraic core and its algebraic-group descent statement), with zero custom Lean axioms and zero `sorry` placeholders anywhere in `PremetStrade/` or `RegistrySolution.lean`. Every mapped declaration depends solely on Lean's three standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **18 of 24 mapped declarations** are proved unconditionally without any external mathematical hypotheses — including all of Appendix B (divided-power algebra, `G(m; n)` membership, special de Rham Künneth cohomology in degrees `q = 0, 1, 2`, power-killing projection, ideal closure, polynomial coordinate functoriality), Lemma 2.2 and Appendix A transitivity across all Cartan families (`W`, `K`, `S` orbits 1–3, `H_1`, `H_2`), Theorem 3.1 (explicit closed-form primitive diagonal torus for every Skryabin normal form), Proposition 4.1, Theorem 4.2 (Pointwise and Parametric Regular Moser Lift over arbitrary commutative `F`-algebras `R` in the stated universe, including algebras with nilpotents, avoiding the extraction of `p`-th roots), Theorem 4.4 and Theorem 1.3 (partial formalizations establishing the height-block-diagonal `F`-point section `σ`, compatibility after applying `Π̃`, and two matrix identities used in the separability argument; the abstract separable isomorphism of connected reductive quotients remains outside the formalized scope), Lemma 5.1 (universal conformal rigidity), Proposition 5.2 Part (1) and Appendix C (cumulative Frobenius transport, strict embeddings, backward polynomial normalization), Theorem 1.2's full algebraic core (`Λ_cent`, `c_min`, `ker(dm) = 0`, exact `μ_2^{diag}` vs `{1}` parity trichotomy, maximal toral rank and rank-1 criteria), and Examples 6.1–6.3.
- **6 of 24 mapped declarations** (`thm_1_1_main1`, `thm_1_2_main2`, `prop_2_1_equiv`, `prop_2_3_sep_aut`, `thm_2_4_non_h1`, `cor_4_3_conformal_seq`) take explicit named `Prop` hypotheses (`PremetStrade/Defs/ExternalInputs.lean`): five (`thm_1_1_main1`, `prop_2_1_equiv`, `prop_2_3_sep_aut`, `thm_2_4_non_h1`, `cor_4_3_conformal_seq`) use cited classical literature hypotheses (Premet–Strade 2006/2008, Tyurin–Wilson 1978/1980, Skryabin 1986/1991, Kac 1974, Borel 1991 / Humphreys 1975), while `thm_1_2_main2` uses `ReductiveQuotientDescent`, an explicit unformalized paper-argued algebraic-group descent bridge (paper Section 4–5 / Appendix C; Mathlib `v4.35.0` currently lacks linear algebraic group theory, proved inhabited for every `SkryabinProfile F` in `Thm12Core.reductiveQuotientDescent_inhabited`). All underlying algebraic subclaims (explicit primitive weights, form scaling, `H^1`/`H^2` exact sequence, and group/differential injectivity) are proved unconditionally.
- `RegistryChallenge.lean` is statement-side Comparator scaffolding (Mathlib-only, pure term-mode, `4` deliberate `sorry` placeholders) comparing 4 flagship unconditional Section 4 / Theorem 1.3 declarations (`thm_1_3_moser_intro`, `prop_4_1_pi_tilde`, `thm_4_2_moser_lift`, `thm_4_4_reductive_bridge`) against `RegistrySolution.lean`.

The [guide](WHAT_TO_READ.md) documents every proved result, each external hypothesis with its source, and how the release was checked.

## How to verify

Install elan, Git, Bash and Python 3. From this directory run

```sh
bash scripts/check.sh
```

On success the last line reads

```text
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
