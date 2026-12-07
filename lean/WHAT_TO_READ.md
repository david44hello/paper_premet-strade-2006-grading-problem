# What to Read: Lean 4 Formalization Guide

This guide explains the structure, mathematical scope, explicit external hypotheses, proof strategy, and verification checks of the Lean 4 (`v4.35.0`) formalization of *Premet and Strade's (2006) Grading Problem Has an Affirmative Answer: Reductive Quotients of First-Kind Hamiltonian Automorphism Groups* (`v1.01`, Zenodo `10.5281/zenodo.24912413`, Hexagon `2612.00636v1`).

## 1. Summary of Scope and Axioms

All `24` mapped declarations in `PremetStrade/Paper/Statements.lean` (covering all `23` numbered results of the paper, splitting Main Theorem 1.2 into its unconditional algebraic core `thm_1_2_algebraic_core` and its algebraic-group descent statement `thm_1_2_main2`) are proved in Lean 4 using only Lean's three standard kernel axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom `axiom` declarations, zero `native_decide`, and zero `sorry` placeholders anywhere in `lean/PremetStrade/` or `lean/RegistrySolution.lean`.

- **`18 / 24` declarations are proved unconditionally** (zero external mathematical hypotheses):
  - **Appendix B (Divided-Power Coordinate Engine, `p > 2`):** `lem_B_1_p_power` (Lemma B.1), `prop_B_2_G_membership` (Proposition B.2), `lem_B_3_kunneth` (Lemma B.3), `lem_B_4_power_kill` (Lemma B.4), `lem_B_5_ideal_closure` (Lemma B.5), `lem_B_6_poly_coords` (Lemma B.6).
  - **Section 2 & Appendix A:** `lem_2_2_faithful` (Lemma 2.2 + Appendix A transitivity across Witt, Contact, all three Tyurin–Wilson Special orbits, and first- and second-kind Hamiltonian algebras).
  - **Section 3 (Explicit Diagonal Tori, `p > 2`):** `thm_3_1_h1_weights` (Theorem 3.1 — explicit closed-form primitive weights across all Skryabin Types I, II with arbitrary Jordan size $s \ge 1$, and III with minimal conformal weights $c_\nu$ and $L_{\mathrm{III}}$).
  - **Section 4 & Theorem 1.3 (Parametric Regular Moser Lift & Reductive Bridge):** `prop_4_1_pi_tilde` (Proposition 4.1), `thm_4_2_moser_lift` (Theorem 4.2 — Pointwise (A) and Parametric Regular Moser Lift (B) over arbitrary commutative $F$-algebras $R$, avoiding all $p$-th roots), `thm_4_4_reductive_bridge` (Theorem 4.4), `thm_1_3_moser_intro` (Theorem 1.3).
  - **Section 5 & Appendix C (Conformal Rigidity, Strict Section, Reductive-Quotient Core):** `lem_5_1_conformal_rigidity` (Lemma 5.1 — $C^{d_0 N} = 1$ whenever $q_2 \ge 1$), `prop_5_2_strict_section` (Proposition 5.2 + Appendix C — cumulative Frobenius exponents $f_\alpha$, strict height-block-diagonal embeddings, backward polynomial normalization $P(N)$, top-layer skew-symmetry), `thm_1_2_algebraic_core` (Theorem 1.2 Algebraic Core — central cocharacter lattice $\Lambda_{\mathrm{cent}}$, exact $c_{\min}$, differential separability $\ker(dm) = 0$, exact $\mu_2^{\mathrm{diag}}$ vs $\{1\}$ parity trichotomy, maximal toral rank and rank-1 criteria).
  - **Section 6 (Concrete Showcases, `p = 5`):** `ex_6_1_type3` (Example 6.1), `ex_6_2_type2` (Example 6.2), `ex_6_3_moser_cocycle` (Example 6.3 — symbolic proof over every field of characteristic $5$ establishing the exact $16$ nonzero divided-power cross-terms).

- **`6 / 24` declarations take explicit named `Prop` hypotheses** (`PremetStrade/Defs/ExternalInputs.lean`) for published classification and algebraic-group theorems (zero custom axioms):
  1. `PremetStradeClassification` and `NonH1Classification` (Premet–Strade 2006/2008; Tyurin–Wilson 1978/1980; Skryabin 1986/1991): used in `thm_1_1_main1` and `thm_2_4_non_h1` to classify finite-dimensional simple Lie algebras over algebraically closed fields of characteristic $p > 3$ into Classical, Melikian ($p = 5$), and Cartan normal-shape presentations. All explicit primitive weights, form-scaling identities, and closed-immersion torus properties for every normal-shape presentation are proved unconditionally.
  2. `KacSkryabinSurjectivity` (Kac 1974; Skryabin 1991; Premet–Strade 2006 Thm. 6): used only in Part (3) of `prop_2_3_sep_aut` and Part (2) of `cor_4_3_conformal_seq` (surjectivity of $\Psi : \operatorname{Stab}_{G(2r;\underline{n})}(F^\times \omega) \to \operatorname{Aut}(H(2r;\underline{n};\omega)^{(2)})$). Group injectivity $\ker(\Psi) = \{\mathrm{id}\}$, differential injectivity $\ker(d\Psi) = \{0\}$, and the exact conformal sequence $1 \to U_{\mathrm{Moser}} \to \operatorname{Stab}_G(F^\times \omega) \to H_{A,B} \to 1$ are proved unconditionally.
  3. `AlgebraicGroupStructure` (Borel 1991; Humphreys 1975): used only for `(2) ↔ (3)` (Borel–Kolchin non-unipotence equivalence) in `prop_2_1_equiv` and the non-unipotence clause of `thm_1_1_main1`. Equivalence `(1) ↔ (2)` (`HasNontrivialZGrading ↔ HasNontrivialGmAction`) is proved unconditionally.
  4. `ReductiveQuotientDescent` (Borel 1991; Humphreys 1975; Section 5 algebraic-group quotient descent): used in `thm_1_2_main2` to lift the unconditional algebraic results (`lem_5_1_conformal_rigidity` and `thm_1_2_algebraic_core`) to the abstract connected reductive quotient $\operatorname{Aut}(L)^\circ / R_u(\operatorname{Aut}(L)^\circ)$.

- **Not formalized in Lean:** Expository Remark 3.2 (`rem:height-uniform`, listed as `NOT COUNTED` in `CLAIM_MAP.tsv`), historical introduction, and bibliography.

## 2. File Layout

- `PremetStrade/Defs/DividedPower.lean`: Divided-power series `DPSeries F m`, multiplication `dpSeriesMul`, exact integer divided powers `dpSeriesDivPow`, special derivations `DPDeriv`, special de Rham complex `Omega1`/`Omega2`, pullback maps `dpComp`/`dpPullback1`/`dpPullback2`, `G(m; n)`, `Π̃`, diagonal tori, and Cartan-type filtered subalgebras.
- `PremetStrade/Defs/SkryabinForms.lean`: Skryabin Types I, II (arbitrary Jordan size $s \ge 1$), and III normal forms, Theorem 3.1 explicit closed-form weights, non-$h_1$ Cartan normal forms and primitive weights, and Section 6 showcase data.
- `PremetStrade/Defs/ReductiveModel.lean`: Height parabolic $P_{\underline{n}}^{\mathrm{up}}$, Levi $L_{\underline{n}}$, Frobenius strata matching, Lemma 5.1 rigidity exponents, cumulative Frobenius exponents $f_\alpha$, symplectic groups/Lie algebras, backward polynomial normalization `normPolyVec`, grouped `SkryabinProfile`, `LStrictElem`, `InLambdaCent`, `InCentralMultKernel`, `InDiffMultKernel`.
- `PremetStrade/Defs/ExternalInputs.lean`: Explicit named `Prop` hypotheses for cited theorems.
- `PremetStrade/Paper/Statements.lean`: All `24` mapped theorem statements wired cleanly to `PremetStrade/Proofs/*`.
- `PremetStrade/Proofs/` (20 modules, all in `module` mode, targeted `Mathlib.*` imports only):
  - Divided-power engine & Moser lift: `DividedPowerRing.lean`, `DividedPowerMaps.lean`, `AppendixB1.lean`, `AppendixB2.lean`, `PiTilde.lean`, `MoserLift.lean`, `Ex63.lean`.
  - Diagonal tori, transitivity, separability, & reductive quotient: `DividedPowerBasics.lean`, `DiagTorus.lean`, `TransitivityH.lean`, `Prop21.lean`, `Lem22Transitivity.lean`, `Prop23.lean`, `Thm31.lean`, `Thm24_11.lean`, `Lemma51.lean`, `Prop52.lean`, `Thm12Lattice.lean`, `Thm12Core.lean`, `Examples61_62.lean`.
- `RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json`: Self-contained Mathlib-only 4-theorem flagship unconditional challenge (`290` lines, pure term-mode definitions, zero tactic proof blocks, `4` deliberate `sorry` placeholders: `thm_1_3_moser_intro`, `prop_4_1_pi_tilde`, `thm_4_2_moser_lift`, `thm_4_4_reductive_bridge`) and solution entry point for Palomar `lake comparator` verification.
- `../comparator/`: All-24-theorem `Challenge.lean`, `comparator.json`, and `lakefile.toml` for whole-library `lake comparator` verification.
- `CLAIM_MAP.tsv`, `PROOF_STEPS.tsv`, `AUDIT_NOTES.md`, `AUDIT.md`, `scripts/{check.sh,audit.py,kernel_replay.sh}`: Traceability maps and verification scripts.

## 3. Mathematical and Mathlib Notes

- **Imported Mathlib theorems:** The formalization relies on Mathlib's `MvPolynomial` universal evaluation (`MvPolynomial.eval₂Hom`, `MvPolynomial.aeval`), `Matrix.det` and adjugate identities (`Matrix.mul_adjugate`, `Matrix.det_mul`, `Matrix.det_transpose`), `Finset` big operators and `Finset.gcd`/`Finset.lcm`, `Nat.digits`, `Nat.Prime` divisibility and `CharP` Frobenius (`add_pow_char`), `IsAlgClosed` root extraction (used in Proposition 4.1 surjectivity and Proposition 2.1/Theorem 1.2 field roots), `FiniteDimensional` linear algebra (`Module.finrank`, `LinearMap`), and `ZMod` arithmetic for Examples 6.1–6.2.
- **Constructive ring-functorial cohomology:** `AppendixB2.lean` defines explicit primitives `dpPrim1`, `dpPrim2`, and `powerKillH` over arbitrary `CommRing R` (commuting automatically with every ring homomorphism `φ : R →+* S`), which directly powers the parametric base-change regularity of Theorem 4.2(B) without choosing non-canonical bases or extracting $p$-th roots.
- **Zero `native_decide`:** Examples 6.1–6.2 use pure kernel reduction over `ZMod 5`, and Example 6.3 is proved symbolically for every field `F` of characteristic `5`.

## 4. Verification Summary

Verified independently from a cold build (`Lean v4.35.0`, `Mathlib v4.35.0`) on the exact frozen Lean and comparator sources:

- **Cold `bash scripts/check.sh` from empty:** PASS (`2,080` jobs, `7m 27s`, `0` errors, `0` warnings, clean working tree, `AUDIT.md` exact match, all `24/24` mapped declarations strictly `[propext, Classical.choice, Quot.sound]`), plus `lake --no-cache build RegistrySolution` (`2.1s`) and `lake env leanchecker RegistrySolution` (PASS).
- **Whole-library kernel replay (`bash scripts/kernel_replay.sh`, `14m 43s`):** PASS — `26` inventoried modules (`25` non-empty + `1` empty parent `PremetStrade`), `1,237/1,237` safe names (`missing=0`), `23,538` declaration records (`181,830,731` bytes, export SHA-256 `f62b66308f5f9d9fc4bc8de01d52bdca166bf43260c6eb74b454f24682cc9399`), accepted by all 6 export checkers: `leanchecker` (`99 s`), `leanchecker-paranoid` (`108 s`), `lean4lean` (`23,535` decls, `168 s`), bundled `nanoda` (`24,789` decls, `33 s`), `con-leche --verified` (`23,538` decls, `60 s`), and `con-ron --verified` (`23,538` decls, `21 s`).
- **Standalone `nanoda 0.4.32`:** PASS on the same export `f62b6630...` (`Checked 24789 declarations with no typechecker errors`, `31.6 s`, `193.8 MiB` RSS).
- **Sandboxed `lake comparator` (`6` positive modes + `1` mutated-definition negative control = `7/7` PASS):**
  - `lean/comparator.json` (`RegistryChallenge` vs `RegistrySolution`, 4 flagship unconditional targets): standard PASS (`1m 35s`), external `nanoda 0.4.32` PASS (`1m 21s`), `--paranoid` (6 kernels: `nanoda`, `leanchecker-paranoid`, `lean4lean` `14,874`, `con-leche` `14,877`, `con-ron` `14,877`, Lean default) PASS (`3m 51s`), mutated-definition negative control (`InParabolicUp`: `n j < n i` → `n j ≤ n i`) properly rejected (`exit 1`, `45 s`).
  - `comparator/comparator.json` (`comparator/Challenge.lean` vs `PremetStrade`, all 24 mapped targets): standard PASS (`2m 39s`), external `nanoda 0.4.32` PASS (`3m 32s`), `--paranoid` (6 kernels: `leanchecker-paranoid`, `lean4lean` `23,184`, `nanoda`, `con-leche` `23,187`, `con-ron` `23,187`, Lean default) PASS (`10m 33s`).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
