# Premet and Strade's (2006) Grading Problem Has an Affirmative Answer: Reductive Quotients of First-Kind Hamiltonian Automorphism Groups

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/LHZXC.RLPTJ  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25574253  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.24912412  
**Hexagon Math:** https://hexagonmath.org/2612.00636

## Abstract

Let F be an algebraically closed field of characteristic p > 3. In Problem 4 of their 2006 classification survey, Alexander Premet and Helmut Strade asked whether every finite-dimensional simple Lie algebra L over F admits a nontrivial Z-grading, or equivalently whether the identity component Aut(L)^o of its automorphism group is never unipotent. We resolve Premet and Strade's grading problem completely in the affirmative. For every filtered Cartan-type simple Lie algebra we exhibit explicit closed-form primitive integer weights defining a closed one-dimensional torus G_m -> Aut(L)^o across all classification families and all Skryabin normal forms, including deformed first-kind Hamiltonian algebras. We also determine the exact linear algebraic group isomorphism type of the connected reductive quotient Aut(L)^o / R_u(Aut(L)^o), the exact maximal toral rank, and the exact solvability criterion for every first-kind Hamiltonian simple Lie algebra: the quotient obeys a sharp trichotomy controlled by balanced periodic summands and a central mu_2-coupling generalizing GSp_{2m}, and the diagonal stabilizer torus in Skryabin normal coordinates is always maximal. To establish this algebraic-group isomorphism, we upgrade Skryabin's pointwise Moser conjugacy to a regular parametric lift avoiding the extraction of p-th roots, whose failure to be a homomorphism lies strictly in the unipotent radical.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_premet-strade-2006-grading-problem/tree/v3/lean (checked with lake comparator using nanoda 0.4.32; Palomar entry PALOMAR-2026-12-07-000050 v1 at https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000050&version=1 registers 4 selected unconditional statements, the F-point core of Proposition 4.1, the pointwise/ring-functorial core of Theorem 4.2, and the concrete height-block-diagonal section and matrix-identity cores of Theorems 1.3 and 4.4, on tag https://github.com/david44hello/paper_premet-strade-2006-grading-problem/tree/v2.03/lean ). 18 of 24 checked statements are proved unconditionally (Lemmas B.1, B.3 in degrees q = 0, 1, 2, B.4–B.5, Proposition B.2, the F-point, weight-scaling, and pointwise/ring-functorial cores of Lemma B.6, Proposition 4.1, and Theorems 3.1 and 4.2, and the algebraic/combinatorial cores of Lemmas 2.2 and 5.1, Proposition 5.2(1)/Appendix C, Theorems 1.2, 1.3, and 4.4, and Examples 6.1–6.3), and 6 (the grading/torus-action cores of Proposition 2.1 and Theorems 1.1 and 2.4, the F-point/differential cores of Proposition 2.3 and Corollary 4.3, and Theorem 1.2) are proved conditionally: the first five from explicit cited literature hypotheses (Premet–Strade 2006/2008, Tyurin–Wilson 1978/1980, Skryabin 1986/1991, Kac 1974, and Borel 1991 / Humphreys 1975, with native Classical and Melikian gradings, using the abstract invariant record AutConnData in Proposition 2.1 and Theorem 1.1) passed as theorem inputs (not formalized in Lean, and not custom Lean axioms), and Theorem 1.2 from its unconditionally proved algebraic core together with an explicit unformalized paper-argued algebraic-group descent hypothesis on AutConnData (proved inhabited in Lean). The linear-algebraic-group, algebraic-variety, regular-morphism, Levi-decomposition, closed-immersion, quotient-isomorphism, and descent layers across Theorems 1.1–1.3, 2.4, 3.1, 4.2, and 4.4, Lemmas 2.2, 5.1, and B.6, Propositions 2.1, 2.3, 4.1, and 5.2, Corollary 4.3, and Examples 6.1–6.3 are not formalized in Lean because Mathlib currently lacks linear algebraic group theory (Zariski identity components, unipotent radicals, reductive quotients, maximal tori, and Lie algebras of algebraic groups). Self-dual Type II transport and Jordan blocks in Appendix C, the Lie-algebra basis/dimension identifications of Examples 6.1–6.2, the exactness, conformal non-stabilization, and Sp_4(F) Moser-lift conclusions of Example 6.3, expository Remark 3.2, and Lemma B.3 in degrees q ≥ 3 are also not formalized in Lean.

## Contents

- `paper/premet_strade_grading_v3.pdf`: the paper (v3, 29 pages).
- `paper/premet_strade_grading_v3.tex`: its LaTeX source.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 17:00:15 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981332** (`2026-12-23 18:01:27 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
