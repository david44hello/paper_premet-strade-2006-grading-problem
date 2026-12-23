/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import PremetStrade.Defs.ReductiveModel
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

namespace PremetStrade

/-! ### Explicit `ℤ`-Gradings, `G_m`-Actions, and Concrete Cartan Lie Isomorphisms -/

/-- A nontrivial `ℤ`-grading `L = ⊕_{i ∈ ℤ} L_i` of a Lie algebra `L` over `F`
satisfying `[L_i, L_j] ⊆ L_{i+j}` and `L_0 ≠ L`. -/
def HasNontrivialZGrading (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L] : Prop :=
  ∃ deg : ℤ → Submodule F L,
    (∀ x : L, ∃ (S : Finset ℤ) (c : ℤ → L), (∀ i ∈ S, c i ∈ deg i) ∧ x = ∑ i ∈ S, c i) ∧
    (∀ (S : Finset ℤ) (c : ℤ → L), (∀ i ∈ S, c i ∈ deg i) → ∑ i ∈ S, c i = 0 → ∀ i ∈ S, c i = 0) ∧
    (∀ (i j : ℤ) (x y : L), x ∈ deg i → y ∈ deg j → ⁅x, y⁆ ∈ deg (i + j)) ∧
    (∃ (i : ℤ) (x : L), i ≠ 0 ∧ x ∈ deg i ∧ x ≠ 0)

/-- A nontrivial rational `G_m`-action `σ : G_m → Aut(L)°` (diagonalizable with a nonzero weight). -/
def HasNontrivialGmAction (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L] : Prop :=
  ∃ (act : Fˣ → (L →ₗ[F] L)),
    (∀ t : Fˣ, ∀ x y : L, act t ⁅x, y⁆ = ⁅act t x, act t y⁆) ∧
    (∀ s t : Fˣ, ∀ x : L, act (s * t) x = act s (act t x)) ∧
    (∀ x : L, act 1 x = x) ∧
    (∃ (S : Finset ℤ) (P : ℤ → (L →ₗ[F] L)),
      (∀ x : L, ∑ i ∈ S, P i x = x) ∧
      (∀ i ∈ S, ∀ j ∈ S, ∀ x : L, P i (P j x) = if i = j then P i x else 0) ∧
      (∀ t : Fˣ, ∀ x : L, act t x = ∑ i ∈ S, ((t ^ i : Fˣ) : F) • P i x) ∧
      (∃ i ∈ S, i ≠ 0 ∧ ∃ x : L, P i x ≠ 0))

/-- Lie-algebra isomorphism identifying `L` with a subalgebra `sub ⊆ W(m; n)`. -/
structure CartanLieIso (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L]
    {m : ℕ} (sub : DPDeriv F m → Prop) where
  toFun : L → DPDeriv F m
  mem : ∀ x : L, sub (toFun x)
  map_add : ∀ x y : L, toFun (x + y) = toFun x + toFun y
  map_smul : ∀ (c : F) (x : L), toFun (c • x) = fun j α => c * toFun x j α
  map_lie : ∀ x y : L, toFun ⁅x, y⁆ = dpDerivBracket (toFun x) (toFun y)
  injective : Function.Injective toFun
  surjective : ∀ D : DPDeriv F m, sub D → ∃ x : L, toFun x = D

/-- Partition condition `{i_0} ⊔ {p1 k, p2 k}` for Contact normal forms `ω_{K, I}`. -/
def IsContactPartition {r : ℕ} (i0 : Fin (2 * r + 1)) (p1 p2 : Fin r → Fin (2 * r + 1)) : Prop :=
  (∀ k : Fin r, p1 k ≠ i0 ∧ p2 k ≠ i0 ∧ p1 k ≠ p2 k) ∧
  (∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → p1 k₁ ≠ p1 k₂ ∧ p2 k₁ ≠ p2 k₂ ∧ p1 k₁ ≠ p2 k₂) ∧
  (∀ a : Fin (2 * r + 1), a = i0 ∨ ∃ k : Fin r, a = p1 k ∨ a = p2 k)

/-- Pair-partition condition `{p1 k, p2 k}` for second-kind Hamiltonian normal forms `ω_{H, i, I}`. -/
def IsPairPartition {r : ℕ} (p1 p2 : Fin r → Fin (2 * r)) : Prop :=
  (∀ k : Fin r, p1 k ≠ p2 k) ∧
  (∀ k₁ k₂ : Fin r, k₁ ≠ k₂ → p1 k₁ ≠ p1 k₂ ∧ p2 k₁ ≠ p2 k₂ ∧ p1 k₁ ≠ p2 k₂) ∧
  (∀ a : Fin (2 * r), ∃ k : Fin r, a = p1 k ∨ a = p2 k)

/-- Normal-shape Cartan presentation of a finite-dimensional Lie algebra `L` over `F`. -/
def IsCartanNormalPresentation (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L] (p : ℕ) : Prop :=
  (∃ (m : ℕ) (_ : 0 < m) (n : Fin m → ℕ) (_ : ∀ i, 0 < n i),
    Nonempty (CartanLieIso F L (InTruncDeriv p n))) ∨
  (∃ (r : ℕ) (_ : 0 < r) (n : Fin (2 * r + 1) → ℕ) (_ : ∀ i, 0 < n i)
      (i0 : Fin (2 * r + 1)) (p1 p2 : Fin r → Fin (2 * r + 1))
      (_ : IsContactPartition i0 p1 p2) (f : DPSeries F (2 * r + 1))
      (_ : IsTruncated p n f) (_ : IsUnit (f 0)),
    Nonempty (CartanLieIso F L
      (InDerivedSubalg (InContactAlg p n (fun j => dpSeriesMul f (contactNormalOmega1 F i0 p1 p2 j)))))) ∨
  (∃ (m : ℕ) (_ : 3 ≤ m) (n : Fin m → ℕ) (_ : ∀ i, 0 < n i),
    Nonempty (CartanLieIso F L (InDerivedSubalg (InSpecialAlg p n (specialOrbit1Factor F m)))) ∨
    Nonempty (CartanLieIso F L (InDerivedSubalg (InSpecialAlg p n (specialOrbit2Factor F p n)))) ∨
    (∃ i0 : Fin m,
      Nonempty (CartanLieIso F L (InDerivedSubalg (InSpecialAlg p n (specialOrbit3Factor F i0)))))) ∨
  (∃ (r : ℕ) (_ : 0 < r) (n : Fin (2 * r) → ℕ) (_ : ∀ i, 0 < n i)
      (i0 : Fin (2 * r)) (p1 p2 : Fin r → Fin (2 * r))
      (_ : IsPairPartition p1 p2),
    Nonempty (CartanLieIso F L
      (InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p n (ham2NormalOmega2 F i0 p1 p2)))))) ∨
  (∃ (nf : SkryabinNormalForm F),
    Nonempty (CartanLieIso F L
      (InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p nf.heights (nf.omega2 p))))))

/-- Lightweight algebraic-group invariants attached to a finite-dimensional Lie algebra `L`
(recording `Aut(L)°` properties used only by the conditional algebraic-group bridges). -/
structure AutConnData (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L] where
  IsUnipotent : Prop
  IsSolvable : Prop
  toralRank : ℕ
  reductiveQuotient : Option ReductiveRegime
  diagTorusIsMaximal : Prop

/-! ### Cited Classical Literature Hypotheses (Zero Custom Declarations) -/

/-- Classical Hypothesis 1: Premet–Strade Classification Theorem (Premet–Strade 2006 Thm. 7,
Premet–Strade 2008) combined with Tyurin–Wilson (1978/1980) and Skryabin (1986/1991) normal-form
orbit reductions in characteristic `p > 3`. Every finite-dimensional simple Lie algebra `L` over
algebraically closed `F` (`char F = p > 3`) is either Classical/Melikian (admitting its native
Chevalley/Melikian `ℤ`-grading) or admits a filtered Cartan-type normal-shape presentation (`W`,
`K`, `S`, `H_2`, or `H_1` in Skryabin normal form). -/
structure PremetStradeClassification (F : Type*) [Field F] (p : ℕ)
    (L : Type*) [LieRing L] [LieAlgebra F L] : Prop where
  classify :
    HasNontrivialZGrading F L ∨ IsCartanNormalPresentation F L p

/-- Non-`h_1` restriction of `PremetStradeClassification` (used in Theorem 2.4). -/
structure NonH1Classification (F : Type*) [Field F] (p : ℕ)
    (L : Type*) [LieRing L] [LieAlgebra F L] : Prop where
  classify_non_h1 :
    HasNontrivialZGrading F L ∨
    (∃ (m : ℕ) (_ : 0 < m) (n : Fin m → ℕ) (_ : ∀ i, 0 < n i),
      Nonempty (CartanLieIso F L (InTruncDeriv p n))) ∨
    (∃ (r : ℕ) (_ : 0 < r) (n : Fin (2 * r + 1) → ℕ) (_ : ∀ i, 0 < n i)
        (i0 : Fin (2 * r + 1)) (p1 p2 : Fin r → Fin (2 * r + 1))
        (_ : IsContactPartition i0 p1 p2) (f : DPSeries F (2 * r + 1))
        (_ : IsTruncated p n f) (_ : IsUnit (f 0)),
      Nonempty (CartanLieIso F L
        (InDerivedSubalg (InContactAlg p n (fun j => dpSeriesMul f (contactNormalOmega1 F i0 p1 p2 j)))))) ∨
    (∃ (m : ℕ) (_ : 3 ≤ m) (n : Fin m → ℕ) (_ : ∀ i, 0 < n i),
      Nonempty (CartanLieIso F L (InDerivedSubalg (InSpecialAlg p n (specialOrbit1Factor F m)))) ∨
      Nonempty (CartanLieIso F L (InDerivedSubalg (InSpecialAlg p n (specialOrbit2Factor F p n)))) ∨
      (∃ i0 : Fin m,
        Nonempty (CartanLieIso F L (InDerivedSubalg (InSpecialAlg p n (specialOrbit3Factor F i0)))))) ∨
    (∃ (r : ℕ) (_ : 0 < r) (n : Fin (2 * r) → ℕ) (_ : ∀ i, 0 < n i)
        (i0 : Fin (2 * r)) (p1 p2 : Fin r → Fin (2 * r))
        (_ : IsPairPartition p1 p2),
      Nonempty (CartanLieIso F L
        (InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p n (ham2NormalOmega2 F i0 p1 p2))))))

/-- Classical Hypothesis 2: Kac–Skryabin Isomorphism Theorem surjectivity (Kac 1974; Skryabin 1991;
Premet–Strade 2006 Thm. 6, over an algebraically closed field `F` of characteristic `p > 3`).
Every `F`-linear Lie-algebra automorphism `φ ∈ Aut_F(H(2r; n; ω)^{(2)})` arises as conjugation
`D ↦ ψ ∘ D ∘ ψ⁻¹` by some `ψ ∈ Stab_{G(2r; n)}(Fˣ ω)`.
(Group injectivity `ker(Ψ) = {id}` and differential injectivity `ker(dΨ) = {0}` are proved
unconditionally in Proposition 2.3.) -/
structure KacSkryabinSurjectivity (F : Type*) [Field F] [IsAlgClosed F] (p : ℕ) [CharP F p]
    {r : ℕ} (n : Fin (2 * r) → ℕ) (ω : Omega2 F (2 * r)) : Prop where
  surjective :
    Nat.Prime p → 3 < p → 0 < r → (∀ i : Fin (2 * r), 0 < n i) → IsFirstKindForm p n ω →
    ∀ (φ : DPDeriv F (2 * r) → DPDeriv F (2 * r)),
      (∀ D, InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p n ω)) D →
            InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p n ω)) (φ D)) →
      (∀ D₁ D₂, InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p n ω)) D₁ →
                InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p n ω)) D₂ →
                φ (D₁ + D₂) = φ D₁ + φ D₂) →
      (∀ (c : F) (D : DPDeriv F (2 * r)),
        InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p n ω)) D →
        φ (fun j α => c * D j α) = fun j α => c * φ D j α) →
      (∀ D₁ D₂, InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p n ω)) D₁ →
                InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p n ω)) D₂ →
                φ (dpDerivBracket D₁ D₂) = dpDerivBracket (φ D₁) (φ D₂)) →
      (∃ ψInv : DPDeriv F (2 * r) → DPDeriv F (2 * r),
        ∀ D, InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p n ω)) D →
             InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p n ω)) (ψInv D) ∧
             ψInv (φ D) = D ∧ φ (ψInv D) = D) →
      ∃ (y yInv : Fin (2 * r) → DPSeries F (2 * r)),
        InConformalAutStab p n ω y ∧
        InDPAutGroup p n yInv ∧
        dpComp y yInv = dpIdMap (2 * r) ∧
        dpComp yInv y = dpIdMap (2 * r) ∧
        ∀ D, InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p n ω)) D →
             φ D = dpConjDeriv y yInv D

/-- Classical Hypothesis 3: Standard linear algebraic group structure theorem (Borel 1991,
Humphreys 1975) for `Aut(L)°` (Borel–Kolchin non-unipotence ↔ nontrivial algebraic torus). -/
structure AlgebraicGroupStructure (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L]
    (aut : AutConnData F L) : Prop where
  torus_iff_not_unipotent :
    HasNontrivialGmAction F L ↔ ¬aut.IsUnipotent

/-! ### Unformalized Paper-Argued Algebraic-Group Descent Bridge (Missing Mathlib Library) -/

/-- Unformalized algebraic-group descent bridge for Theorem 1.2 (paper Theorem 4.4,
Proposition 5.2(2) / Appendix C quiver left inverse `Θ_min`, and Theorem 1.2 Step 3 & Parts (2)–(3),
relying on linear algebraic group theory—Zariski identity component `G°`, unipotent radical `R_u(G)`,
reductive quotient `G / R_u(G)`, maximal tori, Lie algebras of algebraic groups, and Borel 1991 AG.18.2 /
Humphreys 1975 §4.6—which is currently absent from Mathlib `v4.35.0`).
This explicit `Prop` bridge encapsulates the paper's own algebraic-group descent steps rather than a
cited outside theorem. It takes as explicit premises the paper's unconditionally proved algebraic
theorems (Lemma 5.1 conformal rigidity `C^{d_0 N} = 1`, or Theorem 1.2 Algebraic Core: minimal
positive conformal weight `c_min` generating `{c | ∃ w, (w; c) ∈ Λ_cent}`, separable central
multiplication `ker(dm) = 0`, and exact kernel `K = μ_2^{diag}` vs `K = {1}`). -/
structure ReductiveQuotientDescent (F L : Type*) [Field F] [LieRing L] [LieAlgebra F L]
    (p : ℕ) [CharP F p] (prof : SkryabinProfile F) (aut : AutConnData F L) : Prop where
  /-- If `p > 3` is prime, conformal scaling is forced finite (`C^{d_0 N} = 1` for some `N > 0`) by a
  balanced Type II cycle, and `q_2 > 0`, then `H_{A,B}° = ker(χ)°` and `Aut(L)° / R_u ≅ L_strict`
  of rank `q_1 + q_2`. -/
  from_conformal_rigidity :
    Nat.Prime p → 3 < p →
    (∃ (b : TypeIIBlock F) (N : ℕ), 0 < N ∧
      ∀ (d0 : ℕ) (C : Fˣ) (d d' : Fin b.t → Fˣ),
        (∀ i : Fin b.t, d i * d' i = C ^ d0) →
        (∀ i : Fin b.t,
          (d i) ^ (p ^ b.k i) * (d' (cycIdx b.ht (i.val + 1))) ^ (p ^ b.l (cycIdx b.ht (i.val + 1))) = C ^ d0) →
        C ^ (d0 * N) = 1) →
    0 < prof.q2 →
    aut.reductiveQuotient = some .rigidStrict ∧
    aut.toralRank = prof.q1 + prof.q2 ∧
    (aut.IsSolvable ↔ prof.isSolvableCriterion) ∧
    aut.diagTorusIsMaximal
  /-- If `p > 3` is prime, `q_2 = 0`, and there exists `(w_0; c_min) ∈ Λ_cent` (`c_min > 0`) with
  `c_min` minimal positive (`∀ c, (∃ w, InLambdaCent p prof w c) ↔ (c_min : ℤ) ∣ c`), whose central
  multiplication `m : G_m × L_strict → S` is separable (`ker(dm) = 0`) with reduced kernel
  `K = μ_2^{diag}`, then `Aut(L)° / R_u` is the `μ_2^{diag}`-coupled quotient of rank `q_1 + 1`. -/
  from_mu2_kernel :
    Nat.Prime p → 3 < p →
    prof.q2 = 0 →
    (∃ (w0 : CentralWeightVec prof) (cMin : ℕ), 0 < cMin ∧ InLambdaCent p prof w0 (cMin : ℤ) ∧
      (∀ c : ℤ, (∃ w : CentralWeightVec prof, InLambdaCent p prof w c) ↔ ((cMin : ℤ) ∣ c)) ∧
      (∀ tdot X Y, InDiffMultKernel prof w0 tdot X Y →
        tdot = 0 ∧ (∀ j, X j = 0) ∧ (∀ i, Y i = 0)) ∧
      (∀ (t : Fˣ) (g : LStrictElem prof), InCentralMultKernel p prof w0 t g ↔
        (t = 1 ∧ g = LStrictElem.one prof) ∨ (t = -1 ∧ g = LStrictElem.mu2DiagPart prof))) →
    aut.reductiveQuotient = some .mu2Coupled ∧
    aut.toralRank = prof.q1 + 1 ∧
    (aut.IsSolvable ↔ prof.isSolvableCriterion) ∧
    aut.diagTorusIsMaximal
  /-- If `p > 3` is prime, `q_2 = 0`, and there exists `(w_0; c_min) ∈ Λ_cent` (`c_min > 0`) with
  `c_min` minimal positive (`∀ c, (∃ w, InLambdaCent p prof w c) ↔ (c_min : ℤ) ∣ c`), whose central
  multiplication `m : G_m × L_strict → S` is separable (`ker(dm) = 0`) with trivial kernel
  `K = {1}`, then `Aut(L)° / R_u` is the direct product `G_m × L_strict` of rank `q_1 + 1`. -/
  from_trivial_kernel :
    Nat.Prime p → 3 < p →
    prof.q2 = 0 →
    (∃ (w0 : CentralWeightVec prof) (cMin : ℕ), 0 < cMin ∧ InLambdaCent p prof w0 (cMin : ℤ) ∧
      (∀ c : ℤ, (∃ w : CentralWeightVec prof, InLambdaCent p prof w c) ↔ ((cMin : ℤ) ∣ c)) ∧
      (∀ tdot X Y, InDiffMultKernel prof w0 tdot X Y →
        tdot = 0 ∧ (∀ j, X j = 0) ∧ (∀ i, Y i = 0)) ∧
      (∀ (t : Fˣ) (g : LStrictElem prof), InCentralMultKernel p prof w0 t g ↔
        t = 1 ∧ g = LStrictElem.one prof)) →
    aut.reductiveQuotient = some .directProduct ∧
    aut.toralRank = prof.q1 + 1 ∧
    (aut.IsSolvable ↔ prof.isSolvableCriterion) ∧
    aut.diagTorusIsMaximal

end PremetStrade

end
