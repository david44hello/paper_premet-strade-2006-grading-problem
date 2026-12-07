/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

namespace PremetStrade

/-- Completed divided-power algebra `O((m))` over a commutative ring `F`,
represented by coefficient functions on multi-indices `Fin m → ℕ`. -/
abbrev DPSeries (F : Type*) (m : ℕ) : Type _ := (Fin m → ℕ) → F

/-- Total degree `|α| = ∑_i α_i` of a multi-index. -/
def dpTotalDeg {m : ℕ} (α : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, α i

/-- Standard basis multi-index `ε_j`. -/
def dpUnitVec {m : ℕ} (j : Fin m) : Fin m → ℕ :=
  Function.update (0 : Fin m → ℕ) j 1

/-- Pure power multi-index `r • ε_j`. -/
def dpPureVec {m : ℕ} (j : Fin m) (r : ℕ) : Fin m → ℕ :=
  Function.update (0 : Fin m → ℕ) j r

/-- Truncation box condition `0 ≤ α_i < p^{n_i}` for all `i`. -/
def dpInTrunc (p : ℕ) {m : ℕ} (n : Fin m → ℕ) (α : Fin m → ℕ) : Prop :=
  ∀ i : Fin m, α i < p ^ (n i)

/-- Truncated subalgebra `O(m; n) ⊆ O((m))`. -/
def IsTruncated {F : Type*} [Zero F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ) (f : DPSeries F m) : Prop :=
  ∀ α : Fin m → ℕ, f α ≠ 0 → dpInTrunc p n α

/-- Filtration ideal `m^{(k)}((m))` of series supported in total degree `≥ k`. -/
def InFiltration {F : Type*} [Zero F] {m : ℕ} (k : ℕ) (f : DPSeries F m) : Prop :=
  ∀ α : Fin m → ℕ, dpTotalDeg α < k → f α = 0

/-- Maximal ideal `m((m)) = m^{(1)}((m))`. -/
def InMaxIdeal {F : Type*} [Zero F] {m : ℕ} (f : DPSeries F m) : Prop :=
  InFiltration 1 f

/-- Homogeneous divided-power series of total degree `d`. -/
def IsHomogeneous {F : Type*} [Zero F] {m : ℕ} (d : ℕ) (f : DPSeries F m) : Prop :=
  ∀ α : Fin m → ℕ, f α ≠ 0 → dpTotalDeg α = d

/-- Support size `|supp(α)|`: number of coordinates where `α_i ≠ 0`. -/
def dpSuppSize {m : ℕ} (α : Fin m → ℕ) : ℕ :=
  (Finset.univ.filter fun i : Fin m => α i ≠ 0).card

/-- Multi-index is a `p`-power monomial `p^t ε_j` with `t ≥ 1`. -/
def IsPowerMonomial (p : ℕ) {m : ℕ} (α : Fin m → ℕ) : Prop :=
  ∃ (j : Fin m) (t : ℕ), 1 ≤ t ∧ α = dpPureVec j (p ^ t)

/-- Series contains no power monomials `x_j^{(p^t)}` (`t ≥ 1`). -/
def HasNoPowerMonomials {F : Type*} [Zero F] (p : ℕ) {m : ℕ} (f : DPSeries F m) : Prop :=
  ∀ α : Fin m → ℕ, IsPowerMonomial p α → f α = 0

/-- Ideal `J = span_F { x^{(α)} ∈ O(m; n) : |supp(α)| ≥ 2 }`. -/
def InMultiVarIdeal {F : Type*} [Zero F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ) (f : DPSeries F m) : Prop :=
  IsTruncated p n f ∧ ∀ α : Fin m → ℕ, f α ≠ 0 → 2 ≤ dpSuppSize α

/-- Top multi-index `δ_n = (p^{n_1} - 1, ..., p^{n_m} - 1)`. -/
def dpTopIndex (p : ℕ) {m : ℕ} (n : Fin m → ℕ) : Fin m → ℕ :=
  fun i => p ^ (n i) - 1

/-- Maximum total degree `N_max = ∑_i (p^{n_i} - 1)` in `O(m; n)`. -/
def dpMaxDeg (p : ℕ) {m : ℕ} (n : Fin m → ℕ) : ℕ :=
  dpTotalDeg (dpTopIndex p n)

/-- Multiplicative unit `1 ∈ O((m))`. -/
def dpSeriesOne {F : Type*} [Zero F] [One F] {m : ℕ} : DPSeries F m :=
  fun α => if α = 0 then 1 else 0

/-- Divided-power basis monomial `x^{(α)}`. -/
def dpSeriesMonomial {F : Type*} [Zero F] [One F] {m : ℕ} (α : Fin m → ℕ) : DPSeries F m :=
  fun β => if β = α then 1 else 0

/-- Coordinate variable `x_i = x^{(ε_i)}`. -/
def dpSeriesVar {F : Type*} [Zero F] [One F] {m : ℕ} (i : Fin m) : DPSeries F m :=
  dpSeriesMonomial (dpUnitVec i)

/-- Divided-power exponential `exp(x_i) = ∑_{k=0}^∞ x_i^{(k)} ∈ O((m))`. -/
def dpExp {F : Type*} [Zero F] [One F] {m : ℕ} (i : Fin m) : DPSeries F m :=
  fun α => if ∀ j : Fin m, j ≠ i → α j = 0 then 1 else 0

/-- Finite box `{α : Fin m → ℕ | ∀ i, α i ≤ γ i}`. -/
def dpBoxLe {m : ℕ} (γ : Fin m → ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset fun i : Fin m => Finset.range (γ i + 1)

/-- Finite simplex `{α : Fin m → ℕ | |α| ≤ d}`. -/
def dpBoxDeg (m d : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m => Finset.range (d + 1)).filter fun α => dpTotalDeg α ≤ d

/-- Exact divided-power multiplication on `O((m))`. -/
def dpSeriesMul {F : Type*} [CommRing F] {m : ℕ} (f g : DPSeries F m) : DPSeries F m :=
  fun γ =>
    ∑ α ∈ dpBoxLe γ,
      f α * g (fun i => γ i - α i) * ∏ i : Fin m, ((γ i).choose (α i) : F)

/-- Base-`p` digit sum `s_p(k)`. -/
def basePDigitSum (p k : ℕ) : ℕ :=
  (Nat.digits p k).sum

/-- Exact integer divided-power coefficient `(∏ (r α_i)!) / (r! ∏ (α_i!)^r)` for `(x^{(α)})^{(r)}`. -/
def dpMonPowCoeff {m : ℕ} (α : Fin m → ℕ) (r : ℕ) : ℕ :=
  (∏ i : Fin m, (r * α i).factorial) / (r.factorial * ∏ i : Fin m, (α i).factorial ^ r)

/-- Canonical enumeration of `{α : Fin m → ℕ | ∀ i, α i ≤ γ i}` without choice or sorting. -/
def boxList : ∀ {m : ℕ}, (Fin m → ℕ) → List (Fin m → ℕ)
  | 0, _ => [Fin.elim0]
  | _ + 1, γ =>
    (List.range (γ 0 + 1)).flatMap fun a =>
      (boxList (fun i => γ i.succ)).map fun rest => Fin.cons a rest

/-- Divided-power sequence `r ↦ (c • x^{(α)})^{(r)}`. -/
def dpMonoDivPowSeq {F : Type*} [CommRing F] {m : ℕ}
    (c : F) (α : Fin m → ℕ) : ℕ → DPSeries F m :=
  fun r γ => if γ = fun i => r * α i then c ^ r * (dpMonPowCoeff α r : F) else 0

/-- Cauchy unit sequence `1, 0, 0, ...` in `ℕ → O((m))`. -/
def dpCauchyOne {F : Type*} [CommRing F] {m : ℕ} : ℕ → DPSeries F m :=
  fun r => if r = 0 then dpSeriesOne else 0

/-- Cauchy convolution on sequences `ℕ → O((m))`. -/
def dpCauchyMul {F : Type*} [CommRing F] {m : ℕ}
    (A B : ℕ → DPSeries F m) : ℕ → DPSeries F m :=
  fun r => ∑ k ∈ Finset.range (r + 1), dpSeriesMul (A k) (B (r - k))

/-- Exact divided power `f^{(r)}` in `O((m))` (meaningful for `f ∈ m((m))`). -/
def dpSeriesDivPow {F : Type*} [CommRing F] {m : ℕ}
    (f : DPSeries F m) (r : ℕ) : DPSeries F m :=
  fun γ =>
    (((boxList γ).filter fun α => decide (α ≠ 0)).foldl
      (fun acc α => dpCauchyMul acc (dpMonoDivPowSeq (f α) α))
      dpCauchyOne) r γ

/-- Special partial derivation `∂_j(x^{(α)}) = x^{(α - ε_j)}`. -/
def dpPartial {F : Type*} {m : ℕ} (j : Fin m) (f : DPSeries F m) : DPSeries F m :=
  fun α => f (Function.update α j (α j + 1))

/-- Special derivations `W((m)) = ⊕_j O((m)) ∂_j`. -/
abbrev DPDeriv (F : Type*) (m : ℕ) : Type _ := Fin m → DPSeries F m

/-- Action of a special derivation `D = ∑_j D_j ∂_j` on `O((m))`. -/
def dpDerivApply {F : Type*} [CommRing F] {m : ℕ} (D : DPDeriv F m) (f : DPSeries F m) : DPSeries F m :=
  ∑ j : Fin m, dpSeriesMul (D j) (dpPartial j f)

/-- Lie bracket `[D_1, D_2]` in `W((m))`. -/
def dpDerivBracket {F : Type*} [CommRing F] {m : ℕ} (D₁ D₂ : DPDeriv F m) : DPDeriv F m :=
  fun j => dpDerivApply D₁ (D₂ j) - dpDerivApply D₂ (D₁ j)

/-- Truncated special derivations `W(m; n)`. -/
def InTruncDeriv {F : Type*} [Zero F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ) (D : DPDeriv F m) : Prop :=
  ∀ j : Fin m, IsTruncated p n (D j)

/-- Standard filtration `W(m; n)_{(k)}` for `k ≥ 0` (`D_j ∈ m^{(k+1)}`). -/
def InDerivFilt {F : Type*} [Zero F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ) (k : ℕ) (D : DPDeriv F m) : Prop :=
  InTruncDeriv p n D ∧ ∀ j : Fin m, InFiltration (k + 1) (D j)

/-- Divergence `div(D) = ∑_j ∂_j(D_j)`. -/
def dpDivergence {F : Type*} [CommRing F] {m : ℕ} (D : DPDeriv F m) : DPSeries F m :=
  ∑ j : Fin m, dpPartial j (D j)

/-- Special differential `1`-forms `Ω^1(O((m))) = ⊕_j O((m)) dx_j`. -/
abbrev Omega1 (F : Type*) (m : ℕ) : Type _ := Fin m → DPSeries F m

/-- Special differential `2`-forms `Ω^2(O((m)))`, stored as skew-symmetric matrices `ω_{ij}`. -/
abbrev Omega2 (F : Type*) (m : ℕ) : Type _ := Fin m → Fin m → DPSeries F m

/-- Alternating (skew-symmetric, zero-diagonal) `2`-form condition. -/
def IsAltOmega2 {F : Type*} [CommRing F] {m : ℕ} (ω : Omega2 F m) : Prop :=
  (∀ i : Fin m, ω i i = 0) ∧ (∀ i j : Fin m, ω j i = -ω i j)

/-- Truncated `1`-form `η ∈ Ω^1(O(m; n))`. -/
def IsTruncated1 {F : Type*} [Zero F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ) (η : Omega1 F m) : Prop :=
  ∀ j : Fin m, IsTruncated p n (η j)

/-- Truncated `2`-form `ω ∈ Ω^2(O(m; n))`. -/
def IsTruncated2 {F : Type*} [Zero F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ) (ω : Omega2 F m) : Prop :=
  ∀ i j : Fin m, IsTruncated p n (ω i j)

/-- Homogeneous `1`-form of divided-power degree `d`. -/
def IsHomogeneous1 {F : Type*} [Zero F] {m : ℕ} (d : ℕ) (η : Omega1 F m) : Prop :=
  ∀ j : Fin m, IsHomogeneous d (η j)

/-- Homogeneous `2`-form of divided-power degree `d`. -/
def IsHomogeneous2 {F : Type*} [Zero F] {m : ℕ} (d : ℕ) (ω : Omega2 F m) : Prop :=
  ∀ i j : Fin m, IsHomogeneous d (ω i j)

/-- Filtration condition `ω ∈ m^{(k)} Ω^2`. -/
def InFiltration2 {F : Type*} [Zero F] {m : ℕ} (k : ℕ) (ω : Omega2 F m) : Prop :=
  ∀ i j : Fin m, InFiltration k (ω i j)

/-- Homogeneous degree-`d` component of a series, `1`-form, or `2`-form. -/
def dpHomogPart {F : Type*} [Zero F] {m : ℕ} (d : ℕ) (f : DPSeries F m) : DPSeries F m :=
  fun α => if dpTotalDeg α = d then f α else 0

def omega2HomogPart {F : Type*} [Zero F] {m : ℕ} (d : ℕ) (ω : Omega2 F m) : Omega2 F m :=
  fun i j => dpHomogPart d (ω i j)

/-- Exterior derivative `d : Ω^0 → Ω^1`. -/
def extD0 {F : Type*} {m : ℕ} (f : DPSeries F m) : Omega1 F m :=
  fun j => dpPartial j f

/-- Exterior derivative `d : Ω^1 → Ω^2`. -/
def extD1 {F : Type*} [CommRing F] {m : ℕ} (η : Omega1 F m) : Omega2 F m :=
  fun i j => dpPartial i (η j) - dpPartial j (η i)

/-- Closed `1`-form condition `dη = 0`. -/
def IsClosed1 {F : Type*} [CommRing F] {m : ℕ} (η : Omega1 F m) : Prop :=
  extD1 η = 0

/-- Closed `2`-form condition `dω = 0`. -/
def IsClosed2 {F : Type*} [CommRing F] {m : ℕ} (ω : Omega2 F m) : Prop :=
  ∀ i j k : Fin m, dpPartial i (ω j k) - dpPartial j (ω i k) + dpPartial k (ω i j) = 0

/-- Wedge product `η ∧ ξ ∈ Ω^2` of two `1`-forms. -/
def wedge1 {F : Type*} [CommRing F] {m : ℕ} (η ξ : Omega1 F m) : Omega2 F m :=
  fun i j => dpSeriesMul (η i) (ξ j) - dpSeriesMul (η j) (ξ i)

/-- Coordinate `1`-form `dx_i`. -/
def dxForm {F : Type*} [CommRing F] {m : ℕ} (i : Fin m) : Omega1 F m :=
  fun j => if j = i then dpSeriesOne else 0

/-- Canonical de Rham cohomology generator `e_i = x_i^{(p^{n_i}-1)} dx_i`. -/
def cohomGen1 {F : Type*} [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ) (i : Fin m) : Omega1 F m :=
  fun j => if j = i then dpSeriesMonomial (dpPureVec i (p ^ (n i) - 1)) else 0

/-- Extraction of the `H^1_dR` coordinate vector `c_i` of a `1`-form `η`. -/
def cohomVec1 {F : Type*} (p : ℕ) {m : ℕ} (n : Fin m → ℕ) (η : Omega1 F m) : Fin m → F :=
  fun i => η i (dpPureVec i (p ^ (n i) - 1))

/-- Extraction of the constant-term skew-symmetric matrix `A` of a `2`-form `ω`. -/
def constMatrix2 {F : Type*} {m : ℕ} (ω : Omega2 F m) : Matrix (Fin m) (Fin m) F :=
  fun i j => ω i j 0

/-- Extraction of the `H^2_dR` cohomology matrix `B` of a `2`-form `ω`. -/
def cohomMatrix2 {F : Type*} [Zero F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ) (ω : Omega2 F m) :
    Matrix (Fin m) (Fin m) F :=
  fun i j =>
    if i = j then 0
    else ω i j (Function.update (dpPureVec i (p ^ (n i) - 1)) j (p ^ (n j) - 1))

/-- First-kind Hamiltonian `2`-form `ω ∈ h_1(m; n)`: alternating, truncated, closed, nondegenerate constant term `A`. -/
def IsFirstKindForm {F : Type*} [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ) (ω : Omega2 F m) : Prop :=
  IsAltOmega2 ω ∧ IsTruncated2 p n ω ∧ IsClosed2 ω ∧ IsUnit (constMatrix2 ω).det

/-- Interior product `ι_D η` and `ι_D ω`, and Lie derivatives `L_D η`, `L_D ω`. -/
def dpInterior1 {F : Type*} [CommRing F] {m : ℕ} (D : DPDeriv F m) (η : Omega1 F m) : DPSeries F m :=
  ∑ j : Fin m, dpSeriesMul (D j) (η j)

def dpInterior2 {F : Type*} [CommRing F] {m : ℕ} (D : DPDeriv F m) (ω : Omega2 F m) : Omega1 F m :=
  fun j => ∑ i : Fin m, dpSeriesMul (D i) (ω i j)

def dpLieDeriv1 {F : Type*} [CommRing F] {m : ℕ} (D : DPDeriv F m) (η : Omega1 F m) : Omega1 F m :=
  fun j => extD0 (dpInterior1 D η) j + dpInterior2 D (extD1 η) j

def dpLieDeriv2 {F : Type*} [CommRing F] {m : ℕ} (D : DPDeriv F m) (ω : Omega2 F m) : Omega2 F m :=
  fun i j =>
    dpDerivApply D (ω i j)
      + (∑ k : Fin m, dpSeriesMul (ω k j) (dpPartial i (D k)))
      + (∑ k : Fin m, dpSeriesMul (ω i k) (dpPartial j (D k)))

/-- Product `∏_i (y_i)^{(α_i)}` defining continuous divided-power substitution on `x^{(α)}`. -/
def dpProdDivPow {F : Type*} [CommRing F] {m : ℕ}
    (y : Fin m → DPSeries F m) (α : Fin m → ℕ) : DPSeries F m :=
  (List.finRange m).foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y i) (α i))) dpSeriesOne

/-- Action of a continuous divided-power endomorphism `ψ : x_i ↦ y_i` on `O((m))`. -/
def dpApply {F : Type*} [CommRing F] {m : ℕ}
    (y : Fin m → DPSeries F m) (f : DPSeries F m) : DPSeries F m :=
  fun γ => ∑ α ∈ dpBoxDeg m (dpTotalDeg γ), f α * dpProdDivPow y α γ

/-- Identity coordinate map `id(x_i) = x_i`. -/
def dpIdMap {F : Type*} [CommRing F] (m : ℕ) : Fin m → DPSeries F m :=
  fun i => dpSeriesVar i

/-- Composition `(ψ ∘ φ)(x_i) = ψ(φ(x_i))`. -/
def dpComp {F : Type*} [CommRing F] {m : ℕ}
    (y z : Fin m → DPSeries F m) : Fin m → DPSeries F m :=
  fun i => dpApply y (z i)

/-- Action of `ψ : x_i ↦ y_i` on `1`-forms `Ω^1(O((m)))`. -/
def dpPullback1 {F : Type*} [CommRing F] {m : ℕ}
    (y : Fin m → DPSeries F m) (η : Omega1 F m) : Omega1 F m :=
  fun j => ∑ i : Fin m, dpSeriesMul (dpApply y (η i)) (dpPartial j (y i))

/-- Action of `ψ : x_i ↦ y_i` on alternating `2`-forms `Ω^2(O((m)))`. -/
def dpPullback2 {F : Type*} [CommRing F] {m : ℕ}
    (y : Fin m → DPSeries F m) (ω : Omega2 F m) : Omega2 F m :=
  fun a b =>
    ∑ i : Fin m, ∑ j : Fin m,
      if i < j then
        dpSeriesMul (dpApply y (ω i j))
          (dpSeriesMul (dpPartial a (y i)) (dpPartial b (y j)) -
           dpSeriesMul (dpPartial b (y i)) (dpPartial a (y j)))
      else 0

/-- Linear part matrix `M_ψ = (λ_{i, ε_j})` of `ψ(x_i) = y_i`. -/
def linearMatrix {F : Type*} {m : ℕ} (y : Fin m → DPSeries F m) : Matrix (Fin m) (Fin m) F :=
  fun i j => y i (dpUnitVec j)

/-- Action matrix `U_ψ` on `H^1_dR`, with `ψ_*(e_i) = ∑_j U_{ij} e_j`. -/
def cohomMatrix1 {F : Type*} [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (y : Fin m → DPSeries F m) : Matrix (Fin m) (Fin m) F :=
  fun i j => dpSeriesDivPow (y i) (p ^ (n i)) (dpPureVec j (p ^ (n j)))

/-- Transposed linear matrix `M̃_ψ = M_ψᵀ` and cohomology matrix `Ũ_ψ = U_ψᵀ` giving left action `Π̃`. -/
def piTildeM {F : Type*} {m : ℕ} (y : Fin m → DPSeries F m) : Matrix (Fin m) (Fin m) F :=
  (linearMatrix y).transpose

def piTildeU {F : Type*} [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (y : Fin m → DPSeries F m) : Matrix (Fin m) (Fin m) F :=
  (cohomMatrix1 p n y).transpose

/-- Membership in `G(m; n)`: admissible continuous divided-power automorphisms stabilizing `O(m; n)`. -/
def InDPAutGroup {F : Type*} [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (y : Fin m → DPSeries F m) : Prop :=
  (∀ i : Fin m, InMaxIdeal (y i) ∧ IsTruncated p n (y i)) ∧
  IsUnit (linearMatrix y).det ∧
  (∀ f : DPSeries F m, IsTruncated p n f → IsTruncated p n (dpApply y f))

/-- Linear-algebraic coordinate criterion of Prop. B.2 for `G(m; n)`. -/
def SatisfiesGCoords {F : Type*} [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (y : Fin m → DPSeries F m) : Prop :=
  (∀ i : Fin m, InMaxIdeal (y i) ∧ IsTruncated p n (y i)) ∧
  IsUnit (linearMatrix y).det ∧
  (∀ (i j : Fin m) (t : ℕ), y i (dpPureVec j (p ^ t)) ≠ 0 → t + n i ≤ n j)

/-- Kernel `ker(Π̃) ⊆ G(m; n)`. -/
def InKerPiTilde {F : Type*} [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (y : Fin m → DPSeries F m) : Prop :=
  InDPAutGroup p n y ∧ piTildeM y = 1 ∧ piTildeU p n y = 1

/-- Conformal stabilizer `Stab_{G(m; n)}(Fˣ ω)`. -/
def InConformalAutStab {F : Type*} [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (ω : Omega2 F m) (y : Fin m → DPSeries F m) : Prop :=
  InDPAutGroup p n y ∧ ∃ lam : Fˣ, dpPullback2 y ω = fun i j α => (lam : F) * ω i j α

/-- Strict stabilizer `Stab_{G(m; n)}(ω)`. -/
def InStrictAutStab {F : Type*} [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (ω : Omega2 F m) (y : Fin m → DPSeries F m) : Prop :=
  InDPAutGroup p n y ∧ dpPullback2 y ω = ω

/-- Base change of divided-power series, forms, and maps along a ring homomorphism `φ : F →+* R`. -/
def dpSeriesMap {F R : Type*} [NonAssocSemiring F] [NonAssocSemiring R]
    (φ : F →+* R) {m : ℕ} (f : DPSeries F m) : DPSeries R m :=
  fun α => φ (f α)

def omega1Map {F R : Type*} [NonAssocSemiring F] [NonAssocSemiring R]
    (φ : F →+* R) {m : ℕ} (η : Omega1 F m) : Omega1 R m :=
  fun j => dpSeriesMap φ (η j)

def omega2Map {F R : Type*} [NonAssocSemiring F] [NonAssocSemiring R]
    (φ : F →+* R) {m : ℕ} (ω : Omega2 F m) : Omega2 R m :=
  fun i j => dpSeriesMap φ (ω i j)

def dpTupleMap {F R : Type*} [NonAssocSemiring F] [NonAssocSemiring R]
    (φ : F →+* R) {m : ℕ}
    (y : Fin m → DPSeries F m) : Fin m → DPSeries R m :=
  fun i => dpSeriesMap φ (y i)

/-- Diagonal torus coordinate map `τ_w(t)(x_i) = t^{w_i} x_i`. -/
def diagMap {F : Type*} [CommRing F] {m : ℕ} (w : Fin m → ℤ) (t : Fˣ) : Fin m → DPSeries F m :=
  fun i α => if α = dpUnitVec i then ((t ^ (w i) : Fˣ) : F) else 0

/-- Direct formula for `τ_w(t)` on `O((m))`. -/
def diagApply {F : Type*} [CommRing F] {m : ℕ} (w : Fin m → ℤ) (t : Fˣ) (f : DPSeries F m) : DPSeries F m :=
  fun α => ((t ^ (∑ i : Fin m, w i * (α i : ℤ)) : Fˣ) : F) * f α

/-- Direct formula for `τ_w(t)` on `Ω^1(O((m)))`. -/
def diagApply1 {F : Type*} [CommRing F] {m : ℕ} (w : Fin m → ℤ) (t : Fˣ) (η : Omega1 F m) : Omega1 F m :=
  fun j α => ((t ^ (w j + ∑ i : Fin m, w i * (α i : ℤ)) : Fˣ) : F) * η j α

/-- Direct formula for `τ_w(t)` on `Ω^2(O((m)))`. -/
def diagApply2 {F : Type*} [CommRing F] {m : ℕ} (w : Fin m → ℤ) (t : Fˣ) (ω : Omega2 F m) : Omega2 F m :=
  fun a b α => ((t ^ (w a + w b + ∑ i : Fin m, w i * (α i : ℤ)) : Fˣ) : F) * ω a b α

/-- Conjugation action `σ_ψ(D) = ψ ∘ D ∘ ψ⁻¹` on `W((m))`. -/
def dpConjDeriv {F : Type*} [CommRing F] {m : ℕ}
    (y yInv : Fin m → DPSeries F m) (D : DPDeriv F m) : DPDeriv F m :=
  fun i => dpApply y (dpDerivApply D (yInv i))

/-- Euler derivation `E_w = ∑_j w_j x_j ∂_j ∈ W(m; n)_{(0)}` (differential of `τ_w`). -/
def eulerDeriv {F : Type*} [CommRing F] {m : ℕ} (w : Fin m → ℤ) : DPDeriv F m :=
  fun j => fun α => if α = dpUnitVec j then (w j : F) else 0

/-- Cartan-type filtered subalgebras `W, S, H, K` and derived series inside `W(m; n)`. -/
def InSpecialAlg {F : Type*} [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (volFactor : DPSeries F m) (D : DPDeriv F m) : Prop :=
  InTruncDeriv p n D ∧ dpDerivApply D volFactor + dpSeriesMul volFactor (dpDivergence D) = 0

def InHamiltonianAlg {F : Type*} [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (ω : Omega2 F m) (D : DPDeriv F m) : Prop :=
  InTruncDeriv p n D ∧ dpLieDeriv2 D ω = 0

def InContactAlg {F : Type*} [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (ω₁ : Omega1 F m) (D : DPDeriv F m) : Prop :=
  InTruncDeriv p n D ∧
    ∃ g : DPSeries F m, IsTruncated p n g ∧ dpLieDeriv1 D ω₁ = fun j => dpSeriesMul g (ω₁ j)

/-- Derived subalgebra `L^{(1)} = [L, L]` as finite sums of Lie brackets. -/
def InDerivedSubalg {F : Type*} [CommRing F] {m : ℕ}
    (S : DPDeriv F m → Prop) (D : DPDeriv F m) : Prop :=
  ∃ (k : ℕ) (A B : Fin k → DPDeriv F m),
    (∀ r : Fin k, S (A r) ∧ S (B r)) ∧
    D = fun j => ∑ r : Fin k, dpDerivBracket (A r) (B r) j

/-- Transitivity condition `L + W(m; n)_{(0)} = W(m; n)`. -/
def IsTransitiveSubalg {F : Type*} [CommRing F] {m : ℕ} (L : DPDeriv F m → Prop) : Prop :=
  ∀ j : Fin m, ∃ D : DPDeriv F m, L D ∧ ∀ i : Fin m, D i 0 = if i = j then 1 else 0

/-- Primitive integer weight vector (`gcd(w_1, ..., w_m) = 1`). -/
def weightGcd {m : ℕ} (w : Fin m → ℤ) : ℕ :=
  Finset.univ.gcd fun i : Fin m => (w i).natAbs

def IsPrimitiveWeights {m : ℕ} (w : Fin m → ℤ) : Prop :=
  weightGcd w = 1

/-- Linear height-block-diagonal substitution `ψ_0(x_i) = ∑_{n_j = n_i} M̃_{ji} x_j`. -/
def linearHeightLift {F : Type*} [CommRing F] {m : ℕ} (n : Fin m → ℕ)
    (Mtilde : Matrix (Fin m) (Fin m) F) : Fin m → DPSeries F m :=
  fun i α =>
    ∑ j : Fin m,
      if n j = n i ∧ α = dpUnitVec j then Mtilde j i else 0

end PremetStrade

end
