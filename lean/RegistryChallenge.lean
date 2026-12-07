/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Flagship Unconditional Statements: Parametric Regular Moser Lift and Reductive-Quotient Bridge

Self-contained Mathlib-only Palomar challenge (pure term-mode definitions, zero tactic proof
blocks, zero external hypotheses, 4 open theorem stubs as Comparator scaffolding)
comparing `prop_4_1_pi_tilde`, `thm_4_2_moser_lift`, `thm_4_4_reductive_bridge`, and
`thm_1_3_moser_intro` against `RegistrySolution`.
-/

@[expose] public section

universe u
namespace PremetStrade
abbrev DPSeries (F : Type*) (m : ℕ) : Type _ := (Fin m → ℕ) → F
def dpTotalDeg {m : ℕ} (α : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, α i
def dpUnitVec {m : ℕ} (j : Fin m) : Fin m → ℕ :=
  Function.update (0 : Fin m → ℕ) j 1
def dpPureVec {m : ℕ} (j : Fin m) (r : ℕ) : Fin m → ℕ :=
  Function.update (0 : Fin m → ℕ) j r
def dpInTrunc (p : ℕ) {m : ℕ} (n : Fin m → ℕ) (α : Fin m → ℕ) : Prop :=
  ∀ i : Fin m, α i < p ^ (n i)
def IsTruncated {F : Type*} [Zero F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ) (f : DPSeries F m) : Prop :=
  ∀ α : Fin m → ℕ, f α ≠ 0 → dpInTrunc p n α
def InFiltration {F : Type*} [Zero F] {m : ℕ} (k : ℕ) (f : DPSeries F m) : Prop :=
  ∀ α : Fin m → ℕ, dpTotalDeg α < k → f α = 0
def InMaxIdeal {F : Type*} [Zero F] {m : ℕ} (f : DPSeries F m) : Prop :=
  InFiltration 1 f
def dpSeriesOne {F : Type*} [Zero F] [One F] {m : ℕ} : DPSeries F m :=
  fun α => if α = 0 then 1 else 0
def dpSeriesMonomial {F : Type*} [Zero F] [One F] {m : ℕ} (α : Fin m → ℕ) : DPSeries F m :=
  fun β => if β = α then 1 else 0
def dpSeriesVar {F : Type*} [Zero F] [One F] {m : ℕ} (i : Fin m) : DPSeries F m :=
  dpSeriesMonomial (dpUnitVec i)
def dpBoxLe {m : ℕ} (γ : Fin m → ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset fun i : Fin m => Finset.range (γ i + 1)
def dpBoxDeg (m d : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m => Finset.range (d + 1)).filter fun α => dpTotalDeg α ≤ d
def dpSeriesMul {F : Type*} [CommRing F] {m : ℕ} (f g : DPSeries F m) : DPSeries F m :=
  fun γ =>
    ∑ α ∈ dpBoxLe γ,
      f α * g (fun i => γ i - α i) * ∏ i : Fin m, ((γ i).choose (α i) : F)
def dpMonPowCoeff {m : ℕ} (α : Fin m → ℕ) (r : ℕ) : ℕ :=
  (∏ i : Fin m, (r * α i).factorial) / (r.factorial * ∏ i : Fin m, (α i).factorial ^ r)
def boxList : ∀ {m : ℕ}, (Fin m → ℕ) → List (Fin m → ℕ)
  | 0, _ => [Fin.elim0]
  | _ + 1, γ =>
    (List.range (γ 0 + 1)).flatMap fun a =>
      (boxList (fun i => γ i.succ)).map fun rest => Fin.cons a rest
def dpMonoDivPowSeq {F : Type*} [CommRing F] {m : ℕ}
    (c : F) (α : Fin m → ℕ) : ℕ → DPSeries F m :=
  fun r γ => if γ = fun i => r * α i then c ^ r * (dpMonPowCoeff α r : F) else 0
def dpCauchyOne {F : Type*} [CommRing F] {m : ℕ} : ℕ → DPSeries F m :=
  fun r => if r = 0 then dpSeriesOne else 0
def dpCauchyMul {F : Type*} [CommRing F] {m : ℕ}
    (A B : ℕ → DPSeries F m) : ℕ → DPSeries F m :=
  fun r => ∑ k ∈ Finset.range (r + 1), dpSeriesMul (A k) (B (r - k))
def dpSeriesDivPow {F : Type*} [CommRing F] {m : ℕ}
    (f : DPSeries F m) (r : ℕ) : DPSeries F m :=
  fun γ =>
    (((boxList γ).filter fun α => decide (α ≠ 0)).foldl
      (fun acc α => dpCauchyMul acc (dpMonoDivPowSeq (f α) α))
      dpCauchyOne) r γ
def dpPartial {F : Type*} {m : ℕ} (j : Fin m) (f : DPSeries F m) : DPSeries F m :=
  fun α => f (Function.update α j (α j + 1))
abbrev Omega2 (F : Type*) (m : ℕ) : Type _ := Fin m → Fin m → DPSeries F m
def IsAltOmega2 {F : Type*} [CommRing F] {m : ℕ} (ω : Omega2 F m) : Prop :=
  (∀ i : Fin m, ω i i = 0) ∧ (∀ i j : Fin m, ω j i = -ω i j)
def IsTruncated2 {F : Type*} [Zero F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ) (ω : Omega2 F m) : Prop :=
  ∀ i j : Fin m, IsTruncated p n (ω i j)
def IsClosed2 {F : Type*} [CommRing F] {m : ℕ} (ω : Omega2 F m) : Prop :=
  ∀ i j k : Fin m, dpPartial i (ω j k) - dpPartial j (ω i k) + dpPartial k (ω i j) = 0
def constMatrix2 {F : Type*} {m : ℕ} (ω : Omega2 F m) : Matrix (Fin m) (Fin m) F :=
  fun i j => ω i j 0
def cohomMatrix2 {F : Type*} [Zero F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ) (ω : Omega2 F m) :
    Matrix (Fin m) (Fin m) F :=
  fun i j =>
    if i = j then 0
    else ω i j (Function.update (dpPureVec i (p ^ (n i) - 1)) j (p ^ (n j) - 1))
def IsFirstKindForm {F : Type*} [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ) (ω : Omega2 F m) : Prop :=
  IsAltOmega2 ω ∧ IsTruncated2 p n ω ∧ IsClosed2 ω ∧ IsUnit (constMatrix2 ω).det
def dpProdDivPow {F : Type*} [CommRing F] {m : ℕ}
    (y : Fin m → DPSeries F m) (α : Fin m → ℕ) : DPSeries F m :=
  (List.finRange m).foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y i) (α i))) dpSeriesOne
def dpApply {F : Type*} [CommRing F] {m : ℕ}
    (y : Fin m → DPSeries F m) (f : DPSeries F m) : DPSeries F m :=
  fun γ => ∑ α ∈ dpBoxDeg m (dpTotalDeg γ), f α * dpProdDivPow y α γ
def dpIdMap {F : Type*} [CommRing F] (m : ℕ) : Fin m → DPSeries F m :=
  fun i => dpSeriesVar i
def dpComp {F : Type*} [CommRing F] {m : ℕ}
    (y z : Fin m → DPSeries F m) : Fin m → DPSeries F m :=
  fun i => dpApply y (z i)
def dpPullback2 {F : Type*} [CommRing F] {m : ℕ}
    (y : Fin m → DPSeries F m) (ω : Omega2 F m) : Omega2 F m :=
  fun a b =>
    ∑ i : Fin m, ∑ j : Fin m,
      if i < j then
        dpSeriesMul (dpApply y (ω i j))
          (dpSeriesMul (dpPartial a (y i)) (dpPartial b (y j)) -
           dpSeriesMul (dpPartial b (y i)) (dpPartial a (y j)))
      else 0
def linearMatrix {F : Type*} {m : ℕ} (y : Fin m → DPSeries F m) : Matrix (Fin m) (Fin m) F :=
  fun i j => y i (dpUnitVec j)
def cohomMatrix1 {F : Type*} [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (y : Fin m → DPSeries F m) : Matrix (Fin m) (Fin m) F :=
  fun i j => dpSeriesDivPow (y i) (p ^ (n i)) (dpPureVec j (p ^ (n j)))
def piTildeM {F : Type*} {m : ℕ} (y : Fin m → DPSeries F m) : Matrix (Fin m) (Fin m) F :=
  (linearMatrix y).transpose
def piTildeU {F : Type*} [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (y : Fin m → DPSeries F m) : Matrix (Fin m) (Fin m) F :=
  (cohomMatrix1 p n y).transpose
def InDPAutGroup {F : Type*} [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (y : Fin m → DPSeries F m) : Prop :=
  (∀ i : Fin m, InMaxIdeal (y i) ∧ IsTruncated p n (y i)) ∧
  IsUnit (linearMatrix y).det ∧
  (∀ f : DPSeries F m, IsTruncated p n f → IsTruncated p n (dpApply y f))
def InKerPiTilde {F : Type*} [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (y : Fin m → DPSeries F m) : Prop :=
  InDPAutGroup p n y ∧ piTildeM y = 1 ∧ piTildeU p n y = 1
def InConformalAutStab {F : Type*} [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (ω : Omega2 F m) (y : Fin m → DPSeries F m) : Prop :=
  InDPAutGroup p n y ∧ ∃ lam : Fˣ, dpPullback2 y ω = fun i j α => (lam : F) * ω i j α
def dpSeriesMap {F R : Type*} [NonAssocSemiring F] [NonAssocSemiring R]
    (φ : F →+* R) {m : ℕ} (f : DPSeries F m) : DPSeries R m :=
  fun α => φ (f α)
def omega2Map {F R : Type*} [NonAssocSemiring F] [NonAssocSemiring R]
    (φ : F →+* R) {m : ℕ} (ω : Omega2 F m) : Omega2 R m :=
  fun i j => dpSeriesMap φ (ω i j)
def dpTupleMap {F R : Type*} [NonAssocSemiring F] [NonAssocSemiring R]
    (φ : F →+* R) {m : ℕ}
    (y : Fin m → DPSeries F m) : Fin m → DPSeries R m :=
  fun i => dpSeriesMap φ (y i)
def InParabolicUp {F : Type*} [CommRing F] {m : ℕ} (n : Fin m → ℕ)
    (Mtilde : Matrix (Fin m) (Fin m) F) : Prop :=
  IsUnit Mtilde.det ∧ ∀ i j : Fin m, n j < n i → Mtilde j i = 0
def InHeightLevi {F : Type*} [CommRing F] {m : ℕ} (n : Fin m → ℕ)
    (Mtilde : Matrix (Fin m) (Fin m) F) : Prop :=
  IsUnit Mtilde.det ∧ ∀ i j : Fin m, n j ≠ n i → Mtilde j i = 0
def FrobStrataMatch {F : Type*} [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (Mtilde Utilde : Matrix (Fin m) (Fin m) F) : Prop :=
  ∀ i j : Fin m, n j = n i → Utilde j i = (Mtilde j i) ^ (p ^ (n i))
def InPiTildeImage {F : Type*} [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (Mtilde Utilde : Matrix (Fin m) (Fin m) F) : Prop :=
  InParabolicUp n Mtilde ∧ InParabolicUp n Utilde ∧ FrobStrataMatch p n Mtilde Utilde
def leviFrob {F : Type*} [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (Mtilde : Matrix (Fin m) (Fin m) F) : Matrix (Fin m) (Fin m) F :=
  fun j i => if n j = n i then (Mtilde j i) ^ (p ^ (n i)) else 0
def stdSympJ (F : Type*) [CommRing F] (m : ℕ) : Matrix (Fin (m + m)) (Fin (m + m)) F :=
  fun i j =>
    if i.val < m then
      if j.val = m + i.val then 1 else 0
    else
      if m + j.val = i.val then -1 else 0
def InSpLieAlg {F : Type*} [CommRing F] {m : ℕ} (Y : Matrix (Fin (m + m)) (Fin (m + m)) F) : Prop :=
  Y * stdSympJ F m + stdSympJ F m * Y.transpose = 0
theorem prop_4_1_pi_tilde
    {F : Type*} [Field F] [IsAlgClosed F] {p m : ℕ} [CharP F p]
    (hp : Nat.Prime p) (hp2 : 2 < p)
    (n : Fin m → ℕ) (hn : ∀ i : Fin m, 0 < n i) :
    (∀ y : Fin m → DPSeries F m, InDPAutGroup p n y →
      ∀ i j : Fin m,
        (n j < n i → cohomMatrix1 p n y i j = 0) ∧
        (n i ≤ n j → cohomMatrix1 p n y i j =
          (y i (dpPureVec j (p ^ (n j - n i)))) ^ (p ^ (n i)))) ∧
    (∀ y z : Fin m → DPSeries F m, InDPAutGroup p n y → InDPAutGroup p n z →
      piTildeM (dpComp y z) = piTildeM y * piTildeM z ∧
      piTildeU p n (dpComp y z) = piTildeU p n y * piTildeU p n z) ∧
    (∀ (Mtilde Utilde : Matrix (Fin m) (Fin m) F),
      (∃ y : Fin m → DPSeries F m, InDPAutGroup p n y ∧
        piTildeM y = Mtilde ∧ piTildeU p n y = Utilde) ↔
      InPiTildeImage p n Mtilde Utilde) ∧
    (∀ (y : Fin m → DPSeries F m) (ω : Omega2 F m),
      InDPAutGroup p n y → IsFirstKindForm p n ω →
      constMatrix2 (dpPullback2 y ω) = piTildeM y * constMatrix2 ω * (piTildeM y).transpose ∧
      cohomMatrix2 p n (dpPullback2 y ω) = piTildeU p n y * cohomMatrix2 p n ω * (piTildeU p n y).transpose) := sorry
theorem thm_4_2_moser_lift
    {F : Type u} [Field F] {p m : ℕ} [CharP F p] (hp : Nat.Prime p) (hp2 : 2 < p)
    (n : Fin m → ℕ) (hn : ∀ i : Fin m, 0 < n i)
    (ω : Omega2 F m) (hω : IsFirstKindForm p n ω) :
    (∀ ω' : Omega2 F m, IsFirstKindForm p n ω' →
      constMatrix2 ω = constMatrix2 ω' → cohomMatrix2 p n ω = cohomMatrix2 p n ω' →
      ∃ phi : Fin m → DPSeries F m, InKerPiTilde p n phi ∧ dpPullback2 phi ω = ω') ∧
    (∃ (lift : ∀ (R : Type u) [CommRing R] [Algebra F R],
          (Fin m → DPSeries R m) → Rˣ → (Fin m → DPSeries R m)),
      (∀ (R : Type u) [CommRing R] [Algebra F R]
         (y0 : Fin m → DPSeries R m) (lam : Rˣ),
        InDPAutGroup p n y0 →
        piTildeM y0 * (constMatrix2 ω).map (algebraMap F R) * (piTildeM y0).transpose =
          (lam : R) • (constMatrix2 ω).map (algebraMap F R) →
        piTildeU p n y0 * (cohomMatrix2 p n ω).map (algebraMap F R) * (piTildeU p n y0).transpose =
          (lam : R) • (cohomMatrix2 p n ω).map (algebraMap F R) →
        let phi := lift R y0 lam
        let sig := dpComp phi y0
        InKerPiTilde p n phi ∧
        dpPullback2 sig (omega2Map (algebraMap F R) ω) =
          (fun i j α => (lam : R) * (omega2Map (algebraMap F R) ω) i j α) ∧
        piTildeM sig = piTildeM y0 ∧
        piTildeU p n sig = piTildeU p n y0) ∧
      (∀ (R : Type u) [CommRing R] [Algebra F R],
        lift R (dpIdMap m) 1 = dpIdMap m) ∧
      (∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra F R] [Algebra F S]
         (ev : R →ₐ[F] S) (y0 : Fin m → DPSeries R m) (lam : Rˣ),
        InDPAutGroup p n y0 →
        piTildeM y0 * (constMatrix2 ω).map (algebraMap F R) * (piTildeM y0).transpose =
          (lam : R) • (constMatrix2 ω).map (algebraMap F R) →
        piTildeU p n y0 * (cohomMatrix2 p n ω).map (algebraMap F R) * (piTildeU p n y0).transpose =
          (lam : R) • (cohomMatrix2 p n ω).map (algebraMap F R) →
        dpTupleMap ev.toRingHom (lift R y0 lam) =
          lift S (dpTupleMap ev.toRingHom y0) (Units.map ev.toRingHom.toMonoidHom lam))) := sorry
theorem thm_4_4_reductive_bridge
    {F : Type*} [Field F] {p m : ℕ} [CharP F p] (hp : Nat.Prime p) (hp3 : 3 < p)
    (n : Fin m → ℕ) (hn : ∀ i : Fin m, 0 < n i)
    (ω : Omega2 F m) (hω : IsFirstKindForm p n ω) :
    (∃ σ : Matrix (Fin m) (Fin m) F → Fˣ → (Fin m → DPSeries F m),
      (∀ (M : Matrix (Fin m) (Fin m) F) (lam : Fˣ),
        InHeightLevi n M →
        M * constMatrix2 ω * M.transpose = (lam : F) • constMatrix2 ω →
        leviFrob p n M * cohomMatrix2 p n ω * (leviFrob p n M).transpose = (lam : F) • cohomMatrix2 p n ω →
        InConformalAutStab p n ω (σ M lam) ∧
        dpPullback2 (σ M lam) ω = (fun i j α => (lam : F) * ω i j α) ∧
        piTildeM (σ M lam) = M ∧
        piTildeU p n (σ M lam) = leviFrob p n M) ∧
      σ 1 1 = dpIdMap m ∧
      (∀ (M₁ M₂ : Matrix (Fin m) (Fin m) F) (lam₁ lam₂ : Fˣ),
        InHeightLevi n M₁ → InHeightLevi n M₂ →
        M₁ * constMatrix2 ω * M₁.transpose = (lam₁ : F) • constMatrix2 ω →
        leviFrob p n M₁ * cohomMatrix2 p n ω * (leviFrob p n M₁).transpose = (lam₁ : F) • cohomMatrix2 p n ω →
        M₂ * constMatrix2 ω * M₂.transpose = (lam₂ : F) • constMatrix2 ω →
        leviFrob p n M₂ * cohomMatrix2 p n ω * (leviFrob p n M₂).transpose = (lam₂ : F) • cohomMatrix2 p n ω →
        piTildeM (dpComp (σ M₁ lam₁) (σ M₂ lam₂)) = piTildeM (σ (M₁ * M₂) (lam₁ * lam₂)) ∧
        piTildeU p n (dpComp (σ M₁ lam₁) (σ M₂ lam₂)) =
          piTildeU p n (σ (M₁ * M₂) (lam₁ * lam₂)))) ∧
    (∀ k : ℕ, 0 < k → ¬InSpLieAlg (1 : Matrix (Fin (k + k)) (Fin (k + k)) F)) ∧
    (let e : Matrix (Fin 2) (Fin 2) F := ![![0, 1], ![0, 0]]
     let f : Matrix (Fin 2) (Fin 2) F := ![![0, 0], ![1, 0]]
     e * f - f * e = ![![1, 0], ![0, -1]] ∧ e * f - f * e ≠ 0) := sorry
theorem thm_1_3_moser_intro
    {F : Type u} [Field F] {p m : ℕ} [CharP F p] (hp : Nat.Prime p) (hp3 : 3 < p)
    (n : Fin m → ℕ) (hn : ∀ i : Fin m, 0 < n i)
    (ω : Omega2 F m) (hω : IsFirstKindForm p n ω) :
    (∃ (lift : ∀ (R : Type u) [CommRing R] [Algebra F R],
          (Fin m → DPSeries R m) → Rˣ → (Fin m → DPSeries R m)),
      (∀ (R : Type u) [CommRing R] [Algebra F R]
         (y0 : Fin m → DPSeries R m) (lam : Rˣ),
        InDPAutGroup p n y0 →
        piTildeM y0 * (constMatrix2 ω).map (algebraMap F R) * (piTildeM y0).transpose =
          (lam : R) • (constMatrix2 ω).map (algebraMap F R) →
        piTildeU p n y0 * (cohomMatrix2 p n ω).map (algebraMap F R) * (piTildeU p n y0).transpose =
          (lam : R) • (cohomMatrix2 p n ω).map (algebraMap F R) →
        let phi := lift R y0 lam
        let sig := dpComp phi y0
        InKerPiTilde p n phi ∧
        dpPullback2 sig (omega2Map (algebraMap F R) ω) =
          (fun i j α => (lam : R) * (omega2Map (algebraMap F R) ω) i j α) ∧
        piTildeM sig = piTildeM y0 ∧
        piTildeU p n sig = piTildeU p n y0) ∧
      (∀ (R : Type u) [CommRing R] [Algebra F R], lift R (dpIdMap m) 1 = dpIdMap m)) ∧
    (∃ σ : Matrix (Fin m) (Fin m) F → Fˣ → (Fin m → DPSeries F m),
      (∀ (M : Matrix (Fin m) (Fin m) F) (lam : Fˣ),
        InHeightLevi n M →
        M * constMatrix2 ω * M.transpose = (lam : F) • constMatrix2 ω →
        leviFrob p n M * cohomMatrix2 p n ω * (leviFrob p n M).transpose = (lam : F) • cohomMatrix2 p n ω →
        InConformalAutStab p n ω (σ M lam) ∧
        piTildeM (σ M lam) = M ∧
        piTildeU p n (σ M lam) = leviFrob p n M) ∧
      (∀ (M₁ M₂ : Matrix (Fin m) (Fin m) F) (lam₁ lam₂ : Fˣ),
        InHeightLevi n M₁ → InHeightLevi n M₂ →
        M₁ * constMatrix2 ω * M₁.transpose = (lam₁ : F) • constMatrix2 ω →
        leviFrob p n M₁ * cohomMatrix2 p n ω * (leviFrob p n M₁).transpose = (lam₁ : F) • cohomMatrix2 p n ω →
        M₂ * constMatrix2 ω * M₂.transpose = (lam₂ : F) • constMatrix2 ω →
        leviFrob p n M₂ * cohomMatrix2 p n ω * (leviFrob p n M₂).transpose = (lam₂ : F) • cohomMatrix2 p n ω →
        piTildeM (dpComp (σ M₁ lam₁) (σ M₂ lam₂)) = piTildeM (σ (M₁ * M₂) (lam₁ * lam₂)) ∧
        piTildeU p n (dpComp (σ M₁ lam₁) (σ M₂ lam₂)) =
          piTildeU p n (σ (M₁ * M₂) (lam₁ * lam₂)))) := sorry
end PremetStrade
end
