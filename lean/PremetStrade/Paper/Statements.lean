/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import PremetStrade.Defs.DividedPower
public import PremetStrade.Defs.SkryabinForms
public import PremetStrade.Defs.ReductiveModel
public import PremetStrade.Defs.ExternalInputs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Data.Int.Interval
import PremetStrade.Proofs.MoserLift
import PremetStrade.Proofs.Ex63
import PremetStrade.Proofs.Prop21
import PremetStrade.Proofs.Lem22Transitivity
import PremetStrade.Proofs.Prop23
import PremetStrade.Proofs.Thm24_11
import PremetStrade.Proofs.Thm31
import PremetStrade.Proofs.Lemma51
import PremetStrade.Proofs.Prop52
import PremetStrade.Proofs.Thm12Core
import PremetStrade.Proofs.Examples61_62

@[expose] public section

universe u

namespace PremetStrade

/-!
# Formal Statements of All 23 Numbered Results

Every theorem, proposition, lemma, corollary, and concrete example from the paper is stated here
with its exact mathematical hypotheses and conclusions. Zero custom declarations are introduced:
all unconditional algebraic results depend on Lean's standard logical foundation alone, while
classification and algebraic-group bridges explicitly take the named `Prop` hypotheses from
`PremetStrade.Defs.ExternalInputs`.
-/

/-! ### Appendix B: Self-Contained Divided-Power Coordinate Machinery (`p > 2`) -/

/-- **Lemma B.1 (Exact `p`-Power Divided-Power Identity):**
For any prime `p > 2` and field `F` of characteristic `p`:
(1) `u_r = (p^r)! / p^{(p^r - 1)/(p - 1)} ≡ (-1)^r (mod p)`;
(2) `(u^{(p^t)})^{(p^k)} = u^{(p^{k+t})}` in `O((m))` for all `u ∈ m((m))`;
(3) for any monomial `x^{(α)}` (`α ≠ 0`) and `k ≥ 1`, `(x^{(α)})^{(p^k)} = x_j^{(p^{k+t})}` if
`α = p^t ε_j`, and `0` otherwise (`∑_j s_p(α_j) ≥ 2`). -/
theorem lem_B_1_p_power
    {F : Type*} [Field F] {p m : ℕ} [CharP F p] (hp : Nat.Prime p) (hp2 : 2 < p) :
    (∀ r : ℕ,
      (((p ^ r).factorial / p ^ ((p ^ r - 1) / (p - 1)) : ℕ) : F) = (-1 : F) ^ r) ∧
    (∀ (u : DPSeries F m) (_ : InMaxIdeal u) (t k : ℕ),
      dpSeriesDivPow (dpSeriesDivPow u (p ^ t)) (p ^ k) = dpSeriesDivPow u (p ^ (k + t))) ∧
    (∀ (α : Fin m → ℕ) (_ : α ≠ 0) (k : ℕ) (_ : 1 ≤ k),
      (∀ (j : Fin m) (t : ℕ), α = dpPureVec j (p ^ t) →
        dpSeriesDivPow (dpSeriesMonomial (F := F) α) (p ^ k) =
          dpSeriesMonomial (F := F) (dpPureVec j (p ^ (k + t)))) ∧
      ((2 ≤ ∑ j : Fin m, basePDigitSum p (α j)) →
        dpSeriesDivPow (dpSeriesMonomial (F := F) α) (p ^ k) = 0)) :=
  lem_B_1_p_power_proof hp hp2

/-- **Proposition B.2 (Exact Membership Criterion for `G(m; n)`):**
A continuous divided-power automorphism `ψ(x_i) = y_i ∈ m ∩ O(m; n)` with invertible linear part
lies in `G(m; n)` if and only if `λ_{i, p^t ε_j} ≠ 0 → t + n_i ≤ n_j` for all `i, j, t`. -/
theorem prop_B_2_G_membership
    {F : Type*} [Field F] {p m : ℕ} [CharP F p] (hp : Nat.Prime p) (hp2 : 2 < p)
    (n : Fin m → ℕ) (hn : ∀ i : Fin m, 0 < n i) (y : Fin m → DPSeries F m) :
    InDPAutGroup p n y ↔ SatisfiesGCoords p n y :=
  prop_B_2_G_membership_proof hp hp2 n hn y

/-- **Lemma B.3 (Special Divided-Power Cohomology — Künneth Isomorphism for `H^0, H^1, H^2`):**
Over `F` (`char F = p > 2`):
(1) `H^0_dR = F`: a truncated `f ∈ O(m; n)` has `df = 0` iff `f` is constant;
(2) `H^1_dR = ⊕_i F e_i`: a closed truncated `1`-form `η` is exact (`η = df`, `f ∈ O(m; n)`) iff
`cohomVec1 p n η = 0`, and every closed `η` differs from `∑_i (cohomVec1 p n η i) • e_i` by `df`;
(3) `H^2_dR = ⊕_{i<j} F (e_i ∧ e_j)`: a closed alternating truncated `2`-form `ω` is exact
(`ω = dη`, `η ∈ Ω^1(O(m; n))`) iff `cohomMatrix2 p n ω = 0`, and every closed alternating `ω`
differs from `∑_{i<j} B_{ij} (e_i ∧ e_j)` by `dη`. -/
theorem lem_B_3_kunneth
    {F : Type*} [Field F] {p m : ℕ} [CharP F p] (hp : Nat.Prime p) (hp2 : 2 < p)
    (n : Fin m → ℕ) (hn : ∀ i : Fin m, 0 < n i) :
    (∀ f : DPSeries F m, IsTruncated p n f →
      (extD0 f = 0 ↔ ∃ c : F, f = fun α => if α = 0 then c else 0)) ∧
    (∀ η : Omega1 F m, IsTruncated1 p n η → IsClosed1 η →
      ((∃ f : DPSeries F m, IsTruncated p n f ∧ extD0 f = η) ↔ cohomVec1 p n η = 0) ∧
      ∃ f : DPSeries F m, IsTruncated p n f ∧
        η = (fun j α => (∑ i : Fin m, cohomVec1 p n η i * cohomGen1 p n i j α)) + extD0 f) ∧
    (∀ ω : Omega2 F m, IsAltOmega2 ω → IsTruncated2 p n ω → IsClosed2 ω →
      ((∃ η : Omega1 F m, IsTruncated1 p n η ∧ extD1 η = ω) ↔ cohomMatrix2 p n ω = 0) ∧
      ∃ η : Omega1 F m, IsTruncated1 p n η ∧
        ω = (fun a b α =>
              ∑ i : Fin m, ∑ j : Fin m,
                if i < j then cohomMatrix2 p n ω i j * wedge1 (cohomGen1 p n i) (cohomGen1 p n j) a b α
                else 0) + extD1 η) :=
  lem_B_3_kunneth_proof hp hp2 n hn

/-- **Lemma B.4 (Power-Killing Exactness):**
For `p > 2` and any degree `k + 1 ≥ 2`, there is an explicit `F`-linear map
`h : Ω^1_{k+1}(O(m; n)) → O(m; n)_{k+2}` such that `P_{k+1}(η) := η - d(h(η))` is `F`-linear,
truncated, homogeneous of degree `k + 1`, contains no power monomials `x_j^{(p^t)} dx_i` (`t ≥ 1`),
and satisfies `d(P_{k+1}(η)) = dη`. -/
theorem lem_B_4_power_kill
    {F : Type*} [Field F] {p m : ℕ} [CharP F p] (hp : Nat.Prime p) (hp2 : 2 < p)
    (n : Fin m → ℕ) (hn : ∀ i : Fin m, 0 < n i) (k : ℕ) (hk : 1 ≤ k) :
    ∃ h : Omega1 F m → DPSeries F m,
      (∀ η₁ η₂, h (η₁ + η₂) = h η₁ + h η₂) ∧
      (∀ (c : F) (η : Omega1 F m), h (fun j α => c * η j α) = fun α => c * h η α) ∧
      (∀ η : Omega1 F m, IsTruncated1 p n η → IsHomogeneous1 (k + 1) η →
        IsTruncated p n (h η) ∧
        IsHomogeneous (k + 2) (h η) ∧
        IsTruncated1 p n (η - extD0 (h η)) ∧
        IsHomogeneous1 (k + 1) (η - extD0 (h η)) ∧
        (∀ j : Fin m, HasNoPowerMonomials p ((η - extD0 (h η)) j)) ∧
        extD1 (η - extD0 (h η)) = extD1 η) :=
  lem_B_4_power_kill_proof hp hp2 n hn k hk

/-- **Lemma B.5 (Divided-Power Ideal Closure):**
If `f ∈ O(m; n)` is homogeneous of degree `d_1 ≥ 2` with no power monomials `x_j^{(p^t)}` (`t ≥ 1`),
then `f^{(r)} ∈ O(m; n)` for all `r ≥ 0` and `f^{(p^u)} ∈ J ⊂ O(m; n)` for all `u ≥ 1`. -/
theorem lem_B_5_ideal_closure
    {F : Type*} [Field F] {p m : ℕ} [CharP F p] (hp : Nat.Prime p) (hp2 : 2 < p)
    (n : Fin m → ℕ) (hn : ∀ i : Fin m, 0 < n i)
    (d₁ : ℕ) (hd₁ : 2 ≤ d₁) (f : DPSeries F m)
    (hTrunc : IsTruncated p n f) (hHom : IsHomogeneous d₁ f)
    (hNoPow : HasNoPowerMonomials p f) :
    (∀ r : ℕ, IsTruncated p n (dpSeriesDivPow f r)) ∧
    (∀ u : ℕ, 1 ≤ u → InMultiVarIdeal p n (dpSeriesDivPow f (p ^ u))) :=
  lem_B_5_ideal_closure_proof hp hp2 n hn d₁ hd₁ f hTrunc hHom hNoPow

/-- **Lemma B.6 (Polynomial Coordinate Structure of `G(m; n)` and Regular Linear Lift):**
Over any commutative `F`-algebras `R, S` and `F`-algebra homomorphism `φ : R →ₐ[F] S`:
(1) composition `dpComp` and the action `dpPullback2` are universal polynomial maps (commuting
with every ring homomorphism `φ`);
(2) for any height-block-diagonal `M̃ ∈ L_n(R)`, the linear substitution `ψ_0 = linearHeightLift n M̃`
lies in `G(m; n)(R)` with `Π̃(ψ_0) = (M̃, Fr_n(M̃))` (zero `p`-th roots) and commutes with `φ`. -/
theorem lem_B_6_poly_coords
    {F : Type*} [Field F] {p m : ℕ} [CharP F p] (hp : Nat.Prime p) (hp2 : 2 < p)
    (n : Fin m → ℕ) (hn : ∀ i : Fin m, 0 < n i) :
    (∀ (R S : Type*) [CommRing R] [CommRing S] (φ : R →+* S)
       (y z : Fin m → DPSeries R m) (ω : Omega2 R m),
      dpTupleMap φ (dpComp y z) = dpComp (dpTupleMap φ y) (dpTupleMap φ z) ∧
      omega2Map φ (dpPullback2 y ω) = dpPullback2 (dpTupleMap φ y) (omega2Map φ ω)) ∧
    (∀ (R : Type*) [CommRing R] [Algebra F R] (Mtilde : Matrix (Fin m) (Fin m) R),
      InHeightLevi n Mtilde →
      InDPAutGroup p n (linearHeightLift n Mtilde) ∧
      piTildeM (linearHeightLift n Mtilde) = Mtilde ∧
      piTildeU p n (linearHeightLift n Mtilde) = leviFrob p n Mtilde) :=
  lem_B_6_poly_coords_proof hp hp2 n hn

/-! ### Section 4: The Parametric Regular Moser Lift and Reductive-Quotient Bridge -/

/-- **Proposition 4.1 (Action on `H^1_dR`, Exact Image of `Π̃`, and Left Congruence Action):**
Over an algebraically closed field `F` of characteristic `p > 2`:
(1) `U_{ij} = 0` when `n_j < n_i` and `U_{ij} = (λ_{i, p^{n_j - n_i} ε_j})^{p^{n_i}}` when `n_j ≥ n_i`;
(2) `Π̃` is a group homomorphism (`Π̃(ψ ∘ φ) = Π̃(ψ) Π̃(φ)`) with exact image `P_n^up ×_{Fr_n} P_n^up`;
(3) for any `ω ∈ h_1(m; n)` with matrices `(A, B)`, `ψ(ω)` has constant-term matrix
`M̃_ψ A M̃_ψᵀ` and cohomology matrix `Ũ_ψ B Ũ_ψᵀ`. -/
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
      cohomMatrix2 p n (dpPullback2 y ω) = piTildeU p n y * cohomMatrix2 p n ω * (piTildeU p n y).transpose) :=
  prop_4_1_pi_tilde_proof hp hp2 n hn

/-- **Theorem 4.2 (Pointwise (A) and Parametric Regular Moser Lift (B) in `h_1(2r; n)`, `p > 2`):**
Uses zero `p`-th roots (no `IsAlgClosed` hypothesis!).
(A) Pointwise conjugacy: if `ω, ω' ∈ h_1(m; n)` share constant-term matrix `A` and cohomology
matrix `B`, there exists `ϕ ∈ ker(Π̃)` with `ϕ(ω) = ω'`.
(B) Parametric Regular Moser Lift (functor-of-points formulation over all commutative `F`-algebras
`R`): given `ω ∈ h_1(m; n)`, there is a canonical polynomial construction producing for EVERY
commutative `F`-algebra `R`, `ψ_0 ∈ G(m; n)(R)`, and `λ ∈ Rˣ` preserving `(A, B)` up to `λ`, a
lift `ϕ ∈ ker(Π̃)(R)` such that `σ := ϕ ∘ ψ_0` satisfies:
(a) `σ(ω) = λ ω`;
(b) `Π̃(σ) = Π̃(ψ_0)`;
(c) whenever `ψ_0 = id` and `λ = 1`, `ϕ = id` and `σ = id`;
(d) functoriality/regularity: `ϕ` commutes with every `F`-algebra homomorphism `ev : R →ₐ[F] S`. -/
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
          lift S (dpTupleMap ev.toRingHom y0) (Units.map ev.toRingHom.toMonoidHom lam))) :=
  thm_4_2_moser_lift_proof hp hp2 n hn ω hω

/-- **Corollary 4.3 (Exact Conformal Sequence):**
(1) Unconditional: `Π̃` restricts to a surjective homomorphism `Stab_{G(2r; n)}(Fˣ ω) → H_{A,B}`
with unipotent kernel `U_Moser = Stab_{G(2r; n)}(ω) ∩ ker(Π̃)` (fixing `A` forces `λ = 1`, and
every `ϕ ∈ ker(Π̃)` acts trivially on `gr_m(O(2r; n))`).
(2) Combined with `KacSkryabinSurjectivity`, every `φ ∈ Aut(H(2r; n; ω)^{(2)})` lifts to
`Stab_{G(2r; n)}(Fˣ ω)` and projects via `Π̃` onto `H_{A,B}` uniquely up to `U_Moser`. -/
theorem cor_4_3_conformal_seq
    {F : Type*} [Field F] [IsAlgClosed F] {p r : ℕ} [CharP F p]
    (hp : Nat.Prime p) (hp3 : 3 < p) (hr : 0 < r)
    (n : Fin (2 * r) → ℕ) (hn : ∀ i : Fin (2 * r), 0 < n i)
    (ω : Omega2 F (2 * r)) (hω : IsFirstKindForm p n ω) :
    (∀ y : Fin (2 * r) → DPSeries F (2 * r), InConformalAutStab p n ω y →
      InConformalMatrixStab p n (constMatrix2 ω) (cohomMatrix2 p n ω) (piTildeM y) (piTildeU p n y)) ∧
    (∀ (Mtilde Utilde : Matrix (Fin (2 * r)) (Fin (2 * r)) F),
      InConformalMatrixStab p n (constMatrix2 ω) (cohomMatrix2 p n ω) Mtilde Utilde →
      ∃ y : Fin (2 * r) → DPSeries F (2 * r),
        InConformalAutStab p n ω y ∧ piTildeM y = Mtilde ∧ piTildeU p n y = Utilde) ∧
    (∀ y : Fin (2 * r) → DPSeries F (2 * r),
      (InConformalAutStab p n ω y ∧ piTildeM y = 1 ∧ piTildeU p n y = 1) ↔
      (InStrictAutStab p n ω y ∧ InKerPiTilde p n y)) ∧
    (∀ y : Fin (2 * r) → DPSeries F (2 * r), InKerPiTilde p n y →
      ∀ (k : ℕ) (f : DPSeries F (2 * r)), InFiltration k f →
        InFiltration (k + 1) (dpApply y f - f)) ∧
    (KacSkryabinSurjectivity F p n ω →
      ∀ φ : DPDeriv F (2 * r) → DPDeriv F (2 * r),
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
        ∃ y : Fin (2 * r) → DPSeries F (2 * r),
          InConformalAutStab p n ω y ∧
          InConformalMatrixStab p n (constMatrix2 ω) (cohomMatrix2 p n ω) (piTildeM y) (piTildeU p n y) ∧
          ∃ yInv : Fin (2 * r) → DPSeries F (2 * r),
            InDPAutGroup p n yInv ∧
            dpComp y yInv = dpIdMap (2 * r) ∧ dpComp yInv y = dpIdMap (2 * r) ∧
            ∀ D, InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p n ω)) D →
                 φ D = dpConjDeriv y yInv D) :=
  cor_4_3_conformal_seq_proof hp hp3 hr n hn ω hω

/-- **Theorem 4.4 (Height-Block-Diagonal `F`-Point Section, `Π̃` Compatibility, and Separability Matrix Identities — Partial Formalization):**
For a first-kind form `ω` over `F` (`p > 3`), establishes:
(1) a normalized section `σ(M, lam)` on admissible height-block-diagonal `F`-points `(M, lam)` (`InHeightLevi n M` preserving `(constMatrix2 ω, cohomMatrix2 p n ω)` up to `lam`) with `InConformalAutStab p n ω (σ M lam)`, pullback scaling `dpPullback2 (σ M lam) ω = lam • ω`, `piTildeM (σ M lam) = M`, `piTildeU p n (σ M lam) = leviFrob p n M`, and identity normalization `σ 1 1 = dpIdMap m`;
(2) compatibility after applying `Π̃`: for admissible `(M₁, lam₁)` and `(M₂, lam₂)`, `piTildeM (dpComp (σ M₁ lam₁) (σ M₂ lam₂)) = piTildeM (σ (M₁ * M₂) (lam₁ * lam₂))` and `piTildeU p n (dpComp (σ M₁ lam₁) (σ M₂ lam₂)) = piTildeU p n (σ (M₁ * M₂) (lam₁ * lam₂))`;
(3) two matrix identities used in the separability argument for `p > 3`: `I_{2k} ∉ sp_{2k}(F)` for every `k ≥ 1`, and the `2 × 2` `sl_2` commutator `e * f - f * e = diag(1, -1) ≠ 0`.
Outside this formalized result: the abstract separable isomorphism of connected reductive quotients, the inclusion of `ker(Π̃)` in the unipotent radical `R_u`, and descent of `σ` to a regular two-sided inverse. -/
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
     e * f - f * e = ![![1, 0], ![0, -1]] ∧ e * f - f * e ≠ 0) :=
  thm_4_4_reductive_bridge_proof hp hp3 n hn ω hω

/-- **Theorem 1.3 (Introduction Summary: Moser-Lift Family and Compatible `F`-Point Section — Partial Formalization):**
For a first-kind form `ω` over `F` (`p > 3`), establishes:
(1) a Moser-lift family `lift R` over arbitrary commutative `F`-algebras `R` in universe `u` (including algebras with nilpotents, avoiding extracting `p`-th roots) satisfying the conformal pullback and `Π̃`-preservation specification together with identity normalization `lift R (dpIdMap m) 1 = dpIdMap m`;
(2) a section `σ(M, lam)` on admissible height-block-diagonal `F`-points `(M, lam)` satisfying `InConformalAutStab`, `piTildeM`/`piTildeU` section equations, and compatibility after applying `Π̃`.
See `thm_4_2_moser_lift` (Theorem 4.2(B)) for base-change functoriality under `ev : R →ₐ[F] S`, and `thm_4_4_reductive_bridge` (Theorem 4.4) for identity normalization `σ 1 1 = dpIdMap m` of the `F`-point section, pullback scaling, and the two separability matrix identities. Outside this formalized result: the abstract separable isomorphism of connected reductive quotients. -/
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
          piTildeU p n (σ (M₁ * M₂) (lam₁ * lam₂)))) :=
  thm_1_3_moser_intro_proof hp hp3 n hn ω hω

/-! ### Section 2: Algebraic-Group Equivalence, Faithfulness, Separability, and Non-`h_1` Families -/

/-- **Proposition 2.1 (Equivalence of Grading and Non-Unipotence):**
Over an algebraically closed field `F`, for any finite-dimensional Lie algebra `L`:
(1) `HasNontrivialZGrading F L` ↔ (2) `HasNontrivialGmAction F L` (proved 100% unconditionally!),
and given `AlgebraicGroupStructure F L aut` (Borel–Kolchin), both are equivalent to
(3) `¬aut.IsUnipotent`. -/
theorem prop_2_1_equiv
    {F L : Type*} [Field F] [IsAlgClosed F] [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    (aut : AutConnData F L) (hAlg : AlgebraicGroupStructure F L aut) :
    (HasNontrivialZGrading F L ↔ HasNontrivialGmAction F L) ∧
    (HasNontrivialGmAction F L ↔ ¬aut.IsUnipotent) :=
  prop_2_1_equiv_proof aut hAlg

/-- **Lemma 2.2 (Transitivity and Faithfulness of Diagonal Tori + Appendix A):**
(1) Every diagonal weight vector `w ∈ ℤ^m` defines `τ_t ∈ G(m; n)` acting as `diagApply w t`.
(2) For any transitive subalgebra `L ⊆ W(m; n)` preserved by `σ_t(D) = τ_t ∘ D ∘ τ_t⁻¹` with
`w ≠ 0` over an infinite field `F` of characteristic `p > 3`: `σ` is nontrivial, induces a
nontrivial `ℤ`-grading on any Lie algebra isomorphic to `L`, and when `gcd(w) = 1` both
`ker(σ) = {1}` and `dσ(1) ≠ 0` (closed immersion).
(3) Transitivity (`Appendix A`) holds unconditionally for Witt, Contact (`ω_{K,I}`), all three
Tyurin–Wilson Special orbits, and all Hamiltonian algebras (`h_1` and `h_2`). -/
theorem lem_2_2_faithful
    {F : Type*} [Field F] [Infinite F] {p : ℕ} [CharP F p] (hp : Nat.Prime p) (hp3 : 3 < p) :
    (∀ {m : ℕ} (n : Fin m → ℕ) (w : Fin m → ℤ) (t : Fˣ),
      (∀ i, 0 < n i) →
      InDPAutGroup p n (diagMap w t) ∧
      (∀ f : DPSeries F m, dpApply (diagMap w t) f = diagApply w t f) ∧
      (∀ ω : Omega2 F m, IsAltOmega2 ω → dpPullback2 (diagMap w t) ω = diagApply2 w t ω)) ∧
    (∀ {m : ℕ} (n : Fin m → ℕ) (L : DPDeriv F m → Prop) (w : Fin m → ℤ),
      (∀ i, 0 < n i) →
      IsTransitiveSubalg L →
      (∀ D, L D → InTruncDeriv p n D) →
      (∀ (t : Fˣ) (D : DPDeriv F m), L D → L (dpConjDeriv (diagMap w t) (diagMap (fun i => -w i) t) D)) →
      (∃ i : Fin m, w i ≠ 0) →
      (∃ (t : Fˣ) (D : DPDeriv F m), L D ∧
        dpConjDeriv (diagMap w t) (diagMap (fun i => -w i) t) D ≠ D) ∧
      (IsPrimitiveWeights w →
        (∀ t : Fˣ, (∀ D, L D → dpConjDeriv (diagMap w t) (diagMap (fun i => -w i) t) D = D) → t = 1) ∧
        (∃ D : DPDeriv F m, L D ∧ dpDerivBracket (eulerDeriv w) D ≠ 0))) ∧
    (∀ (m : ℕ) (n : Fin m → ℕ), (∀ i, 0 < n i) → IsTransitiveSubalg (InTruncDeriv (F := F) p n)) ∧
    (∀ (r : ℕ) (_ : 0 < r) (n : Fin (2 * r + 1) → ℕ) (_ : ∀ i, 0 < n i)
       (i0 : Fin (2 * r + 1)) (p1 p2 : Fin r → Fin (2 * r + 1))
       (_ : IsContactPartition i0 p1 p2) (f : DPSeries F (2 * r + 1))
       (_ : IsTruncated p n f) (_ : IsUnit (f 0)),
      IsTransitiveSubalg
        (InDerivedSubalg (InContactAlg p n (fun j => dpSeriesMul f (contactNormalOmega1 F i0 p1 p2 j))))) ∧
    (∀ (m : ℕ) (_ : 3 ≤ m) (n : Fin m → ℕ), (∀ i, 0 < n i) →
      IsTransitiveSubalg (InDerivedSubalg (InSpecialAlg (F := F) p n (specialOrbit1Factor F m))) ∧
      IsTransitiveSubalg (InDerivedSubalg (InSpecialAlg (F := F) p n (specialOrbit2Factor F p n))) ∧
      (∀ i0 : Fin m,
        IsTransitiveSubalg (InDerivedSubalg (InSpecialAlg (F := F) p n (specialOrbit3Factor F i0))))) ∧
    (∀ (r : ℕ) (_ : 0 < r) (n : Fin (2 * r) → ℕ) (ω : Omega2 F (2 * r)),
      (∀ i, 0 < n i) → IsFirstKindForm p n ω →
      IsTransitiveSubalg (InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p n ω)))) ∧
    (∀ (r : ℕ) (_ : 0 < r) (n : Fin (2 * r) → ℕ) (_ : ∀ i, 0 < n i)
       (i0 : Fin (2 * r)) (p1 p2 : Fin r → Fin (2 * r)) (_ : IsPairPartition p1 p2),
      IsTransitiveSubalg
        (InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p n (ham2NormalOmega2 F i0 p1 p2))))) :=
  lem_2_2_faithful_proof hp hp3

/-- **Proposition 2.3 (Separable Automorphism Isomorphism for First-Kind Hamiltonian Algebras):**
For `p > 3` and `ω ∈ h_1(2r; n)`:
(1) Unconditional group injectivity: `ker(Ψ) = {id}` (if `ψ ∈ G(2r; n)` commutes with all
`D ∈ H(2r; n; ω)^{(2)}`, then `ψ = id`);
(2) Unconditional differential injectivity: `ker(dΨ) = {0}` (if `E ∈ W(2r; n)_{(0)}` commutes
with all `D ∈ H(2r; n; ω)^{(2)}`, then `E = 0`);
(3) Combined with `KacSkryabinSurjectivity`, every automorphism of `H(2r; n; ω)^{(2)}` is given
by conjugation by a unique `ψ ∈ Stab_{G(2r; n)}(Fˣ ω)`. -/
theorem prop_2_3_sep_aut
    {F : Type*} [Field F] [IsAlgClosed F] {p r : ℕ} [CharP F p] (hp : Nat.Prime p) (hp3 : 3 < p) (hr : 0 < r)
    (n : Fin (2 * r) → ℕ) (hn : ∀ i, 0 < n i)
    (ω : Omega2 F (2 * r)) (hω : IsFirstKindForm p n ω) :
    (∀ y yInv : Fin (2 * r) → DPSeries F (2 * r),
      InDPAutGroup p n y → InDPAutGroup p n yInv →
      dpComp y yInv = dpIdMap (2 * r) → dpComp yInv y = dpIdMap (2 * r) →
      (∀ D, InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p n ω)) D →
        dpConjDeriv y yInv D = D) →
      y = dpIdMap (2 * r)) ∧
    (∀ E : DPDeriv F (2 * r), InDerivFilt p n 0 E →
      (∀ D, InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p n ω)) D →
        dpDerivBracket E D = 0) →
      E = 0) ∧
    (KacSkryabinSurjectivity F p n ω →
      ∀ φ : DPDeriv F (2 * r) → DPDeriv F (2 * r),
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
        ∃! y : Fin (2 * r) → DPSeries F (2 * r),
          InConformalAutStab p n ω y ∧
          ∃ yInv, InDPAutGroup p n yInv ∧
            dpComp y yInv = dpIdMap (2 * r) ∧ dpComp yInv y = dpIdMap (2 * r) ∧
            ∀ D, InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p n ω)) D →
                 φ D = dpConjDeriv y yInv D) :=
  prop_2_3_sep_aut_proof hp hp3 hr n hn ω hω

/-- **Theorem 2.4 (All Non-`h_1` Classification Families):**
Over an algebraically closed field `F` of characteristic `p > 3`, every non-`h_1` finite-dimensional
simple Lie algebra `L` admits a nontrivial `ℤ`-grading and a nontrivial rational `G_m`-action;
moreover, the explicit closed-form weights for Witt, Contact (`ω_{K,I}`), all three Special
Tyurin–Wilson orbits, and second-kind Hamiltonian (`ω_{H,i,I}`) are primitive and preserve their
normal forms up to scalar/unit as stated in Section 2. -/
theorem thm_2_4_non_h1
    {F L : Type*} [Field F] [IsAlgClosed F] [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    {p : ℕ} [CharP F p] (hp : Nat.Prime p) (hp3 : 3 < p)
    (hClass : NonH1Classification F p L) :
    HasNontrivialZGrading F L ∧
    HasNontrivialGmAction F L ∧
    (∀ (m : ℕ), 0 < m → IsPrimitiveWeights (specialOrbit1Weights m)) ∧
    (∀ (r : ℕ) (_ : 0 < r) (i0 : Fin (2 * r + 1)) (p1 p2 : Fin r → Fin (2 * r + 1)),
      IsContactPartition i0 p1 p2 →
      IsPrimitiveWeights (contactPrimitiveWeights i0) ∧
      ∀ t : Fˣ, diagApply1 (contactPrimitiveWeights i0) t (contactNormalOmega1 F i0 p1 p2) =
        fun j α => ((t ^ (2 : ℤ) : Fˣ) : F) * contactNormalOmega1 F i0 p1 p2 j α) ∧
    (∀ (m : ℕ) (hm : 3 ≤ m) (n : Fin m → ℕ), (∀ i, 0 < n i) →
      let hm2 : 2 ≤ m := Nat.le_trans (Nat.le_succ 2) hm
      IsPrimitiveWeights (specialOrbit2Weights p hm2 n) ∧
      (∀ t : Fˣ, diagApply (specialOrbit2Weights p hm2 n) t (specialOrbit2Factor F p n) =
        specialOrbit2Factor F p n) ∧
      (∀ i0 j k : Fin m, j ≠ i0 → k ≠ i0 → j ≠ k →
        IsPrimitiveWeights (specialOrbit3Weights j k) ∧
        (∑ l : Fin m, specialOrbit3Weights j k l = 0) ∧
        ∀ t : Fˣ, diagApply (specialOrbit3Weights j k) t (specialOrbit3Factor F i0) =
          specialOrbit3Factor F i0)) ∧
    (∀ (r : ℕ) (_ : 0 < r) (i0 : Fin (2 * r)) (p1 p2 : Fin r → Fin (2 * r)),
      IsPairPartition p1 p2 →
      IsPrimitiveWeights (ham2PrimitiveWeights i0 p1 p2) ∧
      ∀ t : Fˣ, diagApply2 (ham2PrimitiveWeights i0 p1 p2) t (ham2NormalOmega2 F i0 p1 p2) =
        fun a b α => (t : F) * ham2NormalOmega2 F i0 p1 p2 a b α) :=
  thm_2_4_non_h1_proof hp hp3 hClass

/-! ### Section 3: Explicit Diagonal Tori for All First-Kind Hamiltonian Forms -/

/-- **Theorem 3.1 (Explicit Closed-Form Diagonal Torus for Every `ω' ∈ h_1(2r; m)`):**
100% unconditional! For every `p > 2` and every Skryabin normal form `ω' = nf.omega2 p` (`q ≥ 1`):
(1) The raw closed-form weights `(w; c) = thm31RawWeights p nf` (Subcase 3A when `q₁ + q₂ > 0`,
Subcase 3B when `q₁ = q₂ = 0`) are nonzero and satisfy `τ_w(t)(ω') = t^c ω'` for all `t ∈ Fˣ`.
(2) On every Type III block `b`, `c_ν = b.cMin p` is positive and an integer `c` admits integral
Type III weights on `b` iff `(c_ν : ℤ) ∣ c`.
(3) Dividing `(w; c)` by `g = gcd(w)` produces primitive weights `(w'; c') = thm31PrimitiveWeights p nf`
with `gcd(w') = 1`, `τ_{w'}(t)(ω') = t^{c'} ω'`, and `c' = 0` in Subcase 3A vs `c' = nf.L_III p` in
Subcase 3B. -/
theorem thm_3_1_h1_weights
    {F : Type*} [Field F] {p : ℕ} [CharP F p] (hp : Nat.Prime p) (hp2 : 2 < p)
    (nf : SkryabinNormalForm F) :
    let raw := thm31RawWeights p nf
    let prim := thm31PrimitiveWeights p nf
    (∃ i : Fin nf.totalVars, raw.1 i ≠ 0) ∧
    (∀ t : Fˣ, diagApply2 raw.1 t (nf.omega2 p) =
      fun a b α => ((t ^ raw.2 : Fˣ) : F) * nf.omega2 p a b α) ∧
    ((weightGcd raw.1 : ℤ) ∣ raw.2) ∧
    IsPrimitiveWeights prim.1 ∧
    (∀ t : Fˣ, diagApply2 prim.1 t (nf.omega2 p) =
      fun a b α => ((t ^ prim.2 : Fˣ) : F) * nf.omega2 p a b α) ∧
    (0 < nf.q1 + nf.q2 → prim.2 = 0) ∧
    (nf.q1 + nf.q2 = 0 → prim.2 = (nf.L_III p : ℤ)) ∧
    (∀ (b : TypeIIIBlock),
      0 < b.cMin p ∧
      ∀ c : ℤ,
        ((∃ u v : Fin b.t → ℤ,
          (∀ α : Fin b.t, u α + v α = c) ∧
          (∀ α : Fin b.t,
            (p : ℤ) ^ b.k α * u α +
            (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1)) * v (cycIdx b.ht (α.val + 1)) = c)) ↔
         ((b.cMin p : ℤ) ∣ c))) :=
  thm_3_1_h1_weights_proof hp hp2 nf

/-- **Theorem 1.1 (Main Theorem 1: Affirmative Resolution of the Premet–Strade Grading Problem):**
Over an algebraically closed field `F` of characteristic `p > 3`, every finite-dimensional simple
Lie algebra `L` admits a nontrivial `ℤ`-grading (`L_0 ≠ L`) and a nontrivial rational `G_m`-action
(hence `Aut(L)°` is never unipotent, given `AlgebraicGroupStructure`). Moreover, for every
first-kind Hamiltonian normal-shape presentation `H(2r; m; ω')^{(2)}` (as well as all non-`h_1`
Cartan normal-shape presentations in `thm_2_4_non_h1`), the explicit closed-form primitive weights
`w'` define a closed immersion `τ' : G_m ↪ G(2r; m)` whose conjugation action has `ker(σ) = {1}`
and `dσ(1) ≠ 0`. Does NOT require `KacSkryabinSurjectivity`. -/
theorem thm_1_1_main1
    {F L : Type*} [Field F] [IsAlgClosed F] [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    {p : ℕ} [CharP F p] (hp : Nat.Prime p) (hp3 : 3 < p)
    (hClass : PremetStradeClassification F p L) :
    HasNontrivialZGrading F L ∧
    HasNontrivialGmAction F L ∧
    (∀ aut : AutConnData F L, AlgebraicGroupStructure F L aut → ¬aut.IsUnipotent) ∧
    (∀ (nf : SkryabinNormalForm F),
      let w' := (thm31PrimitiveWeights p nf).1
      let H2 := InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p nf.heights (nf.omega2 p)))
      IsPrimitiveWeights w' ∧
      (∀ t : Fˣ, InDPAutGroup p nf.heights (diagMap w' t)) ∧
      (∀ (t : Fˣ) (D : DPDeriv F nf.totalVars), H2 D →
        H2 (dpConjDeriv (diagMap w' t) (diagMap (fun i => -w' i) t) D)) ∧
      (∀ t : Fˣ, (∀ D, H2 D → dpConjDeriv (diagMap w' t) (diagMap (fun i => -w' i) t) D = D) → t = 1) ∧
      (∃ D : DPDeriv F nf.totalVars, H2 D ∧ dpDerivBracket (eulerDeriv w') D ≠ 0)) :=
  thm_1_1_main1_proof hp hp3 hClass

/-! ### Section 5 & Appendix C: Exact Connected Reductive Quotient, Toral Rank, and Solvability -/

/-- **Lemma 5.1 (Universal Conformal Rigidity Whenever `q_2 ≥ 1`):**
100% unconditional! On any balanced Type II cycle (`K = L`, heights `k_i, l_i ≥ 1`, period `t ≥ 1`),
`N := rigidityExponentN p ht k l > 0`, and any conformal determinant cycle `(d_i, d'_i, C)` with
vertex dimension `d_0 ≥ 1` satisfies `C^{d_0 N} = 1` (so `C` lies in the finite group `μ_{d_0 N}(F)`). -/
theorem lem_5_1_conformal_rigidity
    {F : Type*} [Field F] {p : ℕ} (hp2 : 2 ≤ p)
    (b : TypeIIBlock F) :
    0 < rigidityExponentN p b.ht b.k b.l ∧
    ∀ (d0 : ℕ) (C : Fˣ) (d d' : Fin b.t → Fˣ),
      (∀ i : Fin b.t, d i * d' i = C ^ d0) →
      (∀ i : Fin b.t,
        (d i) ^ (p ^ b.k i) * (d' (cycIdx b.ht (i.val + 1))) ^ (p ^ b.l (cycIdx b.ht (i.val + 1))) =
          C ^ d0) →
      C ^ (d0 * rigidityExponentN p b.ht b.k b.l) = 1 :=
  lem_5_1_conformal_rigidity_proof hp2 b

/-- **Proposition 5.2 (Cumulative Frobenius Exponents, Backward Normalization, & Strict Section `ι`):**
100% unconditional algebraic core (Part 1 + Appendix C)!
(1) Cumulative Frobenius exponents `f_α = frobExp ht k l α ≥ 0` achieve `0` at some anchor vertex `α_0`,
satisfy `k_α + f_α = l_{α+1} + f_{α+1}` (and wrap-around `k_{t-1} + f_{t-1} = l_0 + f_0` in Type II),
and satisfy self-dual symmetry `f_{τ(α)} = f_α` on self-dual Type I and Type II blocks;
(2) Explicit height-block-diagonal embeddings preserve `A_C` and `B_C` identically on non-sd Type I,
sd Type I, and non-sd Type II blocks (for every `g ∈ GL_m(F)` or `Sp_{2m}(F)`);
(3) Self-dual Type II Jordan blocks: the induced top-layer form `⟨u, v⟩ = (u, N^{s-1} v)` is
skew-symmetric for every `s ≥ 1` whenever `N` is symplectically self-adjoint, and the backward
polynomial normalization `α = normPolyVec s c (s - 1)` has `α 0 ≠ 0` and normalizes
`∑_{j=0}^{s-1-k} α_j c_{k+j} = δ_{k, s-1}`. -/
theorem prop_5_2_strict_section
    {F : Type u} [Field F] {p : ℕ} [CharP F p] (hp : Nat.Prime p) (hp2 : 2 < p) :
    (∀ (b : TypeIBlock),
      (∃ α0 : Fin b.n, frobExp b.hn b.k b.l α0 = 0) ∧
      (∀ (α : Fin b.n) (h : α.val + 1 < b.n),
        b.k α + frobExp b.hn b.k b.l α = b.l ⟨α.val + 1, h⟩ + frobExp b.hn b.k b.l ⟨α.val + 1, h⟩) ∧
      (b.isSelfDual → ∀ α : Fin b.n, frobExp b.hn b.k b.l α.rev = frobExp b.hn b.k b.l α)) ∧
    (∀ (b : TypeIIBlock F),
      (∃ α0 : Fin b.t, frobExp b.ht b.k b.l α0 = 0) ∧
      (∀ α : Fin b.t,
        b.k α + frobExp b.ht b.k b.l α =
          b.l (cycIdx b.ht (α.val + 1)) + frobExp b.ht b.k b.l (cycIdx b.ht (α.val + 1))) ∧
      (∀ r0 : Fin b.t, (∀ i : Fin b.t, b.k i = b.l (cycRefl b.ht r0 i)) →
        ∀ α : Fin b.t, frobExp b.ht b.k b.l (cycRefl b.ht r0 α) = frobExp b.ht b.k b.l α)) ∧
    (∀ (b : TypeIBlock) (m : ℕ) (g gInv : Matrix (Fin m) (Fin m) F),
      g * gInv = 1 →
      PreservesNonSdTypeI p b
        (fun α => matFrob p (frobExp b.hn b.k b.l α) g)
        (fun α => matFrob p (frobExp b.hn b.k b.l α) gInv.transpose)) ∧
    (∀ (b : TypeIBlock) (_ : b.isSelfDual) (m : ℕ) (g : Matrix (Fin (m + m)) (Fin (m + m)) F),
      InSpGroup g →
      PreservesSdTypeI p b (fun α => matFrob p (frobExp b.hn b.k b.l α) g)) ∧
    (∀ (b : TypeIIBlock F) (m : ℕ) (g gInv : Matrix (Fin m) (Fin m) F),
      g * gInv = 1 →
      PreservesNonSdTypeII p b
        (fun α => matFrob p (frobExp b.ht b.k b.l α) g)
        (fun α => matFrob p (frobExp b.ht b.k b.l α) gInv.transpose)) ∧
    (∀ (sPred : ℕ) (c : ℕ → F) (_ : c sPred ≠ 0),
      let s := sPred + 1
      let α := normPolyVec s c sPred
      α ⟨0, Nat.zero_lt_succ sPred⟩ ≠ 0 ∧
      ∀ k : Fin s,
        (∑ j : Fin (s - k.val),
          α ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le s k.val)⟩ * c (k.val + j.val)) =
        if k.val = sPred then 1 else 0) ∧
    (∀ (V : Type u) [AddCommGroup V] [Module F V]
       (B : V →ₗ[F] V →ₗ[F] F) (N : V →ₗ[F] V),
      (∀ u v : V, B v u = -B u v) →
      (∀ u v : V, B u (N v) = B (N u) v) →
      ∀ (r : ℕ) (u v : V), B v ((N ^ r) u) = -B u ((N ^ r) v)) :=
  prop_5_2_strict_section_proof hp hp2

/-- **Theorem 1.2 Algebraic Core (100% Unconditional — Zero External Hypotheses):**
For every `p > 3` and every `SkryabinProfile F` with `q₂ = 0`:
(1) `Λ_cent ∩ {c = 0}` is spanned freely by the central cocharacters `centralCocharI_nsd p prof j`;
(2) The minimal positive conformal weight `c_min` generating `{c ∈ ℤ | ∃ w, InLambdaCent p prof w c}`
satisfies `c_min = 2 p^κ L_III` if `q₁^sd ≥ 1 ∧ Odd L_III` and `p^κ L_III` otherwise (`κ ≥ 0`);
(3) There exists a parity-normalized `(w_0; c_min) ∈ Λ_cent` with `ker(dm) = 0` (separability!) and
exact kernel `ker(m) = μ_2^{diag}` iff `q₁^sd ≥ 1 ∧ Odd L_III`, else `ker(m) = {1}`;
(4) For ALL `prof` (any `q₂`), `expectedToralRank prof ≥ 1`, and `expectedToralRank prof = 1 ↔ prof.q1 = 0 ∧ prof.q2 ≤ 1`. -/
theorem thm_1_2_algebraic_core
    {F : Type*} [Field F] {p : ℕ} [CharP F p] (hp : Nat.Prime p) (hp3 : 3 < p)
    (prof : SkryabinProfile F) :
    (1 ≤ prof.expectedToralRank) ∧
    (prof.expectedToralRank = 1 ↔ prof.q1 = 0 ∧ prof.q2 ≤ 1) ∧
    (prof.q2 = 0 →
      (∀ w : CentralWeightVec prof,
        InLambdaCent p prof w 0 ↔
        ∃ z : Fin prof.I_nsd → ℤ,
          (∀ j α, w.u_nsd j α = z j * (centralCocharI_nsd p prof j).u_nsd j α ∧
                  w.v_nsd j α = z j * (centralCocharI_nsd p prof j).v_nsd j α) ∧
          (∀ i α, w.u_sd i α = 0) ∧
          (∀ ν α, w.u_III ν α = 0 ∧ w.v_III ν α = 0)) ∧
      ∃ (κ : ℕ) (w0 : CentralWeightVec prof),
        let cMin : ℕ :=
          if 0 < prof.q1_sd ∧ Odd (prof.L_III p) then 2 * p ^ κ * prof.L_III p
          else p ^ κ * prof.L_III p
        0 < cMin ∧
        InLambdaCent p prof w0 (cMin : ℤ) ∧
        (∀ c : ℤ, (∃ w : CentralWeightVec prof, InLambdaCent p prof w c) ↔ ((cMin : ℤ) ∣ c)) ∧
        (∀ tdot X Y, InDiffMultKernel prof w0 tdot X Y →
          tdot = 0 ∧ (∀ j, X j = 0) ∧ (∀ i, Y i = 0)) ∧
        (if 0 < prof.q1_sd ∧ Odd (prof.L_III p) then
          ∀ (t : Fˣ) (g : LStrictElem prof), InCentralMultKernel p prof w0 t g ↔
            (t = 1 ∧ g = LStrictElem.one prof) ∨ (t = -1 ∧ g = LStrictElem.mu2DiagPart prof)
        else
          ∀ (t : Fˣ) (g : LStrictElem prof), InCentralMultKernel p prof w0 t g ↔
            t = 1 ∧ g = LStrictElem.one prof)) :=
  thm_1_2_algebraic_core_proof hp hp3 prof

/-- **Theorem 1.2 (Main Theorem 2: Exact Connected Reductive Quotient, Maximal Toral Rank, and Solvability):**
Combines `lem_5_1_conformal_rigidity` (`q_2 ≥ 1`) and `thm_1_2_algebraic_core` (`q_2 = 0`) with
`ReductiveQuotientDescent` to establish the exact algebraic-group trichotomy, exact maximal toral
rank (`q_1 + q_2` vs `q_1 + 1`, always `≥ 1`), maximality of `T_diag(ω')`, and exact solvability
and rank-1 criteria. -/
theorem thm_1_2_main2
    {F L : Type*} [Field F] [IsAlgClosed F] [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    {p : ℕ} [CharP F p] (hp : Nat.Prime p) (hp3 : 3 < p)
    (prof : SkryabinProfile F) (aut : AutConnData F L)
    (hDesc : ReductiveQuotientDescent F L p prof aut) :
    aut.reductiveQuotient = some (prof.regime p) ∧
    aut.toralRank = prof.expectedToralRank ∧
    1 ≤ aut.toralRank ∧
    aut.diagTorusIsMaximal ∧
    (aut.IsSolvable ↔ prof.isSolvableCriterion) ∧
    (aut.toralRank = 1 ↔ prof.q1 = 0 ∧ prof.q2 ≤ 1) :=
  thm_1_2_main2_proof hp hp3 prof aut hDesc

/-! ### Section 6: Concrete Showcases, Grading Spectra, and Linear-Lift Obstruction (`p = 5`) -/

/-- **Example 6.1 (Pure Type III Showcase: `m = 2`, `n = (2, 1)`, `p = 5`):**
`D_1 = 20`, `c_1 = L_III = 5` (odd), primitive weights `(w_1, w_2; c') = (-1, 6; 5)`,
`dim L = 124`, exact `ℤ`-degree `6b - a - 5 ∈ [-29, +19]` across `49` nonzero homogeneous components,
`dim L_0 = 4`, and central plateau `dim L_d = 4` for all `d ∈ [-11, +1]`. -/
theorem ex_6_1_type3 :
    let b := ex61TypeIIIBlock
    let nf : SkryabinNormalForm (ZMod 5) := ⟨[.typeIII b], List.cons_ne_nil _ _⟩
    let prim : (Fin 2 → ℤ) × ℤ := thm31PrimitiveWeights 5 nf
    let dom := (Finset.product (Finset.range 25) (Finset.range 5)).erase (0, 0)
    let deg : ℕ × ℕ → ℤ := fun ab => 6 * (ab.2 : ℤ) - (ab.1 : ℤ) - 5
    b.denomD 5 = 20 ∧
    b.cMin 5 = 5 ∧
    nf.L_III 5 = 5 ∧
    prim.1 0 = -1 ∧ prim.1 1 = 6 ∧ prim.2 = 5 ∧
    dom.card = 124 ∧
    (dom.filter fun ab => deg ab = 0).card = 4 ∧
    (dom.image deg).card = 49 ∧
    (∀ ab ∈ dom, -29 ≤ deg ab ∧ deg ab ≤ 19) ∧
    (∀ d ∈ Finset.Icc (-11 : ℤ) 1, (dom.filter fun ab => deg ab = d).card = 4) :=
  ex_6_1_type3_proof

/-- **Example 6.2 (Self-Dual Type II Showcase: `m = 2`, `n = (1, 1)`, `p = 5`):**
Self-dual Type II block with `λ = 2`, primitive weights `(1, -1; 0)`, `dim L = 24`, exact
symmetric spectrum across `9` degrees `[-4, +4]` with `dim L_{±4} = 1`, `dim L_{±3} = 2`,
`dim L_{±2} = 3`, `dim L_{±1} = 4`, `dim L_0 = 4`. -/
theorem ex_6_2_type2 :
    let h2 : (2 : ZMod 5) ≠ 0 := fun h => Nat.noConfusion (congrArg ZMod.val h)
    let b := ex62TypeIIBlock (ZMod 5) h2
    let nf : SkryabinNormalForm (ZMod 5) := ⟨[.typeII b], List.cons_ne_nil _ _⟩
    let prim : (Fin 2 → ℤ) × ℤ := thm31PrimitiveWeights 5 nf
    let dom := (Finset.product (Finset.range 5) (Finset.range 5)).erase (0, 0)
    let deg : ℕ × ℕ → ℤ := fun ab => (ab.1 : ℤ) - (ab.2 : ℤ)
    b.isSelfDual ∧
    prim.1 0 = 1 ∧ prim.1 1 = -1 ∧ prim.2 = 0 ∧
    dom.card = 24 ∧
    (dom.image deg).card = 9 ∧
    (dom.filter fun ab => deg ab = 0).card = 4 ∧
    (∀ d ∈ Finset.Icc (-4 : ℤ) 4,
      (dom.filter fun ab => deg ab = d).card =
        if d = 0 then 4 else 5 - d.natAbs) :=
  ex_6_2_type2_proof

/-- **Example 6.3 (Non-Vanishing Divided-Power Cross-Terms and Necessity of the Moser Lift):**
On `O(4; (1,1,1,1))` over any field `F` of characteristic `5`:
(1) The transvection `ψ_0(g) : x_1 ↦ x_1 + x_2, y_2 ↦ y_2 - y_1` lies in `G(4; (1,1,1,1))` and
preserves `(A, B)` identically (`M̃ A M̃ᵀ = A` and `Ũ B Ũᵀ = B`);
(2) Exact divided-power cocycle identity `(x_1 + x_2)^{(4)} d(x_1 + x_2) = e_{x_1} + e_{x_2} + d(∑_{a=1}^4 x_1^{(a)} x_2^{(5-a)})`;
(3) `ψ_0(g)(ω) - ω` is exact (`cohomMatrix2 = 0`, `constMatrix2 = 0`) yet nonzero, with exactly
`16` nonzero divided-power cross-terms (`i < j`, `α ∈ O(4;(1,1,1,1))`). -/
theorem ex_6_3_moser_cocycle
    {F : Type*} [Field F] [DecidableEq F] [CharP F 5] :
    let n : Fin 4 → ℕ := fun _ => 1
    let ω := ex63Omega2 F
    let y := ex63Transvection F
    let fCross : DPSeries F 4 :=
      ∑ a ∈ Finset.Icc 1 4,
        dpSeriesMul (dpSeriesMonomial (dpPureVec (0 : Fin 4) a))
                    (dpSeriesMonomial (dpPureVec (2 : Fin 4) (5 - a)))
    InDPAutGroup 5 n y ∧
    piTildeM y * constMatrix2 ω * (piTildeM y).transpose = constMatrix2 ω ∧
    piTildeU 5 n y * cohomMatrix2 5 n ω * (piTildeU 5 n y).transpose = cohomMatrix2 5 n ω ∧
    dpPullback1 y (cohomGen1 5 n 0) =
      cohomGen1 5 n 0 + cohomGen1 5 n 2 + extD0 fCross ∧
    dpPullback2 y ω ≠ ω ∧
    (let diff := dpPullback2 y ω - ω
     let box := Fintype.piFinset fun _ : Fin 4 => Finset.range 5
     ((Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2).biUnion fun p =>
       (box.filter fun α => diff p.1 p.2 α ≠ 0).image fun α => (p.1, p.2, α)).card = 16) :=
  ex_6_3_moser_cocycle_proof

end PremetStrade

end
