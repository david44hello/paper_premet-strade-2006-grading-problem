/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import PremetStrade.Defs.SkryabinForms
public import Mathlib.Algebra.Field.Defs

@[expose] public section

namespace PremetStrade

/-! ### Height-Strata Parabolic `P_n^up`, Levi `L_n`, Frobenius Match, and `H_{A,B}` -/

/-- Entrywise `p^k`-th Frobenius twist `M^{(p^k)}`. -/
def matFrob {F : Type*} [CommRing F] {ι κ : Type*} (p k : ℕ) (M : Matrix ι κ F) : Matrix ι κ F :=
  fun i j => (M i j) ^ (p ^ k)

/-- Conjugate upper-triangular height parabolic `P_n^up = {M̃ ∈ GL_m : n_j < n_i → M̃_{ji} = 0}`. -/
def InParabolicUp {F : Type*} [CommRing F] {m : ℕ} (n : Fin m → ℕ)
    (Mtilde : Matrix (Fin m) (Fin m) F) : Prop :=
  IsUnit Mtilde.det ∧ ∀ i j : Fin m, n j < n i → Mtilde j i = 0

/-- Height-block-diagonal Levi subgroup `L_n = {M̃ ∈ GL_m : n_j ≠ n_i → M̃_{ji} = 0}`. -/
def InHeightLevi {F : Type*} [CommRing F] {m : ℕ} (n : Fin m → ℕ)
    (Mtilde : Matrix (Fin m) (Fin m) F) : Prop :=
  IsUnit Mtilde.det ∧ ∀ i j : Fin m, n j ≠ n i → Mtilde j i = 0

/-- Equal-height stratum Frobenius compatibility `Ũ_{ji} = M̃_{ji}^{p^{n_i}}` whenever `n_j = n_i`. -/
def FrobStrataMatch {F : Type*} [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (Mtilde Utilde : Matrix (Fin m) (Fin m) F) : Prop :=
  ∀ i j : Fin m, n j = n i → Utilde j i = (Mtilde j i) ^ (p ^ (n i))

/-- Exact image `P_n^up ×_{Fr_n} P_n^up` of `Π̃` (Proposition 4.1). -/
def InPiTildeImage {F : Type*} [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (Mtilde Utilde : Matrix (Fin m) (Fin m) F) : Prop :=
  InParabolicUp n Mtilde ∧ InParabolicUp n Utilde ∧ FrobStrataMatch p n Mtilde Utilde

/-- Height-block-diagonal Frobenius map `Fr_n(M̃)` for `M̃ ∈ L_n`. -/
def leviFrob {F : Type*} [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (Mtilde : Matrix (Fin m) (Fin m) F) : Matrix (Fin m) (Fin m) F :=
  fun j i => if n j = n i then (Mtilde j i) ^ (p ^ (n i)) else 0

/-- Conformal stabilizer `H_{A,B} ≤ P_n^up ×_{Fr_n} P_n^up` of the matrices `(A, B)`. -/
def InConformalMatrixStab {F : Type*} [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (A B Mtilde Utilde : Matrix (Fin m) (Fin m) F) : Prop :=
  InPiTildeImage p n Mtilde Utilde ∧
    ∃ lam : Fˣ,
      Mtilde * A * Mtilde.transpose = (lam : F) • A ∧
      Utilde * B * Utilde.transpose = (lam : F) • B

/-- Strict stabilizer `ker(χ) ≤ H_{A,B}` preserving `(A, B)` with `λ = 1`. -/
def InStrictMatrixStab {F : Type*} [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (A B Mtilde Utilde : Matrix (Fin m) (Fin m) F) : Prop :=
  InPiTildeImage p n Mtilde Utilde ∧
    Mtilde * A * Mtilde.transpose = A ∧
    Utilde * B * Utilde.transpose = B

/-! ### Universal Conformal Rigidity Exponents (Lemma 5.1) -/

/-- Determinant-cycle exponent `E_i = p^{∑_{j>i} k_j + ∑_{1 ≤ j ≤ i} l_j}` (0-indexed). -/
def rigidityExpE (p : ℕ) {t : ℕ} (k l : Fin t → ℕ) (i : Fin t) : ℕ :=
  p ^ ((∑ j : Fin t, if i.val < j.val then k j else 0) +
       (∑ j : Fin t, if 0 < j.val ∧ j.val ≤ i.val then l j else 0))

/-- Positive exponent `N = ∑_i E_i (p^{l_{i+1}} - 1)` in Lemma 5.1 (`C^{d_0 N} = 1`). -/
def rigidityExponentN (p : ℕ) {t : ℕ} (ht : 0 < t) (k l : Fin t → ℕ) : ℕ :=
  ∑ i : Fin t, rigidityExpE p k l i * (p ^ (l (cycIdx ht (i.val + 1))) - 1)

/-! ### Cumulative Frobenius Transport Exponents (eq. (5.3)) -/

/-- Cumulative Frobenius exponent `e_α = ∑_{r < α} k_r - ∑_{1 ≤ r ≤ α} l_r` (0-indexed). -/
def cumulExp {t : ℕ} (k l : Fin t → ℕ) (α : Fin t) : ℤ :=
  (∑ r : Fin t, if r.val < α.val then (k r : ℤ) else 0) -
  (∑ r : Fin t, if 0 < r.val ∧ r.val ≤ α.val then (l r : ℤ) else 0)

/-- Minimum cumulative exponent `e_min = min_α e_α`. -/
def minCumulExp {t : ℕ} (ht : 0 < t) (k l : Fin t → ℕ) : ℤ :=
  (Finset.univ.image (cumulExp k l)).min'
    ⟨cumulExp k l ⟨0, ht⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- Nonnegative Frobenius transport exponent `f_α = e_α - e_min ≥ 0`. -/
def frobExp {t : ℕ} (ht : 0 < t) (k l : Fin t → ℕ) (α : Fin t) : ℕ :=
  (cumulExp k l α - minCumulExp ht k l).toNat

/-! ### Standard Symplectic Matrices and Backward Polynomial Normalization (Appendix C) -/

/-- Standard `2m × 2m` skew-symmetric symplectic form `J_{2m} = [[0, I_m], [-I_m, 0]]`. -/
def stdSympJ (F : Type*) [CommRing F] (m : ℕ) : Matrix (Fin (m + m)) (Fin (m + m)) F :=
  fun i j =>
    if i.val < m then
      if j.val = m + i.val then 1 else 0
    else
      if m + j.val = i.val then -1 else 0

/-- Membership in `Sp_{2m}(F) = {g : g J_{2m} gᵀ = J_{2m}}`. -/
def InSpGroup {F : Type*} [CommRing F] {m : ℕ} (g : Matrix (Fin (m + m)) (Fin (m + m)) F) : Prop :=
  g * stdSympJ F m * g.transpose = stdSympJ F m

/-- Membership in the symplectic Lie algebra `sp_{2m}(F) = {Y : Y J_{2m} + J_{2m} Yᵀ = 0}`. -/
def InSpLieAlg {F : Type*} [CommRing F] {m : ℕ} (Y : Matrix (Fin (m + m)) (Fin (m + m)) F) : Prop :=
  Y * stdSympJ F m + stdSympJ F m * Y.transpose = 0

/-- Backward recursive polynomial normalization coefficients `α_0, ..., α_n` for self-dual Type II
Jordan blocks (Appendix C Step 1(4)): yields `P(N) = ∑_{j=0}^{s-1} α_j N^j ∈ (F[N]/(N^s))ˣ`
normalizing `(N^a u_i, N^b (P(N) u'_i)) = δ_{a+b, s-1}`. -/
def normPolyVec {F : Type*} [Field F] (s : ℕ) (c : ℕ → F) : (n : ℕ) → Fin (n + 1) → F
  | 0 => fun _ => (c (s - 1))⁻¹
  | n + 1 =>
    let prev := normPolyVec s c n
    Fin.snoc prev
      (-(c (s - 1))⁻¹ * ∑ j : Fin (n + 1), prev j * c (s - 1 - (n + 1) + j.val))

/-! ### Grouped Skryabin Profile, Strict Model Group `L_strict`, and Central Lattice `Λ_cent` -/

/-- Grouped Skryabin summand classification data for a first-kind Hamiltonian form `ω'`. -/
structure SkryabinProfile (F : Type*) [Zero F] where
  I_nsd : ℕ
  typeI_nsd : Fin I_nsd → TypeIBlock
  m_nsd : Fin I_nsd → ℕ
  hm_nsd : ∀ j : Fin I_nsd, 0 < m_nsd j
  hNotSdI : ∀ j : Fin I_nsd, ¬(typeI_nsd j).isSelfDual
  I_sd : ℕ
  typeI_sd : Fin I_sd → TypeIBlock
  m_sd : Fin I_sd → ℕ
  hm_sd : ∀ i : Fin I_sd, 0 < m_sd i
  hSdI : ∀ i : Fin I_sd, (typeI_sd i).isSelfDual
  II_nsd : ℕ
  typeII_nsd : Fin II_nsd → TypeIIBlock F
  b_nsd : Fin II_nsd → ℕ
  hb_nsd : ∀ c : Fin II_nsd, 0 < b_nsd c
  hNotSdII : ∀ c : Fin II_nsd, ¬(typeII_nsd c).isSelfDual
  II_sd : ℕ
  typeII_sd : Fin II_sd → TypeIIBlock F
  a_sd : Fin II_sd → ℕ
  ha_sd : ∀ c : Fin II_sd, 0 < a_sd c
  hSdII : ∀ c : Fin II_sd, (typeII_sd c).isSelfDual
  q3 : ℕ
  typeIII : Fin q3 → TypeIIIBlock
  nonempty :
    0 < (∑ j : Fin I_nsd, m_nsd j) + (∑ i : Fin I_sd, m_sd i) +
        (∑ c : Fin II_nsd, b_nsd c) + (∑ c : Fin II_sd, a_sd c) + q3

def SkryabinProfile.q1_nsd {F : Type*} [Zero F] (prof : SkryabinProfile F) : ℕ :=
  ∑ j : Fin prof.I_nsd, prof.m_nsd j

def SkryabinProfile.q1_sd {F : Type*} [Zero F] (prof : SkryabinProfile F) : ℕ :=
  ∑ i : Fin prof.I_sd, prof.m_sd i

def SkryabinProfile.q1 {F : Type*} [Zero F] (prof : SkryabinProfile F) : ℕ :=
  prof.q1_nsd + prof.q1_sd

def SkryabinProfile.q2 {F : Type*} [Zero F] (prof : SkryabinProfile F) : ℕ :=
  (∑ c : Fin prof.II_nsd, prof.b_nsd c) + (∑ c : Fin prof.II_sd, prof.a_sd c)

def SkryabinProfile.L_III {F : Type*} [Zero F] (p : ℕ) (prof : SkryabinProfile F) : ℕ :=
  Finset.univ.lcm fun ν : Fin prof.q3 => (prof.typeIII ν).cMin p

/-- Exact maximal toral rank formula of Main Theorem 2(2). -/
def SkryabinProfile.expectedToralRank {F : Type*} [Zero F] (prof : SkryabinProfile F) : ℕ :=
  if 0 < prof.q2 then prof.q1 + prof.q2 else prof.q1 + 1

/-- Exact solvability criterion of Main Theorem 2(3). -/
def SkryabinProfile.isSolvableCriterion {F : Type*} [Zero F] (prof : SkryabinProfile F) : Prop :=
  prof.q1_sd = 0 ∧
  (∀ c : Fin prof.II_sd, prof.a_sd c = 0) ∧
  (∀ j : Fin prof.I_nsd, prof.m_nsd j ≤ 1) ∧
  (∀ c : Fin prof.II_nsd, prof.b_nsd c ≤ 1)

/-- The three exact reductive-quotient regimes of Main Theorem 2(1). -/
inductive ReductiveRegime where
  | rigidStrict
  | mu2Coupled
  | directProduct
  deriving DecidableEq

/-- Regime selector matching Main Theorem 2(1). -/
def SkryabinProfile.regime {F : Type*} [Zero F] (p : ℕ) (prof : SkryabinProfile F) : ReductiveRegime :=
  if 0 < prof.q2 then
    .rigidStrict
  else if 0 < prof.q1_sd ∧ Odd (prof.L_III p) then
    .mu2Coupled
  else
    .directProduct

/-- An element of the strict connected reductive model group `L_strict`. -/
structure LStrictElem {F : Type*} [Zero F] (prof : SkryabinProfile F) where
  g_I_nsd : (j : Fin prof.I_nsd) → Matrix (Fin (prof.m_nsd j)) (Fin (prof.m_nsd j)) F
  g_I_sd : (i : Fin prof.I_sd) → Matrix (Fin (prof.m_sd i + prof.m_sd i)) (Fin (prof.m_sd i + prof.m_sd i)) F
  g_II_nsd : (c : Fin prof.II_nsd) → Matrix (Fin (prof.b_nsd c)) (Fin (prof.b_nsd c)) F
  g_II_sd : (c : Fin prof.II_sd) → Matrix (Fin (prof.a_sd c + prof.a_sd c)) (Fin (prof.a_sd c + prof.a_sd c)) F

/-- Group membership predicate for `L_strict(F)`. -/
def LStrictElem.IsMember {F : Type*} [CommRing F] {prof : SkryabinProfile F}
    (g : LStrictElem prof) : Prop :=
  (∀ j : Fin prof.I_nsd, IsUnit (g.g_I_nsd j).det) ∧
  (∀ i : Fin prof.I_sd, InSpGroup (g.g_I_sd i)) ∧
  (∀ c : Fin prof.II_nsd, IsUnit (g.g_II_nsd c).det) ∧
  (∀ c : Fin prof.II_sd, InSpGroup (g.g_II_sd c))

/-- Identity element of `L_strict`. -/
def LStrictElem.one {F : Type*} [CommRing F] (prof : SkryabinProfile F) : LStrictElem prof where
  g_I_nsd := fun _ => 1
  g_I_sd := fun _ => 1
  g_II_nsd := fun _ => 1
  g_II_sd := fun _ => 1

/-- Componentwise matrix multiplication in `L_strict`. -/
def LStrictElem.mul {F : Type*} [CommRing F] {prof : SkryabinProfile F}
    (g h : LStrictElem prof) : LStrictElem prof where
  g_I_nsd := fun j => g.g_I_nsd j * h.g_I_nsd j
  g_I_sd := fun i => g.g_I_sd i * h.g_I_sd i
  g_II_nsd := fun c => g.g_II_nsd c * h.g_II_nsd c
  g_II_sd := fun c => g.g_II_sd c * h.g_II_sd c

/-- Diagonal `-I` on self-dual Type I factors (`(-1, (I_{m'_j}), (-I_{2m_i}))`) generating `μ_2^{diag}`. -/
def LStrictElem.mu2DiagPart {F : Type*} [CommRing F] (prof : SkryabinProfile F) : LStrictElem prof where
  g_I_nsd := fun _ => 1
  g_I_sd := fun _ => -1
  g_II_nsd := fun _ => 1
  g_II_sd := fun _ => 1

/-- Explicit weight equations for a central diagonal cocharacter `(w; c) ∈ Λ_cent` (case `q_2 = 0`):
uniform vertex weights `u_nsd, v_nsd` on each non-sd Type I class, `u_sd` on each sd Type I class
(`v_sd(α) = u_sd(n-1-α)`), and `u_III, v_III` on each Type III block. -/
structure CentralWeightVec {F : Type*} [Zero F] (prof : SkryabinProfile F) where
  u_nsd : (j : Fin prof.I_nsd) → Fin (prof.typeI_nsd j).n → ℤ
  v_nsd : (j : Fin prof.I_nsd) → Fin (prof.typeI_nsd j).n → ℤ
  u_sd : (i : Fin prof.I_sd) → Fin (prof.typeI_sd i).n → ℤ
  u_III : (ν : Fin prof.q3) → Fin (prof.typeIII ν).t → ℤ
  v_III : (ν : Fin prof.q3) → Fin (prof.typeIII ν).t → ℤ

/-- Membership `(w; c) ∈ Λ_cent` for `q_2 = 0`: every `A`-edge and `B`-edge has weight `c`. -/
def InLambdaCent {F : Type*} [Zero F] (p : ℕ) (prof : SkryabinProfile F)
    (w : CentralWeightVec prof) (c : ℤ) : Prop :=
  (∀ (j : Fin prof.I_nsd) (α : Fin (prof.typeI_nsd j).n),
    w.u_nsd j α + w.v_nsd j α = c) ∧
  (∀ (j : Fin prof.I_nsd) (α : Fin (prof.typeI_nsd j).n) (h : α.val + 1 < (prof.typeI_nsd j).n),
    (p : ℤ) ^ (prof.typeI_nsd j).k α * w.u_nsd j α +
    (p : ℤ) ^ (prof.typeI_nsd j).l ⟨α.val + 1, h⟩ * w.v_nsd j ⟨α.val + 1, h⟩ = c) ∧
  (∀ (i : Fin prof.I_sd) (α : Fin (prof.typeI_sd i).n),
    w.u_sd i α + w.u_sd i α.rev = c) ∧
  (∀ (i : Fin prof.I_sd) (α : Fin (prof.typeI_sd i).n) (h : α.val + 1 < (prof.typeI_sd i).n),
    (p : ℤ) ^ (prof.typeI_sd i).k α * w.u_sd i α +
    (p : ℤ) ^ (prof.typeI_sd i).l ⟨α.val + 1, h⟩ * w.u_sd i (⟨α.val + 1, h⟩ : Fin _).rev = c) ∧
  (∀ (ν : Fin prof.q3) (α : Fin (prof.typeIII ν).t),
    w.u_III ν α + w.v_III ν α = c) ∧
  (∀ (ν : Fin prof.q3) (α : Fin (prof.typeIII ν).t),
    (p : ℤ) ^ (prof.typeIII ν).k α * w.u_III ν α +
    (p : ℤ) ^ (prof.typeIII ν).l (cycIdx (prof.typeIII ν).ht (α.val + 1)) *
      w.v_III ν (cycIdx (prof.typeIII ν).ht (α.val + 1)) = c)

/-- Central cocharacter `w(ι_j)` of `Z(GL_{m'_j})` in `Λ_cent ∩ {c = 0}` (Prop. 5.2(1)). -/
def centralCocharI_nsd {F : Type*} [Zero F] (p : ℕ) (prof : SkryabinProfile F)
    (j₀ : Fin prof.I_nsd) : CentralWeightVec prof where
  u_nsd := fun j α =>
    if j = j₀ then (p : ℤ) ^ frobExp (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l α
    else 0
  v_nsd := fun j α =>
    if j = j₀ then -((p : ℤ) ^ frobExp (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l α)
    else 0
  u_sd := fun _ _ => 0
  u_III := fun _ _ => 0
  v_III := fun _ _ => 0

/-- Exact kernel condition `(t, g) ∈ ker(m)` for `m : G_m × L_strict → S` when `q_2 = 0`:
`τ_{w_0}(t) · ι(g) = 1` across every non-sd Type I, sd Type I, and Type III vertex block
(for `g ∈ L_strict`, `t^{u_α} g^{(p^{f_α})} = I` and `t^{v_α} I = (g^{(p^{f_α})})ᵀ`). -/
def InCentralMultKernel {F : Type*} [CommRing F] (p : ℕ) (prof : SkryabinProfile F)
    (w0 : CentralWeightVec prof) (t : Fˣ) (g : LStrictElem prof) : Prop :=
  g.IsMember ∧
  (∀ (j : Fin prof.I_nsd) (α : Fin (prof.typeI_nsd j).n),
    let fα := frobExp (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l α
    ((t ^ (w0.u_nsd j α) : Fˣ) : F) • matFrob p fα (g.g_I_nsd j) = 1 ∧
    ((t ^ (w0.v_nsd j α) : Fˣ) : F) • (1 : Matrix (Fin (prof.m_nsd j)) (Fin (prof.m_nsd j)) F) =
      (matFrob p fα (g.g_I_nsd j)).transpose) ∧
  (∀ (i : Fin prof.I_sd) (α : Fin (prof.typeI_sd i).n),
    let fα := frobExp (prof.typeI_sd i).hn (prof.typeI_sd i).k (prof.typeI_sd i).l α
    ((t ^ (w0.u_sd i α) : Fˣ) : F) • matFrob p fα (g.g_I_sd i) = 1) ∧
  (∀ (ν : Fin prof.q3) (α : Fin (prof.typeIII ν).t),
    t ^ (w0.u_III ν α) = 1 ∧ t ^ (w0.v_III ν α) = 1)

/-- Lie-algebra kernel condition `(ṫ, (X_j), (Y_i)) ∈ ker(dm)` for `q_2 = 0`. -/
def InDiffMultKernel {F : Type*} [CommRing F] (prof : SkryabinProfile F)
    (w0 : CentralWeightVec prof)
    (tdot : F)
    (X : (j : Fin prof.I_nsd) → Matrix (Fin (prof.m_nsd j)) (Fin (prof.m_nsd j)) F)
    (Y : (i : Fin prof.I_sd) → Matrix (Fin (prof.m_sd i + prof.m_sd i)) (Fin (prof.m_sd i + prof.m_sd i)) F) :
    Prop :=
  (∀ i : Fin prof.I_sd, InSpLieAlg (Y i)) ∧
  (∀ (j : Fin prof.I_nsd) (α : Fin (prof.typeI_nsd j).n),
    let fα := frobExp (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l α
    ((w0.u_nsd j α : F) * tdot) • (1 : Matrix (Fin (prof.m_nsd j)) (Fin (prof.m_nsd j)) F) +
      (if fα = 0 then X j else 0) = 0 ∧
    ((w0.v_nsd j α : F) * tdot) • (1 : Matrix (Fin (prof.m_nsd j)) (Fin (prof.m_nsd j)) F) -
      (if fα = 0 then (X j).transpose else 0) = 0) ∧
  (∀ (i : Fin prof.I_sd) (α : Fin (prof.typeI_sd i).n),
    let fα := frobExp (prof.typeI_sd i).hn (prof.typeI_sd i).k (prof.typeI_sd i).l α
    ((w0.u_sd i α : F) * tdot) • (1 : Matrix (Fin (prof.m_sd i + prof.m_sd i)) (Fin (prof.m_sd i + prof.m_sd i)) F) +
      (if fα = 0 then Y i else 0) = 0) ∧
  (∀ (ν : Fin prof.q3) (α : Fin (prof.typeIII ν).t),
    (w0.u_III ν α : F) * tdot = 0 ∧ (w0.v_III ν α : F) * tdot = 0)

/-! ### Explicit Height-Block-Diagonal Section Matrices for Proposition 5.2(1) -/

/-- Exact edge-preservation identity for a non-self-dual Type I class (`M_{x_α} = g^{(p^{f_α})}`,
`M_{y_α} = (g^{-T})^{(p^{f_α})}`): `M_{x_α} M_{y_α}ᵀ = I` and `(M_{x_α})^{(p^{k_α})} (M_{y_{α+1}})^{(p^{l_{α+1}})ᵀ} = I`. -/
def PreservesNonSdTypeI {F : Type*} [CommRing F] (p : ℕ) (b : TypeIBlock) {m : ℕ}
    (Mx My : Fin b.n → Matrix (Fin m) (Fin m) F) : Prop :=
  (∀ α : Fin b.n, Mx α * (My α).transpose = 1) ∧
  (∀ (α : Fin b.n) (h : α.val + 1 < b.n),
    matFrob p (b.k α) (Mx α) * (matFrob p (b.l ⟨α.val + 1, h⟩) (My ⟨α.val + 1, h⟩)).transpose = 1)

/-- Exact edge-preservation identity for a self-dual Type I class (`M_{z_α} = g^{(p^{f_α})}`):
`M_{z_α} J M_{z_{n-1-α}}ᵀ = J` and `M_{z_α}^{(p^{k_α})} J (M_{z_{n-2-α}}^{(p^{k_{n-2-α}})})ᵀ = J`. -/
def PreservesSdTypeI {F : Type*} [CommRing F] (p : ℕ) (b : TypeIBlock) {m : ℕ}
    (Mz : Fin b.n → Matrix (Fin (m + m)) (Fin (m + m)) F) : Prop :=
  (∀ α : Fin b.n, Mz α * stdSympJ F m * (Mz α.rev).transpose = stdSympJ F m) ∧
  (∀ (α : Fin b.n) (h : α.val + 1 < b.n),
    matFrob p (b.k α) (Mz α) * stdSympJ F m *
      (matFrob p (b.l ⟨α.val + 1, h⟩) (Mz (⟨α.val + 1, h⟩ : Fin b.n).rev)).transpose = stdSympJ F m)

/-- Exact edge-preservation identity for a non-self-dual Type II class (`I_s ⊗ g^{(p^{f_α})}`
preserving `A_C`, superdiagonal `B_C`, and the closing Jordan block `J_s(λ) ⊗ I_b`). -/
def PreservesNonSdTypeII {F : Type*} [CommRing F] (p : ℕ) (b : TypeIIBlock F) {m : ℕ}
    (Mx My : Fin b.t → Matrix (Fin m) (Fin m) F) : Prop :=
  (∀ α : Fin b.t, Mx α * (My α).transpose = 1) ∧
  (∀ α : Fin b.t,
    matFrob p (b.k α) (Mx α) *
      (matFrob p (b.l (cycIdx b.ht (α.val + 1))) (My (cycIdx b.ht (α.val + 1)))).transpose = 1)

end PremetStrade

end
