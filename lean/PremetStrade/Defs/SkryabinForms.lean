/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import PremetStrade.Defs.DividedPower
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

namespace PremetStrade

/-- Skryabin Type I indecomposable summand (finite chain of length `n ≥ 1`). -/
structure TypeIBlock where
  n : ℕ
  hn : 0 < n
  k : Fin n → ℕ
  l : Fin n → ℕ
  hk : ∀ i : Fin n, 0 < k i
  hl : ∀ i : Fin n, 0 < l i

/-- Self-duality condition for Type I: `k_α = l_{n+1-α}` for all `α`. -/
def TypeIBlock.isSelfDual (b : TypeIBlock) : Prop :=
  ∀ i : Fin b.n, b.k i = b.l i.rev

/-- Skryabin Type II indecomposable summand (balanced periodic cycle, `K = L`, Jordan size `s ≥ 1`). -/
structure TypeIIBlock (F : Type*) [Zero F] where
  t : ℕ
  ht : 0 < t
  s : ℕ
  hs : 0 < s
  k : Fin t → ℕ
  l : Fin t → ℕ
  hk : ∀ i : Fin t, 0 < k i
  hl : ∀ i : Fin t, 0 < l i
  balanced : ∑ i : Fin t, k i = ∑ i : Fin t, l i
  lam : F
  hlam : lam ≠ 0

/-- Cyclic index shift `(a % t)` as `Fin t`. -/
def cycIdx {t : ℕ} (ht : 0 < t) (a : ℕ) : Fin t :=
  ⟨a % t, Nat.mod_lt a ht⟩

/-- Cyclic reflection `τ(i) ≡ r0 - i (mod t)` for self-dual Type II blocks. -/
def cycRefl {t : ℕ} (ht : 0 < t) (r0 i : Fin t) : Fin t :=
  ⟨(r0.val + t - i.val) % t, Nat.mod_lt _ ht⟩

/-- Self-duality condition for Type II: existence of a cyclic reflection `τ` with `k_α = l_{τ(α)}`. -/
def TypeIIBlock.isSelfDual {F : Type*} [Zero F] (b : TypeIIBlock F) : Prop :=
  ∃ r0 : Fin b.t, ∀ i : Fin b.t, b.k i = b.l (cycRefl b.ht r0 i)

/-- Skryabin Type III indecomposable summand (unbalanced periodic cycle, `K ≠ L`, forced `s = 1`). -/
structure TypeIIIBlock where
  t : ℕ
  ht : 0 < t
  k : Fin t → ℕ
  l : Fin t → ℕ
  hk : ∀ i : Fin t, 0 < k i
  hl : ∀ i : Fin t, 0 < l i
  unbalanced : ∑ i : Fin t, k i ≠ ∑ i : Fin t, l i

/-- Indecomposable first-kind Hamiltonian Skryabin summand (Types I, II, or III). -/
inductive SkryabinSummand (F : Type*) [Zero F] where
  | typeI (b : TypeIBlock)
  | typeII (b : TypeIIBlock F)
  | typeIII (b : TypeIIIBlock)

/-- Number of variables carried by a single Skryabin summand. -/
def SkryabinSummand.varCount {F : Type*} [Zero F] : SkryabinSummand F → ℕ
  | .typeI b => b.n + b.n
  | .typeII b => b.t * b.s + b.t * b.s
  | .typeIII b => b.t + b.t

/-- Height tuple of a single Type I block (`x_0..x_{n-1}`, then `y_0..y_{n-1}`). -/
def TypeIBlock.heights (b : TypeIBlock) : Fin (b.n + b.n) → ℕ :=
  Fin.append b.k b.l

/-- Height tuple of a single Type II block (`x_{α,β}` then `y_{α,β}`, group-uniform in `β`). -/
def TypeIIBlock.heights {F : Type*} [Zero F] (b : TypeIIBlock F) :
    Fin (b.t * b.s + b.t * b.s) → ℕ :=
  Fin.append
    (fun idx : Fin (b.t * b.s) => b.k ⟨idx.val / b.s, Nat.div_lt_of_lt_mul (Nat.mul_comm b.t b.s ▸ idx.isLt)⟩)
    (fun idx : Fin (b.t * b.s) => b.l ⟨idx.val / b.s, Nat.div_lt_of_lt_mul (Nat.mul_comm b.t b.s ▸ idx.isLt)⟩)

/-- Height tuple of a single Type III block (`x_0..x_{t-1}`, then `y_0..y_{t-1}`). -/
def TypeIIIBlock.heights (b : TypeIIIBlock) : Fin (b.t + b.t) → ℕ :=
  Fin.append b.k b.l

/-- Height tuple of a single Skryabin summand. -/
def SkryabinSummand.heights {F : Type*} [Zero F] : (s : SkryabinSummand F) → Fin s.varCount → ℕ
  | .typeI b => b.heights
  | .typeII b => b.heights
  | .typeIII b => b.heights

/-- Explicit Type I Skryabin normal `2`-form `∑ dx_j ∧ dy_j + ∑_{j<n-1} e_{x_j} ∧ e_{y_{j+1}}`. -/
def TypeIBlock.omega2 (F : Type*) [CommRing F] (p : ℕ) (b : TypeIBlock) :
    Omega2 F (b.n + b.n) :=
  (∑ j : Fin b.n,
      wedge1 (dxForm (Fin.castAdd b.n j)) (dxForm (Fin.natAdd b.n j))) +
  (∑ j : Fin b.n,
      if h : j.val + 1 < b.n then
        wedge1
          (cohomGen1 p b.heights (Fin.castAdd b.n j))
          (cohomGen1 p b.heights (Fin.natAdd b.n ⟨j.val + 1, h⟩))
      else 0)

/-- Flat index `(α, β) ↦ α * s + β` in `Fin (t * s)`. -/
def flatTS {t s : ℕ} (α : Fin t) (β : Fin s) : Fin (t * s) :=
  ⟨α.val * s + β.val,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left β.isLt (α.val * s))
      (Nat.le_trans (Nat.le_of_eq (Nat.succ_mul α.val s).symm)
        (Nat.mul_le_mul_right s (Nat.succ_le_of_lt α.isLt)))⟩

/-- Explicit Type II Skryabin normal `2`-form (constant + superdiagonal + `λ` closing + Jordan terms). -/
def TypeIIBlock.omega2 {F : Type*} [CommRing F] (p : ℕ) (b : TypeIIBlock F) :
    Omega2 F (b.t * b.s + b.t * b.s) :=
  let m := b.t * b.s
  let xIdx := fun (α : Fin b.t) (β : Fin b.s) => Fin.castAdd m (flatTS α β)
  let yIdx := fun (α : Fin b.t) (β : Fin b.s) => Fin.natAdd m (flatTS α β)
  let lastT : Fin b.t := ⟨b.t - 1, Nat.sub_lt b.ht Nat.one_pos⟩
  let firstT : Fin b.t := ⟨0, b.ht⟩
  (∑ α : Fin b.t, ∑ β : Fin b.s,
      wedge1 (dxForm (xIdx α β)) (dxForm (yIdx α β))) +
  (∑ α : Fin b.t, ∑ β : Fin b.s,
      if h : α.val + 1 < b.t then
        wedge1
          (cohomGen1 p b.heights (xIdx α β))
          (cohomGen1 p b.heights (yIdx ⟨α.val + 1, h⟩ β))
      else 0) +
  (fun a c γ =>
      b.lam * (∑ β : Fin b.s,
        wedge1
          (cohomGen1 p b.heights (xIdx lastT β))
          (cohomGen1 p b.heights (yIdx firstT β))) a c γ) +
  (∑ β : Fin b.s,
      if h : β.val + 1 < b.s then
        wedge1
          (cohomGen1 p b.heights (xIdx lastT β))
          (cohomGen1 p b.heights (yIdx firstT ⟨β.val + 1, h⟩))
      else 0)

/-- Explicit Type III Skryabin normal `2`-form `∑ dx_α ∧ dy_α + ∑ e_{x_α} ∧ e_{y_{α+1}}`. -/
def TypeIIIBlock.omega2 (F : Type*) [CommRing F] (p : ℕ) (b : TypeIIIBlock) :
    Omega2 F (b.t + b.t) :=
  (∑ α : Fin b.t,
      wedge1 (dxForm (Fin.castAdd b.t α)) (dxForm (Fin.natAdd b.t α))) +
  (∑ α : Fin b.t,
      wedge1
        (cohomGen1 p b.heights (Fin.castAdd b.t α))
        (cohomGen1 p b.heights (Fin.natAdd b.t (cycIdx b.ht (α.val + 1)))))

/-- Explicit `2`-form of a single Skryabin summand. -/
def SkryabinSummand.omega2 {F : Type*} [CommRing F] (p : ℕ) :
    (s : SkryabinSummand F) → Omega2 F s.varCount
  | .typeI b => b.omega2 F p
  | .typeII b => b.omega2 p
  | .typeIII b => b.omega2 F p

/-- Embedding a divided-power series from the left `m₁` or right `m₂` block of `m₁ + m₂` variables. -/
def embedSeriesLeft {F : Type*} [Zero F] {m₁ m₂ : ℕ} (f : DPSeries F m₁) : DPSeries F (m₁ + m₂) :=
  fun α =>
    if ∀ j : Fin m₂, α (Fin.natAdd m₁ j) = 0 then
      f (fun i => α (Fin.castAdd m₂ i))
    else 0

def embedSeriesRight {F : Type*} [Zero F] {m₁ m₂ : ℕ} (f : DPSeries F m₂) : DPSeries F (m₁ + m₂) :=
  fun α =>
    if ∀ i : Fin m₁, α (Fin.castAdd m₂ i) = 0 then
      f (fun j => α (Fin.natAdd m₁ j))
    else 0

/-- Direct sum of two `2`-forms in disjoint variable blocks `m₁` and `m₂`. -/
def directSumOmega2 {F : Type*} [Zero F] {m₁ m₂ : ℕ}
    (ω₁ : Omega2 F m₁) (ω₂ : Omega2 F m₂) : Omega2 F (m₁ + m₂) :=
  fun a b =>
    if ha : a.val < m₁ then
      if hb : b.val < m₁ then
        embedSeriesLeft (ω₁ ⟨a.val, ha⟩ ⟨b.val, hb⟩)
      else 0
    else
      if hb : b.val < m₁ then 0
      else
        embedSeriesRight (ω₂ ⟨a.val - m₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt ha) a.isLt⟩
                             ⟨b.val - m₁, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hb) b.isLt⟩)

/-- Total variables in a list of Skryabin summands. -/
def summandListVars {F : Type*} [Zero F] : List (SkryabinSummand F) → ℕ
  | [] => 0
  | s :: rest => s.varCount + summandListVars rest

/-- Concatenated height tuple for a list of Skryabin summands. -/
def summandListHeights {F : Type*} [Zero F] :
    (L : List (SkryabinSummand F)) → Fin (summandListVars L) → ℕ
  | [] => Fin.elim0
  | s :: rest => Fin.append s.heights (summandListHeights rest)

/-- Direct-sum `2`-form `ω' = ω^{(1)} + ... + ω^{(q)}` in disjoint variable blocks. -/
def summandListOmega2 {F : Type*} [CommRing F] (p : ℕ) :
    (L : List (SkryabinSummand F)) → Omega2 F (summandListVars L)
  | [] => 0
  | s :: rest => directSumOmega2 (s.omega2 p) (summandListOmega2 p rest)

/-- Nonempty Skryabin normal form `ω' = ω^{(1)} + ... + ω^{(q)}` (`q ≥ 1`). -/
structure SkryabinNormalForm (F : Type*) [Zero F] where
  summands : List (SkryabinSummand F)
  nonempty : summands ≠ []

def SkryabinNormalForm.totalVars {F : Type*} [Zero F] (nf : SkryabinNormalForm F) : ℕ :=
  summandListVars nf.summands

def SkryabinNormalForm.heights {F : Type*} [Zero F] (nf : SkryabinNormalForm F) :
    Fin nf.totalVars → ℕ :=
  summandListHeights nf.summands

def SkryabinNormalForm.omega2 {F : Type*} [CommRing F] (p : ℕ) (nf : SkryabinNormalForm F) :
    Omega2 F nf.totalVars :=
  summandListOmega2 p nf.summands

/-- Summand counts `(q₁, q₂, q₃)`. -/
def SkryabinNormalForm.q1 {F : Type*} [Zero F] (nf : SkryabinNormalForm F) : ℕ :=
  nf.summands.countP fun s => match s with | .typeI _ => true | _ => false

def SkryabinNormalForm.q2 {F : Type*} [Zero F] (nf : SkryabinNormalForm F) : ℕ :=
  nf.summands.countP fun s => match s with | .typeII _ => true | _ => false

def SkryabinNormalForm.q3 {F : Type*} [Zero F] (nf : SkryabinNormalForm F) : ℕ :=
  nf.summands.countP fun s => match s with | .typeIII _ => true | _ => false

/-! ### Explicit Closed-Form Weights for Theorem 3.1 (Subcases 3A & 3B) -/

/-- Subcase 3A strictly symplectic weight `u_α = p^{∑_{j<α} k_j + ∑_{j>α} l_j}`. -/
def weights3A_u (p : ℕ) {t : ℕ} (k l : Fin t → ℕ) (α : Fin t) : ℤ :=
  (p : ℤ) ^ ((∑ j : Fin t, if j.val < α.val then k j else 0) +
             (∑ j : Fin t, if α.val < j.val then l j else 0))

/-- Subcase 3A weight vector on a single Type I block (`w(x_α) = u_α, w(y_α) = -u_α`). -/
def TypeIBlock.weights3A (p : ℕ) (b : TypeIBlock) : Fin (b.n + b.n) → ℤ :=
  Fin.append (weights3A_u p b.k b.l) (fun α => -weights3A_u p b.k b.l α)

/-- Subcase 3A weight vector on a single Type II block (independent of Jordan index `β`). -/
def TypeIIBlock.weights3A {F : Type*} [Zero F] (p : ℕ) (b : TypeIIBlock F) :
    Fin (b.t * b.s + b.t * b.s) → ℤ :=
  let uFn : Fin (b.t * b.s) → ℤ := fun idx =>
    weights3A_u p b.k b.l ⟨idx.val / b.s, Nat.div_lt_of_lt_mul (Nat.mul_comm b.t b.s ▸ idx.isLt)⟩
  Fin.append uFn (fun idx => -uFn idx)

/-- Unbalanced Type III denominator `D_ν = p^{K_ν} - p^{L_ν} ∈ ℤ \ {0}`. -/
def TypeIIIBlock.denomD (p : ℕ) (b : TypeIIIBlock) : ℤ :=
  (p : ℤ) ^ (∑ i : Fin b.t, b.k i) - (p : ℤ) ^ (∑ i : Fin b.t, b.l i)

/-- Subcase 3B telescoping weight `u_β(c)` with `c̃ = c / D_ν`. -/
def TypeIIIBlock.weights3B_u (p : ℕ) (b : TypeIIIBlock) (cTilde : ℤ) (β : Fin b.t) : ℤ :=
  cTilde * ∑ j ∈ Finset.range b.t,
    (p : ℤ) ^ ((∑ r ∈ Finset.Icc 1 j, b.l (cycIdx b.ht (β.val + r))) +
               (∑ r ∈ Finset.Icc (j + 1) (b.t - 1), b.k (cycIdx b.ht (β.val + r)))) *
    (1 - (p : ℤ) ^ b.l (cycIdx b.ht (β.val + j + 1)))

/-- Subcase 3B complementary weight `v_β(c) = c - u_β(c)`. -/
def TypeIIIBlock.weights3B_v (p : ℕ) (b : TypeIIIBlock) (c cTilde : ℤ) (β : Fin b.t) : ℤ :=
  c - b.weights3B_u p cTilde β

/-- Subcase 3B full weight vector `(u_β(c), v_β(c))` on a single Type III block. -/
def TypeIIIBlock.weights3B (p : ℕ) (b : TypeIIIBlock) (c : ℤ) : Fin (b.t + b.t) → ℤ :=
  let cTilde := c / b.denomD p
  Fin.append (b.weights3B_u p cTilde) (b.weights3B_v p c cTilde)

/-- Minimal positive integer conformal weight `c_ν = |D_ν| / gcd(u(|D_ν|), v(|D_ν|))`. -/
def TypeIIIBlock.cMin (p : ℕ) (b : TypeIIIBlock) : ℕ :=
  let absD : ℕ := (b.denomD p).natAbs
  let wD := b.weights3B p (absD : ℤ)
  absD / weightGcd wD

/-- Global Type III conformal least common multiple `L_III = lcm_ν c_ν` (`1` if `q_3 = 0`). -/
def summandListLIII {F : Type*} [Zero F] (p : ℕ) : List (SkryabinSummand F) → ℕ
  | [] => 1
  | .typeIII b :: rest => Nat.lcm (b.cMin p) (summandListLIII p rest)
  | _ :: rest => summandListLIII p rest

def SkryabinNormalForm.L_III {F : Type*} [Zero F] (p : ℕ) (nf : SkryabinNormalForm F) : ℕ :=
  summandListLIII p nf.summands

/-- Global `lcm_ν |D_ν|` over all Type III blocks (used in Subcase 3B before `gcd` reduction). -/
def summandListLcmD {F : Type*} [Zero F] (p : ℕ) : List (SkryabinSummand F) → ℕ
  | [] => 1
  | .typeIII b :: rest => Nat.lcm (b.denomD p).natAbs (summandListLcmD p rest)
  | _ :: rest => summandListLcmD p rest

/-- Build the explicit Subcase 3A weight vector (first Type I or II block active, rest `0`). -/
def buildWeights3A {F : Type*} [Zero F] (p : ℕ) :
    (L : List (SkryabinSummand F)) → Fin (summandListVars L) → ℤ
  | [] => Fin.elim0
  | .typeI b :: _rest => Fin.append (b.weights3A p) (fun _ => 0)
  | .typeII b :: _rest => Fin.append (b.weights3A p) (fun _ => 0)
  | .typeIII b :: rest => Fin.append (fun _ : Fin (b.t + b.t) => (0 : ℤ)) (buildWeights3A p rest)

/-- Build the explicit Subcase 3B weight vector at conformal weight `c`. -/
def buildWeights3B {F : Type*} [Zero F] (p : ℕ) (c : ℤ) :
    (L : List (SkryabinSummand F)) → Fin (summandListVars L) → ℤ
  | [] => Fin.elim0
  | .typeIII b :: rest => Fin.append (b.weights3B p c) (buildWeights3B p c rest)
  | s :: rest => Fin.append (fun _ : Fin s.varCount => (0 : ℤ)) (buildWeights3B p c rest)

/-- Primitive reduction of an integer weight vector `w' = w / gcd(w)`. -/
def primitiveVec {m : ℕ} (w : Fin m → ℤ) : Fin m → ℤ :=
  fun i => w i / (weightGcd w : ℤ)

/-- Explicit Theorem 3.1 unreduced `(w; c)` across Subcase 3A (`q1 + q2 > 0`) and Subcase 3B (`q1 = q2 = 0`). -/
def thm31RawWeights {F : Type*} [Zero F] (p : ℕ) (nf : SkryabinNormalForm F) :
    (Fin nf.totalVars → ℤ) × ℤ :=
  if 0 < nf.q1 + nf.q2 then
    (buildWeights3A p nf.summands, 0)
  else
    let c := (summandListLcmD p nf.summands : ℤ)
    (buildWeights3B p c nf.summands, c)

/-- Explicit Theorem 3.1 primitive `(w'; c')` obtained by dividing `(w; c)` by `gcd(w)`. -/
def thm31PrimitiveWeights {F : Type*} [Zero F] (p : ℕ) (nf : SkryabinNormalForm F) :
    (Fin nf.totalVars → ℤ) × ℤ :=
  let raw := thm31RawWeights p nf
  let g := (weightGcd raw.1 : ℤ)
  (fun i => raw.1 i / g, raw.2 / g)

/-! ### Non-`h_1` Cartan Normal Forms and Explicit Primitive Weights (Section 2, Theorem 2.4) -/

/-- Contact normal `1`-form `ω_{K, I} = dx_{i_0} + ∑_{k=1}^r x_{i_k} dx_{i'_k}` for a partition `I`. -/
def contactNormalOmega1 (F : Type*) [CommRing F] {r : ℕ}
    (i0 : Fin (2 * r + 1)) (p1 p2 : Fin r → Fin (2 * r + 1)) : Omega1 F (2 * r + 1) :=
  dxForm i0 + ∑ k : Fin r, fun j =>
    if j = p2 k then dpSeriesVar (p1 k) else 0

/-- Primitive Contact weights: `w(i_0) = 2`, all other indices `1` (`c = 2`, `gcd = 1`). -/
def contactPrimitiveWeights {r : ℕ} (i0 : Fin (2 * r + 1)) : Fin (2 * r + 1) → ℤ :=
  fun j => if j = i0 then 2 else 1

/-- Special Tyurin–Wilson Orbit 1 volume factor `1` (`ω_S = dx_1 ∧ ... ∧ dx_m`). -/
def specialOrbit1Factor (F : Type*) [CommRing F] (m : ℕ) : DPSeries F m :=
  dpSeriesOne

/-- Special Tyurin–Wilson Orbit 2 volume factor `1 - x^{(δ_n)}`. -/
def specialOrbit2Factor (F : Type*) [CommRing F] (p : ℕ) {m : ℕ} (n : Fin m → ℕ) : DPSeries F m :=
  dpSeriesOne - dpSeriesMonomial (dpTopIndex p n)

/-- Special Tyurin–Wilson Orbit 3 volume factor `exp(x_i)`. -/
def specialOrbit3Factor (F : Type*) [CommRing F] {m : ℕ} (i : Fin m) : DPSeries F m :=
  dpExp i

/-- Explicit primitive weights for the three Tyurin–Wilson Special orbits (`m ≥ 3`). -/
def specialOrbit1Weights (m : ℕ) : Fin m → ℤ :=
  fun _ => 1

def specialOrbit2RawWeights (p : ℕ) {m : ℕ} (hm : 2 ≤ m) (n : Fin m → ℕ) : Fin m → ℤ :=
  fun j =>
    if j.val = 0 then (p ^ (n ⟨1, hm⟩) : ℤ) - 1
    else if j.val = 1 then 1 - (p ^ (n ⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm⟩) : ℤ)
    else 0

def specialOrbit2Weights (p : ℕ) {m : ℕ} (hm : 2 ≤ m) (n : Fin m → ℕ) : Fin m → ℤ :=
  primitiveVec (specialOrbit2RawWeights p hm n)

def specialOrbit3Weights {m : ℕ} (j k : Fin m) : Fin m → ℤ :=
  fun l => if l = j then 1 else if l = k then -1 else 0

/-- Second-kind Hamiltonian `2`-form `ω_{H,i,I} = d(exp(x_i) ∑_k x_{i_k} dx_{i'_k})`. -/
def ham2NormalOmega2 (F : Type*) [CommRing F] {r : ℕ}
    (i0 : Fin (2 * r)) (p1 p2 : Fin r → Fin (2 * r)) : Omega2 F (2 * r) :=
  extD1 fun j =>
    dpSeriesMul (dpExp i0)
      (∑ k : Fin r, if j = p2 k then dpSeriesVar (p1 k) else 0)

/-- Primitive weights for `ω_{H,i,I}` (`w_i = 0, w_{j_0} = 1`, `(1, 0)` on all other pairs). -/
def ham2PrimitiveWeights {r : ℕ} (i0 : Fin (2 * r)) (p1 p2 : Fin r → Fin (2 * r)) :
    Fin (2 * r) → ℤ :=
  fun a =>
    if a = i0 then 0
    else if ∃ k : Fin r, (p1 k = i0 ∧ p2 k = a) ∨ (p2 k = i0 ∧ p1 k = a) then 1
    else if ∃ k : Fin r, p1 k = a then 1
    else 0

/-! ### Concrete Showcase Data (Section 6: Examples 6.1, 6.2, 6.3) -/

/-- Example 6.1 block: Pure Type III, `m = 2, n = (2, 1), p = 5`. -/
def ex61TypeIIIBlock : TypeIIIBlock where
  t := 1
  ht := Nat.one_pos
  k := fun _ => 2
  l := fun _ => 1
  hk := fun _ => Nat.succ_pos 1
  hl := fun _ => Nat.one_pos
  unbalanced := fun h =>
    Nat.succ_ne_self 1 ((Fin.sum_univ_one (fun _ : Fin 1 => (2 : ℕ))).symm.trans
      (h.trans (Fin.sum_univ_one (fun _ : Fin 1 => (1 : ℕ)))))

/-- Example 6.2 block: Self-dual Type II, `m = 2, n = (1, 1), p = 5`, `λ = 2`. -/
def ex62TypeIIBlock (F : Type*) [CommRing F] (h2 : (2 : F) ≠ 0) : TypeIIBlock F where
  t := 1
  ht := Nat.one_pos
  s := 1
  hs := Nat.one_pos
  k := fun _ => 1
  l := fun _ => 1
  hk := fun _ => Nat.one_pos
  hl := fun _ => Nat.one_pos
  balanced := rfl
  lam := 2
  hlam := h2

/-- Example 6.3 `2`-form: two identical equal-height Type II blocks on `O(4; (1,1,1,1))`, `p = 5`.
Variables `(0, 1, 2, 3)` represent `(x_1, y_1, x_2, y_2)`. -/
def ex63Omega2 (F : Type*) [CommRing F] : Omega2 F 4 :=
  let n : Fin 4 → ℕ := fun _ => 1
  wedge1 (dxForm (0 : Fin 4)) (dxForm 1) +
  wedge1 (dxForm (2 : Fin 4)) (dxForm 3) +
  wedge1 (cohomGen1 5 n 0) (cohomGen1 5 n 1) +
  wedge1 (cohomGen1 5 n 2) (cohomGen1 5 n 3)

/-- Example 6.3 linear symplectic transvection `ψ_0(g): x_1 ↦ x_1 + x_2, y_2 ↦ y_2 - y_1`. -/
def ex63Transvection (F : Type*) [CommRing F] : Fin 4 → DPSeries F 4 :=
  ![dpSeriesVar (0 : Fin 4) + dpSeriesVar 2,
    dpSeriesVar (1 : Fin 4),
    dpSeriesVar (2 : Fin 4),
    dpSeriesVar (3 : Fin 4) - dpSeriesVar 1]

end PremetStrade

end
