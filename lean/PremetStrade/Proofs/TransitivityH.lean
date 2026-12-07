/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import PremetStrade.Defs.DividedPower
public import PremetStrade.Defs.SkryabinForms
public import PremetStrade.Defs.ExternalInputs
public import PremetStrade.Proofs.DividedPowerBasics
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace PremetStrade

open Lane2

/-! ### Matrix Multiplication and Neumann Inverse over `O(m; n)` -/

def dpMatMul {F : Type*} [CommRing F] {m : ℕ}
    (M N : Matrix (Fin m) (Fin m) (DPSeries F m)) : Matrix (Fin m) (Fin m) (DPSeries F m) :=
  fun i j => ∑ k : Fin m, dpSeriesMul (M i k) (N k j)

def dpMatOne {F : Type*} [CommRing F] (m : ℕ) : Matrix (Fin m) (Fin m) (DPSeries F m) :=
  fun i j => if i = j then dpSeriesOne else 0

def dpMatPow {F : Type*} [CommRing F] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (DPSeries F m)) : ℕ → Matrix (Fin m) (Fin m) (DPSeries F m)
  | 0 => dpMatOne m
  | k + 1 => dpMatMul (dpMatPow M k) M

private lemma dpMatMul_one_left {F : Type*} [CommRing F] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (DPSeries F m)) : dpMatMul (dpMatOne m) M = M := by
  ext i j α
  unfold dpMatMul dpMatOne
  rw [Finset.sum_eq_single i]
  · simp [dpSeriesMul_one_left]
  · intro k _ hki; simp [Ne.symm hki, dpSeriesMul_zero_l]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma dpMatMul_one_right {F : Type*} [CommRing F] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) (DPSeries F m)) : dpMatMul M (dpMatOne m) = M := by
  ext i j α
  unfold dpMatMul dpMatOne
  rw [Finset.sum_eq_single j]
  · simp [dpSeriesMul_one_right]
  · intro k _ hkj; simp [hkj, dpSeriesMul_zero_r]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma dpMatMul_add_left {F : Type*} [CommRing F] {m : ℕ}
    (A B C : Matrix (Fin m) (Fin m) (DPSeries F m)) :
    dpMatMul (fun i j => A i j + B i j) C = fun i j => dpMatMul A C i j + dpMatMul B C i j := by
  ext i j α; unfold dpMatMul
  simp_rw [dpSeriesMul_add_left, Finset.sum_add_distrib]

private lemma dpMatMul_sub_right {F : Type*} [CommRing F] {m : ℕ}
    (A B C : Matrix (Fin m) (Fin m) (DPSeries F m)) :
    dpMatMul A (fun i j => B i j - C i j) = fun i j => dpMatMul A B i j - dpMatMul A C i j := by
  ext i j α; unfold dpMatMul
  simp_rw [dpSeriesMul_sub_right, Finset.sum_sub_distrib]

private lemma dpMatMul_assoc {F : Type*} [CommRing F] {m : ℕ}
    (A B C : Matrix (Fin m) (Fin m) (DPSeries F m)) :
    dpMatMul (dpMatMul A B) C = dpMatMul A (dpMatMul B C) := by
  ext i j α
  unfold dpMatMul
  simp_rw [dpSeriesMul_sum_left, dpSeriesMul_sum_right]
  have h1 : (∑ k : Fin m, ∑ l : Fin m, dpSeriesMul (dpSeriesMul (A i l) (B l k)) (C k j)) =
      ∑ l : Fin m, ∑ k : Fin m, dpSeriesMul (A i l) (dpSeriesMul (B l k) (C k j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => dpSeriesMul_assoc _ _ _
  exact congrFun h1 α

private lemma dpMatMul_sum_left {F : Type*} [CommRing F] {m : ℕ} {ι : Type*}
    (s : Finset ι) (A : ι → Matrix (Fin m) (Fin m) (DPSeries F m))
    (B : Matrix (Fin m) (Fin m) (DPSeries F m)) :
    dpMatMul (fun i j => ∑ r ∈ s, A r i j) B = fun i j => ∑ r ∈ s, dpMatMul (A r) B i j := by
  ext i j α
  unfold dpMatMul
  have h1 : (∑ k : Fin m, dpSeriesMul (∑ r ∈ s, A r i k) (B k j)) =
      ∑ r ∈ s, ∑ k : Fin m, dpSeriesMul (A r i k) (B k j) := by
    simp_rw [dpSeriesMul_sum_left]
    exact Finset.sum_comm
  exact congrFun h1 α

private lemma dpMatPow_isTruncated {F : Type*} [CommRing F] {p m : ℕ} [CharP F p] (hp : Nat.Prime p)
    {n : Fin m → ℕ} {M : Matrix (Fin m) (Fin m) (DPSeries F m)}
    (hM : ∀ i j, IsTruncated p n (M i j)) (k : ℕ) :
    ∀ i j, IsTruncated p n (dpMatPow M k i j) := by
  induction k with
  | zero =>
    intro i j α hne r
    by_cases hij : i = j
    · subst hij
      have hα : α = 0 := by by_contra h; exact hne (by simp [dpMatPow, dpMatOne, dpSeriesOne, h])
      rw [hα]; exact pow_pos hp.pos (n r)
    · exfalso; exact hne (by simp [dpMatPow, dpMatOne, hij])
  | succ k ih =>
    intro i j α hne r
    unfold dpMatPow dpMatMul at hne
    have hex : ∃ s : Fin m, dpSeriesMul (dpMatPow M k i s) (M s j) α ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (by simp [Finset.sum_apply, Finset.sum_eq_zero (fun s _ => hall s)])
    rcases hex with ⟨s, hs⟩
    exact dpSeriesMul_isTruncated hp (ih i s) (hM s j) α hs r

private lemma dpMatPow_inFiltration {F : Type*} [CommRing F] {m : ℕ}
    {M : Matrix (Fin m) (Fin m) (DPSeries F m)}
    (hM : ∀ i j, InMaxIdeal (M i j)) (k : ℕ) :
    ∀ i j, InFiltration k (dpMatPow M k i j) := by
  induction k with
  | zero => intro i j α h; omega
  | succ k ih =>
    intro i j α hlt
    unfold dpMatPow dpMatMul
    simp only [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro s _
    exact dpSeriesMul_inFiltration (ih i s) (hM s j) α hlt

/-- Every truncated matrix `ω` with invertible constant term `A = ω(0)` has a truncated left inverse `S`
satisfying `dpMatMul S ω = dpMatOne` and `S i j 0 = A⁻¹ i j`. -/
lemma dpMat_left_inv {F : Type*} [Field F] {p m : ℕ} [CharP F p] (hp : Nat.Prime p)
    {n : Fin m → ℕ} {ω : Omega2 F m}
    (hTr : IsTruncated2 p n ω) (hDet : IsUnit (constMatrix2 ω).det) :
    ∃ S : Matrix (Fin m) (Fin m) (DPSeries F m),
      (∀ i j, IsTruncated p n (S i j)) ∧
      dpMatMul S ω = dpMatOne m ∧
      (∀ i j, S i j 0 = (constMatrix2 ω)⁻¹ i j) := by
  let A := constMatrix2 ω
  let Ainv : Matrix (Fin m) (Fin m) F := A⁻¹
  have hAinv_mul : Ainv * A = 1 := Matrix.nonsing_inv_mul A hDet
  let AinvDP : Matrix (Fin m) (Fin m) (DPSeries F m) := fun i j α => Ainv i j * dpSeriesOne α
  let Q : Matrix (Fin m) (Fin m) (DPSeries F m) :=
    fun i j => dpMatOne m i j - dpMatMul AinvDP ω i j
  have hAinvDP_tr : ∀ i j, IsTruncated p n (AinvDP i j) := by
    intro i j α hne r
    have hα : α = 0 := by by_contra h; exact hne (by simp [AinvDP, dpSeriesOne, h])
    rw [hα]; exact pow_pos hp.pos (n r)
  have hQ_tr : ∀ i j, IsTruncated p n (Q i j) := by
    intro i j α hne r
    by_cases hα : α = 0
    · rw [hα]; exact pow_pos hp.pos (n r)
    · have hmul_ne : dpMatMul AinvDP ω i j α ≠ 0 := by
        intro h0; apply hne
        have hone0 : dpMatOne (F := F) m i j α = 0 := by
          unfold dpMatOne; split_ifs <;> simp [dpSeriesOne, hα]
        show dpMatOne m i j α - dpMatMul AinvDP ω i j α = 0
        rw [hone0, h0, sub_zero]
      have hex : ∃ s : Fin m, dpSeriesMul (AinvDP i s) (ω s j) α ≠ 0 := by
        by_contra hall; push Not at hall
        exact hmul_ne (by simp [dpMatMul, Finset.sum_apply, Finset.sum_eq_zero (fun s _ => hall s)])
      rcases hex with ⟨s, hs⟩
      exact dpSeriesMul_isTruncated hp (hAinvDP_tr i s) (hTr s j) α hs r
  have hQ_max : ∀ i j, InMaxIdeal (Q i j) := by
    intro i j α hlt
    have hα0 : α = 0 := by
      ext r; unfold dpTotalDeg at hlt
      have hle : α r ≤ ∑ s : Fin m, α s := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
      have h0 : α r = 0 := by omega
      exact h0
    subst hα0
    have hmul0 : dpMatMul AinvDP ω i j 0 = (Ainv * A) i j := by
      unfold dpMatMul
      simp only [Finset.sum_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      have h1 : AinvDP i s = fun β => Ainv i s * dpSeriesOne β := rfl
      rw [h1, dpSeriesMul_smul_left, dpSeriesMul_one_left]
      rfl
    show dpMatOne m i j 0 - dpMatMul AinvDP ω i j 0 = 0
    rw [hmul0, hAinv_mul]
    by_cases hij : i = j <;> simp [dpMatOne, dpSeriesOne, Matrix.one_apply, hij]
  set N := dpMaxDeg p n
  let P : Matrix (Fin m) (Fin m) (DPSeries F m) := fun i j => ∑ k ∈ Finset.range (N + 1), dpMatPow Q k i j
  let S : Matrix (Fin m) (Fin m) (DPSeries F m) := dpMatMul P AinvDP
  have hP_tr : ∀ i j, IsTruncated p n (P i j) := by
    intro i j α hne r
    have hex : ∃ k ∈ Finset.range (N + 1), dpMatPow Q k i j α ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (by simp [P, Finset.sum_apply, Finset.sum_eq_zero hall])
    rcases hex with ⟨k, _, hk⟩
    exact dpMatPow_isTruncated hp hQ_tr k i j α hk r
  have hS_tr : ∀ i j, IsTruncated p n (S i j) := by
    intro i j α hne r
    have hex : ∃ s : Fin m, dpSeriesMul (P i s) (AinvDP s j) α ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (by simp [S, dpMatMul, Finset.sum_apply, Finset.sum_eq_zero (fun s _ => hall s)])
    rcases hex with ⟨s, hs⟩
    exact dpSeriesMul_isTruncated hp (hP_tr i s) (hAinvDP_tr s j) α hs r
  have hnil : dpMatPow Q (N + 1) = fun _ _ => 0 := by
    ext i j α
    exact congrFun (isTruncated_inFiltration_gt_maxDeg
      (dpMatPow_isTruncated hp hQ_tr (N + 1) i j) (dpMatPow_inFiltration hQ_max (N + 1) i j)) α
  have hPQ : dpMatMul P (dpMatMul AinvDP ω) = dpMatOne m := by
    have hrew : dpMatMul AinvDP ω = fun i j => dpMatOne m i j - Q i j := by
      ext i j α; simp [Q]
    rw [hrew, dpMatMul_sub_right, dpMatMul_one_right, dpMatMul_sum_left]
    ext i j α
    show (∑ k ∈ Finset.range (N + 1), dpMatPow Q k i j) α -
        (∑ k ∈ Finset.range (N + 1), dpMatPow Q (k + 1) i j) α = dpMatOne m i j α
    simp only [Finset.sum_apply]
    rw [Finset.sum_range_succ', Finset.sum_range_succ, hnil]
    simp [dpMatPow]
  refine ⟨S, hS_tr, ?_, ?_⟩
  · exact (dpMatMul_assoc P AinvDP (ω : Matrix (Fin m) (Fin m) (DPSeries F m))).trans hPQ
  · intro i j
    have hP0 : ∀ a b, P a b 0 = if a = b then 1 else 0 := by
      intro a b
      simp only [P, Finset.sum_apply]
      rw [Finset.sum_eq_single 0]
      · by_cases hab : a = b <;> simp [dpMatPow, dpMatOne, dpSeriesOne, hab]
      · intro k _ hk0
        exact dpMatPow_inFiltration hQ_max k a b 0 (by simp [dpTotalDeg]; omega)
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) h0
    unfold S dpMatMul
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single i]
    · have h1 : AinvDP i j = fun β => Ainv i j * dpSeriesOne β := rfl
      rw [h1, dpSeriesMul_smul_right, dpSeriesMul_one_right]
      show Ainv i j * P i i 0 = Ainv i j
      rw [hP0 i i, ite_eq_left_of_eq_true _ _ (eq_true rfl), mul_one]
    · intro s _ hsi
      have h1 : AinvDP s j = fun β => Ainv s j * dpSeriesOne β := rfl
      rw [h1, dpSeriesMul_smul_right, dpSeriesMul_one_right]
      show Ainv s j * P i s 0 = 0
      rw [hP0 i s, ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm hsi)), mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi

/-! ### Darboux-Free 3-Bracket Transitivity for Both `h_1` and `h_2` -/

private lemma dpSeriesMul_const0 {F : Type*} [CommRing F] {m : ℕ} (f g : DPSeries F m) :
    dpSeriesMul f g 0 = f 0 * g 0 := by
  unfold dpSeriesMul
  have hbox : dpBoxLe (0 : Fin m → ℕ) = {0} := by
    ext α; simp only [mem_dpBoxLe, Finset.mem_singleton, Pi.zero_apply, Nat.le_zero]
    exact ⟨fun h => funext h, fun h i => by rw [h]; rfl⟩
  have hz : (fun _ : Fin m => (0 : ℕ)) = 0 := rfl
  rw [hbox, Finset.sum_singleton]
  simp [hz]

private lemma dpDerivApply_const0 {F : Type*} [CommRing F] {m : ℕ} (D : DPDeriv F m) (f : DPSeries F m) :
    dpDerivApply D f 0 = ∑ j : Fin m, D j 0 * f (dpUnitVec j) := by
  unfold dpDerivApply
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dpSeriesMul_const0]
  rfl

private lemma dpDerivApply_lin1 {F : Type*} [CommRing F] {m : ℕ} (D : DPDeriv F m) (f : DPSeries F m)
    (hD0 : ∀ j, D j 0 = 0) (_hf0 : f 0 = 0) (s : Fin m) :
    dpDerivApply D f (dpUnitVec s) = ∑ j : Fin m, D j (dpUnitVec s) * f (dpUnitVec j) := by
  unfold dpDerivApply
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold dpSeriesMul
  have hbox : dpBoxLe (dpUnitVec s) = {0, dpUnitVec s} := by
    ext α; simp only [mem_dpBoxLe, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hle
      by_cases hs : α s = 0
      · left; ext k; by_cases hks : k = s
        · subst hks; exact hs
        · have := hle k; simp [dpUnitVec, hks] at this; exact this
      · right; ext k; by_cases hks : k = s
        · subst hks; have := hle k; simp [dpUnitVec] at this ⊢; omega
        · have := hle k; simp [dpUnitVec, hks] at this ⊢; exact this
    · rintro (rfl | rfl) i
      · exact Nat.zero_le _
      · exact le_refl _
  have hne : (0 : Fin m → ℕ) ≠ dpUnitVec s := by
    intro h; have := congrFun h s; simp [dpUnitVec] at this
  rw [hbox, Finset.sum_pair hne, hD0 j, zero_mul, zero_mul, zero_add]
  have hsub : (fun i => dpUnitVec s i - dpUnitVec s i) = 0 := by ext i; exact Nat.sub_self _
  have hprod : (∏ i : Fin m, ((dpUnitVec s i).choose (dpUnitVec s i) : F)) = 1 := by
    apply Finset.prod_eq_one; intro i _; simp
  rw [hsub, hprod, mul_one]
  rfl

private lemma inDerivedSubalg_add {F : Type*} [CommRing F] {m : ℕ} {S : DPDeriv F m → Prop}
    {D₁ D₂ : DPDeriv F m} (h1 : InDerivedSubalg S D₁) (h2 : InDerivedSubalg S D₂) :
    InDerivedSubalg S (D₁ + D₂) := by
  rcases h1 with ⟨k₁, A₁, B₁, hAB₁, rfl⟩
  rcases h2 with ⟨k₂, A₂, B₂, hAB₂, rfl⟩
  refine ⟨k₁ + k₂, Fin.append A₁ A₂, Fin.append B₁ B₂, ?_, ?_⟩
  · intro r; exact Fin.addCases (fun i => by simpa using hAB₁ i) (fun j => by simpa using hAB₂ j) r
  · funext j; show (∑ r : Fin k₁, dpDerivBracket (A₁ r) (B₁ r) j) +
        (∑ r : Fin k₂, dpDerivBracket (A₂ r) (B₂ r) j) = _
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by simp
    · refine Finset.sum_congr rfl fun i _ => by simp

private lemma inDerivedSubalg_smul {F : Type*} [CommRing F] {m : ℕ} {S : DPDeriv F m → Prop}
    (hSmul : ∀ (c : F) (D : DPDeriv F m), S D → S (fun j α => c * D j α))
    (c : F) {D : DPDeriv F m} (hD : InDerivedSubalg S D) :
    InDerivedSubalg S (fun j α => c * D j α) := by
  rcases hD with ⟨k, A, B, hAB, rfl⟩
  refine ⟨k, fun r j α => c * A r j α, B, fun r => ⟨hSmul c _ (hAB r).1, (hAB r).2⟩, ?_⟩
  funext j; ext α
  simp only [Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold dpDerivBracket dpDerivApply
  simp only [Pi.sub_apply, Finset.sum_apply, dpSeriesMul_smul_left, dpPartial_smul,
    dpSeriesMul_smul_right]
  simp_rw [← Finset.mul_sum]
  ring

private lemma inDerivedSubalg_single {F : Type*} [CommRing F] {m : ℕ} {S : DPDeriv F m → Prop}
    {A B : DPDeriv F m} (hA : S A) (hB : S B) :
    InDerivedSubalg S (dpDerivBracket A B) :=
  ⟨1, fun _ => A, fun _ => B, fun _ => ⟨hA, hB⟩, by funext j; simp⟩

private lemma inDerivedSubalg_sum {F : Type*} [CommRing F] {m : ℕ} {S : DPDeriv F m → Prop}
    {ι : Type*} (s : Finset ι) (f : ι → DPDeriv F m) (hf : ∀ x ∈ s, InDerivedSubalg S (f x)) :
    InDerivedSubalg S (fun j => ∑ x ∈ s, f x j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, Fin.elim0, Fin.elim0, fun r => r.elim0, ?_⟩
    funext j; simp
  | insert a s ha ih =>
    have h1 := inDerivedSubalg_add (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have heq : (f a + fun j => ∑ x ∈ s, f x j) = fun j => ∑ x ∈ insert a s, f x j := by
      funext j; simp [Finset.sum_insert ha]
    rwa [heq] at h1

/-- Unified Darboux-free `H^{(2)}` transitivity theorem covering BOTH `h_1` and `h_2`. -/
lemma ham_transitivity_from_lifts {F : Type*} [Field F] {p m : ℕ} [CharP F p] (hp3 : 3 < p)
    (H : DPDeriv F m → Prop)
    (hH_smul : ∀ (c : F) (D : DPDeriv F m), H D → H (fun j α => c * D j α))
    (A : Matrix (Fin m) (Fin m) F) (hA_skew : A.transpose = -A) (hA_det : IsUnit A.det)
    (D1 D2 : Fin m → DPDeriv F m)
    (hD1_mem : ∀ a, H (D1 a)) (hD2_mem : ∀ a, H (D2 a))
    (hD1_0 : ∀ a k, D1 a k 0 = A⁻¹ a k)
    (hD2_0 : ∀ a k, D2 a k 0 = 0)
    (hD2_1 : ∀ a k s, D2 a k (dpUnitVec s) = if s = a then A⁻¹ a k else 0) :
    IsTransitiveSubalg (InDerivedSubalg (InDerivedSubalg H)) := by
  have hAinv_mul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA_det
  have hAinv_skew : A⁻¹.transpose = -A⁻¹ := by
    have hmul : (-A⁻¹.transpose) * A = 1 := by
      calc (-A⁻¹.transpose) * A = A⁻¹.transpose * (-A) := by simp
        _ = A⁻¹.transpose * A.transpose := by rw [hA_skew]
        _ = (A * A⁻¹).transpose := (Matrix.transpose_mul A A⁻¹).symm
        _ = 1 := by rw [hAinv_mul, Matrix.transpose_one]
    have heq : -A⁻¹.transpose = A⁻¹ := by
      calc -A⁻¹.transpose = (-A⁻¹.transpose) * (A * A⁻¹) := by rw [hAinv_mul, Matrix.mul_one]
        _ = ((-A⁻¹.transpose) * A) * A⁻¹ := (Matrix.mul_assoc _ _ _).symm
        _ = A⁻¹ := by rw [hmul, Matrix.one_mul]
    exact neg_eq_iff_eq_neg.mp heq
  have h2ne : (2 : F) ≠ 0 := by
    intro h2z
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h2z)
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  have hAinv_diag : ∀ a : Fin m, A⁻¹ a a = 0 := by
    intro a
    have h := congrFun (congrFun hAinv_skew a) a
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    have h2 : (2 : F) * A⁻¹ a a = 0 := by
      rw [← one_add_one_eq_two, add_mul, one_mul]; exact add_eq_zero_iff_eq_neg.mpr h
    exact (mul_eq_zero.mp h2).resolve_left h2ne
  have hex_b : ∀ a : Fin m, ∃ b : Fin m, A⁻¹ a b ≠ 0 := by
    intro a
    by_contra hall; push Not at hall
    have hmul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hA_det
    have haa := congrFun (congrFun hmul a) a
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at haa
    have hz : (∑ b : Fin m, A⁻¹ a b * A b a) = 0 :=
      Finset.sum_eq_zero fun b _ => by simp [hall b]
    rw [hz] at haa
    exact zero_ne_one haa
  choose partner hpartner using hex_b
  have hRow : ∀ a : Fin m, ∃ E : DPDeriv F m,
      InDerivedSubalg (InDerivedSubalg H) E ∧ ∀ k : Fin m, E k 0 = A⁻¹ a k := by
    intro a
    set b := partner a
    set c := A⁻¹ a b
    have hc : c ≠ 0 := hpartner a
    have hba : A⁻¹ b a = -c := by
      have := congrFun (congrFun hAinv_skew a) b
      simpa [Matrix.transpose_apply, Matrix.neg_apply, c] using this
    let P := dpDerivBracket (D2 a) (D2 b)
    let Q := dpDerivBracket (D2 a) (D1 b)
    let R := dpDerivBracket P Q
    have hP_mem : InDerivedSubalg H P := inDerivedSubalg_single (hD2_mem a) (hD2_mem b)
    have hQ_mem : InDerivedSubalg H Q := inDerivedSubalg_single (hD2_mem a) (hD1_mem b)
    have hR_mem : InDerivedSubalg (InDerivedSubalg H) R := inDerivedSubalg_single hP_mem hQ_mem
    have hP0 : ∀ k, P k 0 = 0 := by
      intro k; unfold P dpDerivBracket
      show dpDerivApply (D2 a) (D2 b k) 0 - dpDerivApply (D2 b) (D2 a k) 0 = 0
      rw [dpDerivApply_const0, dpDerivApply_const0]
      simp [hD2_0]
    have hP1 : ∀ k s, P k (dpUnitVec s) =
        c * (if s = a then A⁻¹ b k else 0) + c * (if s = b then A⁻¹ a k else 0) := by
      intro k s; unfold P dpDerivBracket
      show dpDerivApply (D2 a) (D2 b k) (dpUnitVec s) - dpDerivApply (D2 b) (D2 a k) (dpUnitVec s) = _
      rw [dpDerivApply_lin1 _ _ (hD2_0 a) (hD2_0 b k) s,
          dpDerivApply_lin1 _ _ (hD2_0 b) (hD2_0 a k) s]
      simp_rw [hD2_1]
      rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
      · simp only [↓reduceIte, hba, c]
        split_ifs <;> ring
      · intro r _ hra; simp [hra]
      · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro r _ hrb; simp [hrb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    have hQ0 : ∀ k, Q k 0 = c * A⁻¹ a k := by
      intro k; unfold Q dpDerivBracket
      show dpDerivApply (D2 a) (D1 b k) 0 - dpDerivApply (D1 b) (D2 a k) 0 = _
      rw [dpDerivApply_const0, dpDerivApply_const0]
      simp_rw [hD2_0, zero_mul, Finset.sum_const_zero, zero_sub, hD1_0, hD2_1]
      rw [Finset.sum_eq_single a]
      · simp [hba]
      · intro r _ hra; simp [hra]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hR0 : ∀ k, R k 0 = -(c ^ 3) * A⁻¹ a k := by
      intro k; unfold R dpDerivBracket
      show dpDerivApply P (Q k) 0 - dpDerivApply Q (P k) 0 = _
      rw [dpDerivApply_const0, dpDerivApply_const0]
      simp_rw [hP0, zero_mul, Finset.sum_const_zero, zero_sub, hQ0, hP1]
      have hsplit : (∑ r : Fin m, c * A⁻¹ a r * (c * (if r = a then A⁻¹ b k else 0) +
          c * (if r = b then A⁻¹ a k else 0))) =
          (∑ r : Fin m, c * A⁻¹ a r * (c * (if r = a then A⁻¹ b k else 0))) +
          (∑ r : Fin m, c * A⁻¹ a r * (c * (if r = b then A⁻¹ a k else 0))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hsplit, Finset.sum_eq_single a, Finset.sum_eq_single b]
      · simp only [↓reduceIte, hAinv_diag a, mul_zero, zero_mul, zero_add, c]
        ring
      · intro r _ hrb; simp [hrb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro r _ hra; simp [hra]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hH1_smul : ∀ (lam : F) (D : DPDeriv F m), InDerivedSubalg H D →
        InDerivedSubalg H (fun j α => lam * D j α) := inDerivedSubalg_smul hH_smul
    refine ⟨fun j α => (-(c ^ 3))⁻¹ * R j α, inDerivedSubalg_smul hH1_smul _ hR_mem, fun k => ?_⟩
    dsimp only
    rw [hR0 k, ← mul_assoc, inv_mul_cancel₀ (neg_ne_zero.mpr (pow_ne_zero 3 hc)), one_mul]
  choose E hE_mem hE_0 using hRow
  have hH1_smul : ∀ (lam : F) (D : DPDeriv F m), InDerivedSubalg H D →
      InDerivedSubalg H (fun j α => lam * D j α) := inDerivedSubalg_smul hH_smul
  intro j
  refine ⟨fun k => ∑ a : Fin m, (fun α => A j a * E a k α), ?_, ?_⟩
  · exact inDerivedSubalg_sum Finset.univ (fun a k α => A j a * E a k α)
      fun a _ => inDerivedSubalg_smul hH1_smul (A j a) (hE_mem a)
  · intro i
    simp only [Finset.sum_apply, hE_0]
    have hmul := congrFun (congrFun hAinv_mul j) i
    simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
    by_cases hij : i = j
    · subst hij; simpa using hmul
    · simpa [hij, Ne.symm hij] using hmul

private lemma dpPartial_monomial_var {F : Type*} [CommRing F] {m : ℕ} (r a : Fin m) :
    dpPartial r (dpSeriesVar (F := F) a) = if r = a then dpSeriesOne else 0 := by
  ext α; unfold dpPartial dpSeriesVar dpSeriesMonomial dpSeriesOne
  by_cases hra : r = a
  · subst hra; simp only [↓reduceIte]
    have hiff : Function.update α r (α r + 1) = dpUnitVec r ↔ α = 0 := by
      constructor
      · intro h; ext k; have hk := congrFun h k
        by_cases hkr : k = r
        · subst hkr; simp [dpUnitVec] at hk; exact hk
        · simpa [dpUnitVec, hkr] using hk
      · intro h; subst h; ext k; by_cases hkr : k = r <;> simp [dpUnitVec, hkr]
    by_cases hα : α = 0
    · subst hα; simp [dpUnitVec]
    · simp [hα, mt hiff.mp hα]
  · simp only [hra, ↓reduceIte, Pi.zero_apply]
    have hne : Function.update α r (α r + 1) ≠ dpUnitVec a := by
      intro h; have := congrFun h r; simp [dpUnitVec, hra] at this
    simp [hne]

private lemma dpPartial_quad {F : Type*} [CommRing F] {m : ℕ} (r a : Fin m) :
    dpPartial r (dpSeriesMonomial (F := F) (dpPureVec a 2)) =
      if r = a then dpSeriesVar a else 0 := by
  ext α; unfold dpPartial dpSeriesVar dpSeriesMonomial
  by_cases hra : r = a
  · subst hra; simp only [↓reduceIte]
    have hiff : Function.update α r (α r + 1) = dpPureVec r 2 ↔ α = dpUnitVec r := by
      constructor
      · intro h; ext k; have hk := congrFun h k
        by_cases hkr : k = r
        · subst hkr; simp [dpPureVec, dpUnitVec] at hk ⊢; omega
        · simpa [dpPureVec, dpUnitVec, hkr] using hk
      · intro h; subst h; ext k; by_cases hkr : k = r <;> simp [dpPureVec, dpUnitVec, hkr]
    by_cases hα : α = dpUnitVec r
    · subst hα; simp [dpPureVec, dpUnitVec]
    · simp [hα, mt hiff.mp hα]
  · simp only [hra, ↓reduceIte, Pi.zero_apply]
    have hne : Function.update α r (α r + 1) ≠ dpPureVec a 2 := by
      intro h; have := congrFun h r; simp [dpPureVec, hra] at this
    simp [hne]

private lemma dpSeriesMul_var_lin1 {F : Type*} [CommRing F] {m : ℕ} (a : Fin m) (f : DPSeries F m) (s : Fin m) :
    dpSeriesMul (dpSeriesVar a) f (dpUnitVec s) = if s = a then f 0 else 0 := by
  unfold dpSeriesMul dpSeriesVar dpSeriesMonomial
  have hbox : dpBoxLe (dpUnitVec s) = {0, dpUnitVec s} := by
    ext α; simp only [mem_dpBoxLe, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hle
      by_cases hs : α s = 0
      · left; ext k; by_cases hks : k = s
        · subst hks; exact hs
        · have := hle k; simp [dpUnitVec, hks] at this; exact this
      · right; ext k; by_cases hks : k = s
        · subst hks; have := hle k; simp [dpUnitVec] at this ⊢; omega
        · have := hle k; simp [dpUnitVec, hks] at this ⊢; exact this
    · rintro (rfl | rfl) i
      · exact Nat.zero_le _
      · exact le_refl _
  have hne : (0 : Fin m → ℕ) ≠ dpUnitVec s := by
    intro h; have := congrFun h s; simp [dpUnitVec] at this
  have h0ne : (0 : Fin m → ℕ) ≠ dpUnitVec a := by
    intro h; have := congrFun h a; simp [dpUnitVec] at this
  rw [hbox, Finset.sum_pair hne, ite_eq_right_of_eq_false _ _ (eq_false h0ne), zero_mul, zero_mul, zero_add]
  by_cases hsa : s = a
  · subst hsa
    have hsub : (fun i => dpUnitVec s i - dpUnitVec s i) = 0 := by ext i; exact Nat.sub_self _
    have hprod : (∏ i : Fin m, ((dpUnitVec s i).choose (dpUnitVec s i) : F)) = 1 := by
      apply Finset.prod_eq_one; intro i _; simp
    rw [hsub, hprod]
    simp
  · have hune : dpUnitVec s ≠ dpUnitVec a := by
      intro h; have := congrFun h s; simp [dpUnitVec, hsa] at this
    simp [hsa, hune]

private lemma inHamiltonianAlg_smul {F : Type*} [CommRing F] {p m : ℕ} {n : Fin m → ℕ} {ω : Omega2 F m}
    (c : F) {D : DPDeriv F m} (hD : InHamiltonianAlg p n ω D) :
    InHamiltonianAlg p n ω (fun j α => c * D j α) := by
  refine ⟨fun j α hne => hD.1 j α (fun h0 => hne (by simp [h0])), ?_⟩
  ext i j α
  have h0 := congrFun (congrFun (congrFun hD.2 i) j) α
  unfold dpLieDeriv2 dpDerivApply at h0 ⊢
  simp only [Pi.add_apply, Pi.zero_apply, Finset.sum_apply, dpSeriesMul_smul_left,
    dpPartial_smul, dpSeriesMul_smul_right] at h0 ⊢
  calc (∑ x, c * dpSeriesMul (D x) (dpPartial x (ω i j)) α) +
        (∑ k, c * dpSeriesMul (ω k j) (dpPartial i (D k)) α) +
        (∑ k, c * dpSeriesMul (ω i k) (dpPartial j (D k)) α)
      = c * ((∑ x, dpSeriesMul (D x) (dpPartial x (ω i j)) α) +
          (∑ k, dpSeriesMul (ω k j) (dpPartial i (D k)) α) +
          (∑ k, dpSeriesMul (ω i k) (dpPartial j (D k)) α)) := by
            simp_rw [← Finset.mul_sum]; ring
    _ = 0 := by rw [h0, mul_zero]

/-- Appendix A: Transitivity of first-kind Hamiltonian `H(2r; n; ω)^{(2)}` (`p > 3`). -/
theorem transitivity_h1 {F : Type*} [Field F] {p r : ℕ} [CharP F p]
    (hp : Nat.Prime p) (hp3 : 3 < p) (_hr : 0 < r)
    (n : Fin (2 * r) → ℕ) (hn : ∀ i, 0 < n i)
    (ω : Omega2 F (2 * r)) (hω : IsFirstKindForm p n ω) :
    IsTransitiveSubalg (InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p n ω))) := by
  rcases dpMat_left_inv hp hω.2.1 hω.2.2.2 with ⟨S, hS_tr, hS_mul, hS_0⟩
  let lift : DPSeries F (2 * r) → DPDeriv F (2 * r) := fun f k =>
    ∑ s : Fin (2 * r), dpSeriesMul (dpPartial s f) (S s k)
  have hlift_mem : ∀ f : DPSeries F (2 * r), IsTruncated p n f → InHamiltonianAlg p n ω (lift f) := by
    intro f hf
    refine ⟨fun k α hne i => ?_, ?_⟩
    · have hex : ∃ s : Fin (2 * r), dpSeriesMul (dpPartial s f) (S s k) α ≠ 0 := by
        by_contra hall; push Not at hall
        exact hne (by simp [lift, Finset.sum_apply, Finset.sum_eq_zero (fun s _ => hall s)])
      rcases hex with ⟨s, hs⟩
      exact dpSeriesMul_isTruncated hp (dpPartial_isTruncated s hf) (hS_tr s k) α hs i
    · rw [dpLieDeriv2_eq_extD1_interior2 _ hω.1 hω.2.2.1]
      have hint : dpInterior2 (lift f) ω = extD0 f := by
        ext j α
        unfold dpInterior2 lift extD0
        simp_rw [dpSeriesMul_sum_left]
        have h1 : (∑ i : Fin (2 * r), ∑ s : Fin (2 * r), dpSeriesMul (dpSeriesMul (dpPartial s f) (S s i)) (ω i j)) =
            ∑ s : Fin (2 * r), dpSeriesMul (dpPartial s f) (dpMatMul S ω s j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          unfold dpMatMul
          rw [dpSeriesMul_sum_right]
          refine Finset.sum_congr rfl fun i _ => dpSeriesMul_assoc _ _ _
        rw [h1, hS_mul, Finset.sum_eq_single j]
        · simp [dpMatOne, dpSeriesMul_one_right]
        · intro s _ hsj; simp [dpMatOne, hsj, dpSeriesMul_zero_r]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hint, extD1_extD0]
  have hvar_tr : ∀ a : Fin (2 * r), IsTruncated p n (dpSeriesVar (F := F) a) := by
    intro a α hne i
    have hα : α = dpUnitVec a := by by_contra h; exact hne (by simp [dpSeriesVar, dpSeriesMonomial, h])
    subst hα; by_cases hia : i = a
    · subst hia; simp only [dpUnitVec, Function.update_self]
      calc 1 < p := by omega
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n i := Nat.pow_le_pow_right hp.pos (hn i)
    · simp only [dpUnitVec, Function.update_of_ne hia, Pi.zero_apply]; exact pow_pos hp.pos (n i)
  have hquad_tr : ∀ a : Fin (2 * r), IsTruncated p n (dpSeriesMonomial (F := F) (dpPureVec a 2)) := by
    intro a α hne i
    have hα : α = dpPureVec a 2 := by by_contra h; exact hne (by simp [dpSeriesMonomial, h])
    subst hα; by_cases hia : i = a
    · subst hia; simp only [dpPureVec, Function.update_self]
      calc 2 < p := by omega
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n i := Nat.pow_le_pow_right hp.pos (hn i)
    · simp only [dpPureVec, Function.update_of_ne hia, Pi.zero_apply]; exact pow_pos hp.pos (n i)
  have hA_skew : (constMatrix2 ω).transpose = -(constMatrix2 ω) := by
    ext i j; exact congrFun (hω.1.2 i j) 0
  refine ham_transitivity_from_lifts hp3 (InHamiltonianAlg p n ω) (fun c _ h => inHamiltonianAlg_smul c h)
    (constMatrix2 ω) hA_skew hω.2.2.2
    (fun a => lift (dpSeriesVar a)) (fun a => lift (dpSeriesMonomial (dpPureVec a 2)))
    (fun a => hlift_mem _ (hvar_tr a)) (fun a => hlift_mem _ (hquad_tr a)) ?_ ?_ ?_
  · intro a k
    simp only [lift, Finset.sum_apply, dpPartial_monomial_var]
    rw [Finset.sum_eq_single a]
    · simp [dpSeriesMul_one_left, hS_0]
    · intro s _ hsa; simp [hsa, dpSeriesMul_zero_l]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro a k
    simp only [lift, Finset.sum_apply, dpPartial_quad]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, dpSeriesMul_const0, dpSeriesVar, dpSeriesMonomial]
      have h0 : (0 : Fin (2 * r) → ℕ) ≠ dpUnitVec a := by
        intro h; have := congrFun h a; simp [dpUnitVec] at this
      simp [h0]
    · intro s _ hsa; simp [hsa, dpSeriesMul_zero_l]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro a k s
    simp only [lift, Finset.sum_apply, dpPartial_quad]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, dpSeriesMul_var_lin1, hS_0]
    · intro u _ hua; simp [hua, dpSeriesMul_zero_l]
    · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Appendix A: Transitivity of second-kind Hamiltonian `H(2r; n; ω_{H,i,I})^{(2)}` (`p > 3`). -/
theorem transitivity_h2 {F : Type*} [Field F] {p r : ℕ} [CharP F p]
    (hp : Nat.Prime p) (hp3 : 3 < p) (_hr : 0 < r)
    (n : Fin (2 * r) → ℕ) (hn : ∀ i, 0 < n i)
    (i0 : Fin (2 * r)) (p1 p2 : Fin r → Fin (2 * r)) (hPart : IsPairPartition p1 p2) :
    IsTransitiveSubalg
      (InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p n (ham2NormalOmega2 F i0 p1 p2)))) := by
  let θ : Omega1 F (2 * r) := fun j => ∑ k : Fin r, if j = p2 k then dpSeriesVar (p1 k) else 0
  let ωtilde : Omega2 F (2 * r) := fun i j =>
    extD1 θ i j + ((if i = i0 then θ j else 0) - (if j = i0 then θ i else 0))
  have hdpExp_part : ∀ s : Fin (2 * r), dpPartial s (dpExp (F := F) i0) = if s = i0 then dpExp i0 else 0 := by
    intro s; ext α; unfold dpPartial dpExp
    by_cases hs : s = i0
    · subst hs; simp only [↓reduceIte]
      have hiff : (∀ j : Fin (2 * r), j ≠ s → Function.update α s (α s + 1) j = 0) ↔
          (∀ j : Fin (2 * r), j ≠ s → α j = 0) := by
        constructor <;> intro h j hj <;> simpa [hj] using h j hj
      simp only [hiff]
    · simp only [hs, ↓reduceIte, Pi.zero_apply]
      have hnot : ¬(∀ j : Fin (2 * r), j ≠ i0 → Function.update α s (α s + 1) j = 0) := by
        intro h; have := h s hs; simp at this
      simp [hnot]
  have hham2_eq : ham2NormalOmega2 F i0 p1 p2 = fun i j => dpSeriesMul (dpExp i0) (ωtilde i j) := by
    ext i j α
    unfold ham2NormalOmega2 extD1
    show (dpPartial i (dpSeriesMul (dpExp i0) (θ j)) - dpPartial j (dpSeriesMul (dpExp i0) (θ i))) α = _
    rw [dpPartial_mul, dpPartial_mul, hdpExp_part i, hdpExp_part j]
    have hi : dpSeriesMul (if i = i0 then dpExp (F := F) i0 else 0) (θ j) =
        dpSeriesMul (dpExp i0) (if i = i0 then θ j else 0) := by
      by_cases h : i = i0 <;> simp [h, dpSeriesMul_zero_l, dpSeriesMul_zero_r]
    have hj : dpSeriesMul (if j = i0 then dpExp (F := F) i0 else 0) (θ i) =
        dpSeriesMul (dpExp i0) (if j = i0 then θ i else 0) := by
      by_cases h : j = i0 <;> simp [h, dpSeriesMul_zero_l, dpSeriesMul_zero_r]
    rw [hi, hj]
    simp only [ωtilde, extD1, dpSeriesMul_add_right, dpSeriesMul_sub_right, Pi.add_apply, Pi.sub_apply]
    ring
  have hvar_tr : ∀ a : Fin (2 * r), IsTruncated p n (dpSeriesVar (F := F) a) := by
    intro a α hne i
    have hα : α = dpUnitVec a := by by_contra h; exact hne (by simp [dpSeriesVar, dpSeriesMonomial, h])
    subst hα; by_cases hia : i = a
    · subst hia; simp only [dpUnitVec, Function.update_self]
      calc 1 < p := by omega
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n i := Nat.pow_le_pow_right hp.pos (hn i)
    · simp only [dpUnitVec, Function.update_of_ne hia, Pi.zero_apply]; exact pow_pos hp.pos (n i)
  have hquad_tr : ∀ a : Fin (2 * r), IsTruncated p n (dpSeriesMonomial (F := F) (dpPureVec a 2)) := by
    intro a α hne i
    have hα : α = dpPureVec a 2 := by by_contra h; exact hne (by simp [dpSeriesMonomial, h])
    subst hα; by_cases hia : i = a
    · subst hia; simp only [dpPureVec, Function.update_self]
      calc 2 < p := by omega
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n i := Nat.pow_le_pow_right hp.pos (hn i)
    · simp only [dpPureVec, Function.update_of_ne hia, Pi.zero_apply]; exact pow_pos hp.pos (n i)
  have hθ_tr : ∀ j, IsTruncated p n (θ j) := by
    intro j α hne i
    have hex : ∃ k : Fin r, (if j = p2 k then dpSeriesVar (F := F) (p1 k) else 0) α ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (by simp [θ, Finset.sum_apply, Finset.sum_eq_zero (fun k _ => hall k)])
    rcases hex with ⟨k, hk⟩
    split_ifs at hk with hjp
    · exact hvar_tr (p1 k) α hk i
    · exact absurd rfl hk
  have hωt_tr : IsTruncated2 p n ωtilde := by
    intro i j α hne a
    by_cases h1 : dpPartial i (θ j) α ≠ 0
    · exact dpPartial_isTruncated i (hθ_tr j) α h1 a
    · by_cases h2 : dpPartial j (θ i) α ≠ 0
      · exact dpPartial_isTruncated j (hθ_tr i) α h2 a
      · by_cases h3 : (if i = i0 then θ j else 0) α ≠ 0
        · split_ifs at h3; exact hθ_tr j α h3 a; exact absurd rfl h3
        · by_cases h4 : (if j = i0 then θ i else 0) α ≠ 0
          · split_ifs at h4; exact hθ_tr i α h4 a; exact absurd rfl h4
          · exfalso; push Not at h1 h2 h3 h4
            exact hne (by simp [ωtilde, extD1, h1, h2, h3, h4])
  have hθ0 : ∀ j, θ j 0 = 0 := by
    intro j; simp only [θ, Finset.sum_apply]
    apply Finset.sum_eq_zero; intro k _
    split_ifs
    · have h0 : (0 : Fin (2 * r) → ℕ) ≠ dpUnitVec (p1 k) := by
        intro h; have := congrFun h (p1 k); simp [dpUnitVec] at this
      simp [dpSeriesVar, dpSeriesMonomial, h0]
    · rfl
  -- Compute constMatrix2 ωtilde explicitly: A * (-A) = 1
  have hA_entry : ∀ i j : Fin (2 * r),
      constMatrix2 ωtilde i j =
        (if ∃ k : Fin r, i = p1 k ∧ j = p2 k then 1 else 0) -
        (if ∃ k : Fin r, j = p1 k ∧ i = p2 k then 1 else 0) := by
    intro i j
    have hpart_θ : ∀ a b, dpPartial a (θ b) 0 = if ∃ k : Fin r, a = p1 k ∧ b = p2 k then 1 else 0 := by
      intro a b
      simp only [θ, dpPartial_sum, Finset.sum_apply]
      by_cases hex : ∃ k : Fin r, a = p1 k ∧ b = p2 k
      · rcases hex with ⟨k₀, ha, hb⟩
        simp only [show ∃ k : Fin r, a = p1 k ∧ b = p2 k from ⟨k₀, ha, hb⟩, ↓reduceIte]
        rw [Finset.sum_eq_single k₀]
        · simp [hb, ha, dpPartial_monomial_var, dpSeriesOne]
        · intro k _ hkk
          have hbp : b ≠ p2 k := by rw [hb]; exact (hPart.2.1 k₀ k (Ne.symm hkk)).2.1
          simp [hbp, dpPartial_zero]
        · intro hk; exact absurd (Finset.mem_univ k₀) hk
      · simp only [hex, ↓reduceIte]
        apply Finset.sum_eq_zero; intro k _
        split_ifs with hbp
        · have hap : a ≠ p1 k := fun h => hex ⟨k, h, hbp⟩
          simp [dpPartial_monomial_var, hap]
        · simp [dpPartial_zero]
    show (dpPartial i (θ j) 0 - dpPartial j (θ i) 0) +
        ((if i = i0 then θ j else 0) 0 - (if j = i0 then θ i else 0) 0) = _
    have h1 : (if i = i0 then θ j else 0) 0 = 0 := by split_ifs <;> [exact hθ0 j; rfl]
    have h2 : (if j = i0 then θ i else 0) 0 = 0 := by split_ifs <;> [exact hθ0 i; rfl]
    rw [h1, h2, sub_self, add_zero, hpart_θ i j, hpart_θ j i]
  have hA_sq : constMatrix2 ωtilde * (-(constMatrix2 ωtilde)) = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
    rcases hPart.2.2 i with ⟨k₀, hi1 | hi2⟩
    · subst hi1
      rw [Finset.sum_eq_single (p2 k₀)]
      · have h1 : constMatrix2 ωtilde (p1 k₀) (p2 k₀) = 1 := by
          rw [hA_entry]
          have hpos : ∃ k, p1 k₀ = p1 k ∧ p2 k₀ = p2 k := ⟨k₀, rfl, rfl⟩
          have hneg : ¬∃ k, p2 k₀ = p1 k ∧ p1 k₀ = p2 k := by
            rintro ⟨k, h1, h2⟩
            by_cases hk : k = k₀
            · subst hk; exact (hPart.1 k).symm h1
            · exact (hPart.2.1 k k₀ hk).2.2 h1.symm
          simp [hpos, hneg]
        rw [h1, one_mul]
        by_cases hij : p1 k₀ = j
        · subst hij; simp only [↓reduceIte]; rw [hA_entry]
          have hpos : ¬∃ k, p2 k₀ = p1 k ∧ p1 k₀ = p2 k := by
            rintro ⟨k, h1, h2⟩
            by_cases hk : k = k₀
            · subst hk; exact (hPart.1 k).symm h1
            · exact (hPart.2.1 k k₀ hk).2.2 h1.symm
          have hneg : ∃ k, p1 k₀ = p1 k ∧ p2 k₀ = p2 k := ⟨k₀, rfl, rfl⟩
          simp [hpos, hneg]
        · simp only [hij, ↓reduceIte]; rw [hA_entry]
          have hpos : ¬∃ k, p2 k₀ = p1 k ∧ j = p2 k := by
            rintro ⟨k, h1, _⟩
            by_cases hk : k = k₀
            · subst hk; exact (hPart.1 k).symm h1
            · exact (hPart.2.1 k k₀ hk).2.2 h1.symm
          have hneg : ¬∃ k, j = p1 k ∧ p2 k₀ = p2 k := by
            rintro ⟨k, h1', h2'⟩
            by_cases hk : k = k₀
            · subst hk; exact hij h1'.symm
            · exact (hPart.2.1 k₀ k (Ne.symm hk)).2.1 h2'
          simp [hpos, hneg]
      · intro s _ hs
        rw [hA_entry]
        have hpos : ¬∃ k, p1 k₀ = p1 k ∧ s = p2 k := by
          rintro ⟨k, h1, h2⟩
          by_cases hk : k = k₀
          · subst hk; exact hs h2
          · exact (hPart.2.1 k₀ k (Ne.symm hk)).1 h1
        have hneg : ¬∃ k, s = p1 k ∧ p1 k₀ = p2 k := by
          rintro ⟨k, _, h2⟩
          by_cases hk : k = k₀
          · subst hk; exact hPart.1 k h2
          · exact (hPart.2.1 k₀ k (Ne.symm hk)).2.2 h2
        simp [hpos, hneg]
      · intro hp2; exact absurd (Finset.mem_univ (p2 k₀)) hp2
    · subst hi2
      rw [Finset.sum_eq_single (p1 k₀)]
      · have h1 : constMatrix2 ωtilde (p2 k₀) (p1 k₀) = -1 := by
          rw [hA_entry]
          have hpos : ¬∃ k, p2 k₀ = p1 k ∧ p1 k₀ = p2 k := by
            rintro ⟨k, h1, _⟩
            by_cases hk : k = k₀
            · subst hk; exact (hPart.1 k).symm h1
            · exact (hPart.2.1 k k₀ hk).2.2 h1.symm
          have hneg : ∃ k, p1 k₀ = p1 k ∧ p2 k₀ = p2 k := ⟨k₀, rfl, rfl⟩
          simp [hpos, hneg]
        rw [h1]
        by_cases hij : p2 k₀ = j
        · subst hij; simp only [↓reduceIte]; rw [hA_entry]
          have hpos : ∃ k, p1 k₀ = p1 k ∧ p2 k₀ = p2 k := ⟨k₀, rfl, rfl⟩
          have hneg : ¬∃ k, p2 k₀ = p1 k ∧ p1 k₀ = p2 k := by
            rintro ⟨k, h1, _⟩
            by_cases hk : k = k₀
            · subst hk; exact (hPart.1 k).symm h1
            · exact (hPart.2.1 k k₀ hk).2.2 h1.symm
          simp [hpos, hneg]
        · simp only [hij, ↓reduceIte]; rw [hA_entry]
          have hpos : ¬∃ k, p1 k₀ = p1 k ∧ j = p2 k := by
            rintro ⟨k, h1, h2⟩
            by_cases hk : k = k₀
            · subst hk; exact hij h2.symm
            · exact (hPart.2.1 k₀ k (Ne.symm hk)).1 h1
          have hneg : ¬∃ k, j = p1 k ∧ p1 k₀ = p2 k := by
            rintro ⟨k, _, h2⟩
            by_cases hk : k = k₀
            · subst hk; exact hPart.1 k h2
            · exact (hPart.2.1 k₀ k (Ne.symm hk)).2.2 h2
          simp [hpos, hneg]
      · intro s _ hs
        rw [hA_entry]
        have hpos : ¬∃ k, p2 k₀ = p1 k ∧ s = p2 k := by
          rintro ⟨k, h1, _⟩
          by_cases hk : k = k₀
          · subst hk; exact (hPart.1 k).symm h1
          · exact (hPart.2.1 k k₀ hk).2.2 h1.symm
        have hneg : ¬∃ k, s = p1 k ∧ p2 k₀ = p2 k := by
          rintro ⟨k, h1, h2⟩
          by_cases hk : k = k₀
          · subst hk; exact hs h1
          · exact (hPart.2.1 k₀ k (Ne.symm hk)).2.1 h2
        simp [hpos, hneg]
      · intro hp1; exact absurd (Finset.mem_univ (p1 k₀)) hp1
  have hDet : IsUnit (constMatrix2 ωtilde).det := by
    have hdet := congrArg Matrix.det hA_sq
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨_, hdet⟩
  have hA_skew : (constMatrix2 ωtilde).transpose = -(constMatrix2 ωtilde) := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, hA_entry]; ring
  rcases dpMat_left_inv hp hωt_tr hDet with ⟨S, hS_tr, hS_mul, hS_0⟩
  let lift : DPSeries F (2 * r) → DPDeriv F (2 * r) := fun f k =>
    ∑ s : Fin (2 * r), dpSeriesMul (dpPartial s f + if s = i0 then f else 0) (S s k)
  have hham2_alt : IsAltOmega2 (ham2NormalOmega2 F i0 p1 p2) := by
    constructor
    · intro i; unfold ham2NormalOmega2 extD1; simp
    · intro i j; unfold ham2NormalOmega2 extD1; ext α; simp [Pi.sub_apply, Pi.neg_apply]
  have hham2_closed : IsClosed2 (ham2NormalOmega2 F i0 p1 p2) := by
    intro i j k; unfold ham2NormalOmega2 extD1
    ext α
    simp only [dpPartial_sub, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
    rw [dpPartial_comm i k, dpPartial_comm j k, dpPartial_comm j i]
    ring
  have hlift_mem : ∀ f : DPSeries F (2 * r), IsTruncated p n f →
      InHamiltonianAlg p n (ham2NormalOmega2 F i0 p1 p2) (lift f) := by
    intro f hf
    refine ⟨fun k α hne a => ?_, ?_⟩
    · have hex : ∃ s : Fin (2 * r), dpSeriesMul (dpPartial s f + if s = i0 then f else 0) (S s k) α ≠ 0 := by
        by_contra hall; push Not at hall
        exact hne (by simp [lift, Finset.sum_apply, Finset.sum_eq_zero (fun s _ => hall s)])
      rcases hex with ⟨s, hs⟩
      have harg_tr : IsTruncated p n (dpPartial s f + if s = i0 then f else 0) := by
        intro β hβ b
        by_cases h1 : dpPartial s f β ≠ 0
        · exact dpPartial_isTruncated s hf β h1 b
        · push Not at h1
          have h2 : (if s = i0 then f else 0) β ≠ 0 := fun h0 => hβ (by simp [h1, h0])
          split_ifs at h2
          · exact hf β h2 b
          · exact absurd rfl h2
      exact dpSeriesMul_isTruncated hp harg_tr (hS_tr s k) α hs a
    · rw [dpLieDeriv2_eq_extD1_interior2 _ hham2_alt hham2_closed]
      have hint : dpInterior2 (lift f) (ham2NormalOmega2 F i0 p1 p2) = extD0 (dpSeriesMul (dpExp i0) f) := by
        ext j α
        rw [hham2_eq]
        unfold dpInterior2 lift extD0
        have h1 : (∑ i : Fin (2 * r), dpSeriesMul
            (∑ s : Fin (2 * r), dpSeriesMul (dpPartial s f + if s = i0 then f else 0) (S s i))
            (dpSeriesMul (dpExp i0) (ωtilde i j))) =
            dpSeriesMul (dpExp i0)
              (∑ s : Fin (2 * r), dpSeriesMul (dpPartial s f + if s = i0 then f else 0) (dpMatMul S ωtilde s j)) := by
          simp_rw [dpSeriesMul_sum_left, dpSeriesMul_sum_right]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          unfold dpMatMul
          rw [dpSeriesMul_sum_right, dpSeriesMul_sum_right]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← dpSeriesMul_assoc, dpSeriesMul_comm (dpSeriesMul _ (S s i)) (dpExp i0),
            dpSeriesMul_assoc, dpSeriesMul_assoc]
        rw [h1, hS_mul, Finset.sum_eq_single j]
        · simp only [dpMatOne, ↓reduceIte, dpSeriesMul_one_right, dpPartial_mul, hdpExp_part j]
          have hmul : dpSeriesMul (if j = i0 then dpExp (F := F) i0 else 0) f =
              dpSeriesMul (dpExp i0) (if j = i0 then f else 0) := by
            by_cases h : j = i0 <;> simp [h, dpSeriesMul_zero_l, dpSeriesMul_zero_r]
          rw [hmul, dpSeriesMul_add_right, add_comm]
        · intro s _ hsj; simp [dpMatOne, hsj, dpSeriesMul_zero_r]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hint, extD1_extD0]
  refine ham_transitivity_from_lifts hp3 (InHamiltonianAlg p n (ham2NormalOmega2 F i0 p1 p2))
    (fun c _ h => inHamiltonianAlg_smul c h)
    (constMatrix2 ωtilde) hA_skew hDet
    (fun a => lift (dpSeriesVar a)) (fun a => lift (dpSeriesMonomial (dpPureVec a 2)))
    (fun a => hlift_mem _ (hvar_tr a)) (fun a => hlift_mem _ (hquad_tr a)) ?_ ?_ ?_
  · intro a k
    simp only [lift, Finset.sum_apply, dpPartial_monomial_var, dpSeriesMul_add_left, Pi.add_apply]
    have hvar0 : dpSeriesVar (F := F) a 0 = 0 := by
      have h0 : (0 : Fin (2 * r) → ℕ) ≠ dpUnitVec a := by
        intro h; have := congrFun h a; simp [dpUnitVec] at this
      simp [dpSeriesVar, dpSeriesMonomial, h0]
    have h2 : ∀ s : Fin (2 * r), dpSeriesMul (if s = i0 then dpSeriesVar a else 0) (S s k) 0 = 0 := by
      intro s; rw [dpSeriesMul_const0]; split_ifs <;> simp [hvar0]
    simp_rw [h2, add_zero]
    rw [Finset.sum_eq_single a]
    · simp [dpSeriesMul_one_left, hS_0]
    · intro s _ hsa; simp [hsa, dpSeriesMul_zero_l]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  · intro a k
    simp only [lift, Finset.sum_apply, dpPartial_quad, dpSeriesMul_add_left, Pi.add_apply]
    have hq0 : dpSeriesMonomial (F := F) (dpPureVec a 2) 0 = 0 := by
      have h0 : (0 : Fin (2 * r) → ℕ) ≠ dpPureVec a 2 := by
        intro h; have := congrFun h a; simp [dpPureVec] at this
      simp [dpSeriesMonomial, h0]
    have hvar0 : dpSeriesVar (F := F) a 0 = 0 := by
      have h0 : (0 : Fin (2 * r) → ℕ) ≠ dpUnitVec a := by
        intro h; have := congrFun h a; simp [dpUnitVec] at this
      simp [dpSeriesVar, dpSeriesMonomial, h0]
    apply Finset.sum_eq_zero; intro s _
    rw [dpSeriesMul_const0, dpSeriesMul_const0]
    split_ifs <;> simp [hq0, hvar0]
  · intro a k s
    simp only [lift, Finset.sum_apply, dpPartial_quad, dpSeriesMul_add_left, Pi.add_apply]
    have hquad_lin : ∀ u : Fin (2 * r),
        dpSeriesMul (dpSeriesMonomial (F := F) (dpPureVec a 2)) (S u k) (dpUnitVec s) = 0 := by
      intro u
      have hfil : InFiltration 2 (dpSeriesMul (dpSeriesMonomial (F := F) (dpPureVec a 2)) (S u k)) := by
        have h1 : InFiltration 2 (dpSeriesMonomial (F := F) (dpPureVec a 2)) := by
          intro α hlt
          have hne : α ≠ dpPureVec a 2 := by
            intro h; subst h
            have hdeg : dpTotalDeg (dpPureVec a 2) = 2 := by
              unfold dpTotalDeg
              rw [Finset.sum_eq_single a]
              · simp [dpPureVec]
              · intro j _ hja; simp [dpPureVec, hja]
              · intro ha; exact absurd (Finset.mem_univ a) ha
            omega
          simp [dpSeriesMonomial, hne]
        simpa using dpSeriesMul_inFiltration h1 (fun _ h => by omega : InFiltration 0 (S u k))
      apply hfil (dpUnitVec s)
      have hdeg : dpTotalDeg (dpUnitVec s) = 1 := by
        unfold dpTotalDeg
        rw [Finset.sum_eq_single s]
        · simp [dpUnitVec]
        · intro j _ hjs; simp [dpUnitVec, hjs]
        · intro hs; exact absurd (Finset.mem_univ s) hs
      omega
    have h2 : ∀ u : Fin (2 * r),
        dpSeriesMul (if u = i0 then dpSeriesMonomial (dpPureVec a 2) else 0) (S u k) (dpUnitVec s) = 0 := by
      intro u; split_ifs
      · exact hquad_lin u
      · simp [dpSeriesMul_zero_l]
    simp_rw [h2, add_zero]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, dpSeriesMul_var_lin1, hS_0]
    · intro u _ hua; simp [hua, dpSeriesMul_zero_l]
    · intro ha; exact absurd (Finset.mem_univ a) ha

end PremetStrade

end
