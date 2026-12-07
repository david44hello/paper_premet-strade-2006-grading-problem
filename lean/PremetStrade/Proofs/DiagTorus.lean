/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import PremetStrade.Defs.DividedPower
public import PremetStrade.Proofs.DividedPowerBasics
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

namespace PremetStrade.Lane2

/-! ### `boxList` Membership and Nodup -/

lemma mem_boxList : ∀ {m : ℕ} (γ α : Fin m → ℕ), α ∈ boxList γ ↔ ∀ i : Fin m, α i ≤ γ i
  | 0, _, α => by
    simp only [boxList, List.mem_singleton]
    exact ⟨fun _ i => i.elim0, fun _ => funext fun i => i.elim0⟩
  | m + 1, γ, α => by
    simp only [boxList, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨a, ha, rest, hrest, hcons⟩
      have hih := (mem_boxList (fun i => γ i.succ) rest).mp hrest
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [← hcons]; simp; omega
      · rw [← hcons]; simp; exact hih j
    · intro hle
      refine ⟨α 0, Nat.lt_succ_of_le (hle 0), fun j => α j.succ,
        (mem_boxList (fun i => γ i.succ) _).mpr (fun j => hle j.succ), ?_⟩
      ext i; exact Fin.cases rfl (fun _ => rfl) i

lemma nodup_boxList : ∀ {m : ℕ} (γ : Fin m → ℕ), (boxList γ).Nodup
  | 0, _ => List.nodup_singleton _
  | m + 1, γ => by
    unfold boxList
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => (nodup_boxList (fun i => γ i.succ)).map ?_, ?_⟩
    · intro r₁ r₂ heq
      ext j
      have := congrFun heq j.succ
      simpa using this
    · exact List.pairwise_lt_range.imp fun {a b} hab => by
        dsimp only [Function.onFun]
        rw [List.disjoint_left]
        intro x hx1 hx2
        simp only [List.mem_map] at hx1 hx2
        rcases hx1 with ⟨r₁, _, rfl⟩
        rcases hx2 with ⟨r₂, _, hcons⟩
        have h0 := congrFun hcons 0
        simp only [Fin.cons_zero] at h0
        omega

/-! ### `dpCauchyMul` and `dpSeriesDivPow` on Scaled Variables -/

lemma dpCauchyMul_one_right {F : Type*} [CommRing F] {m : ℕ} (A : ℕ → DPSeries F m) :
    dpCauchyMul A dpCauchyOne = A := by
  funext r
  unfold dpCauchyMul
  rw [Finset.sum_eq_single r]
  · simp [dpCauchyOne, dpSeriesMul_one_right]
  · intro k hk hkr
    have hne : r - k ≠ 0 := by rw [Finset.mem_range] at hk; omega
    simp [dpCauchyOne, hne, dpSeriesMul_zero_r]
  · intro hr; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hr

lemma dpCauchyMul_one_left {F : Type*} [CommRing F] {m : ℕ} (B : ℕ → DPSeries F m) :
    dpCauchyMul dpCauchyOne B = B := by
  funext r
  unfold dpCauchyMul
  rw [Finset.sum_eq_single 0]
  · simp [dpCauchyOne, dpSeriesMul_one_left]
  · intro k _ hk0
    simp [dpCauchyOne, hk0, dpSeriesMul_zero_l]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ r)) h0

lemma dpMonoDivPowSeq_zero {F : Type*} [CommRing F] {m : ℕ} (α : Fin m → ℕ) :
    dpMonoDivPowSeq (0 : F) α = dpCauchyOne := by
  funext r γ
  unfold dpMonoDivPowSeq dpCauchyOne
  cases r with
  | zero =>
    simp only [zero_mul, pow_zero, one_mul, ↓reduceIte, dpSeriesOne]
    have hcoeff : dpMonPowCoeff α 0 = 1 := by simp [dpMonPowCoeff]
    rw [hcoeff, Nat.cast_one]
    have hfun : (fun _ : Fin m => (0 : ℕ)) = 0 := rfl
    rw [hfun]
  | succ r =>
    simp [zero_pow (Nat.succ_ne_zero r)]

lemma dpMonPowCoeff_unitVec {m : ℕ} (i : Fin m) (r : ℕ) :
    dpMonPowCoeff (dpUnitVec i) r = 1 := by
  unfold dpMonPowCoeff
  have hnum : (∏ j : Fin m, (r * dpUnitVec i j).factorial) = r.factorial := by
    rw [Finset.prod_eq_single i]
    · simp [dpUnitVec]
    · intro j _ hji; simp [dpUnitVec, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hden : (∏ j : Fin m, (dpUnitVec i j).factorial ^ r) = 1 := by
    apply Finset.prod_eq_one; intro j _
    by_cases hji : j = i
    · subst hji; simp [dpUnitVec]
    · simp [dpUnitVec, hji]
  rw [hnum, hden, mul_one]
  exact Nat.div_self (Nat.factorial_pos r)

private lemma foldl_cauchy_single {F : Type*} [CommRing F] {m : ℕ}
    (c : F) (i : Fin m) :
    ∀ (L : List (Fin m → ℕ)) (_ : L.Nodup) (acc : ℕ → DPSeries F m),
      L.foldl (fun a α => dpCauchyMul a (dpMonoDivPowSeq (if α = dpUnitVec i then c else 0) α)) acc =
      if dpUnitVec i ∈ L then dpCauchyMul acc (dpMonoDivPowSeq c (dpUnitVec i)) else acc
  | [], _, acc => by simp
  | x :: xs, hnd, acc => by
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons]
    by_cases hx : x = dpUnitVec i
    · subst hx
      have hnotmem : dpUnitVec i ∉ xs := hnd.1
      simp only [↓reduceIte, foldl_cauchy_single c i xs hnd.2, hnotmem, List.mem_cons_self]
    · simp only [hx, ↓reduceIte, dpMonoDivPowSeq_zero, dpCauchyMul_one_right,
        foldl_cauchy_single c i xs hnd.2]
      have hmem : dpUnitVec i ∈ x :: xs ↔ dpUnitVec i ∈ xs := by
        simp [List.mem_cons, Ne.symm hx]
      simp only [hmem]

lemma dpSeriesDivPow_var_smul {F : Type*} [CommRing F] {m : ℕ} (i : Fin m) (c : F) (r : ℕ) :
    dpSeriesDivPow (fun α => if α = dpUnitVec i then c else 0) r =
      fun γ => if γ = dpPureVec i r then c ^ r else 0 := by
  ext γ
  unfold dpSeriesDivPow
  have hnd : ((boxList γ).filter fun α => decide (α ≠ 0)).Nodup := (nodup_boxList γ).filter _
  rw [foldl_cauchy_single c i _ hnd dpCauchyOne, dpCauchyMul_one_left]
  have hunit_ne : dpUnitVec i ≠ 0 := by
    intro h0; have := congrFun h0 i; simp [dpUnitVec] at this
  have hmem : dpUnitVec i ∈ (boxList γ).filter (fun α => decide (α ≠ 0)) ↔ 1 ≤ γ i := by
    rw [List.mem_filter, mem_boxList, decide_eq_true_iff]
    constructor
    · intro ⟨hle, _⟩; have := hle i; simpa [dpUnitVec] using this
    · intro h1
      refine ⟨fun j => ?_, hunit_ne⟩
      by_cases hji : j = i
      · subst hji; simpa [dpUnitVec] using h1
      · simp [dpUnitVec, hji]
  have hmul_vec : (fun j : Fin m => r * dpUnitVec i j) = dpPureVec i r := by
    ext j; by_cases hji : j = i
    · subst hji; simp [dpUnitVec, dpPureVec]
    · simp [dpUnitVec, dpPureVec, hji]
  by_cases hγ : γ = dpPureVec i r
  · subst hγ
    simp only [↓reduceIte]
    cases r with
    | zero =>
      have h0 : ¬(1 ≤ dpPureVec i 0 i) := by simp [dpPureVec]
      have hnm : dpUnitVec i ∉ (boxList (dpPureVec i 0)).filter (fun α => decide (α ≠ 0)) := mt hmem.mp h0
      simp only [hnm, ↓reduceIte]
      have hz : dpPureVec i 0 = 0 := by ext j; by_cases h : j = i <;> simp [dpPureVec, h]
      simp [dpCauchyOne, dpSeriesOne, hz]
    | succ r =>
      have h1 : 1 ≤ dpPureVec i (r + 1) i := by simp [dpPureVec]
      have hm : dpUnitVec i ∈ (boxList (dpPureVec i (r + 1))).filter (fun α => decide (α ≠ 0)) := hmem.mpr h1
      simp only [hm, ↓reduceIte, dpMonoDivPowSeq, hmul_vec, dpMonPowCoeff_unitVec, Nat.cast_one, mul_one]
  · simp only [hγ, ↓reduceIte]
    by_cases h1 : 1 ≤ γ i
    · have hm : dpUnitVec i ∈ (boxList γ).filter (fun α => decide (α ≠ 0)) := hmem.mpr h1
      simp only [hm, ↓reduceIte, dpMonoDivPowSeq, hmul_vec, hγ]
    · have hnm : dpUnitVec i ∉ (boxList γ).filter (fun α => decide (α ≠ 0)) := mt hmem.mp h1
      simp only [hnm, ↓reduceIte]
      cases r with
      | zero =>
        have hne0 : γ ≠ 0 := by
          intro h0; apply hγ; rw [h0]; ext j; by_cases h : j = i <;> simp [dpPureVec, h]
        simp [dpCauchyOne, dpSeriesOne, hne0]
      | succ r => simp [dpCauchyOne]

/-! ### `dpApply`, `InDPAutGroup`, `dpPullback2`, and `dpConjDeriv` on `diagMap` -/

lemma dpSeriesMul_monomial_smul {F : Type*} [CommRing F] {m : ℕ}
    (c₁ c₂ : F) (α β : Fin m → ℕ) :
    dpSeriesMul (fun γ => if γ = α then c₁ else 0) (fun γ => if γ = β then c₂ else 0) =
      fun γ => if γ = (fun i => α i + β i) then c₁ * c₂ * ∏ i : Fin m, ((α i + β i).choose (α i) : F) else 0 := by
  ext γ
  unfold dpSeriesMul
  by_cases hγ : γ = fun i => α i + β i
  · subst hγ
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single α]
    · simp
    · intro δ _ hδα; simp [hδα]
    · intro hnot; exact absurd (mem_dpBoxLe.mpr fun i => Nat.le_add_right _ _) hnot
  · simp only [hγ, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro δ hδ
    by_cases hδα : δ = α
    · subst hδα
      have hsub : (fun i => γ i - δ i) ≠ β := by
        intro heq; apply hγ; ext i
        have hle := mem_dpBoxLe.mp hδ i
        have hi := congrFun heq i; omega
      simp [hsub]
    · simp [hδα]

private lemma foldl_diag_prod_gen {F : Type*} [CommRing F] {m : ℕ}
    (w : Fin m → ℤ) (t : Fˣ) (α : Fin m → ℕ) :
    ∀ (L : List (Fin m)) (S : Finset (Fin m)) (_ : L.Nodup) (_ : ∀ i ∈ L, i ∉ S),
      L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (diagMap w t i) (α i)))
        (fun γ => if γ = (fun j => if j ∈ S then α j else 0) then
          ((t ^ (∑ j ∈ S, w j * (α j : ℤ)) : Fˣ) : F) else 0) =
      fun γ =>
        if γ = (fun j => if j ∈ S ∪ L.toFinset then α j else 0) then
          ((t ^ (∑ j ∈ S ∪ L.toFinset, w j * (α j : ℤ)) : Fˣ) : F)
        else 0
  | [], S, _, _ => by
    simp
  | a :: rest, S, hnd, hdisj => by
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons]
    have ha_notS : a ∉ S := hdisj a List.mem_cons_self
    have hdiv : dpSeriesDivPow (diagMap w t a) (α a) =
        fun γ => if γ = dpPureVec a (α a) then ((t ^ (w a * (α a : ℤ)) : Fˣ) : F) else 0 := by
      have h1 := dpSeriesDivPow_var_smul a ((t ^ (w a) : Fˣ) : F) (α a)
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul] at h1
      exact h1
    rw [hdiv, dpSeriesMul_monomial_smul]
    have hsum_vec : (fun j : Fin m => (if j ∈ S then α j else 0) + dpPureVec a (α a) j) =
        fun j => if j ∈ insert a S then α j else 0 := by
      ext j
      by_cases hja : j = a
      · subst hja; simp [dpPureVec, ha_notS]
      · simp [dpPureVec, hja]
    have hprod_choose : (∏ i : Fin m, (((if i ∈ S then α i else 0) + dpPureVec a (α a) i).choose
        (if i ∈ S then α i else 0) : F)) = 1 := by
      apply Finset.prod_eq_one; intro i _
      by_cases hia : i = a
      · subst hia; simp [dpPureVec, ha_notS]
      · simp [dpPureVec, hia]
    have hmul_val : ((t ^ (∑ j ∈ S, w j * (α j : ℤ)) : Fˣ) : F) *
        ((t ^ (w a * (α a : ℤ)) : Fˣ) : F) * 1 =
        ((t ^ (∑ j ∈ insert a S, w j * (α j : ℤ)) : Fˣ) : F) := by
      rw [mul_one, ← Units.val_mul, ← zpow_add, Finset.sum_insert ha_notS, add_comm]
    simp only [hsum_vec, hprod_choose, hmul_val]
    have hdisj' : ∀ i ∈ rest, i ∉ insert a S := by
      intro i hi hmem
      rcases Finset.mem_insert.mp hmem with rfl | hS
      · exact hnd.1 hi
      · exact hdisj i (List.mem_cons_of_mem _ hi) hS
    rw [foldl_diag_prod_gen w t α rest (insert a S) hnd.2 hdisj']
    have hunion : insert a S ∪ rest.toFinset = S ∪ (a :: rest).toFinset := by
      ext x; simp [Finset.mem_union, Finset.mem_insert]
    rw [hunion]

lemma dpProdDivPow_diagMap {F : Type*} [CommRing F] {m : ℕ}
    (w : Fin m → ℤ) (t : Fˣ) (α : Fin m → ℕ) :
    dpProdDivPow (diagMap w t) α =
      fun γ => if γ = α then ((t ^ (∑ i : Fin m, w i * (α i : ℤ)) : Fˣ) : F) else 0 := by
  unfold dpProdDivPow
  have hz : (fun _ : Fin m => (0 : ℕ)) = 0 := rfl
  have hinit : (dpSeriesOne (F := F) (m := m)) =
      fun γ => if γ = (fun j => if j ∈ (∅ : Finset (Fin m)) then α j else 0) then
        ((t ^ (∑ j ∈ (∅ : Finset (Fin m)), w j * (α j : ℤ)) : Fˣ) : F) else 0 := by
    ext γ; simp [dpSeriesOne, hz]
  rw [hinit, foldl_diag_prod_gen w t α (List.finRange m) ∅ (List.nodup_finRange m) (fun _ _ => Finset.notMem_empty _)]
  have huniv : (∅ : Finset (Fin m)) ∪ (List.finRange m).toFinset = Finset.univ := by
    ext x; simp
  rw [huniv]
  ext γ; simp only [Finset.mem_univ, ↓reduceIte]

lemma dpApply_diagMap {F : Type*} [CommRing F] {m : ℕ}
    (w : Fin m → ℤ) (t : Fˣ) (f : DPSeries F m) :
    dpApply (diagMap w t) f = diagApply w t f := by
  ext γ
  unfold dpApply diagApply
  simp_rw [dpProdDivPow_diagMap]
  have hmem : γ ∈ dpBoxDeg m (dpTotalDeg γ) := by
    unfold dpBoxDeg
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), le_refl _⟩
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [Finset.sum_eq_single γ]
  · simp [mul_comm]
  · intro α _ hαγ; simp [Ne.symm hαγ]
  · intro hnot; exact absurd hmem hnot

lemma inDPAutGroup_diagMap {F : Type*} [CommRing F] {p m : ℕ} (hp : 1 < p)
    (n : Fin m → ℕ) (hn : ∀ i, 0 < n i) (w : Fin m → ℤ) (t : Fˣ) :
    InDPAutGroup p n (diagMap w t) := by
  refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_⟩
  · intro α hlt
    have hne : α ≠ dpUnitVec i := by
      intro heq; subst heq
      have hdeg : dpTotalDeg (dpUnitVec i) = 1 := by
        unfold dpTotalDeg
        rw [Finset.sum_eq_single i]
        · simp [dpUnitVec]
        · intro j _ hji; simp [dpUnitVec, hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      omega
    simp [diagMap, hne]
  · intro α hne j
    have hα : α = dpUnitVec i := by by_contra h; exact hne (by simp [diagMap, h])
    subst hα
    by_cases hji : j = i
    · subst hji; simp only [dpUnitVec, Function.update_self]
      calc 1 < p := hp
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n j := Nat.pow_le_pow_right (by omega) (hn j)
    · simp only [dpUnitVec, Function.update_of_ne hji, Pi.zero_apply]
      exact pow_pos (by omega) (n j)
  · have hlin : linearMatrix (diagMap w t) = Matrix.diagonal (fun i => ((t ^ (w i) : Fˣ) : F)) := by
      ext i j
      unfold linearMatrix diagMap
      by_cases hij : i = j
      · subst hij; simp
      · have hne : dpUnitVec j ≠ dpUnitVec i := by
          intro heq; have := congrFun heq j; simp [dpUnitVec, Ne.symm hij] at this
        simp [Matrix.diagonal, hij, hne]
    rw [hlin, Matrix.det_diagonal]
    refine ⟨⟨∏ i : Fin m, ((t ^ (w i) : Fˣ) : F), ∏ i : Fin m, ((t ^ (-w i) : Fˣ) : F), ?_, ?_⟩, rfl⟩
    · rw [← Finset.prod_mul_distrib]; apply Finset.prod_eq_one; intro i _
      rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
    · rw [← Finset.prod_mul_distrib]; apply Finset.prod_eq_one; intro i _
      rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  · intro f hf
    rw [dpApply_diagMap]
    intro α hne
    apply hf α
    intro h0; exact hne (by simp [diagApply, h0])

lemma dpPullback2_diagMap {F : Type*} [CommRing F] {m : ℕ}
    (w : Fin m → ℤ) (t : Fˣ) {ω : Omega2 F m} (halt : IsAltOmega2 ω) :
    dpPullback2 (diagMap w t) ω = diagApply2 w t ω := by
  have hpart : ∀ a i : Fin m, dpPartial a (diagMap w t i) =
      if a = i then fun γ => if γ = 0 then ((t ^ (w i) : Fˣ) : F) else 0 else 0 := by
    intro a i; ext γ
    unfold dpPartial diagMap
    by_cases hai : a = i
    · subst hai; simp only [↓reduceIte]
      have hiff : Function.update γ a (γ a + 1) = dpUnitVec a ↔ γ = 0 := by
        constructor
        · intro heq; ext k
          have hk := congrFun heq k
          by_cases hka : k = a
          · subst hka; simp [dpUnitVec] at hk; exact hk
          · simpa [dpUnitVec, hka] using hk
        · intro h0; subst h0; ext k
          by_cases hka : k = a <;> simp [dpUnitVec, hka]
      by_cases hγ : γ = 0
      · subst hγ; simp [dpUnitVec]
      · simp [hγ, mt hiff.mp hγ]
    · simp only [hai, ↓reduceIte, Pi.zero_apply]
      have hne : Function.update γ a (γ a + 1) ≠ dpUnitVec i := by
        intro heq; have := congrFun heq a; simp [dpUnitVec, hai] at this
      simp [hne]
  have hmul_const : ∀ (f : DPSeries F m) (c : F),
      dpSeriesMul f (fun γ => if γ = 0 then c else 0) = fun γ => c * f γ := by
    intro f c
    have : (fun γ : Fin m → ℕ => if γ = 0 then c else 0) = fun γ => c * dpSeriesOne γ := by
      ext γ; by_cases h : γ = 0 <;> simp [dpSeriesOne, h]
    rw [this, dpSeriesMul_smul_right, dpSeriesMul_one_right]
  have hterm : ∀ a b i j : Fin m,
      (if i < j then
        dpSeriesMul (diagApply w t (ω i j))
          (dpSeriesMul (dpPartial a (diagMap w t i)) (dpPartial b (diagMap w t j)) -
           dpSeriesMul (dpPartial b (diagMap w t i)) (dpPartial a (diagMap w t j)))
       else 0) =
      if i < j ∧ a = i ∧ b = j then
        fun α => ((t ^ (w a + w b + ∑ r : Fin m, w r * (α r : ℤ)) : Fˣ) : F) * ω a b α
      else if i < j ∧ b = i ∧ a = j then
        fun α => ((t ^ (w a + w b + ∑ r : Fin m, w r * (α r : ℤ)) : Fˣ) : F) * ω a b α
      else 0 := by
    intro a b i j
    have hz : (fun _ : Fin m => (0 : ℕ)) = 0 := rfl
    have hz0 : (fun _ : Fin m => (0 : ℕ) + 0) = 0 := rfl
    by_cases hij : i < j
    · by_cases h1 : a = i ∧ b = j
      · rcases h1 with ⟨rfl, rfl⟩
        have hba : b ≠ a := ne_of_gt hij
        have hsub_eq : dpSeriesMul (dpPartial a (diagMap w t a)) (dpPartial b (diagMap w t b)) -
            dpSeriesMul (dpPartial b (diagMap w t a)) (dpPartial a (diagMap w t b)) =
            fun γ => if γ = 0 then ((t ^ w a : Fˣ) : F) * ((t ^ w b : Fˣ) : F) else 0 := by
          simp only [hpart, ↓reduceIte, hba, Ne.symm hba, dpSeriesMul_zero_l, sub_zero,
            dpSeriesMul_monomial_smul, Pi.zero_apply, Nat.choose_zero_right, Nat.cast_one,
            Finset.prod_const_one, mul_one, hz0]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hij), hsub_eq, hmul_const]
        simp only [hij, and_self, ↓reduceIte, diagApply]
        ext α
        calc ((t ^ w a : Fˣ) : F) * ((t ^ w b : Fˣ) : F) *
              (((t ^ (∑ i : Fin m, w i * (α i : ℤ)) : Fˣ) : F) * ω a b α)
            = (((t ^ w a : Fˣ) : F) * ((t ^ w b : Fˣ) : F) *
                ((t ^ (∑ i : Fin m, w i * (α i : ℤ)) : Fˣ) : F)) * ω a b α := by ring
          _ = ((t ^ (w a + w b + ∑ r : Fin m, w r * (α r : ℤ)) : Fˣ) : F) * ω a b α := by
              rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
      · by_cases h2 : b = i ∧ a = j
        · rcases h2 with ⟨rfl, rfl⟩
          have hab : a ≠ b := ne_of_gt hij
          have hsub_eq : dpSeriesMul (dpPartial a (diagMap w t b)) (dpPartial b (diagMap w t a)) -
              dpSeriesMul (dpPartial b (diagMap w t b)) (dpPartial a (diagMap w t a)) =
              fun γ => if γ = 0 then -(((t ^ w b : Fˣ) : F) * ((t ^ w a : Fˣ) : F)) else 0 := by
            simp only [hpart, ↓reduceIte, hab, Ne.symm hab, dpSeriesMul_zero_l, zero_sub,
              dpSeriesMul_monomial_smul, Pi.zero_apply, Nat.choose_zero_right, Nat.cast_one,
              Finset.prod_const_one, mul_one, hz0]
            ext γ; by_cases h : γ = 0 <;> simp [h]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hij), hsub_eq, hmul_const]
          split_ifs with hs1 hs2
          · exact absurd hs1.2.1 hab
          · ext α
            unfold diagApply
            rw [halt.2 a b, Pi.neg_apply]
            calc -(((t ^ w b : Fˣ) : F) * ((t ^ w a : Fˣ) : F)) *
                  (((t ^ (∑ i : Fin m, w i * (α i : ℤ)) : Fˣ) : F) * -ω a b α)
                = (((t ^ w a : Fˣ) : F) * ((t ^ w b : Fˣ) : F) *
                    ((t ^ (∑ i : Fin m, w i * (α i : ℤ)) : Fˣ) : F)) * ω a b α := by ring
              _ = ((t ^ (w a + w b + ∑ r : Fin m, w r * (α r : ℤ)) : Fˣ) : F) * ω a b α := by
                  rw [← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
          · exact absurd ⟨hij, rfl, rfl⟩ hs2
        · have hzero : dpSeriesMul (dpPartial a (diagMap w t i)) (dpPartial b (diagMap w t j)) -
              dpSeriesMul (dpPartial b (diagMap w t i)) (dpPartial a (diagMap w t j)) = 0 := by
            have h1' : dpSeriesMul (dpPartial a (diagMap w t i)) (dpPartial b (diagMap w t j)) = 0 := by
              rw [hpart, hpart]
              by_cases ha : a = i
              · have hb : b ≠ j := fun h => h1 ⟨ha, h⟩
                simp [ha, hb, dpSeriesMul_zero_r]
              · simp [ha, dpSeriesMul_zero_l]
            have h2' : dpSeriesMul (dpPartial b (diagMap w t i)) (dpPartial a (diagMap w t j)) = 0 := by
              rw [hpart, hpart]
              by_cases hb : b = i
              · have ha : a ≠ j := fun h => h2 ⟨hb, h⟩
                simp [hb, ha, dpSeriesMul_zero_r]
              · simp [hb, dpSeriesMul_zero_l]
            rw [h1', h2', sub_zero]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hij), hzero, dpSeriesMul_zero_r]
          simp [hij, h1, h2]
    · simp [hij]
  ext a b α
  unfold dpPullback2
  simp_rw [dpApply_diagMap, hterm]
  by_cases hab : a = b
  · subst hab
    have hsum0 : (∑ i : Fin m, ∑ j : Fin m,
        if i < j ∧ a = i ∧ a = j then
          fun α => ((t ^ (w a + w a + ∑ r : Fin m, w r * (α r : ℤ)) : Fˣ) : F) * ω a a α
        else if i < j ∧ a = i ∧ a = j then
          fun α => ((t ^ (w a + w a + ∑ r : Fin m, w r * (α r : ℤ)) : Fˣ) : F) * ω a a α
        else 0) = 0 := by
      apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
      split_ifs with h <;> [exact absurd (h.2.1.symm.trans h.2.2) (ne_of_lt h.1); rfl]
    rw [hsum0]; simp [diagApply2, halt.1 a]
  · by_cases hlt : a < b
    · have hsum_a : (∑ i : Fin m, ∑ j : Fin m,
          if i < j ∧ a = i ∧ b = j then
            fun α => ((t ^ (w a + w b + ∑ r : Fin m, w r * (α r : ℤ)) : Fˣ) : F) * ω a b α
          else if i < j ∧ b = i ∧ a = j then
            fun α => ((t ^ (w a + w b + ∑ r : Fin m, w r * (α r : ℤ)) : Fˣ) : F) * ω a b α
          else 0) = fun α => ((t ^ (w a + w b + ∑ r : Fin m, w r * (α r : ℤ)) : Fˣ) : F) * ω a b α := by
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp [hlt]
          · intro j _ hjb
            split_ifs with h1 h2
            · exact absurd h1.2.2.symm hjb
            · exact absurd h2.2.1.symm hab
            · rfl
          · intro hnb; exact absurd (Finset.mem_univ b) hnb
        · intro i _ hia
          apply Finset.sum_eq_zero; intro j _
          split_ifs with h1 h2
          · exact absurd h1.2.1.symm hia
          · exact absurd (h2.2.1 ▸ h2.2.2 ▸ h2.1) (lt_asymm hlt)
          · rfl
        · intro hna; exact absurd (Finset.mem_univ a) hna
      rw [hsum_a]; rfl
    · have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab)
      have hsum_b : (∑ i : Fin m, ∑ j : Fin m,
          if i < j ∧ a = i ∧ b = j then
            fun α => ((t ^ (w a + w b + ∑ r : Fin m, w r * (α r : ℤ)) : Fˣ) : F) * ω a b α
          else if i < j ∧ b = i ∧ a = j then
            fun α => ((t ^ (w a + w b + ∑ r : Fin m, w r * (α r : ℤ)) : Fˣ) : F) * ω a b α
          else 0) = fun α => ((t ^ (w a + w b + ∑ r : Fin m, w r * (α r : ℤ)) : Fˣ) : F) * ω a b α := by
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single a]
          · split_ifs with h1 h2
            · exact absurd h1.2.1 hab
            · rfl
            · exact absurd ⟨hgt, rfl, rfl⟩ h2
          · intro j _ hja
            split_ifs with h1 h2
            · exact absurd h1.2.1 hab
            · exact absurd h2.2.2.symm hja
            · rfl
          · intro hna; exact absurd (Finset.mem_univ a) hna
        · intro i _ hib
          apply Finset.sum_eq_zero; intro j _
          split_ifs with h1 h2
          · exact absurd (h1.2.1 ▸ h1.2.2 ▸ h1.1) (lt_asymm hgt)
          · exact absurd h2.2.1.symm hib
          · rfl
        · intro hnb; exact absurd (Finset.mem_univ b) hnb
      rw [hsum_b]; rfl

lemma dpConjDeriv_diagMap {F : Type*} [CommRing F] {m : ℕ}
    (w : Fin m → ℤ) (t : Fˣ) (D : DPDeriv F m) :
    dpConjDeriv (diagMap w t) (diagMap (fun i => -w i) t) D =
      fun i α => ((t ^ ((∑ r : Fin m, w r * (α r : ℤ)) - w i) : Fˣ) : F) * D i α := by
  ext i α
  unfold dpConjDeriv
  rw [dpApply_diagMap]
  have hderiv : dpDerivApply D (diagMap (fun j => -w j) t i) =
      fun β => ((t ^ (-w i) : Fˣ) : F) * D i β := by
    ext β
    unfold dpDerivApply
    rw [Finset.sum_eq_single i]
    · have hpart : dpPartial i (diagMap (fun j => -w j) t i) =
          fun γ => if γ = 0 then ((t ^ (-w i) : Fˣ) : F) else 0 := by
        ext γ; unfold dpPartial diagMap
        have hiff : Function.update γ i (γ i + 1) = dpUnitVec i ↔ γ = 0 := by
          constructor
          · intro heq; ext k; have hk := congrFun heq k
            by_cases hki : k = i
            · subst hki; simp [dpUnitVec] at hk; exact hk
            · simpa [dpUnitVec, hki] using hk
          · intro h0; subst h0; ext k; by_cases hki : k = i <;> simp [dpUnitVec, hki]
        by_cases hγ : γ = 0
        · subst hγ; simp [dpUnitVec]
        · simp [hγ, mt hiff.mp hγ]
      rw [hpart]
      have h1 : (fun γ : Fin m → ℕ => if γ = 0 then ((t ^ (-w i) : Fˣ) : F) else 0) =
          fun γ => ((t ^ (-w i) : Fˣ) : F) * dpSeriesOne γ := by
        ext γ; by_cases h : γ = 0 <;> simp [dpSeriesOne, h]
      rw [h1, dpSeriesMul_smul_right, dpSeriesMul_one_right]
    · intro j _ hji
      have hpart : dpPartial j (diagMap (fun k => -w k) t i) = 0 := by
        ext γ; unfold dpPartial diagMap
        have hne : Function.update γ j (γ j + 1) ≠ dpUnitVec i := by
          intro heq; have := congrFun heq j; simp [dpUnitVec, hji] at this
        simp [hne]
      rw [hpart, dpSeriesMul_zero_r]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hderiv]
  simp only [diagApply, ← mul_assoc, ← Units.val_mul, ← zpow_add, sub_eq_add_neg]

end PremetStrade.Lane2

end
