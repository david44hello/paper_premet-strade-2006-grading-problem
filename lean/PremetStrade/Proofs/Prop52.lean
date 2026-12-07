/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import PremetStrade.Defs.ReductiveModel
public import PremetStrade.Proofs.Lemma51
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

namespace PremetStrade

universe u

/-! ### Cumulative Frobenius Exponents `cumulExp` and `frobExp` -/

lemma frobExp_exists_zero {t : ℕ} (ht : 0 < t) (k l : Fin t → ℕ) :
    ∃ α0 : Fin t, frobExp ht k l α0 = 0 := by
  have hmem := Finset.min'_mem (Finset.univ.image (cumulExp k l))
    ⟨cumulExp k l ⟨0, ht⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  rcases Finset.mem_image.mp hmem with ⟨α0, _, hα0⟩
  refine ⟨α0, ?_⟩
  unfold frobExp minCumulExp
  rw [hα0, sub_self]
  rfl

lemma minCumulExp_le {t : ℕ} (ht : 0 < t) (k l : Fin t → ℕ) (α : Fin t) :
    minCumulExp ht k l ≤ cumulExp k l α :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))

lemma cumulExp_step {t : ℕ} (k l : Fin t → ℕ) (α : Fin t) (h : α.val + 1 < t) :
    cumulExp k l ⟨α.val + 1, h⟩ - cumulExp k l α = (k α : ℤ) - (l ⟨α.val + 1, h⟩ : ℤ) := by
  unfold cumulExp
  have hk : (∑ r : Fin t, if r.val < α.val + 1 then (k r : ℤ) else 0) =
      (k α : ℤ) + ∑ r : Fin t, if r.val < α.val then (k r : ℤ) else 0 := by
    have hp : ∀ r : Fin t,
        (if r.val < α.val + 1 then (k r : ℤ) else 0) =
        (if r = α then (k r : ℤ) else 0) + (if r.val < α.val then (k r : ℤ) else 0) := by
      intro r
      by_cases hr : r = α
      · subst hr; split_ifs <;> omega
      · have : r.val ≠ α.val := fun heq => hr (Fin.ext heq)
        split_ifs <;> omega
    simp_rw [hp, Finset.sum_add_distrib]
    simp
  have hl : (∑ r : Fin t, if 0 < r.val ∧ r.val ≤ α.val + 1 then (l r : ℤ) else 0) =
      (l ⟨α.val + 1, h⟩ : ℤ) + ∑ r : Fin t, if 0 < r.val ∧ r.val ≤ α.val then (l r : ℤ) else 0 := by
    let α1 : Fin t := ⟨α.val + 1, h⟩
    have hp : ∀ r : Fin t,
        (if 0 < r.val ∧ r.val ≤ α.val + 1 then (l r : ℤ) else 0) =
        (if r = α1 then (l r : ℤ) else 0) + (if 0 < r.val ∧ r.val ≤ α.val then (l r : ℤ) else 0) := by
      intro r
      by_cases hr : r = α1
      · subst hr; dsimp only [α1]; split_ifs <;> omega
      · have : r.val ≠ α.val + 1 := fun heq => hr (Fin.ext heq)
        split_ifs <;> omega
    simp_rw [hp, Finset.sum_add_distrib]
    simp [α1]
  rw [hk, hl]
  omega

lemma frobExp_step {t : ℕ} (ht : 0 < t) (k l : Fin t → ℕ) (α : Fin t) (h : α.val + 1 < t) :
    k α + frobExp ht k l α = l ⟨α.val + 1, h⟩ + frobExp ht k l ⟨α.val + 1, h⟩ := by
  have h1 := minCumulExp_le ht k l α
  have h2 := minCumulExp_le ht k l ⟨α.val + 1, h⟩
  have hstep := cumulExp_step k l α h
  unfold frobExp
  omega

lemma cumulExp_zero {t : ℕ} (ht : 0 < t) (k l : Fin t → ℕ) :
    cumulExp k l ⟨0, ht⟩ = 0 := by
  unfold cumulExp
  have h1 : (∑ r : Fin t, if r.val < 0 then (k r : ℤ) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro r _; simp
  have h2 : (∑ r : Fin t, if 0 < r.val ∧ r.val ≤ 0 then (l r : ℤ) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro r _; split_ifs with h <;> [omega; rfl]
  rw [h1, h2, sub_self]

lemma cumulExp_wrap {t : ℕ} (ht : 0 < t) (k l : Fin t → ℕ)
    (hbal : ∑ i : Fin t, k i = ∑ i : Fin t, l i) (α : Fin t) :
    cumulExp k l (cycIdx ht (α.val + 1)) - cumulExp k l α =
      (k α : ℤ) - (l (cycIdx ht (α.val + 1)) : ℤ) := by
  by_cases hlt : α.val + 1 < t
  · have hcyc : cycIdx ht (α.val + 1) = ⟨α.val + 1, hlt⟩ := by
      ext; simp [cycIdx, Nat.mod_eq_of_lt hlt]
    rw [hcyc]
    exact cumulExp_step k l α hlt
  · have hα : α.val = t - 1 := by omega
    have hcyc : cycIdx ht (α.val + 1) = ⟨0, ht⟩ := by
      ext; simp [cycIdx, show α.val + 1 = t by omega]
    rw [hcyc, cumulExp_zero ht k l]
    unfold cumulExp
    have hk : (k α : ℤ) + (∑ r : Fin t, if r.val < α.val then (k r : ℤ) else 0) =
        ∑ r : Fin t, (k r : ℤ) := by
      have hp : ∀ r : Fin t,
          (k r : ℤ) = (if r = α then (k r : ℤ) else 0) + (if r.val < α.val then (k r : ℤ) else 0) := by
        intro r
        by_cases hr : r = α
        · subst hr; split_ifs <;> omega
        · have : r.val ≠ α.val := fun heq => hr (Fin.ext heq)
          split_ifs <;> omega
      conv_rhs => rw [Finset.sum_congr rfl fun r _ => hp r, Finset.sum_add_distrib]
      simp
    have hl : (l ⟨0, ht⟩ : ℤ) + (∑ r : Fin t, if 0 < r.val ∧ r.val ≤ α.val then (l r : ℤ) else 0) =
        ∑ r : Fin t, (l r : ℤ) := by
      have hp : ∀ r : Fin t,
          (l r : ℤ) = (if r = ⟨0, ht⟩ then (l r : ℤ) else 0) +
            (if 0 < r.val ∧ r.val ≤ α.val then (l r : ℤ) else 0) := by
        intro r
        by_cases hr : r = ⟨0, ht⟩
        · subst hr
          have hz : (⟨0, ht⟩ : Fin t).val = 0 := rfl
          split_ifs <;> omega
        · have : r.val ≠ 0 := fun heq => hr (Fin.ext heq)
          split_ifs <;> omega
      conv_rhs => rw [Finset.sum_congr rfl fun r _ => hp r, Finset.sum_add_distrib]
      simp
    have hbalZ : (∑ r : Fin t, (k r : ℤ)) = ∑ r : Fin t, (l r : ℤ) := by
      exact_mod_cast hbal
    omega

lemma frobExp_wrap {t : ℕ} (ht : 0 < t) (k l : Fin t → ℕ)
    (hbal : ∑ i : Fin t, k i = ∑ i : Fin t, l i) (α : Fin t) :
    k α + frobExp ht k l α =
      l (cycIdx ht (α.val + 1)) + frobExp ht k l (cycIdx ht (α.val + 1)) := by
  have h1 := minCumulExp_le ht k l α
  have h2 := minCumulExp_le ht k l (cycIdx ht (α.val + 1))
  have hw := cumulExp_wrap ht k l hbal α
  unfold frobExp
  omega

lemma cumulExp_rev_selfDual (b : TypeIBlock) (hsd : b.isSelfDual) (α : Fin b.n) :
    cumulExp b.k b.l α.rev = cumulExp b.k b.l α := by
  have hconst : ∀ (m : ℕ) (hm : m < b.n),
      cumulExp b.k b.l (⟨m, hm⟩ : Fin b.n).rev - cumulExp b.k b.l ⟨m, hm⟩ =
      cumulExp b.k b.l (⟨0, b.hn⟩ : Fin b.n).rev - cumulExp b.k b.l ⟨0, b.hn⟩ := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hm' : m < b.n := Nat.lt_of_succ_lt hm
      have h1 := cumulExp_step b.k b.l ⟨m, hm'⟩ hm
      let r1 : Fin b.n := (⟨m + 1, hm⟩ : Fin b.n).rev
      have hr1_lt : r1.val + 1 < b.n := by simp [r1, Fin.val_rev]; omega
      have hr1_succ : (⟨r1.val + 1, hr1_lt⟩ : Fin b.n) = (⟨m, hm'⟩ : Fin b.n).rev := by
        ext; simp [r1, Fin.val_rev]; omega
      have h2 := cumulExp_step b.k b.l r1 hr1_lt
      rw [hr1_succ] at h2
      have hsd1 : b.k ⟨m, hm'⟩ = b.l (⟨m, hm'⟩ : Fin b.n).rev := hsd ⟨m, hm'⟩
      have hsd2 : b.k r1 = b.l ⟨m + 1, hm⟩ := by
        have := hsd r1
        simpa [r1, Fin.rev_rev] using this
      have ih' := ih hm'
      dsimp only [r1] at h1 h2 hsd1 hsd2 ih'
      omega
  have hrev0 := hconst ((⟨0, b.hn⟩ : Fin b.n).rev).val ((⟨0, b.hn⟩ : Fin b.n).rev).isLt
  have h0rev_eq : (⟨((⟨0, b.hn⟩ : Fin b.n).rev).val, ((⟨0, b.hn⟩ : Fin b.n).rev).isLt⟩ : Fin b.n) =
      (⟨0, b.hn⟩ : Fin b.n).rev := rfl
  rw [h0rev_eq, Fin.rev_rev] at hrev0
  have hα := hconst α.val α.isLt
  have hα_eq : (⟨α.val, α.isLt⟩ : Fin b.n) = α := rfl
  rw [hα_eq] at hα
  omega

lemma frobExp_rev_selfDual (b : TypeIBlock) (hsd : b.isSelfDual) (α : Fin b.n) :
    frobExp b.hn b.k b.l α.rev = frobExp b.hn b.k b.l α := by
  unfold frobExp
  rw [cumulExp_rev_selfDual b hsd α]

lemma cycRefl_val {t : ℕ} (ht : 0 < t) (r0 i : Fin t) :
    (cycRefl ht r0 i).val = if i.val ≤ r0.val then r0.val - i.val else r0.val + t - i.val := by
  simp only [cycRefl]
  split_ifs with h
  · have h1 : r0.val + t - i.val = (r0.val - i.val) + t := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (show r0.val - i.val < t by omega)]
  · exact Nat.mod_eq_of_lt (show r0.val + t - i.val < t by omega)

lemma cycRefl_invol {t : ℕ} (ht : 0 < t) (r0 i : Fin t) :
    cycRefl ht r0 (cycRefl ht r0 i) = i := by
  ext
  rw [cycRefl_val, cycRefl_val]
  split_ifs <;> omega

lemma cycRefl_succ {t : ℕ} (ht : 0 < t) (r0 i : Fin t) :
    cycRefl ht r0 (cycIdx ht (i.val + 1)) = cycPrev ht (cycRefl ht r0 i) := by
  ext
  have hprev : ∀ x : Fin t, (cycPrev ht x).val = if x.val = 0 then t - 1 else x.val - 1 := by
    intro x
    simp only [cycPrev]
    split_ifs with hx
    · rw [hx, Nat.mod_eq_of_lt (show 0 + t - 1 < t by omega)]
      omega
    · have : x.val + t - 1 = (x.val - 1) + t := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (show x.val - 1 < t by omega)]
  have hidx : (cycIdx ht (i.val + 1)).val = if i.val + 1 < t then i.val + 1 else 0 := by
    simp only [cycIdx]
    split_ifs with hi
    · exact Nat.mod_eq_of_lt hi
    · have : i.val + 1 = t := by omega
      rw [this, Nat.mod_self]
  rw [cycRefl_val, hprev, cycRefl_val, hidx]
  split_ifs <;> omega

lemma cumulExp_cycRefl_selfDual {F : Type*} [Zero F] (b : TypeIIBlock F)
    (r0 : Fin b.t) (hsd : ∀ i : Fin b.t, b.k i = b.l (cycRefl b.ht r0 i)) (α : Fin b.t) :
    cumulExp b.k b.l (cycRefl b.ht r0 α) = cumulExp b.k b.l α := by
  have hconst : ∀ (m : ℕ) (hm : m < b.t),
      cumulExp b.k b.l (cycRefl b.ht r0 ⟨m, hm⟩) - cumulExp b.k b.l ⟨m, hm⟩ =
      cumulExp b.k b.l (cycRefl b.ht r0 ⟨0, b.ht⟩) - cumulExp b.k b.l ⟨0, b.ht⟩ := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hm' : m < b.t := Nat.lt_of_succ_lt hm
      have h1 := cumulExp_step b.k b.l ⟨m, hm'⟩ hm
      let a0 : Fin b.t := ⟨m, hm'⟩
      let a1 : Fin b.t := ⟨m + 1, hm⟩
      have ha1 : a1 = cycIdx b.ht (a0.val + 1) := by
        ext; simp [a0, a1, cycIdx, Nat.mod_eq_of_lt hm]
      let r1 : Fin b.t := cycRefl b.ht r0 a1
      have hr1_succ : cycIdx b.ht (r1.val + 1) = cycRefl b.ht r0 a0 := by
        have := cycRefl_succ b.ht r0 a0
        rw [← ha1] at this
        change cycIdx b.ht ((cycRefl b.ht r0 a1).val + 1) = cycRefl b.ht r0 a0
        rw [this, cycIdx_succ_cycPrev]
      have h2 := cumulExp_wrap b.ht b.k b.l b.balanced r1
      rw [hr1_succ] at h2
      have hsd1 : b.k a0 = b.l (cycRefl b.ht r0 a0) := hsd a0
      have hsd2 : b.k r1 = b.l a1 := by
        have := hsd r1
        simpa [r1, cycRefl_invol] using this
      have ih' := ih hm'
      dsimp only [a0, a1, r1] at h1 h2 hsd1 hsd2 ih'
      omega
  have href0 := hconst (cycRefl b.ht r0 ⟨0, b.ht⟩).val (cycRefl b.ht r0 ⟨0, b.ht⟩).isLt
  have href0' :
      cumulExp b.k b.l ⟨0, b.ht⟩ - cumulExp b.k b.l (cycRefl b.ht r0 ⟨0, b.ht⟩) =
      cumulExp b.k b.l (cycRefl b.ht r0 ⟨0, b.ht⟩) - cumulExp b.k b.l ⟨0, b.ht⟩ := by
    simpa [Fin.eta, cycRefl_invol] using href0
  have hα := hconst α.val α.isLt
  have hα' :
      cumulExp b.k b.l (cycRefl b.ht r0 α) - cumulExp b.k b.l α =
      cumulExp b.k b.l (cycRefl b.ht r0 ⟨0, b.ht⟩) - cumulExp b.k b.l ⟨0, b.ht⟩ := by
    simpa [Fin.eta] using hα
  omega

lemma frobExp_cycRefl_selfDual {F : Type*} [Zero F] (b : TypeIIBlock F)
    (r0 : Fin b.t) (hsd : ∀ i : Fin b.t, b.k i = b.l (cycRefl b.ht r0 i)) (α : Fin b.t) :
    frobExp b.ht b.k b.l (cycRefl b.ht r0 α) = frobExp b.ht b.k b.l α := by
  unfold frobExp
  rw [cumulExp_cycRefl_selfDual b r0 hsd α]

/-! ### Matrix Frobenius Properties -/

lemma pow_char_pow_add {F : Type*} [CommSemiring F] {p : ℕ} [CharP F p] (hp : Nat.Prime p)
    (x y : F) (r : ℕ) : (x + y) ^ (p ^ r) = x ^ (p ^ r) + y ^ (p ^ r) := by
  have : Fact p.Prime := ⟨hp⟩
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_pow_char]

lemma pow_char_pow_sum {F : Type*} [CommSemiring F] {p : ℕ} [CharP F p] (hp : Nat.Prime p)
    {ι : Type*} (s : Finset ι) (f : ι → F) (r : ℕ) :
    (∑ i ∈ s, f i) ^ (p ^ r) = ∑ i ∈ s, (f i) ^ (p ^ r) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero_pow (pow_ne_zero r hp.ne_zero)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pow_char_pow_add hp, ih]

lemma matFrob_mul {F : Type*} [CommRing F] {p : ℕ} [CharP F p] (hp : Nat.Prime p)
    {l m n : ℕ} (r : ℕ) (A : Matrix (Fin l) (Fin m) F) (B : Matrix (Fin m) (Fin n) F) :
    matFrob p r (A * B) = matFrob p r A * matFrob p r B := by
  ext i j
  simp only [matFrob, Matrix.mul_apply]
  rw [pow_char_pow_sum hp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_pow]

lemma matFrob_one {F : Type*} [CommRing F] {p : ℕ} (hp : Nat.Prime p) {m : ℕ} (r : ℕ) :
    matFrob p r (1 : Matrix (Fin m) (Fin m) F) = 1 := by
  ext i j
  simp only [matFrob, Matrix.one_apply]
  split_ifs
  · exact one_pow _
  · exact zero_pow (pow_ne_zero r hp.ne_zero)

lemma matFrob_transpose {F : Type*} [CommRing F] {p : ℕ} {m n : ℕ} (r : ℕ)
    (A : Matrix (Fin m) (Fin n) F) :
    (matFrob p r A).transpose = matFrob p r A.transpose := rfl

lemma matFrob_matFrob {F : Type*} [CommRing F] {p : ℕ} {m n : ℕ} (a b : ℕ)
    (A : Matrix (Fin m) (Fin n) F) :
    matFrob p a (matFrob p b A) = matFrob p (a + b) A := by
  ext i j
  simp only [matFrob, ← pow_mul, ← pow_add, add_comm]

lemma matFrob_stdSympJ {F : Type*} [CommRing F] {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (m r : ℕ) :
    matFrob p r (stdSympJ F m) = stdSympJ F m := by
  have hodd : Odd (p ^ r) := Odd.pow (hp.odd_of_ne_two (by omega))
  ext i j
  simp only [matFrob, stdSympJ]
  split_ifs
  · exact one_pow _
  · exact zero_pow (pow_ne_zero r hp.ne_zero)
  · exact hodd.neg_one_pow
  · exact zero_pow (pow_ne_zero r hp.ne_zero)

/-! ### Backward Polynomial Normalization `normPolyVec` -/

lemma normPolyVec_zero {F : Type*} [Field F] (s : ℕ) (c : ℕ → F) (n : ℕ) :
    normPolyVec s c n ⟨0, Nat.zero_lt_succ n⟩ = (c (s - 1))⁻¹ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold normPolyVec
    change Fin.snoc (α := fun _ => F) (normPolyVec s c n) _ (Fin.castSucc ⟨0, Nat.zero_lt_succ n⟩) = _
    rw [Fin.snoc_castSucc]
    exact ih

lemma normPolyVec_prefix {F : Type*} [Field F] (s : ℕ) (c : ℕ → F)
    (m n : ℕ) (hmn : m ≤ n) (j : Fin (m + 1)) :
    normPolyVec s c n ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.add_le_add_right hmn 1)⟩ =
      normPolyVec s c m j := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0
    rfl
  | succ n ih =>
    by_cases h : m = n + 1
    · subst h; rfl
    · have hle : m ≤ n := by omega
      have hlt : j.val < n + 1 := Nat.lt_of_lt_of_le j.isLt (Nat.add_le_add_right hle 1)
      change Fin.snoc (α := fun _ => F) (normPolyVec s c n) _ (Fin.castSucc ⟨j.val, hlt⟩) =
        normPolyVec s c m j
      rw [Fin.snoc_castSucc]
      exact ih hle

lemma normPolyVec_last {F : Type*} [Field F] (s : ℕ) (c : ℕ → F) (n : ℕ) :
    normPolyVec s c (n + 1) ⟨n + 1, Nat.lt_succ_self (n + 1)⟩ =
      -(c (s - 1))⁻¹ * ∑ j : Fin (n + 1), normPolyVec s c n j * c (s - 1 - (n + 1) + j.val) := by
  change Fin.snoc (α := fun _ => F) (normPolyVec s c n) _ (Fin.last (n + 1)) = _
  rw [Fin.snoc_last]

lemma normPolyVec_orthog {F : Type*} [Field F] (sPred : ℕ) (c : ℕ → F) (hc : c sPred ≠ 0) :
    let s := sPred + 1
    let α := normPolyVec s c sPred
    α ⟨0, Nat.zero_lt_succ sPred⟩ ≠ 0 ∧
    ∀ k : Fin s,
      (∑ j : Fin (s - k.val),
        α ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le s k.val)⟩ * c (k.val + j.val)) =
      if k.val = sPred then 1 else 0 := by
  dsimp only
  constructor
  · rw [normPolyVec_zero]
    exact inv_ne_zero hc
  · intro k
    split_ifs with hk
    · have hsub : sPred + 1 - k.val = 1 := by omega
      have hsum :
          (∑ j : Fin (sPred + 1 - k.val),
            normPolyVec (sPred + 1) c sPred
              ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.sub_le (sPred + 1) k.val)⟩ *
              c (k.val + j.val)) =
          normPolyVec (sPred + 1) c sPred ⟨0, Nat.zero_lt_succ sPred⟩ * c (k.val + 0) := by
        let e : Fin 1 ≃ Fin (sPred + 1 - k.val) := finCongr hsub.symm
        rw [← Fintype.sum_equiv e (fun j : Fin 1 =>
          normPolyVec (sPred + 1) c sPred ⟨j.val, by omega⟩ * c (k.val + j.val)) _ (fun _ => rfl)]
        rw [Fin.sum_univ_one]
        rfl
      rw [hsum, normPolyVec_zero]
      simpa [hk] using inv_mul_cancel₀ hc
    · set n := sPred - 1 - k.val with hn_def
      have hsub : sPred + 1 - k.val = n + 2 := by omega
      have hn1_le : n + 1 ≤ sPred := by omega
      have hn_le : n ≤ sPred := by omega
      have hk_eq : k.val = sPred - (n + 1) := by omega
      let e : Fin (n + 2) ≃ Fin (sPred + 1 - k.val) := finCongr hsub.symm
      rw [← Fintype.sum_equiv e (fun j : Fin (n + 2) =>
        normPolyVec (sPred + 1) c sPred ⟨j.val, by omega⟩ * c (k.val + j.val)) _ (fun _ => rfl)]
      rw [Fin.sum_univ_castSucc]
      have hlast_idx : (Fin.last (n + 1)).val = n + 1 := Fin.val_last (n + 1)
      have hlast_val :
          normPolyVec (sPred + 1) c sPred ⟨(Fin.last (n + 1)).val, by omega⟩ =
            -(c sPred)⁻¹ * ∑ j : Fin (n + 1),
              normPolyVec (sPred + 1) c sPred ⟨j.val, by omega⟩ * c (k.val + j.val) := by
        have hpref := normPolyVec_prefix (sPred + 1) c (n + 1) sPred hn1_le ⟨n + 1, Nat.lt_succ_self _⟩
        have heq1 : normPolyVec (sPred + 1) c sPred ⟨(Fin.last (n + 1)).val, by omega⟩ =
            normPolyVec (sPred + 1) c (n + 1) ⟨n + 1, Nat.lt_succ_self _⟩ := by
          simpa [hlast_idx] using hpref
        rw [heq1, normPolyVec_last, show sPred + 1 - 1 = sPred by omega, ← hk_eq]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← normPolyVec_prefix (sPred + 1) c n sPred hn_le j]
      have hkc : k.val + (Fin.last (n + 1)).val = sPred := by
        rw [hlast_idx]; omega
      rw [hlast_val, hkc]
      have hcancel : (-(c sPred)⁻¹ * ∑ j : Fin (n + 1),
          normPolyVec (sPred + 1) c sPred ⟨j.val, by omega⟩ * c (k.val + j.val)) * c sPred =
          -(∑ j : Fin (n + 1),
            normPolyVec (sPred + 1) c sPred ⟨j.val, by omega⟩ * c (k.val + j.val)) := by
        rw [neg_mul, neg_mul, mul_assoc, mul_comm (∑ j : Fin (n + 1), _), ← mul_assoc,
          inv_mul_cancel₀ hc, one_mul]
      rw [hcancel]
      have hsum_eq :
          (∑ i : Fin (n + 1),
            normPolyVec (sPred + 1) c sPred ⟨(Fin.castSucc i).val, by omega⟩ *
              c (k.val + (Fin.castSucc i).val)) =
          ∑ j : Fin (n + 1),
            normPolyVec (sPred + 1) c sPred ⟨j.val, by omega⟩ * c (k.val + j.val) := by
        refine Finset.sum_congr rfl fun j _ => rfl
      rw [hsum_eq, add_neg_cancel]

/-! ### Self-Adjoint Skew Form Power Identity -/

lemma skew_selfAdj_pow {F : Type u} [Field F] {V : Type u} [AddCommGroup V] [Module F V]
    (B : V →ₗ[F] V →ₗ[F] F) (N : V →ₗ[F] V)
    (hskew : ∀ x y : V, B y x = -B x y)
    (hsadj : ∀ x y : V, B x (N y) = B (N x) y)
    (r : ℕ) (x y : V) : B y ((N ^ r) x) = -B x ((N ^ r) y) := by
  have hpow : ∀ k (a b : V), B a ((N ^ k) b) = B ((N ^ k) a) b := by
    intro k
    induction k with
    | zero => intro a b; simp
    | succ k ih =>
      intro a b
      calc B a ((N ^ (k + 1)) b)
          = B a (N ((N ^ k) b)) := by rw [pow_succ', Module.End.mul_apply]
        _ = B (N a) ((N ^ k) b) := hsadj _ _
        _ = B ((N ^ k) (N a)) b := ih _ _
        _ = B ((N ^ (k + 1)) a) b := by rw [pow_succ, Module.End.mul_apply]
  rw [hskew, hpow]

/-! ### Full Proof of Proposition 5.2 -/

/-- Proof of Proposition 5.2 (`prop_5_2_strict_section`). -/
theorem prop_5_2_strict_section_proof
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
      ∀ (r : ℕ) (u v : V), B v ((N ^ r) u) = -B u ((N ^ r) v)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    exact ⟨frobExp_exists_zero b.hn b.k b.l, frobExp_step b.hn b.k b.l, frobExp_rev_selfDual b⟩
  · intro b
    exact ⟨frobExp_exists_zero b.ht b.k b.l, frobExp_wrap b.ht b.k b.l b.balanced,
      frobExp_cycRefl_selfDual b⟩
  · intro b m g gInv hg
    constructor
    · intro α
      rw [matFrob_transpose, Matrix.transpose_transpose, ← matFrob_mul hp, hg, matFrob_one hp]
    · intro α h
      rw [matFrob_matFrob, matFrob_matFrob, matFrob_transpose, Matrix.transpose_transpose,
        frobExp_step b.hn b.k b.l α h, ← matFrob_mul hp, hg, matFrob_one hp]
  · intro b hsd m g hg
    constructor
    · intro α
      dsimp only
      rw [frobExp_rev_selfDual b hsd α, matFrob_transpose, ← matFrob_stdSympJ hp hp2 m (frobExp b.hn b.k b.l α),
        ← matFrob_mul hp, ← matFrob_mul hp, hg, matFrob_stdSympJ hp hp2]
    · intro α h
      dsimp only
      rw [frobExp_rev_selfDual b hsd ⟨α.val + 1, h⟩, matFrob_matFrob, matFrob_matFrob,
        matFrob_transpose, frobExp_step b.hn b.k b.l α h,
        ← matFrob_stdSympJ hp hp2 m (b.l ⟨α.val + 1, h⟩ + frobExp b.hn b.k b.l ⟨α.val + 1, h⟩),
        ← matFrob_mul hp, ← matFrob_mul hp, hg, matFrob_stdSympJ hp hp2]
  · intro b m g gInv hg
    constructor
    · intro α
      rw [matFrob_transpose, Matrix.transpose_transpose, ← matFrob_mul hp, hg, matFrob_one hp]
    · intro α
      rw [matFrob_matFrob, matFrob_matFrob, matFrob_transpose, Matrix.transpose_transpose,
        frobExp_wrap b.ht b.k b.l b.balanced α, ← matFrob_mul hp, hg, matFrob_one hp]
  · intro sPred c hc
    exact normPolyVec_orthog sPred c hc
  · intro V _ _ B N hskew hsadj r u v
    exact skew_selfAdj_pow B N hskew hsadj r u v

end PremetStrade

end
