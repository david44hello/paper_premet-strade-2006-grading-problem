/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import PremetStrade.Defs.ReductiveModel
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace PremetStrade

/-- Cyclic predecessor `(i + t - 1) % t` inverting `cycIdx ht (i + 1)`. -/
def cycPrev {t : ℕ} (ht : 0 < t) (i : Fin t) : Fin t :=
  ⟨(i.val + t - 1) % t, Nat.mod_lt _ ht⟩

lemma cycIdx_succ_cycPrev {t : ℕ} (ht : 0 < t) (j : Fin t) :
    cycIdx ht ((cycPrev ht j).val + 1) = j := by
  ext
  simp only [cycIdx, cycPrev]
  by_cases hj : j.val = 0
  · have hlt : 0 + t - 1 < t := by omega
    rw [hj, Nat.mod_eq_of_lt hlt]
    have h2 : 0 + t - 1 + 1 = t := by omega
    rw [h2, Nat.mod_self]
  · have h1 : (j.val + t - 1) % t = j.val - 1 := by
      have : j.val + t - 1 = (j.val - 1) + t := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (show j.val - 1 < t by omega)]
    rw [h1]
    have h2 : j.val - 1 + 1 = j.val := by omega
    rw [h2, Nat.mod_eq_of_lt j.isLt]

lemma cycPrev_cycIdx_succ {t : ℕ} (ht : 0 < t) (i : Fin t) :
    cycPrev ht (cycIdx ht (i.val + 1)) = i := by
  ext
  simp only [cycIdx, cycPrev]
  by_cases hi : i.val + 1 < t
  · rw [Nat.mod_eq_of_lt hi]
    have : i.val + 1 + t - 1 = i.val + t := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have heq : i.val + 1 = t := by omega
    rw [heq, Nat.mod_self]
    have : 0 + t - 1 = i.val := by omega
    rw [this, Nat.mod_eq_of_lt i.isLt]

/-- The cyclic shift `i ↦ i + 1 (mod t)` as an equivalence on `Fin t`. -/
def cycShiftEquiv {t : ℕ} (ht : 0 < t) : Fin t ≃ Fin t where
  toFun i := cycIdx ht (i.val + 1)
  invFun j := cycPrev ht j
  left_inv := cycPrev_cycIdx_succ ht
  right_inv := cycIdx_succ_cycPrev ht

/-- Exponent-matching identity `p^{l_j} * E_{prev(j)} = p^{k_j} * E_j` along a balanced cycle. -/
private lemma rigidityExpE_match {p t : ℕ} (ht : 0 < t) (k l : Fin t → ℕ)
    (hbal : ∑ r : Fin t, k r = ∑ r : Fin t, l r) (j : Fin t) :
    p ^ l j * rigidityExpE p k l (cycPrev ht j) = p ^ k j * rigidityExpE p k l j := by
  simp only [rigidityExpE, ← pow_add]
  congr 1
  by_cases hj : j.val = 0
  · have hprev : (cycPrev ht j).val = t - 1 := by
      simp only [cycPrev, hj]
      have hlt : 0 + t - 1 < t := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    have h1 : (∑ r : Fin t, if (cycPrev ht j).val < r.val then k r else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      rw [hprev]
      split_ifs with hr
      · omega
      · rfl
    have h2 : l j + (∑ r : Fin t, if 0 < r.val ∧ r.val ≤ (cycPrev ht j).val then l r else 0) =
        ∑ r : Fin t, l r := by
      have hsplit : ∑ r : Fin t, l r =
          (∑ r : Fin t, if r = j then l r else 0) +
          (∑ r : Fin t, if r ≠ j then l r else 0) := by
        rw [← Finset.sum_add_distrib]
        congr 1
        ext r
        split_ifs <;> omega
      rw [hsplit]
      congr 1
      · simp
      · apply Finset.sum_congr rfl
        intro r _
        rw [hprev]
        split_ifs with hA hB hB
        · rfl
        · exfalso; apply hB; intro heq; subst heq; omega
        · exfalso
          have : r.val ≠ 0 := fun h0 => hB (Fin.ext (by omega))
          exact hA ⟨by omega, by omega⟩
        · rfl
    have h3 : k j + (∑ r : Fin t, if j.val < r.val then k r else 0) = ∑ r : Fin t, k r := by
      have hsplit : ∑ r : Fin t, k r =
          (∑ r : Fin t, if r = j then k r else 0) +
          (∑ r : Fin t, if r ≠ j then k r else 0) := by
        rw [← Finset.sum_add_distrib]
        congr 1
        ext r
        split_ifs <;> omega
      rw [hsplit]
      congr 1
      · simp
      · apply Finset.sum_congr rfl
        intro r _
        split_ifs with hA hB hB
        · rfl
        · exfalso; apply hB; intro heq; subst heq; omega
        · exfalso
          have : r.val ≠ 0 := fun h0 => hB (Fin.ext (by omega))
          exact hA (by omega)
        · rfl
    have h4 : (∑ r : Fin t, if 0 < r.val ∧ r.val ≤ j.val then l r else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      split_ifs with hr
      · omega
      · rfl
    rw [h1, h4, zero_add, add_zero, h2, h3, hbal]
  · have hprev : (cycPrev ht j).val = j.val - 1 := by
      simp only [cycPrev]
      have : j.val + t - 1 = (j.val - 1) + t := by omega
      rw [this, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (show j.val - 1 < t by omega)
    have hk_eq : (∑ r : Fin t, if (cycPrev ht j).val < r.val then k r else 0) =
        k j + ∑ r : Fin t, if j.val < r.val then k r else 0 := by
      have hpoint : ∀ r : Fin t,
          (if (cycPrev ht j).val < r.val then k r else 0) =
          (if r = j then k r else 0) + (if j.val < r.val then k r else 0) := by
        intro r
        rw [hprev]
        by_cases hrj : r = j
        · subst hrj
          split_ifs <;> omega
        · have hrne : r.val ≠ j.val := fun h => hrj (Fin.ext h)
          split_ifs <;> omega
      simp_rw [hpoint, Finset.sum_add_distrib]
      simp
    have hl_eq : (∑ r : Fin t, if 0 < r.val ∧ r.val ≤ j.val then l r else 0) =
        l j + ∑ r : Fin t, if 0 < r.val ∧ r.val ≤ (cycPrev ht j).val then l r else 0 := by
      have hpoint : ∀ r : Fin t,
          (if 0 < r.val ∧ r.val ≤ j.val then l r else 0) =
          (if r = j then l r else 0) + (if 0 < r.val ∧ r.val ≤ (cycPrev ht j).val then l r else 0) := by
        intro r
        rw [hprev]
        by_cases hrj : r = j
        · subst hrj
          split_ifs <;> omega
        · have hrne : r.val ≠ j.val := fun h => hrj (Fin.ext h)
          split_ifs <;> omega
      simp_rw [hpoint, Finset.sum_add_distrib]
      simp
    rw [hk_eq, hl_eq]
    omega

/-- Proof of Lemma 5.1 (`lem_5_1_conformal_rigidity`). -/
theorem lem_5_1_conformal_rigidity_proof
    {F : Type*} [Field F] {p : ℕ} (hp2 : 2 ≤ p)
    (b : TypeIIBlock F) :
    0 < rigidityExponentN p b.ht b.k b.l ∧
    ∀ (d0 : ℕ) (C : Fˣ) (d d' : Fin b.t → Fˣ),
      (∀ i : Fin b.t, d i * d' i = C ^ d0) →
      (∀ i : Fin b.t,
        (d i) ^ (p ^ b.k i) * (d' (cycIdx b.ht (i.val + 1))) ^ (p ^ b.l (cycIdx b.ht (i.val + 1))) =
          C ^ d0) →
      C ^ (d0 * rigidityExponentN p b.ht b.k b.l) = 1 := by
  constructor
  · unfold rigidityExponentN
    let i0 : Fin b.t := ⟨0, b.ht⟩
    have hEpos : 0 < rigidityExpE p b.k b.l i0 := by
      unfold rigidityExpE
      exact pow_pos (by omega) _
    have hpow : 2 ≤ p ^ b.l (cycIdx b.ht (i0.val + 1)) := by
      calc 2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ b.l (cycIdx b.ht (i0.val + 1)) :=
          Nat.pow_le_pow_right (by omega) (b.hl _)
    have hterm : 0 < rigidityExpE p b.k b.l i0 * (p ^ b.l (cycIdx b.ht (i0.val + 1)) - 1) :=
      Nat.mul_pos hEpos (by omega)
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum
        (f := fun i : Fin b.t => rigidityExpE p b.k b.l i * (p ^ b.l (cycIdx b.ht (i.val + 1)) - 1))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0))
  · intro d0 C d d' h1 h2
    have hstep : ∀ i : Fin b.t,
        (d i) ^ (p ^ b.k i * rigidityExpE p b.k b.l i) *
          C ^ (d0 * (rigidityExpE p b.k b.l i * (p ^ b.l (cycIdx b.ht (i.val + 1)) - 1))) =
        (d (cycIdx b.ht (i.val + 1))) ^
          (p ^ b.l (cycIdx b.ht (i.val + 1)) * rigidityExpE p b.k b.l i) := by
      intro i
      set j := cycIdx b.ht (i.val + 1)
      have hlj_pos : 1 ≤ p ^ b.l j := Nat.one_le_pow _ _ (by omega)
      have hlj_split : p ^ b.l j = 1 + (p ^ b.l j - 1) := by omega
      have hmul :
          (d i) ^ (p ^ b.k i) * (C ^ d0) ^ (p ^ b.l j) =
          C ^ d0 * (d j) ^ (p ^ b.l j) := by
        calc (d i) ^ (p ^ b.k i) * (C ^ d0) ^ (p ^ b.l j)
            = (d i) ^ (p ^ b.k i) * (d j * d' j) ^ (p ^ b.l j) := by rw [h1 j]
          _ = ((d i) ^ (p ^ b.k i) * (d' j) ^ (p ^ b.l j)) * (d j) ^ (p ^ b.l j) := by
                rw [mul_pow, mul_comm ((d j) ^ (p ^ b.l j)), mul_assoc]
          _ = C ^ d0 * (d j) ^ (p ^ b.l j) := by rw [h2 i]
      have helim : (d i) ^ (p ^ b.k i) * (C ^ d0) ^ (p ^ b.l j - 1) = (d j) ^ (p ^ b.l j) := by
        apply mul_left_cancel (a := C ^ d0)
        calc C ^ d0 * ((d i) ^ (p ^ b.k i) * (C ^ d0) ^ (p ^ b.l j - 1))
            = (d i) ^ (p ^ b.k i) * ((C ^ d0) ^ 1 * (C ^ d0) ^ (p ^ b.l j - 1)) := by
                rw [pow_one, mul_left_comm]
          _ = (d i) ^ (p ^ b.k i) * (C ^ d0) ^ (p ^ b.l j) := by
                rw [← pow_add, ← hlj_split]
          _ = C ^ d0 * (d j) ^ (p ^ b.l j) := hmul
      have hpowE := congrArg (fun x : Fˣ => x ^ rigidityExpE p b.k b.l i) helim
      simpa [mul_pow, ← pow_mul, mul_assoc, mul_left_comm, mul_comm] using hpowE
    have hprod :
        (∏ i : Fin b.t, (d i) ^ (p ^ b.k i * rigidityExpE p b.k b.l i)) *
          (∏ i : Fin b.t, C ^ (d0 * (rigidityExpE p b.k b.l i * (p ^ b.l (cycIdx b.ht (i.val + 1)) - 1)))) =
        ∏ i : Fin b.t,
          (d (cycIdx b.ht (i.val + 1))) ^
            (p ^ b.l (cycIdx b.ht (i.val + 1)) * rigidityExpE p b.k b.l i) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => hstep i
    have hrhs :
        (∏ i : Fin b.t,
          (d (cycIdx b.ht (i.val + 1))) ^
            (p ^ b.l (cycIdx b.ht (i.val + 1)) * rigidityExpE p b.k b.l i)) =
        ∏ j : Fin b.t, (d j) ^ (p ^ b.k j * rigidityExpE p b.k b.l j) := by
      refine Fintype.prod_equiv (cycShiftEquiv b.ht) _ _ fun i => ?_
      change (d (cycIdx b.ht (i.val + 1))) ^
          (p ^ b.l (cycIdx b.ht (i.val + 1)) * rigidityExpE p b.k b.l i) =
        (d (cycIdx b.ht (i.val + 1))) ^
          (p ^ b.k (cycIdx b.ht (i.val + 1)) * rigidityExpE p b.k b.l (cycIdx b.ht (i.val + 1)))
      set j := cycIdx b.ht (i.val + 1)
      have hi : i = cycPrev b.ht j := (cycPrev_cycIdx_succ b.ht i).symm
      rw [hi, rigidityExpE_match b.ht b.k b.l b.balanced j]
    have hCprod :
        (∏ i : Fin b.t,
          C ^ (d0 * (rigidityExpE p b.k b.l i * (p ^ b.l (cycIdx b.ht (i.val + 1)) - 1)))) =
        C ^ (d0 * rigidityExponentN p b.ht b.k b.l) := by
      rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
      rfl
    rw [hrhs, hCprod] at hprod
    exact mul_left_cancel (a := ∏ i : Fin b.t, (d i) ^ (p ^ b.k i * rigidityExpE p b.k b.l i))
      (hprod.trans (mul_one _).symm)

end PremetStrade

end
