/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import PremetStrade.Defs.ReductiveModel
public import PremetStrade.Proofs.DividedPowerMaps
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.Wilson

@[expose] public section

namespace PremetStrade

/-! ### Helper Arithmetic for Lemma B.1: Wilson, Geometric Sum, and Base-`p` Valuation -/

/-- Exact geometric sum `(p - 1) * ((p^r - 1) / (p - 1)) = p^r - 1` for `p ≥ 2`. -/
lemma geom_sum_mul (p r : ℕ) (hp : 2 ≤ p) :
    (p - 1) * ((p ^ r - 1) / (p - 1)) = p ^ r - 1 := by
  have hdvd : (p - 1) ∣ (p ^ r - 1) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rcases ih with ⟨q, hq⟩
      have h1 : 1 ≤ p ^ r := Nat.one_le_pow r p (by omega)
      refine ⟨p * q + 1, ?_⟩
      have h1 : 1 ≤ p ^ r := Nat.one_le_pow r p (by omega)
      have h2 : 1 ≤ p ^ (r + 1) := Nat.one_le_pow (r + 1) p (by omega)
      have hmul : (p - 1) * (p * q + 1) = p * ((p - 1) * q) + (p - 1) := by ring
      rw [hmul, ← hq]
      zify [h1, h2, (by omega : 1 ≤ p)]
      rw [pow_succ']
      ring
  exact Nat.mul_div_cancel' hdvd

lemma geom_sum_succ (p r : ℕ) (hp : 2 ≤ p) :
    (p ^ (r + 1) - 1) / (p - 1) = p ^ r + (p ^ r - 1) / (p - 1) := by
  have hp1 : 0 < p - 1 := by omega
  apply Nat.eq_of_mul_eq_mul_left hp1
  rw [geom_sum_mul p (r + 1) hp, mul_add, geom_sum_mul p r hp]
  have h1 : 1 ≤ p ^ r := Nat.one_le_pow r p (by omega)
  have h2 : 1 ≤ p ^ (r + 1) := Nat.one_le_pow (r + 1) p (by omega)
  zify [h1, h2, (by omega : 1 ≤ p)]
  rw [pow_succ']
  ring

/-- Product factorization `(p * N)! = p^N * N! * ∏_{a < N} ∏_{b=1}^{p-1} (a * p + b)`. -/
lemma factorial_mul_prime_factor (p N : ℕ) (hp : 1 ≤ p) :
    (p * N).factorial =
      p ^ N * N.factorial *
        ∏ a ∈ Finset.range N, ∏ b ∈ Finset.Icc 1 (p - 1), (a * p + b) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
    have hstep : (p * (N + 1)).factorial =
        (p * N).factorial * (p * (N + 1)) * ∏ b ∈ Finset.Icc 1 (p - 1), (N * p + b) := by
      have hfac_prod : ∀ k : ℕ, k.factorial = ∏ i ∈ Finset.Icc 1 k, i := by
        intro k
        induction k with
        | zero => simp
        | succ k ihk =>
          rw [Nat.factorial_succ, ihk, Finset.prod_Icc_succ_top (Nat.succ_pos k), mul_comm]
      rw [hfac_prod (p * (N + 1)), hfac_prod (p * N)]
      have hsplit : Finset.Icc 1 (p * (N + 1)) =
          Finset.Icc 1 (p * N) ∪ Finset.Icc (p * N + 1) (p * (N + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_union]
        have hle : p * N ≤ p * (N + 1) := Nat.mul_le_mul_left p (Nat.le_succ N)
        omega
      have hdisj : Disjoint (Finset.Icc 1 (p * N)) (Finset.Icc (p * N + 1) (p * (N + 1))) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_Icc] at hx1 hx2; omega
      rw [hsplit, Finset.prod_union hdisj]
      have htail : ∏ i ∈ Finset.Icc (p * N + 1) (p * (N + 1)), i =
          (p * (N + 1)) * ∏ b ∈ Finset.Icc 1 (p - 1), (N * p + b) := by
        have htop : p * N + 1 ≤ p * (N + 1) := by rw [Nat.mul_succ]; omega
        have hpeel : Finset.Icc (p * N + 1) (p * (N + 1)) =
            insert (p * (N + 1)) (Finset.Icc (p * N + 1) (p * (N + 1) - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hpeel, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
        congr 1
        refine Finset.prod_bij (fun x _ => x - p * N) ?_ ?_ ?_ ?_
        · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; rw [Nat.mul_succ] at hx; omega
        · intro x₁ h₁ x₂ h₂ heq; simp only [Finset.mem_Icc] at h₁ h₂; omega
        · intro b hb; simp only [Finset.mem_Icc] at hb
          refine ⟨p * N + b, ?_, by omega⟩
          simp only [Finset.mem_Icc]; rw [Nat.mul_succ]; omega
        · intro x hx; simp only [Finset.mem_Icc] at hx; rw [Nat.mul_comm N p]; omega
      rw [htail]; ring
    rw [hstep, ih]; ring

/-- Divisibility `p^{(p^r - 1)/(p - 1)} ∣ (p^r)!` and exact quotient recursion. -/
lemma prime_pow_dvd_factorial_pow (p r : ℕ) (hp : 2 ≤ p) :
    p ^ ((p ^ r - 1) / (p - 1)) ∣ (p ^ r).factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [geom_sum_succ p r hp, pow_add, pow_succ']
    rw [factorial_mul_prime_factor p (p ^ r) (by omega)]
    rcases ih with ⟨q, hq⟩
    refine ⟨q * ∏ a ∈ Finset.range (p ^ r), ∏ b ∈ Finset.Icc 1 (p - 1), (a * p + b), ?_⟩
    rw [hq]; ring

/-- Exact `ℕ` recursion for `u_r = (p^r)! / p^{(p^r - 1)/(p - 1)}`. -/
lemma u_r_succ (p r : ℕ) (hp : 2 ≤ p) :
    (p ^ (r + 1)).factorial / p ^ ((p ^ (r + 1) - 1) / (p - 1)) =
      ((p ^ r).factorial / p ^ ((p ^ r - 1) / (p - 1))) *
        ∏ a ∈ Finset.range (p ^ r), ∏ b ∈ Finset.Icc 1 (p - 1), (a * p + b) := by
  have hp0 : 0 < p ^ ((p ^ (r + 1) - 1) / (p - 1)) := pow_pos (by omega) _
  apply Nat.eq_of_mul_eq_mul_left hp0
  rw [Nat.mul_div_cancel' (prime_pow_dvd_factorial_pow p (r + 1) hp)]
  rw [geom_sum_succ p r hp, pow_add, pow_one, mul_comm (p ^ r) p,
      factorial_mul_prime_factor p (p ^ r) (by omega)]
  have hcancel := Nat.mul_div_cancel' (prime_pow_dvd_factorial_pow p r hp)
  calc p ^ (p ^ r) * (p ^ r).factorial *
          ∏ a ∈ Finset.range (p ^ r), ∏ b ∈ Finset.Icc 1 (p - 1), (a * p + b)
      = p ^ (p ^ r) * (p ^ ((p ^ r - 1) / (p - 1)) *
          ((p ^ r).factorial / p ^ ((p ^ r - 1) / (p - 1)))) *
          ∏ a ∈ Finset.range (p ^ r), ∏ b ∈ Finset.Icc 1 (p - 1), (a * p + b) := by rw [hcancel]
    _ = _ := by ring

/-- Wilson's theorem in any field `F` of prime characteristic `p`: `((p - 1)! : F) = -1`. -/
lemma wilson_in_charP {F : Type*} [CommRing F] {p : ℕ} [CharP F p] (hp : Nat.Prime p) :
    (((p - 1).factorial : ℕ) : F) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hw : (((p - 1).factorial : ℕ) : ZMod p) = -1 := ZMod.wilsons_lemma p
  have hhom := congrArg (ZMod.castHom (dvd_refl p) F) hw
  rw [map_natCast, map_neg, map_one] at hhom
  exact hhom

/-- Part (1) of Lemma B.1: `u_r ≡ (-1)^r (mod p)` in any ring of odd prime characteristic `p > 2`. -/
lemma u_r_eq_neg_one_pow {F : Type*} [CommRing F] {p : ℕ} [CharP F p]
    (hp : Nat.Prime p) (hp2 : 2 < p) (r : ℕ) :
    (((p ^ r).factorial / p ^ ((p ^ r - 1) / (p - 1)) : ℕ) : F) = (-1 : F) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [u_r_succ p r (by omega), Nat.cast_mul, ih, Nat.cast_prod]
    have hinner : ∀ a ∈ Finset.range (p ^ r),
        ((∏ b ∈ Finset.Icc 1 (p - 1), (a * p + b) : ℕ) : F) = -1 := by
      intro a _
      rw [Nat.cast_prod]
      have hmod : ∏ b ∈ Finset.Icc 1 (p - 1), ((a * p + b : ℕ) : F) =
          ∏ b ∈ Finset.Icc 1 (p - 1), (b : F) := by
        refine Finset.prod_congr rfl fun b _ => ?_
        simp [CharP.cast_eq_zero]
      rw [hmod, ← Nat.cast_prod]
      have hfac : ∏ b ∈ Finset.Icc 1 (p - 1), b = (p - 1).factorial := by
        have h : ∀ k : ℕ, ∏ b ∈ Finset.Icc 1 k, b = k.factorial := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk =>
            rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), ihk, Nat.factorial_succ, mul_comm]
        exact h (p - 1)
      rw [hfac]
      exact wilson_in_charP hp
    rw [Finset.prod_congr rfl hinner, Finset.prod_const, Finset.card_range]
    have hodd : Odd (p ^ r) := (hp.odd_of_ne_two (by omega)).pow
    rw [Odd.neg_one_pow hodd, pow_succ]

/-- `C(t, k) = (p^{k+t})! / ((p^t!)^{p^k} * (p^k)!)` equals `1` in char `p > 2`. -/
lemma compCoeff_p_pow_eq_one {F : Type*} [CommRing F] {p : ℕ} [CharP F p]
    (hp : Nat.Prime p) (hp2 : 2 < p) (t k : ℕ) :
    ((((p ^ t * p ^ k).factorial / ((p ^ t).factorial ^ (p ^ k) * (p ^ k).factorial)) : ℕ) : F) = 1 := by
  set C := (p ^ t * p ^ k).factorial / ((p ^ t).factorial ^ (p ^ k) * (p ^ k).factorial)
  have hC : C * ((p ^ t).factorial ^ (p ^ k) * (p ^ k).factorial) = (p ^ (t + k)).factorial := by
    rw [pow_add]
    exact Nat.div_mul_cancel (compCoeff_dvd (p ^ t) (p ^ k) (Nat.one_le_pow t p hp.pos))
  -- Factor out p^{(p^{t+k} - 1)/(p - 1)} from both sides
  have hexp : (p ^ (t + k) - 1) / (p - 1) =
      p ^ k * ((p ^ t - 1) / (p - 1)) + (p ^ k - 1) / (p - 1) := by
    have hp1 : 0 < p - 1 := by omega
    apply Nat.eq_of_mul_eq_mul_left hp1
    rw [geom_sum_mul p (t + k) (by omega), mul_add, ← mul_assoc, mul_comm (p - 1) (p ^ k),
        mul_assoc, geom_sum_mul p t (by omega), geom_sum_mul p k (by omega)]
    have h1 : 1 ≤ p ^ t := Nat.one_le_pow t p hp.pos
    have h2 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
    have h3 : 1 ≤ p ^ (t + k) := Nat.one_le_pow (t + k) p hp.pos
    zify [h1, h2, h3]
    rw [pow_add]
    ring
  set ut := (p ^ t).factorial / p ^ ((p ^ t - 1) / (p - 1))
  set uk := (p ^ k).factorial / p ^ ((p ^ k - 1) / (p - 1))
  set utk := (p ^ (t + k)).factorial / p ^ ((p ^ (t + k) - 1) / (p - 1))
  have hut : p ^ ((p ^ t - 1) / (p - 1)) * ut = (p ^ t).factorial :=
    Nat.mul_div_cancel' (prime_pow_dvd_factorial_pow p t (by omega))
  have huk : p ^ ((p ^ k - 1) / (p - 1)) * uk = (p ^ k).factorial :=
    Nat.mul_div_cancel' (prime_pow_dvd_factorial_pow p k (by omega))
  have hutk : p ^ ((p ^ (t + k) - 1) / (p - 1)) * utk = (p ^ (t + k)).factorial :=
    Nat.mul_div_cancel' (prime_pow_dvd_factorial_pow p (t + k) (by omega))
  have hrel : C * (ut ^ (p ^ k) * uk) = utk := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos ((p ^ (t + k) - 1) / (p - 1)))
    rw [hutk, ← hC, ← hut, ← huk, hexp, pow_add, mul_pow, ← pow_mul, mul_comm ((p ^ t - 1) / (p - 1)) (p ^ k)]
    ring
  have hcast := congrArg (Nat.cast (R := F)) hrel
  simp only [Nat.cast_mul, Nat.cast_pow] at hcast
  rw [u_r_eq_neg_one_pow hp hp2 t, u_r_eq_neg_one_pow hp hp2 k, u_r_eq_neg_one_pow hp hp2 (t + k)] at hcast
  have hodd : Odd (p ^ k) := (hp.odd_of_ne_two (by omega)).pow
  have hpow_neg : ((-1 : F) ^ t) ^ (p ^ k) = (-1 : F) ^ t := by
    rw [← pow_mul, mul_comm t (p ^ k), pow_mul, Odd.neg_one_pow hodd]
  rw [hpow_neg, ← pow_add] at hcast
  -- Multiply both sides by (-1)^(t + k)
  have hmul := congrArg (fun x : F => x * (-1 : F) ^ (t + k)) hcast
  have hsq : (-1 : F) ^ (t + k) * (-1 : F) ^ (t + k) = 1 := by
    rw [← mul_pow]; norm_num
  rw [mul_assoc, hsq, mul_one] at hmul
  exact hmul

/-- Legendre's formula `(p - 1) * v_p(N!) + s_p(N) = N`. -/
lemma legendre_padicValNat_factorial {p : ℕ} (hp : Nat.Prime p) (N : ℕ) :
    (p - 1) * padicValNat p N.factorial + basePDigitSum p N = N := by
  have : Fact p.Prime := ⟨hp⟩
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hN : N = 0
    · subst hN; simp [basePDigitSum]
    · have hlt : N / p < N := Nat.div_lt_self (Nat.pos_of_ne_zero hN) hp.one_lt
      have hih := ih (N / p) hlt
      have hval : padicValNat p N.factorial = N / p + padicValNat p (N / p).factorial := by
        have hfac := factorial_mul_prime_factor p (N / p) hp.pos
        have hrem : N = p * (N / p) + N % p := (Nat.div_add_mod N p).symm
        have hvp_rem : padicValNat p N.factorial = padicValNat p (p * (N / p)).factorial := by
          have hprod : N.factorial = (p * (N / p)).factorial * ∏ b ∈ Finset.Icc 1 (N % p), (p * (N / p) + b) := by
            have hstep : ∀ r : ℕ, (p * (N / p) + r).factorial =
                (p * (N / p)).factorial * ∏ b ∈ Finset.Icc 1 r, (p * (N / p) + b) := by
              intro r
              induction r with
              | zero => simp
              | succ r ihr =>
                rw [← Nat.add_assoc, Nat.factorial_succ, ihr, Finset.prod_Icc_succ_top (Nat.succ_pos r)]
                ring
            conv_lhs => rw [hrem]
            exact hstep (N % p)
          rw [hprod, padicValNat.mul (Nat.factorial_ne_zero _)
            (Finset.prod_ne_zero_iff.mpr fun b hb => by simp only [Finset.mem_Icc] at hb; omega)]
          have hzero : padicValNat p (∏ b ∈ Finset.Icc 1 (N % p), (p * (N / p) + b)) = 0 := by
            rw [padicValNat.eq_zero_iff]
            right; right
            intro hdvd
            rw [Prime.dvd_finsetProd_iff hp.prime] at hdvd
            rcases hdvd with ⟨b, hb, hpb⟩
            simp only [Finset.mem_Icc] at hb
            have hltp : b < p := lt_of_le_of_lt hb.2 (Nat.mod_lt N hp.pos)
            have h1 : p ∣ b := (Nat.dvd_add_right (dvd_mul_right p (N / p))).mp hpb
            exact absurd (Nat.le_of_dvd hb.1 h1) (not_le.mpr hltp)
          omega
        rw [hvp_rem, hfac, padicValNat.mul (mul_ne_zero (pow_ne_zero _ hp.ne_zero) (Nat.factorial_ne_zero _))
          (Finset.prod_ne_zero_iff.mpr fun a _ => Finset.prod_ne_zero_iff.mpr fun b hb => by
            simp only [Finset.mem_Icc] at hb; omega)]
        rw [padicValNat.mul (pow_ne_zero _ hp.ne_zero) (Nat.factorial_ne_zero _),
            padicValNat.prime_pow (N / p)]
        have hzero : padicValNat p (∏ a ∈ Finset.range (N / p), ∏ b ∈ Finset.Icc 1 (p - 1), (a * p + b)) = 0 := by
          rw [padicValNat.eq_zero_iff]
          right; right
          intro hdvd
          rw [Prime.dvd_finsetProd_iff hp.prime] at hdvd
          rcases hdvd with ⟨a, _, ha⟩
          rw [Prime.dvd_finsetProd_iff hp.prime] at ha
          rcases ha with ⟨b, hb, hpb⟩
          simp only [Finset.mem_Icc] at hb
          have h1 : p ∣ b := (Nat.dvd_add_right (dvd_mul_left p a)).mp hpb
          exact absurd (Nat.le_of_dvd hb.1 h1) (by omega)
        omega
      have hdig : basePDigitSum p N = N % p + basePDigitSum p (N / p) := by
        unfold basePDigitSum
        rw [Nat.digits_def' hp.one_lt (Nat.pos_of_ne_zero hN)]
        simp
      rw [hval, mul_add, hdig]
      have hdm := Nat.div_add_mod N p
      zify [hp.pos] at hih hdm ⊢
      linarith

lemma basePDigitSum_mul_pow {p : ℕ} (hp : Nat.Prime p) (k a : ℕ) :
    basePDigitSum p (p ^ k * a) = basePDigitSum p a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    by_cases ha : p ^ k * a = 0
    · rw [ha, mul_zero]
      have ha0 : a = 0 := (mul_eq_zero.mp ha).resolve_left (pow_ne_zero k hp.ne_zero)
      rw [ha0]
    · unfold basePDigitSum
      rw [Nat.digits_def' hp.one_lt (Nat.mul_pos hp.pos (Nat.pos_of_ne_zero ha))]
      simp only [Nat.mul_mod_right, Nat.mul_div_right _ hp.pos, List.sum_cons, zero_add]
      exact ih

/-- **Proof of Lemma B.1 (`lem_B_1_p_power`).** -/
theorem lem_B_1_p_power_proof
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
        dpSeriesDivPow (dpSeriesMonomial (F := F) α) (p ^ k) = 0)) := by
  refine ⟨fun r => u_r_eq_neg_one_pow hp hp2 r, ?_, ?_⟩
  · intro u hu t k
    rw [dpSeriesDivPow_comp hu (Nat.one_le_pow t p hp.pos) (p ^ k)]
    rw [compCoeff_p_pow_eq_one hp hp2 t k]
    funext γ
    rw [one_mul, ← pow_add, add_comm t k]
  · intro α hα k hk
    refine ⟨?_, ?_⟩
    · intro j t hαeq
      subst hαeq
      have h1 := dpSeriesDivPow_monomial (F := F) (1 : F) hα (p ^ k)
      have hcoeff : dpMonPowCoeff (dpPureVec j (p ^ t)) (p ^ k) =
          (p ^ t * p ^ k).factorial / ((p ^ t).factorial ^ (p ^ k) * (p ^ k).factorial) := by
        unfold dpMonPowCoeff
        have hnum : (∏ i : Fin m, (p ^ k * dpPureVec j (p ^ t) i).factorial) = (p ^ t * p ^ k).factorial := by
          rw [Finset.prod_eq_single j]
          · simp [dpPureVec, mul_comm]
          · intro i _ hi; simp [dpPureVec, Function.update_of_ne hi]
          · intro h; exact (h (Finset.mem_univ j)).elim
        have hden : (∏ i : Fin m, (dpPureVec j (p ^ t) i).factorial ^ (p ^ k)) =
            (p ^ t).factorial ^ (p ^ k) := by
          rw [Finset.prod_eq_single j]
          · simp [dpPureVec]
          · intro i _ hi; simp [dpPureVec, Function.update_of_ne hi]
          · intro h; exact (h (Finset.mem_univ j)).elim
        rw [hnum, hden, mul_comm (p ^ k).factorial]
      have hvec : (fun i : Fin m => p ^ k * dpPureVec j (p ^ t) i) = dpPureVec j (p ^ (k + t)) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp [dpPureVec, pow_add]
        · simp [dpPureVec, Function.update_of_ne hij]
      funext γ
      have h1γ := congrFun h1 γ
      rw [hcoeff, hvec, compCoeff_p_pow_eq_one hp hp2 t k] at h1γ
      simp only [one_pow, mul_one] at h1γ
      exact h1γ
    · intro hdig
      have h1 := dpSeriesDivPow_monomial (F := F) (1 : F) hα (p ^ k)
      have : Fact p.Prime := ⟨hp⟩
      have hvp_prod : ∀ (s : Finset (Fin m)) (g : Fin m → ℕ), (∀ i ∈ s, g i ≠ 0) →
          padicValNat p (∏ i ∈ s, g i) = ∑ i ∈ s, padicValNat p (g i) := by
        intro s g hg
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha iht =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha,
              padicValNat.mul (hg a (Finset.mem_insert_self ..))
                (Finset.prod_ne_zero_iff.mpr fun i hi => hg i (Finset.mem_insert_of_mem hi)),
              iht (fun i hi => hg i (Finset.mem_insert_of_mem hi))]
      -- Show p ∣ dpMonPowCoeff α (p ^ k) via Legendre's formula
      have hdvd : p ∣ dpMonPowCoeff α (p ^ k) := by
        have hmul := dpMonPowCoeff_mul_eq hα (p ^ k)
        have hnz : dpMonPowCoeff α (p ^ k) ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hmul
          exact (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero _) hmul.symm
        have hvp : 0 < padicValNat p (dpMonPowCoeff α (p ^ k)) := by
          have hv := congrArg (padicValNat p) hmul
          rw [padicValNat.mul hnz (mul_ne_zero (Nat.factorial_ne_zero _)
            (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (Nat.factorial_ne_zero _))),
            padicValNat.mul (Nat.factorial_ne_zero _)
              (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (Nat.factorial_ne_zero _)),
            hvp_prod Finset.univ (fun i => (p ^ k * α i).factorial) (fun i _ => Nat.factorial_ne_zero _),
            hvp_prod Finset.univ (fun i => (α i).factorial ^ (p ^ k))
              (fun i _ => pow_ne_zero _ (Nat.factorial_ne_zero _))] at hv
          have hvp_pow : ∀ (a : ℕ), a ≠ 0 → padicValNat p (a ^ (p ^ k)) = p ^ k * padicValNat p a := by
            intro a ha
            suffices h : ∀ e : ℕ, padicValNat p (a ^ e) = e * padicValNat p a from h (p ^ k)
            intro e
            induction e with
            | zero => simp
            | succ e ihe =>
              rw [pow_succ, padicValNat.mul (pow_ne_zero e ha) ha, ihe, Nat.succ_mul]
          simp_rw [hvp_pow _ (Nat.factorial_ne_zero _)] at hv
          have hL1 : (p - 1) * ∑ i : Fin m, padicValNat p (p ^ k * α i).factorial +
              ∑ i : Fin m, basePDigitSum p (α i) = p ^ k * ∑ i : Fin m, α i := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← basePDigitSum_mul_pow hp k (α i)]
            exact legendre_padicValNat_factorial hp (p ^ k * α i)
          have hL2 : (p - 1) * ∑ i : Fin m, p ^ k * padicValNat p (α i).factorial +
              p ^ k * ∑ i : Fin m, basePDigitSum p (α i) = p ^ k * ∑ i : Fin m, α i := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have h := congrArg (p ^ k * ·) (legendre_padicValNat_factorial hp (α i))
            calc (p - 1) * (p ^ k * padicValNat p (α i).factorial) + p ^ k * basePDigitSum p (α i)
                = p ^ k * ((p - 1) * padicValNat p (α i).factorial + basePDigitSum p (α i)) := by ring
              _ = p ^ k * α i := h
          have hL3 : (p - 1) * padicValNat p (p ^ k).factorial + 1 = p ^ k := by
            have hdig_pk : basePDigitSum p (p ^ k) = 1 := by
              have := basePDigitSum_mul_pow hp k 1
              rw [mul_one] at this
              rw [this]
              unfold basePDigitSum
              rw [Nat.digits_of_lt p 1 (by omega) hp.one_lt]
              simp
            have := legendre_padicValNat_factorial hp (p ^ k)
            rw [hdig_pk] at this; exact this
          have hpk_gt : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
          have hvp_pos : 0 < (p - 1) * padicValNat p (dpMonPowCoeff α (p ^ k)) := by
            have hscaled := congrArg (fun x => (p - 1) * x) hv
            simp only [mul_add] at hscaled
            nlinarith
          exact Nat.pos_of_mul_pos_left hvp_pos
        by_contra hndvd
        have h0 : padicValNat p (dpMonPowCoeff α (p ^ k)) = 0 :=
          padicValNat.eq_zero_iff.mpr (Or.inr (Or.inr hndvd))
        omega
      have hzero : ((dpMonPowCoeff α (p ^ k) : ℕ) : F) = 0 := by
        rcases hdvd with ⟨q, hq⟩
        rw [hq, Nat.cast_mul, CharP.cast_eq_zero, zero_mul]
      funext γ
      have h1γ := congrFun h1 γ
      rw [hzero, mul_zero] at h1γ
      simp only [ite_self] at h1γ
      exact h1γ

/-! ### Base-`p` Decomposition Miracle for Divided Powers in Characteristic `p` -/

/-- For `0 ≤ a < p`, `f^{(a + p * q)} = f^{(a)} * f^{(p * q)}` identically in characteristic `p`. -/
lemma dpSeriesDivPow_add_mul_prime {R : Type*} [CommRing R] {p m : ℕ} [CharP R p]
    (hp : Nat.Prime p) (f : DPSeries R m) {a : ℕ} (ha : a < p) (q : ℕ) :
    dpSeriesDivPow f (a + p * q) = dpSeriesMul (dpSeriesDivPow f a) (dpSeriesDivPow f (p * q)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [dpSeriesDivPow_mul]
  have hch : (((a + p * q).choose a : ℕ) : R) = 1 := by
    have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := a + p * q) (k := a) (p := p)
    have hmod : (a + p * q) % p = a := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
    have hmod_a : a % p = a := Nat.mod_eq_of_lt ha
    have hdiv_a : a / p = 0 := Nat.div_eq_of_lt ha
    rw [hmod, hmod_a, hdiv_a, Nat.choose_self, Nat.choose_zero_right, mul_one] at hlucas
    have hcast : (((a + p * q).choose a : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hlucas
    have hhom := congrArg (ZMod.castHom (dvd_refl p) R) hcast
    rw [map_natCast, map_natCast, Nat.cast_one] at hhom
    exact hhom
  funext γ; simp [hch]

/-- In prime characteristic `p`, `(f^{(p)})^{(q)} = f^{(p * q)}` identically for `f ∈ m((m))`. -/
lemma dpSeriesDivPow_mul_prime {R : Type*} [CommRing R] {p m : ℕ} [CharP R p]
    (hp : Nat.Prime p) {f : DPSeries R m} (hf : InMaxIdeal f) (q : ℕ) :
    dpSeriesDivPow (dpSeriesDivPow f p) q = dpSeriesDivPow f (p * q) := by
  rw [dpSeriesDivPow_comp hf hp.pos q]
  set C := (p * q).factorial / (p.factorial ^ q * q.factorial)
  have hC : C * (p.factorial ^ q * q.factorial) = (p * q).factorial :=
    Nat.div_mul_cancel (compCoeff_dvd p q hp.pos)
  have hfac := factorial_mul_prime_factor p q hp.pos
  have hpfac : p.factorial = p * (p - 1).factorial := by
    have := Nat.mul_factorial_pred hp.ne_zero
    simpa [mul_comm] using this.symm
  have hrel : C * (p - 1).factorial ^ q = ∏ a ∈ Finset.range q, ∏ b ∈ Finset.Icc 1 (p - 1), (a * p + b) := by
    apply Nat.eq_of_mul_eq_mul_left (mul_pos (pow_pos hp.pos q) (Nat.factorial_pos q))
    rw [← hfac, ← hC, hpfac, mul_pow]
    ring
  have hcast := congrArg (Nat.cast (R := R)) hrel
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod] at hcast
  have hrhs : (∏ a ∈ Finset.range q, ((∏ b ∈ Finset.Icc 1 (p - 1), (a * p + b) : ℕ) : R)) =
      (((p - 1).factorial : ℕ) : R) ^ q := by
    have hinner : ∀ a ∈ Finset.range q,
        ((∏ b ∈ Finset.Icc 1 (p - 1), (a * p + b) : ℕ) : R) = (((p - 1).factorial : ℕ) : R) := by
      intro a _
      rw [Nat.cast_prod]
      have hmod : ∏ b ∈ Finset.Icc 1 (p - 1), ((a * p + b : ℕ) : R) =
          ∏ b ∈ Finset.Icc 1 (p - 1), (b : R) :=
        Finset.prod_congr rfl fun b _ => by simp [CharP.cast_eq_zero]
      rw [hmod, ← Nat.cast_prod]
      have hfp : ∏ b ∈ Finset.Icc 1 (p - 1), b = (p - 1).factorial := by
        have h : ∀ k : ℕ, ∏ b ∈ Finset.Icc 1 k, b = k.factorial := by
          intro k
          induction k with
          | zero => simp
          | succ k ihk => rw [Finset.prod_Icc_succ_top (Nat.succ_pos k), ihk, Nat.factorial_succ, mul_comm]
        exact h (p - 1)
      rw [hfp]
    rw [Finset.prod_congr rfl hinner, Finset.prod_const, Finset.card_range]
  rw [hrhs, wilson_in_charP hp] at hcast
  have hmul := congrArg (fun x : R => x * (-1 : R) ^ q) hcast
  have hsq : (-1 : R) ^ q * (-1 : R) ^ q = 1 := by rw [← mul_pow]; norm_num
  have hC1 : (C : R) = 1 := by simpa [mul_assoc, hsq] using hmul
  funext γ; simp [C, hC1]

lemma not_prime_dvd_factorial_of_lt {p a : ℕ} (hp : Nat.Prime p) (ha : a < p) :
    ¬(p ∣ a.factorial) := by
  induction a with
  | zero => simp [hp.not_dvd_one]
  | succ a ih =>
    rw [Nat.factorial_succ]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact absurd (Nat.le_of_dvd (Nat.succ_pos a) h1) (not_le.mpr ha)
    · exact ih (lt_of_lt_of_le (Nat.lt_succ_self a) (le_of_lt ha)) h2

/-- Base-`p` truncation closure: if `f ∈ m ∩ O(m; n)` and `f^{(p^s)} ∈ O(m; n)` for all `s < k`,
then `f^{(r)} ∈ O(m; n)` for all `r < p^k`. -/
lemma dpSeriesDivPow_isTruncated_lt_pow {F : Type*} [Field F] {p m : ℕ} [CharP F p]
    (hp : Nat.Prime p) {n : Fin m → ℕ} {f : DPSeries F m}
    (hf_max : InMaxIdeal f) (hf_tr : IsTruncated p n f) :
    ∀ (k : ℕ), (∀ s < k, IsTruncated p n (dpSeriesDivPow f (p ^ s))) →
      ∀ r < p ^ k, IsTruncated p n (dpSeriesDivPow f r) := by
  intro k
  induction k generalizing f with
  | zero =>
    intro _ r hr
    have hr0 : r = 0 := Nat.lt_one_iff.mp hr
    subst hr0
    rw [dpSeriesDivPow_zero_r]
    intro α hα i
    have h0 : α = 0 := by by_contra hne; exact hα (by simp [dpSeriesOne, hne])
    subst h0; exact pow_pos hp.pos _
  | succ k ih =>
    intro hpows r hr
    have hr_decomp : r = r % p + p * (r / p) := (Nat.mod_add_div r p).symm
    have hrem : r % p < p := Nat.mod_lt r hp.pos
    have hquot : r / p < p ^ k := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hr)
    have hrem_tr : IsTruncated p n (dpSeriesDivPow f (r % p)) := by
      have hfac := factorial_mul_dpSeriesDivPow hf_max (r % p)
      have hne : ((r % p).factorial : F) ≠ 0 := by
        rw [Ne, CharP.cast_eq_zero_iff F p]
        exact not_prime_dvd_factorial_of_lt hp hrem
      have hpow_tr : ∀ a : ℕ, IsTruncated p n (dpSeriesPow f a) := by
        intro a
        induction a with
        | zero =>
          intro α hα i
          have h0 : α = 0 := by by_contra hne; exact hα (by simp [dpSeriesPow_zero, dpSeriesOne, hne])
          subst h0; exact pow_pos hp.pos _
        | succ a iha => exact dpSeriesMul_isTruncated hp iha hf_tr
      intro α hα
      apply hpow_tr (r % p) α
      rw [← congrFun hfac α]
      exact mul_ne_zero hne hα
    by_cases hq0 : r / p = 0
    · have hr_eq : r = r % p := by conv_lhs => rw [hr_decomp]; rw [hq0, mul_zero, add_zero]
      rw [hr_eq]; exact hrem_tr
    · have hkpos : 0 < k := by
        by_contra hk0
        have hk' : k = 0 := Nat.eq_zero_of_not_pos hk0
        subst hk'; simp only [pow_zero, Nat.lt_one_iff] at hquot; exact hq0 hquot
      rw [hr_decomp, dpSeriesDivPow_add_mul_prime hp f hrem (r / p),
          ← dpSeriesDivPow_mul_prime hp hf_max (r / p)]
      refine dpSeriesMul_isTruncated hp hrem_tr ?_
      have hfp_max : InMaxIdeal (dpSeriesDivPow f p) := by
        have h := dpSeriesDivPow_inFiltration hf_max p
        rw [mul_one] at h
        intro α hα; exact h α (lt_of_lt_of_le hα hp.pos)
      have hfp_tr : IsTruncated p n (dpSeriesDivPow f p) := by
        simpa using hpows 1 (Nat.succ_lt_succ hkpos)
      refine ih hfp_max hfp_tr (fun s hs => ?_) (r / p) hquot
      rw [dpSeriesDivPow_mul_prime hp hf_max (p ^ s), ← pow_succ']
      exact hpows (s + 1) (Nat.succ_lt_succ hs)

/-! ### Simultaneous Inductive Proof of Proposition B.2 and `p^k` Expansion -/

/-- For any single monomial `x^{(α)}` (`α ≠ 0`) inside `O(m; n)`:
- if `∑_j s_p(α_j) ≥ 2`, then `(c • x^{(α)})^{(r)} ∈ O(m; n)` for ALL `r ≥ 0`;
- if `α = p^t ε_j` and `t + k ≤ n j`, then `(c • x^{(α)})^{(r)} ∈ O(m; n)` for ALL `r < p^k`. -/
lemma mono_divPow_isTruncated {F : Type*} [Field F] {p m : ℕ} [CharP F p]
    (hp : Nat.Prime p) (hp2 : 2 < p) {n : Fin m → ℕ}
    (c : F) {α : Fin m → ℕ} (hα : α ≠ 0) (hα_tr : dpInTrunc p n α) :
    ((2 ≤ ∑ j : Fin m, basePDigitSum p (α j)) →
      ∀ r : ℕ, IsTruncated p n (dpSeriesDivPow (fun β => if β = α then c else 0) r)) ∧
    (∀ (j : Fin m) (t k : ℕ), α = dpPureVec j (p ^ t) → t + k ≤ n j →
      ∀ r < p ^ k, IsTruncated p n (dpSeriesDivPow (fun β => if β = α then c else 0) r)) := by
  have hmono_max : InMaxIdeal (fun β => if β = α then c else 0) :=
    inMaxIdeal_iff.mpr (by simp [Ne.symm hα])
  have hmono_tr : IsTruncated p n (fun β => if β = α then c else 0) := by
    intro β hβ
    by_cases hβα : β = α
    · subst hβα; exact hα_tr
    · exact absurd (by simp [hβα]) hβ
  have hsmul_eq : (fun β => if β = α then c else 0) = fun β => c * dpSeriesMonomial (F := F) α β := by
    funext β; unfold dpSeriesMonomial; split_ifs <;> simp
  refine ⟨?_, ?_⟩
  · intro hdig r
    -- Pick K large enough so r < p^K
    have hK : ∃ K : ℕ, r < p ^ K := ⟨r + 1, lt_of_lt_of_le (Nat.lt_succ_self r)
      (le_of_lt (Nat.lt_pow_self hp.one_lt))⟩
    rcases hK with ⟨K, hK⟩
    refine dpSeriesDivPow_isTruncated_lt_pow hp hmono_max hmono_tr K (fun s _ => ?_) r hK
    cases s with
    | zero => simpa [dpSeriesDivPow_one_r hmono_max] using hmono_tr
    | succ s =>
      rw [hsmul_eq, dpSeriesDivPow_smul]
      have h0 := ((lem_B_1_p_power_proof (F := F) (m := m) hp hp2).2.2 α hα (s + 1) (Nat.succ_pos s)).2 hdig
      rw [h0]
      intro β hβ; simp at hβ
  · intro j t k hαeq htk r hr
    refine dpSeriesDivPow_isTruncated_lt_pow hp hmono_max hmono_tr k (fun s hs => ?_) r hr
    cases s with
    | zero => simpa [dpSeriesDivPow_one_r hmono_max] using hmono_tr
    | succ s =>
      rw [hsmul_eq, dpSeriesDivPow_smul]
      have h1 := ((lem_B_1_p_power_proof (F := F) (m := m) hp hp2).2.2 α hα (s + 1) (Nat.succ_pos s)).1 j t hαeq
      rw [h1]
      intro β hβ i
      have hβeq : β = dpPureVec j (p ^ (s + 1 + t)) := by
        by_contra hne; exact hβ (by simp [dpSeriesMonomial, hne])
      subst hβeq
      by_cases hij : i = j
      · subst hij
        simp only [dpPureVec, Function.update_self]
        exact Nat.pow_lt_pow_right hp.one_lt (by omega)
      · simp only [dpPureVec, Function.update_of_ne hij]
        exact pow_pos hp.pos _

/-- Dichotomy on nonzero multi-indices: either `α = p^t ε_j` for unique `(j, t)`, or `2 ≤ ∑ s_p(α_j)`. -/
lemma multiIndex_pow_or_digitSum_ge_two {p m : ℕ} (hp : Nat.Prime p)
    {α : Fin m → ℕ} (hα : α ≠ 0) :
    (∃ (j : Fin m) (t : ℕ), α = dpPureVec j (p ^ t)) ∨
    (2 ≤ ∑ j : Fin m, basePDigitSum p (α j)) := by
  have hsum_pos : 1 ≤ ∑ j : Fin m, basePDigitSum p (α j) := by
    have hex : ∃ j : Fin m, α j ≠ 0 := by
      by_contra h; push Not at h; exact hα (funext h)
    rcases hex with ⟨j, hj⟩
    have hdig_pos : 1 ≤ basePDigitSum p (α j) := by
      unfold basePDigitSum
      have hne : Nat.digits p (α j) ≠ [] := by
        rw [Nat.digits_ne_nil_iff_ne_zero]; exact hj
      have hlast := Nat.getLast_digit_ne_zero p hj
      have hmem : (Nat.digits p (α j)).getLast hne ∈ Nat.digits p (α j) := List.getLast_mem hne
      have hle : (Nat.digits p (α j)).getLast hne ≤ (Nat.digits p (α j)).sum :=
        List.single_le_sum (fun _ _ => Nat.zero_le _) _ hmem
      omega
    exact le_trans hdig_pos (Finset.single_le_sum (f := fun i => basePDigitSum p (α i))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
  by_cases hge2 : 2 ≤ ∑ j : Fin m, basePDigitSum p (α j)
  · exact Or.inr hge2
  · left
    have hsum1 : ∑ j : Fin m, basePDigitSum p (α j) = 1 := by omega
    have hex : ∃ j : Fin m, basePDigitSum p (α j) = 1 := by
      by_contra h; push Not at h
      have h0 : ∀ j : Fin m, basePDigitSum p (α j) = 0 := by
        intro j
        have hle : basePDigitSum p (α j) ≤ 1 := by
          have := Finset.single_le_sum (f := fun i => basePDigitSum p (α i))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
        have := h j; omega
      simp [h0] at hsum1
    rcases hex with ⟨j, hj1⟩
    have hother : ∀ i : Fin m, i ≠ j → α i = 0 := by
      intro i hij
      have hsum_er := Finset.add_sum_erase Finset.univ (fun k => basePDigitSum p (α k)) (Finset.mem_univ j)
      rw [hsum1, hj1] at hsum_er
      have hzero : basePDigitSum p (α i) = 0 := by
        have hle := Finset.single_le_sum (f := fun k => basePDigitSum p (α k))
          (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
        omega
      by_contra hne
      have hneL : Nat.digits p (α i) ≠ [] := (Nat.digits_ne_nil_iff_ne_zero).mpr hne
      have hlast := Nat.getLast_digit_ne_zero p hne
      have hle := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.getLast_mem hneL)
      unfold basePDigitSum at hzero; omega
    -- Now basePDigitSum p (α j) = 1 implies α j = p^t for some t
    have hpow_j : ∃ t : ℕ, α j = p ^ t := by
      suffices h : ∀ N : ℕ, basePDigitSum p N = 1 → ∃ t : ℕ, N = p ^ t from h (α j) hj1
      intro N
      induction N using Nat.strong_induction_on with
      | h N ih =>
        intro hN1
        have hN0 : N ≠ 0 := by intro h0; subst h0; simp [basePDigitSum] at hN1
        have hdef : basePDigitSum p N = N % p + basePDigitSum p (N / p) := by
          unfold basePDigitSum
          rw [Nat.digits_def' hp.one_lt (Nat.pos_of_ne_zero hN0)]; simp
        rw [hdef] at hN1
        by_cases hmod : N % p = 0
        · rw [hmod, zero_add] at hN1
          rcases ih (N / p) (Nat.div_lt_self (Nat.pos_of_ne_zero hN0) hp.one_lt) hN1 with ⟨t, ht⟩
          refine ⟨t + 1, ?_⟩
          have hdm := Nat.div_add_mod N p
          rw [hmod, add_zero, ht] at hdm
          rw [← hdm, pow_succ']
        · have hmod1 : N % p = 1 := by omega
          have hq0 : basePDigitSum p (N / p) = 0 := by omega
          have hdiv0 : N / p = 0 := by
            by_contra hne
            have hneL : Nat.digits p (N / p) ≠ [] := (Nat.digits_ne_nil_iff_ne_zero).mpr hne
            have hlast := Nat.getLast_digit_ne_zero p hne
            have hle := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.getLast_mem hneL)
            unfold basePDigitSum at hq0; omega
          refine ⟨0, ?_⟩
          have hdm := Nat.div_add_mod N p
          rw [hdiv0, mul_zero, zero_add, hmod1] at hdm
          simpa using hdm.symm
    rcases hpow_j with ⟨t, ht⟩
    refine ⟨j, t, funext fun i => ?_⟩
    by_cases hij : i = j
    · subst hij; simp [dpPureVec, ht]
    · simp [dpPureVec, Function.update_of_ne hij, hother i hij]

/-- Core `p^k`-th divided power expansion for a finite sum of monomials whose individual `< p^k`
divided powers lie in `O(m; n)`: modulo `O(m; n)`, `(∑ u_i)^{(p^k)} ≡ ∑ u_i^{(p^k)}`. -/
lemma dpSeriesDivPow_sum_p_pow_mod_trunc {F : Type*} [Field F] {p m : ℕ} [CharP F p]
    (hp : Nat.Prime p) {n : Fin m → ℕ} {ι : Type*}
    (s : Finset ι) (u : ι → DPSeries F m) (k : ℕ)
    (htr : ∀ a ∈ s, ∀ r < p ^ k, IsTruncated p n (dpSeriesDivPow (u a) r))
    {γ : Fin m → ℕ} (hγ : ¬dpInTrunc p n γ) :
    dpSeriesDivPow (∑ a ∈ s, u a) (p ^ k) γ =
      ∑ a ∈ s, dpSeriesDivPow (u a) (p ^ k) γ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [dpSeriesDivPow_zero_f, ite_eq_right (pow_ne_zero k hp.ne_zero)]; rfl
  | insert a s ha ih =>
    have htr_a : ∀ r < p ^ k, IsTruncated p n (dpSeriesDivPow (u a) r) :=
      fun r hr => htr a (Finset.mem_insert_self a s) r hr
    have htr_s : ∀ b ∈ s, ∀ r < p ^ k, IsTruncated p n (dpSeriesDivPow (u b) r) :=
      fun b hb => htr b (Finset.mem_insert_of_mem hb)
    have hsum_tr : ∀ r < p ^ k, IsTruncated p n (dpSeriesDivPow (∑ b ∈ s, u b) r) := by
      suffices hgen : ∀ (T : Finset ι), (∀ b ∈ T, ∀ r < p ^ k, IsTruncated p n (dpSeriesDivPow (u b) r)) →
          ∀ r < p ^ k, IsTruncated p n (dpSeriesDivPow (∑ b ∈ T, u b) r) from hgen s htr_s
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _ r _
        rw [Finset.sum_empty, dpSeriesDivPow_zero_f]
        split_ifs
        · intro α hα i
          have h0 : α = 0 := by by_contra hne; exact hα (by simp [dpSeriesOne, hne])
          subst h0; exact pow_pos hp.pos _
        · intro α hα; simp at hα
      | insert b t hb iht =>
        intro htrT r hr
        rw [Finset.sum_insert hb, dpSeriesDivPow_add]
        intro α hα
        by_contra hnot
        apply hα
        simp only [Finset.sum_apply]
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjle : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have h1 : IsTruncated p n (dpSeriesDivPow (u b) j) :=
          htrT b (Finset.mem_insert_self b t) j (lt_of_le_of_lt hjle hr)
        have h2 : IsTruncated p n (dpSeriesDivPow (∑ c ∈ t, u c) (r - j)) :=
          iht (fun c hc => htrT c (Finset.mem_insert_of_mem hc)) (r - j) (lt_of_le_of_lt (Nat.sub_le r j) hr)
        by_contra hne
        exact hnot (dpSeriesMul_isTruncated hp h1 h2 α hne)
    rw [Finset.sum_insert ha, dpSeriesDivPow_add, Finset.sum_insert ha]
    simp only [Finset.sum_apply]
    rw [Finset.sum_range_succ, Nat.sub_self, dpSeriesDivPow_zero_r, dpSeriesMul_one_right]
    have hpos : 0 < p ^ k := pow_pos hp.pos k
    have hr : p ^ k = (p ^ k - 1) + 1 := (Nat.sub_add_cancel hpos).symm
    have hfirst : ∑ j ∈ Finset.range (p ^ k),
        dpSeriesMul (dpSeriesDivPow (u a) j) (dpSeriesDivPow (∑ b ∈ s, u b) (p ^ k - j)) γ =
        dpSeriesDivPow (∑ b ∈ s, u b) (p ^ k) γ := by
      conv_lhs => rw [hr]
      rw [Finset.sum_range_succ', Nat.sub_zero, dpSeriesDivPow_zero_r, dpSeriesMul_one_left]
      have hmid : ∑ j ∈ Finset.range (p ^ k - 1),
          dpSeriesMul (dpSeriesDivPow (u a) (j + 1)) (dpSeriesDivPow (∑ b ∈ s, u b) ((p ^ k - 1) + 1 - (j + 1))) γ = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjlt : j + 1 < p ^ k := by have := Finset.mem_range.mp hj; omega
        have hsublt : (p ^ k - 1) + 1 - (j + 1) < p ^ k := by omega
        by_contra hne
        exact hγ (dpSeriesMul_isTruncated hp (htr_a (j + 1) hjlt) (hsum_tr _ hsublt) γ hne)
      rw [hmid, zero_add, Nat.sub_add_cancel hpos]
    rw [hfirst, ih htr_s, add_comm]

/-- Decomposition of any truncated `f ∈ m ∩ O(m; n)` as a finite sum of its box monomials. -/
lemma eq_sum_truncBox {F : Type*} [CommRing F] {p m : ℕ} {n : Fin m → ℕ}
    {f : DPSeries F m} (hf_max : InMaxIdeal f) (hf_tr : IsTruncated p n f) :
    f = ∑ α ∈ (Fintype.piFinset fun i : Fin m => Finset.range (p ^ (n i))).erase 0,
      fun β => if β = α then f α else 0 := by
  funext β
  simp only [Finset.sum_apply]
  by_cases hβ0 : β = 0
  · subst hβ0
    rw [inMaxIdeal_iff.mp hf_max]
    symm
    refine Finset.sum_eq_zero fun α hα => ?_
    simp [Ne.symm (Finset.mem_erase.mp hα).1]
  · by_cases htr : dpInTrunc p n β
    · have hmem : β ∈ (Fintype.piFinset fun i : Fin m => Finset.range (p ^ (n i))).erase 0 :=
        Finset.mem_erase.mpr ⟨hβ0, Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (htr i)⟩
      rw [Finset.sum_eq_single β]
      · simp
      · intro α _ hα; simp [Ne.symm hα]
      · intro h; exact (h hmem).elim
    · have hzero : f β = 0 := by by_contra hne; exact htr (hf_tr β hne)
      rw [hzero]
      symm
      refine Finset.sum_eq_zero fun α hα => ?_
      have hne : β ≠ α := fun h => htr (h ▸ fun i =>
        Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_erase.mp hα).2 i))
      simp [hne]

/-- Exact inductive characterization of `f^{(p^s)} ∈ O(m; n)` for `0 ≤ s ≤ k` and the exact
outside-box formula for `f^{(p^{k+1})}` (Proposition B.2 + Proposition 4.1(1) engine). -/
lemma trunc_divPow_iff_and_next {F : Type*} [Field F] {p m : ℕ} [CharP F p]
    (hp : Nat.Prime p) (hp2 : 2 < p) {n : Fin m → ℕ}
    {f : DPSeries F m} (hf_max : InMaxIdeal f) (hf_tr : IsTruncated p n f) :
    ∀ k : ℕ,
      ((∀ s ≤ k, IsTruncated p n (dpSeriesDivPow f (p ^ s))) ↔
        (∀ (j : Fin m) (t : ℕ), f (dpPureVec j (p ^ t)) ≠ 0 → t + k < n j)) ∧
      ((∀ (j : Fin m) (t : ℕ), f (dpPureVec j (p ^ t)) ≠ 0 → t + k < n j) →
        ∀ (γ : Fin m → ℕ), ¬dpInTrunc p n γ →
          dpSeriesDivPow f (p ^ (k + 1)) γ =
            ∑ j : Fin m, ∑ t ∈ Finset.range (n j),
              if γ = dpPureVec j (p ^ (k + 1 + t)) then (f (dpPureVec j (p ^ t))) ^ (p ^ (k + 1)) else 0) := by
  let box : Finset (Fin m → ℕ) :=
    (Fintype.piFinset fun i : Fin m => Finset.range (p ^ (n i))).erase 0
  have hf_box : f = ∑ α ∈ box, fun β => if β = α then f α else 0 := eq_sum_truncBox hf_max hf_tr
  -- Helper: given ∀ j t, f (p^t ε_j) ≠ 0 → t + k < n j, compute f^{(p^{k+1})} outside box
  have hnext_formula : ∀ k : ℕ,
      (∀ (j : Fin m) (t : ℕ), f (dpPureVec j (p ^ t)) ≠ 0 → t + k < n j) →
      ∀ (γ : Fin m → ℕ), ¬dpInTrunc p n γ →
        dpSeriesDivPow f (p ^ (k + 1)) γ =
          ∑ j : Fin m, ∑ t ∈ Finset.range (n j),
            if γ = dpPureVec j (p ^ (k + 1 + t)) then (f (dpPureVec j (p ^ t))) ^ (p ^ (k + 1)) else 0 := by
    intro k hcond γ hγ
    have htr_each : ∀ α ∈ box, ∀ r < p ^ (k + 1),
        IsTruncated p n (dpSeriesDivPow (fun β => if β = α then f α else 0) r) := by
      intro α hα r hr
      have hα_nz : α ≠ 0 := (Finset.mem_erase.mp hα).1
      have hα_tr : dpInTrunc p n α := fun i =>
        Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_erase.mp hα).2 i)
      by_cases hfα : f α = 0
      · have h0 : (fun β => if β = α then f α else 0) = 0 := funext fun β => by simp [hfα]
        rw [h0, dpSeriesDivPow_zero_f]
        split_ifs
        · intro β hβ i
          have hβ0 : β = 0 := by by_contra hne; exact hβ (by simp [dpSeriesOne, hne])
          subst hβ0; exact pow_pos hp.pos _
        · intro β hβ; simp at hβ
      · rcases multiIndex_pow_or_digitSum_ge_two hp hα_nz with ⟨j, t, hαeq⟩ | hdig
        · have htk : t + (k + 1) ≤ n j := by
            have := hcond j t (hαeq ▸ hfα); omega
          exact (mono_divPow_isTruncated hp hp2 (f α) hα_nz hα_tr).2 j t (k + 1) hαeq htk r hr
        · exact (mono_divPow_isTruncated hp hp2 (f α) hα_nz hα_tr).1 hdig r
    conv_lhs => rw [hf_box]
    rw [dpSeriesDivPow_sum_p_pow_mod_trunc hp box _ (k + 1) htr_each hγ]
    -- Evaluate each term (f α • x^{(α)})^{(p^{k+1})} γ
    have hterm_eval : ∀ α ∈ box,
        dpSeriesDivPow (fun β => if β = α then f α else 0) (p ^ (k + 1)) γ =
          ∑ j : Fin m, ∑ t ∈ Finset.range (n j),
            if α = dpPureVec j (p ^ t) ∧ γ = dpPureVec j (p ^ (k + 1 + t)) then
              (f α) ^ (p ^ (k + 1))
            else 0 := by
      intro α hα
      have hα_nz : α ≠ 0 := (Finset.mem_erase.mp hα).1
      have hα_tr : dpInTrunc p n α := fun i =>
        Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_erase.mp hα).2 i)
      have hsmul : (fun β => if β = α then f α else 0) = fun β => f α * dpSeriesMonomial (F := F) α β := by
        funext β; unfold dpSeriesMonomial; split_ifs <;> simp
      rw [hsmul, dpSeriesDivPow_smul]
      rcases multiIndex_pow_or_digitSum_ge_two hp hα_nz with ⟨j₀, t₀, hαeq⟩ | hdig
      · have ht0_lt : t₀ < n j₀ := by
          have := hα_tr j₀
          rw [hαeq, dpPureVec, Function.update_self] at this
          exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp this
        have hpow := ((lem_B_1_p_power_proof (F := F) (m := m) hp hp2).2.2 α hα_nz (k + 1) (Nat.succ_pos k)).1 j₀ t₀ hαeq
        rw [hpow]
        symm
        rw [Finset.sum_eq_single j₀]
        · rw [Finset.sum_eq_single t₀]
          · simp only [hαeq, true_and, dpSeriesMonomial]
            split_ifs <;> simp
          · intro t _ ht
            have hne : α ≠ dpPureVec j₀ (p ^ t) := by
              rw [hαeq]; intro heq
              have hj := congrFun heq j₀
              simp only [dpPureVec, Function.update_self] at hj
              exact ht ((Nat.pow_right_injective hp.two_le) hj).symm
            simp [hne]
          · intro hnot; exact (hnot (Finset.mem_range.mpr ht0_lt)).elim
        · intro j _ hj
          refine Finset.sum_eq_zero fun t _ => ?_
          have hne : α ≠ dpPureVec j (p ^ t) := by
            rw [hαeq]; intro heq
            have hj0 := congrFun heq j₀
            simp only [dpPureVec, Function.update_self, Function.update_of_ne (Ne.symm hj)] at hj0
            exact pow_ne_zero t₀ hp.ne_zero hj0
          simp [hne]
        · intro hnot; exact (hnot (Finset.mem_univ j₀)).elim
      · have h0 := ((lem_B_1_p_power_proof (F := F) (m := m) hp hp2).2.2 α hα_nz (k + 1) (Nat.succ_pos k)).2 hdig
        rw [h0]
        simp only [Pi.zero_apply, mul_zero]
        symm
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun t _ => ?_
        have hne : α ≠ dpPureVec j (p ^ t) := by
          intro hαeq
          have hsum1 : ∑ i : Fin m, basePDigitSum p (α i) = 1 := by
            rw [hαeq, Finset.sum_eq_single j]
            · simp only [dpPureVec, Function.update_self]
              have := basePDigitSum_mul_pow hp t 1
              rw [mul_one] at this; rw [this]
              unfold basePDigitSum; rw [Nat.digits_of_lt p 1 (by omega) hp.one_lt]; simp
            · intro i _ hi; simp [dpPureVec, Function.update_of_ne hi, basePDigitSum]
            · intro h; exact (h (Finset.mem_univ j)).elim
          omega
        simp [hne]
    rw [Finset.sum_congr rfl hterm_eval, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht_lt : t < n j := Finset.mem_range.mp ht
    have hmem : dpPureVec j (p ^ t) ∈ box := by
      refine Finset.mem_erase.mpr ⟨fun h0 => pow_ne_zero t hp.ne_zero (by simpa [dpPureVec] using congrFun h0 j),
        Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_⟩
      by_cases hij : i = j
      · subst hij; simp only [dpPureVec, Function.update_self]
        exact Nat.pow_lt_pow_right hp.one_lt ht_lt
      · simp only [dpPureVec, Function.update_of_ne hij]
        exact pow_pos hp.pos _
    rw [Finset.sum_eq_single (dpPureVec j (p ^ t))]
    · simp
    · intro α _ hα; simp [hα]
    · intro hnot; exact (hnot hmem).elim
  -- Now prove the iff by induction on k
  intro k
  refine ⟨?_, hnext_formula k⟩
  induction k with
  | zero =>
    constructor
    · intro _ j t hfjt
      have h := hf_tr (dpPureVec j (p ^ t)) hfjt j
      simp only [dpPureVec, Function.update_self] at h
      have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp h
      omega
    · intro _ s hs
      have hs0 : s = 0 := Nat.le_zero.mp hs
      subst hs0
      simpa [dpSeriesDivPow_one_r hf_max] using hf_tr
  | succ k ih =>
    constructor
    · intro htr
      have hcond_k : ∀ (j : Fin m) (t : ℕ), f (dpPureVec j (p ^ t)) ≠ 0 → t + k < n j :=
        ih.mp fun s hs => htr s (Nat.le_succ_of_le hs)
      intro j t hfjt
      have htk : t + k < n j := hcond_k j t hfjt
      by_contra hnot
      have hge : n j ≤ k + 1 + t := by omega
      let γ := dpPureVec j (p ^ (k + 1 + t))
      have hγ_out : ¬dpInTrunc p n γ := by
        intro htrγ
        have h := htrγ j
        simp only [γ, dpPureVec, Function.update_self] at h
        have := (Nat.pow_lt_pow_iff_right hp.one_lt).mp h
        omega
      have hval := hnext_formula k hcond_k γ hγ_out
      have hzero : dpSeriesDivPow f (p ^ (k + 1)) γ = 0 := by
        by_contra hne; exact hγ_out (htr (k + 1) (le_refl _) γ hne)
      rw [hzero] at hval
      -- Extract the unique (j, t) term in the sum
      have huniq : (∑ j' : Fin m, ∑ t' ∈ Finset.range (n j'),
            if γ = dpPureVec j' (p ^ (k + 1 + t')) then (f (dpPureVec j' (p ^ t'))) ^ (p ^ (k + 1)) else 0) =
          (f (dpPureVec j (p ^ t))) ^ (p ^ (k + 1)) := by
        rw [Finset.sum_eq_single j]
        · rw [Finset.sum_eq_single t]
          · simp [γ]
          · intro t' _ ht'
            have hne : γ ≠ dpPureVec j (p ^ (k + 1 + t')) := by
              intro heq
              have hj := congrFun heq j
              simp only [γ, dpPureVec, Function.update_self] at hj
              have := (Nat.pow_right_injective hp.two_le) hj
              omega
            simp [hne]
          · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
        · intro j' _ hj'
          refine Finset.sum_eq_zero fun t' _ => ?_
          have hne : γ ≠ dpPureVec j' (p ^ (k + 1 + t')) := by
            intro heq
            have hj := congrFun heq j
            simp only [γ, dpPureVec, Function.update_self, Function.update_of_ne (Ne.symm hj')] at hj
            exact pow_ne_zero _ hp.ne_zero hj
          simp [hne]
        · intro hnot; exact (hnot (Finset.mem_univ j)).elim
      rw [huniq] at hval
      exact pow_ne_zero _ hfjt hval.symm
    · intro hcond s hs
      have hcond_k : ∀ (j : Fin m) (t : ℕ), f (dpPureVec j (p ^ t)) ≠ 0 → t + k < n j :=
        fun j t hfjt => by have := hcond j t hfjt; omega
      by_cases hsk : s ≤ k
      · exact ih.mpr hcond_k s hsk
      · have hs_eq : s = k + 1 := by omega
        subst hs_eq
        intro γ hγne
        by_contra hγ_out
        have hval := hnext_formula k hcond_k γ hγ_out
        apply hγne
        rw [hval]
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun t _ => ?_
        split_ifs with hγeq
        · by_cases hfjt : f (dpPureVec j (p ^ t)) = 0
          · rw [hfjt, zero_pow (pow_ne_zero _ hp.ne_zero)]
          · exfalso
            have hlt := hcond j t hfjt
            apply hγ_out
            rw [hγeq]
            intro i
            by_cases hij : i = j
            · subst hij; simp only [dpPureVec, Function.update_self]
              exact Nat.pow_lt_pow_right hp.one_lt (by omega)
            · simp only [dpPureVec, Function.update_of_ne hij]
              exact pow_pos hp.pos _
        · rfl

/-- **Proof of Proposition B.2 (`prop_B_2_G_membership`).** -/
theorem prop_B_2_G_membership_proof
    {F : Type*} [Field F] {p m : ℕ} [CharP F p] (hp : Nat.Prime p) (hp2 : 2 < p)
    (n : Fin m → ℕ) (hn : ∀ i : Fin m, 0 < n i) (y : Fin m → DPSeries F m) :
    InDPAutGroup p n y ↔ SatisfiesGCoords p n y := by
  unfold InDPAutGroup SatisfiesGCoords
  constructor
  · rintro ⟨hy, hdet, hstab⟩
    refine ⟨hy, hdet, fun i j t hne => ?_⟩
    have htr_pows : ∀ s ≤ n i - 1, IsTruncated p n (dpSeriesDivPow (y i) (p ^ s)) := by
      intro s hs
      have hmono_tr : IsTruncated p n (dpSeriesMonomial (F := F) (dpPureVec i (p ^ s))) := by
        intro α hα k
        have hαeq : α = dpPureVec i (p ^ s) := by
          by_contra hne'; exact hα (by simp [dpSeriesMonomial, hne'])
        subst hαeq
        by_cases hki : k = i
        · subst hki; simp only [dpPureVec, Function.update_self]
          exact Nat.pow_lt_pow_right hp.one_lt (by have := hn k; omega)
        · simp only [dpPureVec, Function.update_of_ne hki]; exact pow_pos hp.pos _
      have hres := hstab _ hmono_tr
      rw [dpApply_monomial (fun k => (hy k).1), dpProdDivPow_pureVec] at hres
      exact hres
    have hcond := (trunc_divPow_iff_and_next hp hp2 (hy i).1 (hy i).2 (n i - 1)).1.mp htr_pows j t hne
    have hni := hn i
    omega
  · rintro ⟨hy, hdet, hcoords⟩
    refine ⟨hy, hdet, fun f hf => ?_⟩
    -- For every i and r < p^{n i}, (y i)^{(r)} ∈ O(m; n)
    have hy_div_tr : ∀ (i : Fin m) (r : ℕ), r < p ^ (n i) → IsTruncated p n (dpSeriesDivPow (y i) r) := by
      intro i r hr
      have hcond : ∀ (j : Fin m) (t : ℕ), y i (dpPureVec j (p ^ t)) ≠ 0 → t + (n i - 1) < n j := by
        intro j t hne; have := hcoords i j t hne; have := hn i; omega
      have hpows := (trunc_divPow_iff_and_next hp hp2 (hy i).1 (hy i).2 (n i - 1)).1.mpr hcond
      refine dpSeriesDivPow_isTruncated_lt_pow hp (hy i).1 (hy i).2 (n i) (fun s hs => ?_) r hr
      exact hpows s (by have := hn i; omega)
    -- Hence for every α in the box, dpProdDivPow y α ∈ O(m; n)
    have hprod_tr : ∀ α : Fin m → ℕ, dpInTrunc p n α → IsTruncated p n (dpProdDivPow y α) := by
      intro α hα
      unfold dpProdDivPow
      suffices h : ∀ (L : List (Fin m)) (init : DPSeries F m), IsTruncated p n init →
          IsTruncated p n (L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y i) (α i))) init) by
        refine h (List.finRange m) dpSeriesOne ?_
        intro β hβ i
        have hβ0 : β = 0 := by by_contra hne; exact hβ (by simp [dpSeriesOne, hne])
        subst hβ0; exact pow_pos hp.pos _
      intro L
      induction L with
      | nil => intro init hinit; exact hinit
      | cons a t ih =>
        intro init hinit
        simp only [List.foldl_cons]
        exact ih _ (dpSeriesMul_isTruncated hp hinit (hy_div_tr a (α a) (hα a)))
    -- Finally, dpApply y f is a sum of f α • dpProdDivPow y α over α in the box
    intro γ hγne
    by_contra hγ_out
    apply hγne
    unfold dpApply
    refine Finset.sum_eq_zero fun α _ => ?_
    by_cases hfα : f α = 0
    · simp [hfα]
    · have hzero : dpProdDivPow y α γ = 0 := by
        by_contra hne; exact hγ_out (hprod_tr α (hf α hfα) γ hne)
      rw [hzero, mul_zero]

/-! ### Lemma B.5: Divided-Power Ideal Closure -/

/-- `InMultiVarIdeal p n` is closed under addition, `dpSeriesMul` with `O(m; n)`, and `p`-th divided power. -/
lemma inMultiVarIdeal_add {F : Type*} [CommRing F] {p m : ℕ} {n : Fin m → ℕ}
    {f g : DPSeries F m} (hf : InMultiVarIdeal p n f) (hg : InMultiVarIdeal p n g) :
    InMultiVarIdeal p n (f + g) := by
  refine ⟨fun α hα => ?_, fun α hα => ?_⟩
  · by_cases hfα : f α = 0
    · exact hg.1 α (by simpa [Pi.add_apply, hfα] using hα)
    · exact hf.1 α hfα
  · by_cases hfα : f α = 0
    · exact hg.2 α (by simpa [Pi.add_apply, hfα] using hα)
    · exact hf.2 α hfα

lemma inMultiVarIdeal_mul_right {F : Type*} [CommRing F] {p m : ℕ} [CharP F p] (hp : Nat.Prime p)
    {n : Fin m → ℕ} {f g : DPSeries F m}
    (hf : InMultiVarIdeal p n f) (hg : IsTruncated p n g) :
    InMultiVarIdeal p n (dpSeriesMul f g) := by
  refine ⟨dpSeriesMul_isTruncated hp hf.1 hg, fun γ hγ => ?_⟩
  have hex : ∃ α ∈ dpBoxLe γ, f α ≠ 0 := by
    by_contra hall; push Not at hall
    apply hγ; unfold dpSeriesMul
    exact Finset.sum_eq_zero fun α hα => by simp [hall α hα]
  rcases hex with ⟨α, hα, hfα⟩
  have hsub : (Finset.univ.filter fun i : Fin m => α i ≠ 0) ⊆
      (Finset.univ.filter fun i : Fin m => γ i ≠ 0) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hle := mem_dpBoxLe.mp hα i; omega
  exact le_trans (hf.2 α hfα) (Finset.card_le_card hsub)

lemma inMultiVarIdeal_mul_left {F : Type*} [CommRing F] {p m : ℕ} [CharP F p] (hp : Nat.Prime p)
    {n : Fin m → ℕ} {f g : DPSeries F m}
    (hf : IsTruncated p n f) (hg : InMultiVarIdeal p n g) :
    InMultiVarIdeal p n (dpSeriesMul f g) := by
  rw [dpSeriesMul_comm]; exact inMultiVarIdeal_mul_right hp hg hf

lemma inMultiVarIdeal_sum {F : Type*} [CommRing F] {p m : ℕ} {n : Fin m → ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → DPSeries F m) (h : ∀ i ∈ s, InMultiVarIdeal p n (f i)) :
    InMultiVarIdeal p n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ h0 => (h0 rfl).elim, fun _ h0 => (h0 rfl).elim⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inMultiVarIdeal_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma inMultiVarIdeal_inMaxIdeal {F : Type*} [Zero F] {p m : ℕ} {n : Fin m → ℕ}
    {f : DPSeries F m} (hf : InMultiVarIdeal p n f) : InMaxIdeal f := by
  rw [inMaxIdeal_iff]
  by_contra h0
  have h2 := hf.2 0 h0
  simp [dpSuppSize] at h2

/-- **Proof of Lemma B.5 (`lem_B_5_ideal_closure`):**
Uses homogeneity `IsHomogeneous d₁ f` (`d₁ ≥ 2`) + `HasNoPowerMonomials p f`:
write `f = (∑_j f(d₁ ε_j) x_j^{(d₁)}) + v` with `v ∈ J` (Paper L1075!). -/
theorem lem_B_5_ideal_closure_proof
    {F : Type*} [Field F] {p m : ℕ} [CharP F p] (hp : Nat.Prime p) (hp2 : 2 < p)
    (n : Fin m → ℕ) (_hn : ∀ i : Fin m, 0 < n i)
    (d₁ : ℕ) (hd₁ : 2 ≤ d₁) (f : DPSeries F m)
    (hTrunc : IsTruncated p n f) (hHom : IsHomogeneous d₁ f)
    (hNoPow : HasNoPowerMonomials p f) :
    (∀ r : ℕ, IsTruncated p n (dpSeriesDivPow f r)) ∧
    (∀ u : ℕ, 1 ≤ u → InMultiVarIdeal p n (dpSeriesDivPow f (p ^ u))) := by
  have hf_max : InMaxIdeal f := by
    rw [inMaxIdeal_iff]
    by_contra h0
    have := hHom 0 h0
    rw [dpTotalDeg_zero] at this; omega
  -- First prove: any v ∈ J satisfies v^{(p)} ∈ J
  have hJ_p : ∀ v : DPSeries F m, InMultiVarIdeal p n v → InMultiVarIdeal p n (dpSeriesDivPow v p) := by
    intro v hv
    let box : Finset (Fin m → ℕ) :=
      (Fintype.piFinset fun i : Fin m => Finset.range (p ^ (n i))).erase 0
    have hv_box : v = ∑ α ∈ box, fun β => if β = α then v α else 0 :=
      eq_sum_truncBox (inMultiVarIdeal_inMaxIdeal hv) hv.1
    suffices hT : ∀ (T : Finset (Fin m → ℕ)),
        (∀ α ∈ T, α ≠ 0 ∧ dpInTrunc p n α ∧ (v α ≠ 0 → 2 ≤ dpSuppSize α)) →
        InMultiVarIdeal p n (dpSeriesDivPow (∑ α ∈ T, fun β => if β = α then v α else 0) p) by
      rw [hv_box]
      refine hT box fun α hα => ⟨(Finset.mem_erase.mp hα).1, fun i =>
        Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_erase.mp hα).2 i), fun hne => hv.2 α hne⟩
    intro T
    classical
    induction T using Finset.induction_on with
    | empty =>
      intro _; simp only [Finset.sum_empty]
      rw [dpSeriesDivPow_zero_f, ite_eq_right hp.ne_zero]
      exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩
    | insert a s ha ih =>
      intro hcond
      have ha_info := hcond a (Finset.mem_insert_self a s)
      have hs_info : ∀ α ∈ s, α ≠ 0 ∧ dpInTrunc p n α ∧ (v α ≠ 0 → 2 ≤ dpSuppSize α) :=
        fun α hα => hcond α (Finset.mem_insert_of_mem hα)
      have hsupp_dig : ∀ α : Fin m → ℕ, 2 ≤ dpSuppSize α → 2 ≤ ∑ j : Fin m, basePDigitSum p (α j) := by
        intro α hsupp
        have hle : (Finset.univ.filter fun j : Fin m => α j ≠ 0).card ≤
            ∑ j ∈ Finset.univ.filter (fun j : Fin m => α j ≠ 0), basePDigitSum p (α j) := by
          rw [Finset.card_eq_sum_ones]
          refine Finset.sum_le_sum fun j hj => ?_
          have hne : α j ≠ 0 := (Finset.mem_filter.mp hj).2
          unfold basePDigitSum
          have hneL : Nat.digits p (α j) ≠ [] := (Nat.digits_ne_nil_iff_ne_zero).mpr hne
          have hlast := Nat.getLast_digit_ne_zero p hne
          have hmem := List.getLast_mem hneL
          have h1 := List.single_le_sum (fun _ _ => Nat.zero_le _) _ hmem
          omega
        exact le_trans hsupp (le_trans hle (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _))
      rw [Finset.sum_insert ha, dpSeriesDivPow_add]
      refine inMultiVarIdeal_sum _ _ fun j hj => ?_
      by_cases hj0 : j = 0
      · subst hj0
        rw [Nat.sub_zero, dpSeriesDivPow_zero_r, dpSeriesMul_one_left]
        exact ih hs_info
      · by_cases hjp : j = p
        · subst hjp
          rw [Nat.sub_self, dpSeriesDivPow_zero_r, dpSeriesMul_one_right]
          by_cases hva : v a = 0
          · have h0 : (fun β => if β = a then v a else 0) = 0 := funext fun β => by simp [hva]
            rw [h0, dpSeriesDivPow_zero_f, ite_eq_right hp.ne_zero]
            exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩
          · have hsmul : (fun β => if β = a then v a else 0) = fun β => v a * dpSeriesMonomial (F := F) a β := by
              funext β; unfold dpSeriesMonomial; split_ifs <;> simp
            rw [hsmul, dpSeriesDivPow_smul]
            have h0 := ((lem_B_1_p_power_proof (F := F) (m := m) hp hp2).2.2 a ha_info.1 1 (le_refl 1)).2
              (hsupp_dig a (ha_info.2.2 hva))
            simp only [pow_one] at h0
            rw [h0]
            exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
        · -- 0 < j < p: first factor (v a • x^{(a)})^{(j)} ALREADY lies in J!!
          have hjlt : j < p := by have := Finset.mem_range.mp hj; omega
          have ha_J : InMultiVarIdeal p n (dpSeriesDivPow (fun β => if β = a then v a else 0) j) := by
            by_cases hva : v a = 0
            · have h0 : (fun β => if β = a then v a else 0) = 0 := funext fun β => by simp [hva]
              rw [h0, dpSeriesDivPow_zero_f, ite_eq_right hj0]
              exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩
            · refine ⟨(mono_divPow_isTruncated hp hp2 (v a) ha_info.1 ha_info.2.1).1
                (hsupp_dig a (ha_info.2.2 hva)) j, fun γ hγ => ?_⟩
              rw [dpSeriesDivPow_monomial (v a) ha_info.1 j] at hγ
              have hγeq : γ = fun i => j * a i := by
                by_contra hne; exact hγ (by simp [hne])
              rw [hγeq]
              have hsub : (Finset.univ.filter fun i : Fin m => a i ≠ 0) ⊆
                  (Finset.univ.filter fun i : Fin m => j * a i ≠ 0) := by
                intro i hi
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
                exact mul_ne_zero hj0 hi
              exact le_trans (ha_info.2.2 hva) (Finset.card_le_card hsub)
          have hs_tr : IsTruncated p n (dpSeriesDivPow (∑ α ∈ s, fun β => if β = α then v α else 0) (p - j)) := by
            have hs_max : InMaxIdeal (∑ α ∈ s, fun β => if β = α then v α else 0) := by
              rw [inMaxIdeal_iff]; simp only [Finset.sum_apply]
              exact Finset.sum_eq_zero fun α hα => by simp [Ne.symm (hs_info α hα).1]
            have hs_tr0 : IsTruncated p n (∑ α ∈ s, fun β => if β = α then v α else 0) := by
              intro β hβ; by_contra hnot; apply hβ; simp only [Finset.sum_apply]
              exact Finset.sum_eq_zero fun α hα => by
                have hne : β ≠ α := fun h => hnot (h ▸ (hs_info α hα).2.1)
                simp [hne]
            refine dpSeriesDivPow_isTruncated_lt_pow hp hs_max hs_tr0 1 (fun k hk => ?_) (p - j) (by rw [pow_one]; omega)
            have hk0 : k = 0 := Nat.lt_one_iff.mp hk
            subst hk0; simpa [dpSeriesDivPow_one_r hs_max] using hs_tr0
          exact inMultiVarIdeal_mul_right hp ha_J hs_tr
  -- Now prove f^{(p)} ∈ J by decomposing f = (∑_j c_j x_j^{(d₁)}) + v with v ∈ J!
  have hf_p_J : InMultiVarIdeal p n (dpSeriesDivPow f p) := by
    let s1 : DPSeries F m := ∑ j : Fin m, fun β => if β = dpPureVec j d₁ then f (dpPureVec j d₁) else 0
    let v : DPSeries F m := fun α => if 2 ≤ dpSuppSize α then f α else 0
    have hv_J : InMultiVarIdeal p n v := by
      refine ⟨fun α hα => ?_, fun α hα => ?_⟩
      · by_cases h2 : 2 ≤ dpSuppSize α
        · exact hTrunc α (by simpa [v, h2] using hα)
        · exact absurd (by simp [v, h2]) hα
      · by_contra h2; exact hα (by simp [v, h2])
    have hf_split : f = s1 + v := by
      funext α
      simp only [Pi.add_apply, s1, v, Finset.sum_apply]
      by_cases hfα : f α = 0
      · have hzero : ∑ j : Fin m, (if α = dpPureVec j d₁ then f (dpPureVec j d₁) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ => by
            split_ifs with h
            · rw [← h, hfα]
            · rfl
        simp [hfα, hzero]
      · have hdeg := hHom α hfα
        by_cases h2 : 2 ≤ dpSuppSize α
        · have hzero : ∑ j : Fin m, (if α = dpPureVec j d₁ then f (dpPureVec j d₁) else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by
              have hne : α ≠ dpPureVec j d₁ := by
                intro heq; rw [heq] at h2
                have hle : dpSuppSize (dpPureVec j d₁) ≤ 1 := by
                  unfold dpSuppSize
                  calc (Finset.univ.filter fun i : Fin m => dpPureVec j d₁ i ≠ 0).card
                      ≤ ({j} : Finset (Fin m)).card := Finset.card_le_card fun i hi => by
                        simp only [Finset.mem_filter, Finset.mem_singleton] at hi ⊢
                        by_contra hij; exact hi.2 (by simp [dpPureVec, Function.update_of_ne hij])
                    _ = 1 := Finset.card_singleton j
                omega
              simp [hne]
          simp [h2, hzero]
        · have hsupp1 : dpSuppSize α = 1 := by
            have hne0 : α ≠ 0 := fun h0 => by rw [h0, dpTotalDeg_zero] at hdeg; omega
            have hex : ∃ j : Fin m, α j ≠ 0 := by by_contra h; push Not at h; exact hne0 (funext h)
            rcases hex with ⟨j, hj⟩
            have hpos : 1 ≤ dpSuppSize α := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
            omega
          rcases Finset.card_eq_one.mp hsupp1 with ⟨j, hjset⟩
          have hαeq : α = dpPureVec j d₁ := by
            have hother : ∀ i : Fin m, i ≠ j → α i = 0 := by
              intro i hij
              by_contra hne
              have hmem : i ∈ Finset.univ.filter (fun k : Fin m => α k ≠ 0) :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
              rw [hjset, Finset.mem_singleton] at hmem
              exact hij hmem
            have hval : α j = d₁ := by
              rw [← hdeg]; unfold dpTotalDeg
              rw [Finset.sum_eq_single j]
              · intro i _ hi; exact hother i hi
              · intro h; exact (h (Finset.mem_univ j)).elim
            funext i
            by_cases hij : i = j
            · subst hij; simp [dpPureVec, hval]
            · simp [dpPureVec, Function.update_of_ne hij, hother i hij]
          rw [ite_eq_right h2, add_zero, Finset.sum_eq_single j]
          · simp [hαeq]
          · intro j' _ hj'
            have hne : α ≠ dpPureVec j' d₁ := by
              rw [hαeq]; intro heq
              have hjv := congrFun heq j
              simp only [dpPureVec, Function.update_self, Function.update_of_ne (Ne.symm hj'), Pi.zero_apply] at hjv
              omega
            simp [hne]
          · intro h; exact (h (Finset.mem_univ j)).elim
    -- First show s1^{(p)} ∈ J by induction on S ⊆ Finset.univ!
    have hs1_p : InMultiVarIdeal p n (dpSeriesDivPow s1 p) := by
      -- For every j with f(d₁ ε_j) ≠ 0, we have 2 ≤ basePDigitSum p d₁ (since d₁ ≥ 2 and ¬IsPowerMonomial)
      have hdig_d1 : ∀ j : Fin m, f (dpPureVec j d₁) ≠ 0 → 2 ≤ basePDigitSum p d₁ := by
        intro j hfj
        have hnz : dpPureVec j d₁ ≠ 0 := fun h0 => by
          have := congrFun h0 j; simp [dpPureVec] at this; omega
        rcases multiIndex_pow_or_digitSum_ge_two hp hnz with ⟨j', t, heq⟩ | hdig
        · exfalso
          have hjeq : j' = j := by
            by_contra hne
            have hjv := congrFun heq j
            simp only [dpPureVec, Function.update_self, Function.update_of_ne (Ne.symm hne), Pi.zero_apply] at hjv
            omega
          rw [hjeq] at heq
          have hd1eq : d₁ = p ^ t := by
            have hjv := congrFun heq j; simpa [dpPureVec] using hjv
          have ht1 : 1 ≤ t := by
            by_contra ht0
            have ht0' : t = 0 := Nat.eq_zero_of_not_pos ht0
            rw [ht0', pow_zero] at hd1eq; omega
          exact hfj (hNoPow (dpPureVec j d₁) ⟨j, t, ht1, by rw [hd1eq]⟩)
        · have hsum : ∑ i : Fin m, basePDigitSum p (dpPureVec j d₁ i) = basePDigitSum p d₁ := by
            rw [Finset.sum_eq_single j]
            · simp [dpPureVec]
            · intro i _ hi; simp [dpPureVec, Function.update_of_ne hi, basePDigitSum]
            · intro h; exact (h (Finset.mem_univ j)).elim
          omega
      suffices hS : ∀ S : Finset (Fin m),
          InMultiVarIdeal p n (dpSeriesDivPow (∑ j ∈ S, fun β => if β = dpPureVec j d₁ then f (dpPureVec j d₁) else 0) p) by
        exact hS Finset.univ
      intro S
      classical
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        rw [dpSeriesDivPow_zero_f, ite_eq_right hp.ne_zero]
        exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩
      | insert a T ha ih =>
        rw [Finset.sum_insert ha, dpSeriesDivPow_add]
        refine inMultiVarIdeal_sum _ _ fun k hk => ?_
        by_cases hk0 : k = 0
        · subst hk0; rw [Nat.sub_zero, dpSeriesDivPow_zero_r, dpSeriesMul_one_left]; exact ih
        · by_cases hkp : k = p
          · rw [hkp, Nat.sub_self, dpSeriesDivPow_zero_r, dpSeriesMul_one_right]
            by_cases hfa : f (dpPureVec a d₁) = 0
            · have h0 : (fun β => if β = dpPureVec a d₁ then f (dpPureVec a d₁) else 0) = 0 :=
                funext fun β => by simp [hfa]
              rw [h0, dpSeriesDivPow_zero_f, ite_eq_right hp.ne_zero]
              exact ⟨fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩
            · have hsmul : (fun β => if β = dpPureVec a d₁ then f (dpPureVec a d₁) else 0) =
                  fun β => f (dpPureVec a d₁) * dpSeriesMonomial (F := F) (dpPureVec a d₁) β := by
                funext β; unfold dpSeriesMonomial; split_ifs <;> simp
              rw [hsmul, dpSeriesDivPow_smul]
              have hnz : dpPureVec a d₁ ≠ 0 := fun h0 => by
                have := congrFun h0 a; simp [dpPureVec] at this; omega
              have hdig : 2 ≤ ∑ i : Fin m, basePDigitSum p (dpPureVec a d₁ i) := by
                have hsum : ∑ i : Fin m, basePDigitSum p (dpPureVec a d₁ i) = basePDigitSum p d₁ := by
                  rw [Finset.sum_eq_single a]
                  · simp [dpPureVec]
                  · intro i _ hi; simp [dpPureVec, Function.update_of_ne hi, basePDigitSum]
                  · intro h; exact (h (Finset.mem_univ a)).elim
                rw [hsum]; exact hdig_d1 a hfa
              have h0 := ((lem_B_1_p_power_proof (F := F) (m := m) hp hp2).2.2 _ hnz 1 (le_refl 1)).2 hdig
              simp only [pow_one] at h0; rw [h0]
              exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
          · -- 0 < k < p: factor 1 has a-coordinate > 0; factor 2 is supported in variables T (a ∉ T) with degree ≥ 1!
            have hklt : k < p := by have := Finset.mem_range.mp hk; omega
            have ha_tr : IsTruncated p n (dpSeriesDivPow (fun β => if β = dpPureVec a d₁ then f (dpPureVec a d₁) else 0) k) := by
              by_cases hfa : f (dpPureVec a d₁) = 0
              · have h0 : (fun β => if β = dpPureVec a d₁ then f (dpPureVec a d₁) else 0) = 0 :=
                  funext fun β => by simp [hfa]
                rw [h0, dpSeriesDivPow_zero_f, ite_eq_right hk0]; intro β hβ; simp at hβ
              · have hnz : dpPureVec a d₁ ≠ 0 := fun h0 => by
                  have := congrFun h0 a; simp [dpPureVec] at this; omega
                have hdig : 2 ≤ ∑ i : Fin m, basePDigitSum p (dpPureVec a d₁ i) := by
                  have hsum : ∑ i : Fin m, basePDigitSum p (dpPureVec a d₁ i) = basePDigitSum p d₁ := by
                    rw [Finset.sum_eq_single a]
                    · simp [dpPureVec]
                    · intro i _ hi; simp [dpPureVec, Function.update_of_ne hi, basePDigitSum]
                    · intro h; exact (h (Finset.mem_univ a)).elim
                  rw [hsum]; exact hdig_d1 a hfa
                exact (mono_divPow_isTruncated hp hp2 (f (dpPureVec a d₁)) hnz (hTrunc _ hfa)).1 hdig k
            have hT_max : InMaxIdeal (∑ j ∈ T, fun β => if β = dpPureVec j d₁ then f (dpPureVec j d₁) else 0) := by
              rw [inMaxIdeal_iff]; simp only [Finset.sum_apply]
              exact Finset.sum_eq_zero fun j _ => by
                have hne : (0 : Fin m → ℕ) ≠ dpPureVec j d₁ := fun h0 => by
                  have := congrFun h0 j; simp [dpPureVec] at this; omega
                simp [hne]
            have hT_tr0 : IsTruncated p n (∑ j ∈ T, fun β => if β = dpPureVec j d₁ then f (dpPureVec j d₁) else 0) := by
              intro β hβ; by_contra hnot; apply hβ; simp only [Finset.sum_apply]
              exact Finset.sum_eq_zero fun j _ => by
                split_ifs with h
                · by_contra hfj; exact hnot (h ▸ hTrunc _ hfj)
                · rfl
            have hT_tr : IsTruncated p n (dpSeriesDivPow (∑ j ∈ T, fun β => if β = dpPureVec j d₁ then f (dpPureVec j d₁) else 0) (p - k)) := by
              refine dpSeriesDivPow_isTruncated_lt_pow hp hT_max hT_tr0 1 (fun r hr => ?_) (p - k) (by rw [pow_one]; omega)
              have hr0 : r = 0 := Nat.lt_one_iff.mp hr
              subst hr0; simpa [dpSeriesDivPow_one_r hT_max] using hT_tr0
            refine ⟨dpSeriesMul_isTruncated hp ha_tr hT_tr, fun γ hγ => ?_⟩
            -- Pick α ≤ γ with both factors nonzero; α = k • d₁ ε_a, and β = γ - α has β a = 0 and β ≠ 0!
            have hex : ∃ α ∈ dpBoxLe γ,
                dpSeriesDivPow (fun β => if β = dpPureVec a d₁ then f (dpPureVec a d₁) else 0) k α ≠ 0 ∧
                dpSeriesDivPow (∑ j ∈ T, fun β => if β = dpPureVec j d₁ then f (dpPureVec j d₁) else 0) (p - k) (fun i => γ i - α i) ≠ 0 := by
              by_contra hall; push Not at hall
              apply hγ; unfold dpSeriesMul
              refine Finset.sum_eq_zero fun α hα => ?_
              by_cases h1 : dpSeriesDivPow (fun β => if β = dpPureVec a d₁ then f (dpPureVec a d₁) else 0) k α = 0
              · simp [h1]
              · simp [hall α hα h1]
            rcases hex with ⟨α, hαle, h1ne, h2ne⟩
            have hnz_a : dpPureVec a d₁ ≠ 0 := fun h0 => by
              have := congrFun h0 a; simp [dpPureVec] at this; omega
            rw [dpSeriesDivPow_monomial _ hnz_a k] at h1ne
            have hαeq : α = fun i => k * dpPureVec a d₁ i := by
              by_contra hne; exact h1ne (by simp [hne])
            have hγa_pos : γ a ≠ 0 := by
              have hle := mem_dpBoxLe.mp hαle a
              rw [hαeq] at hle; simp only [dpPureVec, Function.update_self] at hle
              have hpos : 0 < k * d₁ := Nat.mul_pos (Nat.pos_of_ne_zero hk0) (by omega)
              omega
            -- Factor 2 is supported on variables in T (so its a-coordinate is 0!) and has total deg ≥ p - k ≥ 1!
            have hT_supp_a : ∀ (L : List (Fin m → ℕ)) (r : ℕ) (δ : Fin m → ℕ),
                dpFoldDivPow (∑ j ∈ T, fun β => if β = dpPureVec j d₁ then f (dpPureVec j d₁) else 0) L r δ ≠ 0 →
                δ a = 0 := by
              intro L
              induction L with
              | nil =>
                intro r δ hδ
                cases r with
                | zero =>
                  have h0 : δ = 0 := by by_contra hne; exact hδ (by simp [dpFoldDivPow_nil, dpCauchyOne, dpSeriesOne, hne])
                  simp [h0]
                | succ r => exact absurd (by simp [dpFoldDivPow_nil, dpCauchyOne]) hδ
              | cons u L' ihL =>
                intro r δ hδ
                rw [dpFoldDivPow_cons] at hδ
                simp only [dpCauchyMul, Finset.sum_apply, dpSeriesMul] at hδ
                have hex' : ∃ q ∈ Finset.range (r + 1), ∃ β ∈ dpBoxLe δ,
                    dpMonoDivPowSeq ((∑ j ∈ T, fun β => if β = dpPureVec j d₁ then f (dpPureVec j d₁) else 0) u) u q β ≠ 0 ∧
                    dpFoldDivPow (∑ j ∈ T, fun β => if β = dpPureVec j d₁ then f (dpPureVec j d₁) else 0) L' (r - q) (fun i => δ i - β i) ≠ 0 := by
                  by_contra hall; push Not at hall; apply hδ
                  refine Finset.sum_eq_zero fun q hq => Finset.sum_eq_zero fun β hβ => ?_
                  by_cases h1 : dpMonoDivPowSeq ((∑ j ∈ T, fun β => if β = dpPureVec j d₁ then f (dpPureVec j d₁) else 0) u) u q β = 0
                  · simp only [Finset.sum_apply] at h1; simp [h1]
                  · simp [hall q hq β hβ h1]
                rcases hex' with ⟨q, _, β, hβle, hq1, hq2⟩
                have h2a := ihL (r - q) (fun i => δ i - β i) hq2
                have h1a : β a = 0 := by
                  unfold dpMonoDivPowSeq at hq1
                  have hβeq : β = fun i => q * u i := by by_contra hne; exact hq1 (by simp [hne])
                  rw [hβeq]
                  cases q with
                  | zero => simp
                  | succ q =>
                    have hune : (∑ j ∈ T, fun β => if β = dpPureVec j d₁ then f (dpPureVec j d₁) else 0) u ≠ 0 := by
                      intro h0; exact hq1 (by simp [h0, zero_pow (Nat.succ_ne_zero q)])
                    simp only [Finset.sum_apply] at hune
                    have hexj : ∃ j ∈ T, u = dpPureVec j d₁ := by
                      by_contra hall; push Not at hall; apply hune
                      exact Finset.sum_eq_zero fun j hj => by simp [hall j hj]
                    rcases hexj with ⟨j, hjT, rfl⟩
                    have hja : a ≠ j := fun h => ha (h ▸ hjT)
                    simp [dpPureVec, Function.update_of_ne hja]
                have hle := mem_dpBoxLe.mp hβle a
                omega
            have hβ_deg : 1 ≤ dpTotalDeg (fun i => γ i - α i) := by
              by_contra hlt
              have h0 : dpTotalDeg (fun i => γ i - α i) < (p - k) * 1 := by omega
              exact h2ne (dpSeriesDivPow_inFiltration hT_max (p - k) _ h0)
            have hβ_a : γ a - α a = 0 := hT_supp_a _ (p - k) _ h2ne
            have hex_b : ∃ b : Fin m, b ≠ a ∧ γ b ≠ 0 := by
              have hex_pos : ∃ b : Fin m, γ b - α b ≠ 0 := by
                by_contra hall; push Not at hall
                have h0 : (fun i => γ i - α i) = 0 := funext hall
                rw [h0, dpTotalDeg_zero] at hβ_deg; omega
              rcases hex_pos with ⟨b, hb⟩
              have hba : b ≠ a := fun h => hb (h ▸ hβ_a)
              refine ⟨b, hba, by omega⟩
            rcases hex_b with ⟨b, hba, hγb_pos⟩
            have hsub : ({a, b} : Finset (Fin m)) ⊆ Finset.univ.filter (fun i : Fin m => γ i ≠ 0) := by
              intro i hi
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rcases hi with rfl | rfl
              · exact hγa_pos
              · exact hγb_pos
            have hcard : ({a, b} : Finset (Fin m)).card = 2 := Finset.card_pair (Ne.symm hba)
            exact hcard ▸ Finset.card_le_card hsub
    -- Now combine f = s1 + v via dpSeriesDivPow_add
    rw [hf_split, dpSeriesDivPow_add]
    refine inMultiVarIdeal_sum _ _ fun k hk => ?_
    by_cases hk0 : k = 0
    · subst hk0; rw [Nat.sub_zero, dpSeriesDivPow_zero_r, dpSeriesMul_one_left]; exact hJ_p v hv_J
    · by_cases hkp : k = p
      · subst hkp; rw [Nat.sub_self, dpSeriesDivPow_zero_r, dpSeriesMul_one_right]; exact hs1_p
      · -- 0 < k < p: second factor v^{(p - k)} ∈ J (since p - k ≥ 1 and v ∈ J)!
        have hklt : k < p := by have := Finset.mem_range.mp hk; omega
        have hs1_max : InMaxIdeal s1 := by
          rw [inMaxIdeal_iff]; simp only [s1, Finset.sum_apply]
          exact Finset.sum_eq_zero fun j _ => by
            have hne : (0 : Fin m → ℕ) ≠ dpPureVec j d₁ := fun h0 => by
              have := congrFun h0 j; simp [dpPureVec] at this; omega
            simp [hne]
        have hs1_tr0 : IsTruncated p n s1 := by
          intro β hβ; by_contra hnot; apply hβ; simp only [s1, Finset.sum_apply]
          exact Finset.sum_eq_zero fun j _ => by
            split_ifs with h
            · by_contra hfj; exact hnot (h ▸ hTrunc _ hfj)
            · rfl
        have hs1_trk : IsTruncated p n (dpSeriesDivPow s1 k) := by
          refine dpSeriesDivPow_isTruncated_lt_pow hp hs1_max hs1_tr0 1 (fun r hr => ?_) k (by rw [pow_one]; exact hklt)
          have hr0 : r = 0 := Nat.lt_one_iff.mp hr
          subst hr0; simpa [dpSeriesDivPow_one_r hs1_max] using hs1_tr0
        have hv_pow_J : InMultiVarIdeal p n (dpSeriesDivPow v (p - k)) := by
          have hfac := factorial_mul_dpSeriesDivPow (inMultiVarIdeal_inMaxIdeal hv_J) (p - k)
          have hne : ((p - k).factorial : F) ≠ 0 := by
            rw [Ne, CharP.cast_eq_zero_iff F p]
            exact not_prime_dvd_factorial_of_lt hp (by omega)
          have hpowJ : ∀ r : ℕ, 1 ≤ r → InMultiVarIdeal p n (dpSeriesPow v r) := by
            intro r hr
            induction r with
            | zero => omega
            | succ r ihr =>
              cases r with
              | zero => simpa [dpSeriesPow_one] using hv_J
              | succ r => exact inMultiVarIdeal_mul_right hp (ihr (Nat.succ_pos r)) hv_J.1
          have hpow := hpowJ (p - k) (by omega)
          refine ⟨fun α hα => hpow.1 α (by rw [← congrFun hfac α]; exact mul_ne_zero hne hα),
                  fun α hα => hpow.2 α (by rw [← congrFun hfac α]; exact mul_ne_zero hne hα)⟩
        exact inMultiVarIdeal_mul_left hp hs1_trk hv_pow_J
  -- By induction on u ≥ 1 using Lemma B.1(2) and hJ_p, f^{(p^u)} ∈ J for ALL u ≥ 1!
  have hf_pu_J : ∀ u : ℕ, 1 ≤ u → InMultiVarIdeal p n (dpSeriesDivPow f (p ^ u)) := by
    intro u hu
    induction u with
    | zero => omega
    | succ u ih =>
      cases u with
      | zero => simpa using hf_p_J
      | succ u =>
        have hstep := (lem_B_1_p_power_proof (F := F) (m := m) hp hp2).2.1 f hf_max (u + 1) 1
        simp only [pow_one, add_comm 1 (u + 1)] at hstep
        rw [← hstep]
        exact hJ_p _ (ih (Nat.succ_pos u))
  -- Finally, f^{(r)} ∈ O(m; n) for ALL r ≥ 0 via dpSeriesDivPow_isTruncated_lt_pow!
  refine ⟨fun r => ?_, hf_pu_J⟩
  have hK : r < p ^ (r + 1) := lt_of_lt_of_le (Nat.lt_succ_self r) (le_of_lt (Nat.lt_pow_self hp.one_lt))
  refine dpSeriesDivPow_isTruncated_lt_pow hp hf_max hTrunc (r + 1) (fun s _ => ?_) r hK
  cases s with
  | zero => simpa [dpSeriesDivPow_one_r hf_max] using hTrunc
  | succ s => exact (hf_pu_J (s + 1) (Nat.succ_pos s)).1

/-! ### Lemma B.6: Polynomial Coordinate Structure and Regular Linear Height Lift -/

/-- **Proof of Lemma B.6 (`lem_B_6_poly_coords`).** -/
theorem lem_B_6_poly_coords_proof
    {F : Type*} [Field F] {p m : ℕ} [CharP F p] (hp : Nat.Prime p) (_hp2 : 2 < p)
    (n : Fin m → ℕ) (hn : ∀ i : Fin m, 0 < n i) :
    (∀ (R S : Type*) [CommRing R] [CommRing S] (φ : R →+* S)
       (y z : Fin m → DPSeries R m) (ω : Omega2 R m),
      dpTupleMap φ (dpComp y z) = dpComp (dpTupleMap φ y) (dpTupleMap φ z) ∧
      omega2Map φ (dpPullback2 y ω) = dpPullback2 (dpTupleMap φ y) (omega2Map φ ω)) ∧
    (∀ (R : Type*) [CommRing R] [Algebra F R] (Mtilde : Matrix (Fin m) (Fin m) R),
      InHeightLevi n Mtilde →
      InDPAutGroup p n (linearHeightLift n Mtilde) ∧
      piTildeM (linearHeightLift n Mtilde) = Mtilde ∧
      piTildeU p n (linearHeightLift n Mtilde) = leviFrob p n Mtilde) := by
  refine ⟨fun R S _ _ φ y z ω => ⟨dpComp_map φ y z, dpPullback2_map φ y ω⟩, ?_⟩
  intro R _ _ Mtilde hLevi
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · refine ⟨⟨fun i => ⟨fun α _ => Subsingleton.elim _ _, fun α hne => (hne (Subsingleton.elim _ _)).elim⟩,
      ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩,
      fun _ _ α hne => (hne (Subsingleton.elim _ _)).elim⟩,
      Matrix.ext fun _ _ => Subsingleton.elim _ _,
      Matrix.ext fun _ _ => Subsingleton.elim _ _⟩
  have : CharP R p := charP_of_injective_algebraMap (algebraMap F R).injective p
  set y := linearHeightLift n Mtilde
  have hy_lin : ∀ (i : Fin m), y i = ∑ j : Fin m, fun α =>
      if α = dpUnitVec j then (if n j = n i then Mtilde j i else 0) else 0 := by
    intro i; funext α
    simp only [y, linearHeightLift, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp_all
  have hy_max : ∀ i : Fin m, InMaxIdeal (y i) := by
    intro i; rw [inMaxIdeal_iff]
    simp only [y, linearHeightLift]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : (0 : Fin m → ℕ) ≠ dpUnitVec j := fun h => by
      have := congrFun h j; simp [dpUnitVec] at this
    simp [hne]
  have hy_tr : ∀ i : Fin m, IsTruncated p n (y i) := by
    intro i α hα
    by_contra hnot; apply hα; simp only [y, linearHeightLift]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · exfalso; apply hnot; rw [h.2]; intro k
      by_cases hkj : k = j
      · subst hkj; simp only [dpUnitVec, Function.update_self]
        exact one_lt_pow₀ hp.one_lt (Nat.ne_of_gt (hn k))
      · simp only [dpUnitVec, Function.update_of_ne hkj]; exact pow_pos hp.pos _
    · rfl
  have hpiM : piTildeM y = Mtilde := by
    ext j i
    simp only [piTildeM, Matrix.transpose_apply, linearMatrix, y, linearHeightLift]
    rw [Finset.sum_eq_single j]
    · by_cases hnj : n j = n i
      · simp [hnj]
      · simp [hnj, hLevi.2 i j hnj]
    · intro k _ hkj
      have hne : dpUnitVec j ≠ dpUnitVec k := fun h => by
        have := congrFun h j; simp [dpUnitVec, Function.update_of_ne (Ne.symm hkj)] at this
      simp [hne]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hdet : IsUnit (linearMatrix y).det := by
    have h1 : (linearMatrix y).det = (piTildeM y).det := by
      unfold piTildeM; exact (Matrix.det_transpose _).symm
    rw [h1, hpiM]; exact hLevi.1
  -- Compute y_i^{(r)} for any r: each summand c_j x_j has (c_j x_j)^{(r)} = c_j^r x_j^{(r)}!
  have hy_div_var : ∀ (i j : Fin m) (r : ℕ),
      dpSeriesDivPow (fun α => if α = dpUnitVec j then (if n j = n i then Mtilde j i else 0) else 0) r =
        fun α => if α = dpPureVec j r then (if n j = n i then Mtilde j i else 0) ^ r else 0 := by
    intro i j r
    have hnz : dpUnitVec j ≠ 0 := fun h => by have := congrFun h j; simp [dpUnitVec] at this
    rw [dpSeriesDivPow_monomial _ hnz r]
    have hcoeff : dpMonPowCoeff (dpUnitVec j) r = 1 := by
      unfold dpMonPowCoeff
      have hnum : (∏ k : Fin m, (r * dpUnitVec j k).factorial) = r.factorial := by
        rw [Finset.prod_eq_single j]
        · simp [dpUnitVec]
        · intro k _ hk; simp [dpUnitVec, Function.update_of_ne hk]
        · intro h; exact (h (Finset.mem_univ j)).elim
      have hden : (∏ k : Fin m, (dpUnitVec j k).factorial ^ r) = 1 :=
        Finset.prod_eq_one fun k _ => by
          by_cases hkj : k = j
          · subst hkj; simp [dpUnitVec]
          · simp [dpUnitVec, Function.update_of_ne hkj]
      rw [hnum, hden, mul_one]; exact Nat.div_self (Nat.factorial_pos r)
    have hvec : (fun k : Fin m => r * dpUnitVec j k) = dpPureVec j r := by
      funext k
      by_cases hkj : k = j
      · subst hkj; simp [dpUnitVec, dpPureVec]
      · simp [dpUnitVec, dpPureVec, Function.update_of_ne hkj]
    funext α; simp [hcoeff, hvec]
  -- Truncation of any partial sum of y_i's terms at degree s < p^{n i}
  have hy_sub_tr : ∀ (i : Fin m) (S : Finset (Fin m)) (s : ℕ), s < p ^ (n i) →
      IsTruncated p n (dpSeriesDivPow (∑ j ∈ S, fun α =>
        if α = dpUnitVec j then (if n j = n i then Mtilde j i else 0) else 0) s) := by
    intro i S
    classical
    induction S using Finset.induction_on with
    | empty =>
      intro s _
      simp only [Finset.sum_empty]; rw [dpSeriesDivPow_zero_f]
      split_ifs
      · intro α hα k
        have h0 : α = 0 := by by_contra hne; exact hα (by simp [dpSeriesOne, hne])
        subst h0; exact pow_pos hp.pos _
      · intro α hα; simp at hα
    | insert a T ha ih =>
      intro s hs
      rw [Finset.sum_insert ha, dpSeriesDivPow_add]
      intro α hα; by_contra hnot; apply hα; simp only [Finset.sum_apply]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hqle : q ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
      have h1 : IsTruncated p n (dpSeriesDivPow (fun α =>
          if α = dpUnitVec a then (if n a = n i then Mtilde a i else 0) else 0) q) := by
        rw [hy_div_var i a q]
        intro β hβ
        have hβeq : β = dpPureVec a q := by by_contra hne; exact hβ (by simp [hne])
        subst hβeq
        by_cases hna : n a = n i
        · intro k
          by_cases hka : k = a
          · subst hka; simp only [dpPureVec, Function.update_self]; rw [hna]; omega
          · simp only [dpPureVec, Function.update_of_ne hka]; exact pow_pos hp.pos _
        · cases q with
          | zero =>
            intro k
            by_cases hka : k = a
            · subst hka; simp only [dpPureVec, Function.update_self]; exact pow_pos hp.pos _
            · simp only [dpPureVec, Function.update_of_ne hka]; exact pow_pos hp.pos _
          | succ q => exfalso; exact hβ (by simp [hna, zero_pow (Nat.succ_ne_zero q)])
      have h2 := ih (s - q) (by omega)
      by_contra hne
      exact hnot (dpSeriesMul_isTruncated hp h1 h2 α hne)
  have hy_div_tr : ∀ (i : Fin m) (r : ℕ), r < p ^ (n i) → IsTruncated p n (dpSeriesDivPow (y i) r) := by
    intro i r hr
    rw [hy_lin i]
    exact hy_sub_tr i Finset.univ r hr
  -- Compute piTildeU p n y = leviFrob p n Mtilde
  have hpiU : piTildeU p n y = leviFrob p n Mtilde := by
    ext j i
    simp only [piTildeU, Matrix.transpose_apply, cohomMatrix1, leviFrob]
    have hγ_out : ¬dpInTrunc p n (dpPureVec j (p ^ (n j))) := by
      intro htr; have h := htr j; simp [dpPureVec] at h
    have hsum_mod : ∀ (S : Finset (Fin m)),
        dpSeriesDivPow (∑ k ∈ S, fun α =>
          if α = dpUnitVec k then (if n k = n i then Mtilde k i else 0) else 0) (p ^ (n i))
          (dpPureVec j (p ^ (n j))) =
        ∑ k ∈ S, (if dpPureVec j (p ^ (n j)) = dpPureVec k (p ^ (n i)) then
          (if n k = n i then Mtilde k i else 0) ^ (p ^ (n i)) else 0) := by
      intro S
      classical
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]; rw [dpSeriesDivPow_zero_f, ite_eq_right (pow_ne_zero _ hp.ne_zero)]; rfl
      | insert a T ha ih =>
        rw [Finset.sum_insert ha, dpSeriesDivPow_add, Finset.sum_insert ha]
        simp only [Finset.sum_apply]
        rw [Finset.sum_range_succ, Nat.sub_self, dpSeriesDivPow_zero_r, dpSeriesMul_one_right, hy_div_var]
        have hpos : 0 < p ^ (n i) := pow_pos hp.pos (n i)
        have hr : p ^ (n i) = (p ^ (n i) - 1) + 1 := (Nat.sub_add_cancel hpos).symm
        have hfirst : ∑ q ∈ Finset.range (p ^ (n i)),
            dpSeriesMul
              (dpSeriesDivPow (fun α => if α = dpUnitVec a then (if n a = n i then Mtilde a i else 0) else 0) q)
              (dpSeriesDivPow (∑ k ∈ T, fun α => if α = dpUnitVec k then (if n k = n i then Mtilde k i else 0) else 0)
                (p ^ (n i) - q)) (dpPureVec j (p ^ (n j))) =
            dpSeriesDivPow (∑ k ∈ T, fun α => if α = dpUnitVec k then (if n k = n i then Mtilde k i else 0) else 0)
              (p ^ (n i)) (dpPureVec j (p ^ (n j))) := by
          conv_lhs => rw [hr]
          rw [Finset.sum_range_succ', Nat.sub_zero, dpSeriesDivPow_zero_r, dpSeriesMul_one_left]
          have hmid : ∑ q ∈ Finset.range (p ^ (n i) - 1),
              dpSeriesMul
                (dpSeriesDivPow (fun α => if α = dpUnitVec a then (if n a = n i then Mtilde a i else 0) else 0) (q + 1))
                (dpSeriesDivPow (∑ k ∈ T, fun α => if α = dpUnitVec k then (if n k = n i then Mtilde k i else 0) else 0)
                  ((p ^ (n i) - 1) + 1 - (q + 1))) (dpPureVec j (p ^ (n j))) = 0 := by
            refine Finset.sum_eq_zero fun q hq => ?_
            have hqlt : q + 1 < p ^ (n i) := by have := Finset.mem_range.mp hq; omega
            have hsublt : (p ^ (n i) - 1) + 1 - (q + 1) < p ^ (n i) := by omega
            have h1 : IsTruncated p n (dpSeriesDivPow (fun α =>
                if α = dpUnitVec a then (if n a = n i then Mtilde a i else 0) else 0) (q + 1)) := by
              rw [hy_div_var]; intro β hβ
              have hβeq : β = dpPureVec a (q + 1) := by by_contra hne; exact hβ (by simp [hne])
              subst hβeq
              by_cases hna : n a = n i
              · intro k
                by_cases hka : k = a
                · subst hka; simp only [dpPureVec, Function.update_self]; rw [hna]; exact hqlt
                · simp only [dpPureVec, Function.update_of_ne hka]; exact pow_pos hp.pos _
              · exfalso; exact hβ (by simp [hna, zero_pow (Nat.succ_ne_zero q)])
            have h2 := hy_sub_tr i T ((p ^ (n i) - 1) + 1 - (q + 1)) hsublt
            by_contra hne
            exact hγ_out (dpSeriesMul_isTruncated hp h1 h2 _ hne)
          rw [hmid, zero_add, Nat.sub_add_cancel hpos]
        rw [hfirst, ih, add_comm]
    rw [hy_lin i, hsum_mod Finset.univ, Finset.sum_eq_single j]
    · by_cases hnj : n j = n i
      · simp [hnj]
      · simp [hnj, zero_pow (pow_ne_zero _ hp.ne_zero)]
    · intro k _ hkj
      have hne : dpPureVec j (p ^ (n j)) ≠ dpPureVec k (p ^ (n i)) := by
        intro heq; have hj := congrFun heq j
        simp only [dpPureVec, Function.update_self, Function.update_of_ne (Ne.symm hkj)] at hj
        exact pow_ne_zero _ hp.ne_zero hj
      simp [hne]
    · intro h; exact (h (Finset.mem_univ j)).elim
  -- Combine into InDPAutGroup + piTildeM + piTildeU
  refine ⟨⟨fun i => ⟨hy_max i, hy_tr i⟩, hdet, fun f hf => ?_⟩, hpiM, hpiU⟩
  have hprod_tr : ∀ α : Fin m → ℕ, dpInTrunc p n α → IsTruncated p n (dpProdDivPow y α) := by
    intro α hα
    unfold dpProdDivPow
    suffices h : ∀ (L : List (Fin m)) (init : DPSeries R m), IsTruncated p n init →
        IsTruncated p n (L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y i) (α i))) init) by
      refine h (List.finRange m) dpSeriesOne ?_
      intro β hβ k
      have h0 : β = 0 := by by_contra hne; exact hβ (by simp [dpSeriesOne, hne])
      subst h0; exact pow_pos hp.pos _
    intro L
    induction L with
    | nil => intro init hinit; exact hinit
    | cons a t ih =>
      intro init hinit; simp only [List.foldl_cons]
      exact ih _ (dpSeriesMul_isTruncated hp hinit (hy_div_tr a (α a) (hα a)))
  intro γ hγne
  by_contra hγ_out
  apply hγne
  unfold dpApply
  refine Finset.sum_eq_zero fun α _ => ?_
  by_cases hfα : f α = 0
  · simp [hfα]
  · have hzero : dpProdDivPow y α γ = 0 := by
      by_contra hne; exact hγ_out (hprod_tr α (hf α hfα) γ hne)
    rw [hzero, mul_zero]

end PremetStrade

end
