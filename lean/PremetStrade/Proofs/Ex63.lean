/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import PremetStrade.Proofs.AppendixB2

@[expose] public section

namespace PremetStrade

/-!
# Example 6.3: Non-Vanishing Divided-Power Cross-Terms and Necessity of the Moser Lift

Over any field `F` of characteristic `5` on `O(4; (1,1,1,1))`, the symplectic transvection
`ψ_0(g) : x_1 ↦ x_1 + x_2, y_2 ↦ y_2 - y_1` lies in `G(4; (1,1,1,1))`, preserves `(A, B)`
identically, satisfies the exact cocycle identity
`ψ_0(g)(e_0) = e_0 + e_2 + d(∑_{a=1}^4 x_0^{(a)} x_2^{(5-a)})`,
and produces `ψ_0(g)(ω) - ω ≠ 0` with exactly `16` nonzero divided-power cross-terms.
-/

private def ex63Mat (F : Type*) [CommRing F] : Matrix (Fin 4) (Fin 4) F :=
  ![![1, 0, 0, 0],
    ![0, 1, 0, -1],
    ![1, 0, 1, 0],
    ![0, 0, 0, 1]]

private def ex63MatInv (F : Type*) [CommRing F] : Matrix (Fin 4) (Fin 4) F :=
  ![![1, 0, 0, 0],
    ![0, 1, 0, 1],
    ![-1, 0, 1, 0],
    ![0, 0, 0, 1]]

private def ex63SympA (F : Type*) [CommRing F] : Matrix (Fin 4) (Fin 4) F :=
  ![![0, 1, 0, 0],
    ![-1, 0, 0, 0],
    ![0, 0, 0, 1],
    ![0, 0, -1, 0]]

private lemma ex63Mat_mul_inv {F : Type*} [CommRing F] :
    ex63Mat F * ex63MatInv F = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    (dsimp; simp [ex63Mat, ex63MatInv])

private lemma ex63Mat_inHeightLevi {F : Type*} [CommRing F] :
    InHeightLevi (fun _ : Fin 4 => 1) (ex63Mat F) := by
  refine ⟨?_, fun i j h => (h rfl).elim⟩
  exact isUnit_iff_exists_inv.mpr ⟨(ex63MatInv F).det,
    by rw [← Matrix.det_mul, ex63Mat_mul_inv, Matrix.det_one]⟩

private lemma ex63Transvection_eq_linearHeightLift {F : Type*} [CommRing F] :
    ex63Transvection F = linearHeightLift (fun _ : Fin 4 => 1) (ex63Mat F) := by
  funext i α
  fin_cases i <;> dsimp
  · simp [ex63Transvection, linearHeightLift, ex63Mat, Fin.sum_univ_four,
      dpSeriesVar, dpSeriesMonomial]
  · simp [ex63Transvection, linearHeightLift, ex63Mat, Fin.sum_univ_four,
      dpSeriesVar, dpSeriesMonomial]
  · simp [ex63Transvection, linearHeightLift, ex63Mat, Fin.sum_univ_four,
      dpSeriesVar, dpSeriesMonomial]
  · change dpSeriesVar (F := F) 3 α - dpSeriesVar 1 α =
      ∑ j : Fin 4, if (1 : ℕ) = 1 ∧ α = dpUnitVec j then ex63Mat F j 3 else 0
    simp only [Fin.sum_univ_four, dpSeriesVar, dpSeriesMonomial, true_and]
    have h03 : ex63Mat F 0 3 = 0 := rfl
    have h13 : ex63Mat F 1 3 = -1 := rfl
    have h23 : ex63Mat F 2 3 = 0 := rfl
    have h33 : ex63Mat F 3 3 = 1 := rfl
    rw [h03, h13, h23, h33]
    simp only [ite_self, zero_add, add_zero]
    split_ifs <;> ring

private lemma ex63_leviFrob_eq {F : Type*} [CommRing F] :
    leviFrob 5 (fun _ : Fin 4 => 1) (ex63Mat F) = ex63Mat F := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [leviFrob, ex63Mat]
  ring

private lemma ex63_inMaxIdeal {F : Type*} [CommRing F] :
    ∀ i : Fin 4, InMaxIdeal (ex63Transvection F i) := by
  intro i
  rw [inMaxIdeal_iff]
  have hne : ∀ k : Fin 4, (0 : Fin 4 → ℕ) ≠ dpUnitVec k := fun k h => by
    have := congrFun h k; simp [dpUnitVec] at this
  fin_cases i <;> simp [ex63Transvection, dpSeriesVar, dpSeriesMonomial, hne]

private lemma ex63_constMatrix2 {F : Type*} [CommRing F] :
    constMatrix2 (ex63Omega2 F) = ex63SympA F := by
  ext i j
  have hne : ∀ (a b c d : Fin 4), a < b →
      wedge1 (cohomGen1 (F := F) 5 (fun _ => 1) a) (cohomGen1 5 (fun _ => 1) b) c d 0 = 0 := by
    intro a b c d hab
    rw [wedge1_cohomGen1 5 (fun _ => 1) hab]
    have h0 : (0 : Fin 4 → ℕ) ≠ Function.update (dpPureVec a 4) b 4 := by
      intro h; have := congrFun h b; simp at this
    simp only [pow_one, Nat.reduceSub]
    split_ifs <;> simp [dpSeriesMonomial, h0]
  have h01 := hne 0 1
  have h23 := hne 2 3
  fin_cases i <;> fin_cases j <;>
    (dsimp [constMatrix2, ex63Omega2, ex63SympA]
     rw [h01 _ _ (by decide), h23 _ _ (by decide)]
     simp [wedge1, dxForm, dpSeriesMul_one_left, dpSeriesMul_zero_left, dpSeriesMul_zero_right, dpSeriesOne])

private lemma ex63_cohomMatrix2 {F : Type*} [CommRing F] :
    cohomMatrix2 5 (fun _ : Fin 4 => 1) (ex63Omega2 F) = ex63SympA F := by
  ext i j
  have hdx : ∀ (a b : Fin 4) (c d : Fin 4), c ≠ d →
      wedge1 (dxForm (F := F) a) (dxForm b) c d
        (Function.update (dpPureVec c 4) d 4) = 0 := by
    intro a b c d _
    have hne0 : Function.update (dpPureVec c 4) d 4 ≠ 0 := by
      intro h; have := congrFun h d; simp at this
    simp only [wedge1, dxForm, Pi.sub_apply]
    split_ifs <;> simp [dpSeriesMul_one_left, dpSeriesMul_zero_left, dpSeriesMul_zero_right,
      dpSeriesOne, hne0]
  have hupd_symm : ∀ (a b : Fin 4), a ≠ b →
      Function.update (dpPureVec b 4) a 4 = Function.update (dpPureVec a 4) b 4 := fun a b hab => by
    funext l
    by_cases hla : l = a
    · subst hla; simp [dpPureVec, Function.update_of_ne hab]
    · by_cases hlb : l = b
      · subst hlb; simp [dpPureVec, Function.update_of_ne hla]
      · simp [dpPureVec, Function.update_of_ne hla, Function.update_of_ne hlb]
  have hu01 := hupd_symm 0 1 (by decide)
  have hu23 := hupd_symm 2 3 (by decide)
  fin_cases i <;> fin_cases j
  all_goals
    dsimp
    simp only [cohomMatrix2, ex63Omega2, ex63SympA, Pi.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Fin.reduceEq, ↓reduceIte, pow_one, Nat.reduceSub]
    try rfl
  all_goals
    rw [hdx 0 1 _ _ (by decide), hdx 2 3 _ _ (by decide),
        wedge1_cohomGen1 5 (fun _ => 1) (by decide : (0 : Fin 4) < 1),
        wedge1_cohomGen1 5 (fun _ => 1) (by decide : (2 : Fin 4) < 3)]
    simp [dpSeriesMonomial, hu01, hu23]

private lemma dpSeriesMul_pure_ne {F : Type*} [CommRing F] {m : ℕ}
    {i j : Fin m} (hij : i ≠ j) (a b : ℕ) :
    dpSeriesMul (dpSeriesMonomial (F := F) (dpPureVec i a))
      (dpSeriesMonomial (dpPureVec j b)) =
    dpSeriesMonomial (Function.update (dpPureVec i a) j b) := by
  rw [dpSeriesMul_monomial]
  have hadd : (fun l => dpPureVec i a l + dpPureVec j b l) =
      Function.update (dpPureVec i a) j b := by
    funext l
    by_cases hlj : l = j
    · subst hlj; simp [dpPureVec, Function.update_of_ne hij.symm]
    · by_cases hli : l = i
      · subst hli; simp [dpPureVec, Function.update_of_ne hij]
      · simp [dpPureVec, Function.update_of_ne hlj, Function.update_of_ne hli]
  have hprod : (∏ l : Fin m,
      ((dpPureVec i a l + dpPureVec j b l).choose (dpPureVec i a l) : F)) = 1 := by
    refine Finset.prod_eq_one fun l _ => ?_
    by_cases hlj : l = j
    · subst hlj; simp [dpPureVec, Function.update_of_ne hij.symm]
    · simp [dpPureVec, Function.update_of_ne hlj]
  funext α; simp [hadd, hprod, dpSeriesMonomial]

private lemma dpSeriesDivPow_var {F : Type*} [CommRing F] {m : ℕ} (i : Fin m) (r : ℕ) :
    dpSeriesDivPow (dpSeriesVar (F := F) i) r = dpSeriesMonomial (dpPureVec i r) := by
  have hne : dpUnitVec i ≠ 0 := by
    intro h; have := congrFun h i; simp [dpUnitVec] at this
  have hmul : (fun l => r * dpUnitVec i l) = dpPureVec i r := by
    funext l
    by_cases hli : l = i
    · subst hli; simp [dpUnitVec, dpPureVec]
    · simp [dpUnitVec, dpPureVec, Function.update_of_ne hli]
  have hcoeff : dpMonPowCoeff (dpUnitVec i) r = 1 := by
    unfold dpMonPowCoeff
    have hnum : (∏ l : Fin m, (r * dpUnitVec i l).factorial) = r.factorial := by
      rw [Finset.prod_eq_single i]
      · simp [dpUnitVec]
      · intro l _ hli; simp [dpUnitVec, Function.update_of_ne hli]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hden : (∏ l : Fin m, (dpUnitVec i l).factorial ^ r) = 1 := by
      refine Finset.prod_eq_one fun l _ => ?_
      by_cases hli : l = i
      · subst hli; simp [dpUnitVec]
      · simp [dpUnitVec, Function.update_of_ne hli]
    rw [hnum, hden, mul_one, Nat.div_self (Nat.factorial_pos r)]
  have hsmul : dpSeriesVar (F := F) i = fun β => (1 : F) * dpSeriesMonomial (dpUnitVec i) β := by
    funext β; simp [dpSeriesVar]
  rw [hsmul]
  have h := dpSeriesDivPow_monomial (F := F) (1 : F) hne r
  funext α
  have hα := congrFun h α
  simpa [hmul, hcoeff, dpSeriesMonomial] using hα

private lemma dpPartial_var_eq {F : Type*} [CommRing F] {m : ℕ} (k j : Fin m) :
    dpPartial j (dpSeriesVar (F := F) k) = if j = k then dpSeriesOne else 0 := by
  funext α
  by_cases hjk : j = k
  · rw [hjk]
    simp only [dpPartial, dpSeriesVar, dpSeriesMonomial, dpSeriesOne, dpUnitVec, ↓reduceIte]
    by_cases hα : α = 0
    · subst hα; simp
    · have hne : Function.update α k (α k + 1) ≠ Function.update (0 : Fin m → ℕ) k 1 := by
        intro h; apply hα; funext l
        by_cases hlk : l = k
        · rw [hlk]; have := congrFun h k; simp at this; omega
        · have := congrFun h l; simp [Function.update_of_ne hlk] at this; exact this
      simp [hα, hne]
  · simp only [dpPartial, dpSeriesVar, dpSeriesMonomial, dpUnitVec, hjk, ↓reduceIte, Pi.zero_apply]
    have hne : Function.update α j (α j + 1) ≠ Function.update (0 : Fin m → ℕ) k 1 := by
      intro h; have := congrFun h j; simp [Function.update_of_ne hjk] at this
    simp [hne]

private lemma ex63_pullback1_e0 {F : Type*} [CommRing F] :
    let n : Fin 4 → ℕ := fun _ => 1
    let y := ex63Transvection F
    let fCross : DPSeries F 4 :=
      ∑ a ∈ Finset.Icc 1 4,
        dpSeriesMul (dpSeriesMonomial (dpPureVec (0 : Fin 4) a))
                    (dpSeriesMonomial (dpPureVec (2 : Fin 4) (5 - a)))
    dpPullback1 y (cohomGen1 5 n 0) =
      cohomGen1 5 n 0 + cohomGen1 5 n 2 + extD0 fCross := by
  intro n y fCross
  have hy_max := ex63_inMaxIdeal (F := F)
  have hy0_pow : dpApply y (dpSeriesMonomial (dpPureVec (0 : Fin 4) 4)) =
      ∑ a ∈ Finset.range 5, dpSeriesMonomial (Function.update (dpPureVec (0 : Fin 4) a) 2 (4 - a)) := by
    rw [dpApply_monomial hy_max, dpProdDivPow_pureVec y (0 : Fin 4) 4]
    have hy0 : y 0 = dpSeriesVar (0 : Fin 4) + dpSeriesVar 2 := rfl
    rw [hy0, dpSeriesDivPow_add]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [dpSeriesDivPow_var, dpSeriesDivPow_var, dpSeriesMul_pure_ne (by decide)]
  have hpart_y0 : ∀ j : Fin 4, dpPartial j (y 0) =
      if j = 0 ∨ j = 2 then dpSeriesOne else 0 := fun j => by
    have hy0 : y 0 = dpSeriesVar (0 : Fin 4) + dpSeriesVar 2 := rfl
    rw [hy0, dpPartial_add, dpPartial_var_eq, dpPartial_var_eq]
    fin_cases j <;> simp
  have hfCross_eq : fCross =
      ∑ a ∈ Finset.Icc 1 4, dpSeriesMonomial (Function.update (dpPureVec (0 : Fin 4) a) 2 (5 - a)) :=
    Finset.sum_congr rfl fun a _ => dpSeriesMul_pure_ne (by decide) a (5 - a)
  have hpart_mon : ∀ (j : Fin 4) (a : ℕ) (_ : 1 ≤ a) (_ : a ≤ 4),
      dpPartial j (dpSeriesMonomial (F := F) (Function.update (dpPureVec (0 : Fin 4) a) 2 (5 - a))) =
      if j = 0 then dpSeriesMonomial (Function.update (dpPureVec (0 : Fin 4) (a - 1)) 2 (5 - a))
      else if j = 2 then dpSeriesMonomial (Function.update (dpPureVec (0 : Fin 4) a) 2 (4 - a))
      else 0 := by
    intro j a ha1 ha4
    funext α
    fin_cases j <;> dsimp
    · simp only [dpPartial, dpSeriesMonomial]
      have hiff : Function.update α 0 (α 0 + 1) = Function.update (dpPureVec (0 : Fin 4) a) 2 (5 - a) ↔
          α = Function.update (dpPureVec (0 : Fin 4) (a - 1)) 2 (5 - a) := by
        constructor
        · intro h; funext l
          by_cases hl0 : l = 0
          · subst hl0; have := congrFun h 0; simp [dpPureVec] at this ⊢; omega
          · by_cases hl2 : l = 2
            · subst hl2; have := congrFun h 2; simp [dpPureVec] at this ⊢; exact this
            · have := congrFun h l
              simp [dpPureVec, Function.update_of_ne hl0, Function.update_of_ne hl2] at this ⊢
              exact this
        · intro h; subst h; funext l
          by_cases hl0 : l = 0
          · subst hl0; simp [dpPureVec]; omega
          · by_cases hl2 : l = 2
            · subst hl2; simp [dpPureVec]
            · simp [dpPureVec, Function.update_of_ne hl0, Function.update_of_ne hl2]
      simp [hiff]
    · simp only [dpPartial, dpSeriesMonomial]
      have hne : Function.update α 1 (α 1 + 1) ≠ Function.update (dpPureVec (0 : Fin 4) a) 2 (5 - a) := by
        intro h; have := congrFun h 1; simp [dpPureVec] at this
      simp [hne]
    · simp only [dpPartial, dpSeriesMonomial]
      have hiff : Function.update α 2 (α 2 + 1) = Function.update (dpPureVec (0 : Fin 4) a) 2 (5 - a) ↔
          α = Function.update (dpPureVec (0 : Fin 4) a) 2 (4 - a) := by
        constructor
        · intro h; funext l
          by_cases hl2 : l = 2
          · subst hl2; have := congrFun h 2; simp [dpPureVec] at this ⊢; omega
          · by_cases hl0 : l = 0
            · subst hl0; have := congrFun h 0; simp [dpPureVec] at this ⊢; exact this
            · have := congrFun h l
              simp [dpPureVec, Function.update_of_ne hl0, Function.update_of_ne hl2] at this ⊢
              exact this
        · intro h; subst h; funext l
          by_cases hl2 : l = 2
          · subst hl2; simp [dpPureVec]; omega
          · by_cases hl0 : l = 0
            · subst hl0; simp [dpPureVec]
            · simp [dpPureVec, Function.update_of_ne hl0, Function.update_of_ne hl2]
      simp [hiff]
    · simp only [dpPartial, dpSeriesMonomial]
      have hne : Function.update α 3 (α 3 + 1) ≠ Function.update (dpPureVec (0 : Fin 4) a) 2 (5 - a) := by
        intro h; have := congrFun h 3; simp [dpPureVec] at this
      simp [hne]
  have hpull : ∀ j : Fin 4, dpPullback1 y (cohomGen1 5 n 0) j =
      if j = 0 ∨ j = 2 then
        ∑ a ∈ Finset.range 5, dpSeriesMonomial (Function.update (dpPureVec (0 : Fin 4) a) 2 (4 - a))
      else 0 := by
    intro j
    simp only [dpPullback1]
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · simp only [cohomGen1, ↓reduceIte, n, pow_one, Nat.reduceSub, hy0_pow, hpart_y0]
      split_ifs
      · exact dpSeriesMul_one_right _
      · exact dpSeriesMul_zero_right _
    · intro i _ hi0
      simp [cohomGen1, hi0, dpApply_zero, dpSeriesMul_zero_left]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  funext j α
  rw [hpull j]
  simp only [Pi.add_apply, extD0, hfCross_eq, cohomGen1, n, pow_one, Nat.reduceSub]
  have hpart_sum : ∀ (S : Finset ℕ) (g : ℕ → DPSeries F 4),
      dpPartial j (∑ a ∈ S, g a) α = ∑ a ∈ S, dpPartial j (g a) α := fun S g => by
    simp [dpPartial]
  rw [hpart_sum]
  have hIcc : (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} := by decide
  have hRng : (Finset.range 5 : Finset ℕ) = {0, 1, 2, 3, 4} := by decide
  fin_cases j <;> dsimp
  · simp only [add_zero, hIcc, hRng, Finset.sum_apply,
      Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    rw [congrFun (hpart_mon 0 1 (by omega) (by omega)) α,
        congrFun (hpart_mon 0 2 (by omega) (by omega)) α,
        congrFun (hpart_mon 0 3 (by omega) (by omega)) α,
        congrFun (hpart_mon 0 4 (by omega) (by omega)) α]
    have h40 : Function.update (dpPureVec (0 : Fin 4) 4) 2 0 = dpPureVec (0 : Fin 4) 4 := by
      funext l; fin_cases l <;> simp [dpPureVec]
    simp only [↓reduceIte, h40]
    ring
  · simp only [or_self, zero_add, hIcc, Finset.sum_insert,
      Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true,
      Finset.sum_singleton]
    rw [congrFun (hpart_mon 1 1 (by omega) (by omega)) α,
        congrFun (hpart_mon 1 2 (by omega) (by omega)) α,
        congrFun (hpart_mon 1 3 (by omega) (by omega)) α,
        congrFun (hpart_mon 1 4 (by omega) (by omega)) α]
    simp
  · simp only [zero_add, hIcc, hRng, Finset.sum_apply,
      Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton]
    rw [congrFun (hpart_mon 2 1 (by omega) (by omega)) α,
        congrFun (hpart_mon 2 2 (by omega) (by omega)) α,
        congrFun (hpart_mon 2 3 (by omega) (by omega)) α,
        congrFun (hpart_mon 2 4 (by omega) (by omega)) α]
    have h04 : Function.update (dpPureVec (0 : Fin 4) 0) 2 4 = dpPureVec (2 : Fin 4) 4 := by
      funext l; fin_cases l <;> simp [dpPureVec]
    simp only [Fin.reduceEq, ↓reduceIte, h04]
  · simp only [or_self, zero_add, hIcc, Finset.sum_insert,
      Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true,
      Finset.sum_singleton]
    rw [congrFun (hpart_mon 3 1 (by omega) (by omega)) α,
        congrFun (hpart_mon 3 2 (by omega) (by omega)) α,
        congrFun (hpart_mon 3 3 (by omega) (by omega)) α,
        congrFun (hpart_mon 3 4 (by omega) (by omega)) α]
    simp

private lemma ex63_pullback1_e3 {F : Type*} [CommRing F] :
    let n : Fin 4 → ℕ := fun _ => 1
    let y := ex63Transvection F
    let gCross : DPSeries F 4 :=
      ∑ b ∈ Finset.Icc 1 4,
        fun α => ((-1 : F) ^ b) *
          dpSeriesMonomial (Function.update (dpPureVec (1 : Fin 4) b) 3 (5 - b)) α
    dpPullback1 y (cohomGen1 5 n 3) =
      cohomGen1 5 n 3 - cohomGen1 5 n 1 + extD0 gCross := by
  intro n y gCross
  have hy_max := ex63_inMaxIdeal (F := F)
  have hy3_pow : dpApply y (dpSeriesMonomial (dpPureVec (3 : Fin 4) 4)) =
      ∑ b ∈ Finset.range 5,
        fun α => ((-1 : F) ^ b) *
          dpSeriesMonomial (Function.update (dpPureVec (1 : Fin 4) b) 3 (4 - b)) α := by
    rw [dpApply_monomial hy_max, dpProdDivPow_pureVec y (3 : Fin 4) 4]
    have hy3 : y 3 = dpSeriesVar (3 : Fin 4) + fun α => (-1 : F) * dpSeriesVar (1 : Fin 4) α := by
      funext α; simp [y, ex63Transvection, sub_eq_add_neg]
    rw [hy3, dpSeriesDivPow_add]
    funext α
    simp only [Finset.sum_apply]
    rw [← Finset.sum_range_reflect (fun b =>
      dpSeriesMul (dpSeriesDivPow (dpSeriesVar (F := F) 3) b)
        (dpSeriesDivPow (fun β => (-1 : F) * dpSeriesVar 1 β) (4 - b)) α) 5]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb4 : b ≤ 4 := by have := Finset.mem_range.mp hb; omega
    have hsub : 4 - (5 - 1 - b) = b := by omega
    have hsub2 : 5 - 1 - b = 4 - b := by omega
    rw [hsub, hsub2, dpSeriesDivPow_smul, dpSeriesDivPow_var, dpSeriesDivPow_var,
        dpSeriesMul_smul_right, dpSeriesMul_comm, dpSeriesMul_pure_ne (by decide)]
  have hpart_y3 : ∀ j : Fin 4, dpPartial j (y 3) =
      if j = 3 then dpSeriesOne else if j = 1 then -dpSeriesOne else 0 := fun j => by
    have hy3 : y 3 = dpSeriesVar (3 : Fin 4) - dpSeriesVar 1 := rfl
    rw [hy3, dpPartial_sub, dpPartial_var_eq, dpPartial_var_eq]
    fin_cases j <;> simp
  have hpart_mon : ∀ (j : Fin 4) (b : ℕ) (_ : 1 ≤ b) (_ : b ≤ 4),
      dpPartial j (dpSeriesMonomial (F := F) (Function.update (dpPureVec (1 : Fin 4) b) 3 (5 - b))) =
      if j = 1 then dpSeriesMonomial (Function.update (dpPureVec (1 : Fin 4) (b - 1)) 3 (5 - b))
      else if j = 3 then dpSeriesMonomial (Function.update (dpPureVec (1 : Fin 4) b) 3 (4 - b))
      else 0 := by
    intro j b hb1 hb4
    funext α
    fin_cases j <;> dsimp
    · simp only [dpPartial, dpSeriesMonomial]
      have hne : Function.update α 0 (α 0 + 1) ≠ Function.update (dpPureVec (1 : Fin 4) b) 3 (5 - b) := by
        intro h; have := congrFun h 0; simp [dpPureVec] at this
      simp [hne]
    · simp only [dpPartial, dpSeriesMonomial]
      have hiff : Function.update α 1 (α 1 + 1) = Function.update (dpPureVec (1 : Fin 4) b) 3 (5 - b) ↔
          α = Function.update (dpPureVec (1 : Fin 4) (b - 1)) 3 (5 - b) := by
        constructor
        · intro h; funext l
          by_cases hl1 : l = 1
          · subst hl1; have := congrFun h 1; simp [dpPureVec] at this ⊢; omega
          · by_cases hl3 : l = 3
            · subst hl3; have := congrFun h 3; simp [dpPureVec] at this ⊢; exact this
            · have := congrFun h l
              simp [dpPureVec, Function.update_of_ne hl1, Function.update_of_ne hl3] at this ⊢
              exact this
        · intro h; subst h; funext l
          by_cases hl1 : l = 1
          · subst hl1; simp [dpPureVec]; omega
          · by_cases hl3 : l = 3
            · subst hl3; simp [dpPureVec]
            · simp [dpPureVec, Function.update_of_ne hl1, Function.update_of_ne hl3]
      simp [hiff]
    · simp only [dpPartial, dpSeriesMonomial]
      have hne : Function.update α 2 (α 2 + 1) ≠ Function.update (dpPureVec (1 : Fin 4) b) 3 (5 - b) := by
        intro h; have := congrFun h 2; simp [dpPureVec] at this
      simp [hne]
    · simp only [dpPartial, dpSeriesMonomial]
      have hiff : Function.update α 3 (α 3 + 1) = Function.update (dpPureVec (1 : Fin 4) b) 3 (5 - b) ↔
          α = Function.update (dpPureVec (1 : Fin 4) b) 3 (4 - b) := by
        constructor
        · intro h; funext l
          by_cases hl3 : l = 3
          · subst hl3; have := congrFun h 3; simp [dpPureVec] at this ⊢; omega
          · by_cases hl1 : l = 1
            · subst hl1; have := congrFun h 1; simp [dpPureVec] at this ⊢; exact this
            · have := congrFun h l
              simp [dpPureVec, Function.update_of_ne hl1, Function.update_of_ne hl3] at this ⊢
              exact this
        · intro h; subst h; funext l
          by_cases hl3 : l = 3
          · subst hl3; simp [dpPureVec]; omega
          · by_cases hl1 : l = 1
            · subst hl1; simp [dpPureVec]
            · simp [dpPureVec, Function.update_of_ne hl1, Function.update_of_ne hl3]
      simp [hiff]
  have hpull : ∀ j : Fin 4, dpPullback1 y (cohomGen1 5 n 3) j =
      if j = 3 then
        ∑ b ∈ Finset.range 5, fun α => ((-1 : F) ^ b) *
          dpSeriesMonomial (Function.update (dpPureVec (1 : Fin 4) b) 3 (4 - b)) α
      else if j = 1 then
        -(∑ b ∈ Finset.range 5, fun α => ((-1 : F) ^ b) *
          dpSeriesMonomial (Function.update (dpPureVec (1 : Fin 4) b) 3 (4 - b)) α)
      else 0 := by
    intro j
    simp only [dpPullback1]
    rw [Finset.sum_eq_single (3 : Fin 4)]
    · simp only [cohomGen1, ↓reduceIte, n, pow_one, Nat.reduceSub, hy3_pow, hpart_y3]
      split_ifs
      · exact dpSeriesMul_one_right _
      · rw [dpSeriesMul_neg_right, dpSeriesMul_one_right]
      · exact dpSeriesMul_zero_right _
    · intro i _ hi3
      simp [cohomGen1, hi3, dpApply_zero, dpSeriesMul_zero_left]
    · intro h3; exact absurd (Finset.mem_univ _) h3
  funext j α
  rw [hpull j]
  simp only [Pi.add_apply, Pi.sub_apply, extD0, gCross, cohomGen1, n, pow_one, Nat.reduceSub]
  have hpart_sum : ∀ (S : Finset ℕ) (g : ℕ → DPSeries F 4),
      dpPartial j (∑ b ∈ S, g b) α = ∑ b ∈ S, dpPartial j (g b) α := fun S g => by
    simp [dpPartial]
  have hpart_smul : ∀ (j' : Fin 4) (c : F) (f : DPSeries F 4),
      dpPartial j' (fun β => c * f β) α = c * dpPartial j' f α := fun _ _ _ => rfl
  rw [hpart_sum]
  have hIcc : (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} := by decide
  have hRng : (Finset.range 5 : Finset ℕ) = {0, 1, 2, 3, 4} := by decide
  fin_cases j <;> dsimp
  · simp only [sub_zero, zero_add, hIcc, Finset.sum_insert,
      Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true,
      Finset.sum_singleton, hpart_smul]
    rw [congrFun (hpart_mon 0 1 (by omega) (by omega)) α,
        congrFun (hpart_mon 0 2 (by omega) (by omega)) α,
        congrFun (hpart_mon 0 3 (by omega) (by omega)) α,
        congrFun (hpart_mon 0 4 (by omega) (by omega)) α]
    simp
  · simp only [zero_sub, hIcc, hRng, Finset.sum_apply,
      Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, hpart_smul]
    rw [congrFun (hpart_mon 1 1 (by omega) (by omega)) α,
        congrFun (hpart_mon 1 2 (by omega) (by omega)) α,
        congrFun (hpart_mon 1 3 (by omega) (by omega)) α,
        congrFun (hpart_mon 1 4 (by omega) (by omega)) α]
    have h40 : Function.update (dpPureVec (1 : Fin 4) 4) 3 0 = dpPureVec (1 : Fin 4) 4 := by
      funext l; fin_cases l <;> simp [dpPureVec]
    simp only [↓reduceIte, h40]
    ring
  · simp only [sub_zero, zero_add, hIcc, Finset.sum_insert,
      Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true,
      Finset.sum_singleton, hpart_smul]
    rw [congrFun (hpart_mon 2 1 (by omega) (by omega)) α,
        congrFun (hpart_mon 2 2 (by omega) (by omega)) α,
        congrFun (hpart_mon 2 3 (by omega) (by omega)) α,
        congrFun (hpart_mon 2 4 (by omega) (by omega)) α]
    simp
  · simp only [sub_zero, hIcc, hRng, Finset.sum_apply,
      Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, hpart_smul]
    rw [congrFun (hpart_mon 3 1 (by omega) (by omega)) α,
        congrFun (hpart_mon 3 2 (by omega) (by omega)) α,
        congrFun (hpart_mon 3 3 (by omega) (by omega)) α,
        congrFun (hpart_mon 3 4 (by omega) (by omega)) α]
    have h04 : Function.update (dpPureVec (1 : Fin 4) 0) 3 4 = dpPureVec (3 : Fin 4) 4 := by
      funext l; fin_cases l <;> simp [dpPureVec]
    simp only [Fin.reduceEq, ↓reduceIte, h04]
    ring

private lemma ex63_pullback1_fixed {F : Type*} [CommRing F] (k : Fin 4) (hk : k = 1 ∨ k = 2) :
    let n : Fin 4 → ℕ := fun _ => 1
    let y := ex63Transvection F
    dpPullback1 y (dxForm k) = dxForm k ∧
    dpPullback1 y (cohomGen1 5 n k) = cohomGen1 5 n k := by
  intro n y
  have hy_max := ex63_inMaxIdeal (F := F)
  have hyk : y k = dpSeriesVar k := by rcases hk with rfl | rfl <;> rfl
  constructor
  · funext j
    simp only [dpPullback1]
    rw [Finset.sum_eq_single k]
    · simp only [dxForm, ↓reduceIte, dpApply_one y, dpSeriesMul_one_left, hyk, dpPartial_var_eq]
    · intro i _ hik; simp [dxForm, hik, dpApply_zero y, dpSeriesMul_zero_left]
    · intro h; exact absurd (Finset.mem_univ k) h
  · funext j
    simp only [dpPullback1]
    rw [Finset.sum_eq_single k]
    · simp only [cohomGen1, ↓reduceIte, n, pow_one, Nat.reduceSub, hyk, dpPartial_var_eq]
      rw [dpApply_monomial hy_max, dpProdDivPow_pureVec y k 4, hyk, dpSeriesDivPow_var]
      split_ifs
      · exact dpSeriesMul_one_right _
      · exact dpSeriesMul_zero_right _
    · intro i _ hik; simp [cohomGen1, hik, dpApply_zero y, dpSeriesMul_zero_left]
    · intro h; exact absurd (Finset.mem_univ k) h

private lemma ex63_pullback1_dx0_dx3 {F : Type*} [CommRing F] :
    let y := ex63Transvection F
    dpPullback1 y (dxForm (0 : Fin 4)) = dxForm 0 + dxForm 2 ∧
    dpPullback1 y (dxForm (3 : Fin 4)) = dxForm 3 - dxForm 1 := by
  intro y
  have h0 : dpPullback1 y (dxForm (0 : Fin 4)) = extD0 (y 0) := by
    funext j; simp only [dpPullback1]
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · simp [dxForm, dpApply_one y, dpSeriesMul_one_left, extD0]
    · intro i _ hi; simp [dxForm, hi, dpApply_zero y, dpSeriesMul_zero_left]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h3 : dpPullback1 y (dxForm (3 : Fin 4)) = extD0 (y 3) := by
    funext j; simp only [dpPullback1]
    rw [Finset.sum_eq_single (3 : Fin 4)]
    · simp [dxForm, dpApply_one y, dpSeriesMul_one_left, extD0]
    · intro i _ hi; simp [dxForm, hi, dpApply_zero y, dpSeriesMul_zero_left]
    · intro h; exact absurd (Finset.mem_univ _) h
  constructor
  · rw [h0]; funext j
    have hy0 : y 0 = dpSeriesVar (0 : Fin 4) + dpSeriesVar 2 := rfl
    simp only [extD0, hy0, dpPartial_add, dpPartial_var_eq]
    rfl
  · rw [h3]; funext j
    have hy3 : y 3 = dpSeriesVar (3 : Fin 4) - dpSeriesVar 1 := rfl
    simp only [extD0, hy3, dpPartial_sub, dpPartial_var_eq]
    rfl

private lemma wedge1_add_left {F : Type*} [CommRing F] {m : ℕ} (η₁ η₂ ξ : Omega1 F m) :
    wedge1 (η₁ + η₂) ξ = wedge1 η₁ ξ + wedge1 η₂ ξ := by
  funext a b α
  simp only [wedge1, Pi.add_apply, Pi.sub_apply, dpSeriesMul_add_left]
  ring

private lemma wedge1_add_right {F : Type*} [CommRing F] {m : ℕ} (η ξ₁ ξ₂ : Omega1 F m) :
    wedge1 η (ξ₁ + ξ₂) = wedge1 η ξ₁ + wedge1 η ξ₂ := by
  funext a b α
  simp only [wedge1, Pi.add_apply, Pi.sub_apply, dpSeriesMul_add_right]
  ring

private lemma wedge1_sub_right {F : Type*} [CommRing F] {m : ℕ} (η ξ₁ ξ₂ : Omega1 F m) :
    wedge1 η (ξ₁ - ξ₂) = wedge1 η ξ₁ - wedge1 η ξ₂ := by
  funext a b α
  simp only [wedge1, Pi.sub_apply, dpSeriesMul_sub_right]
  ring

private lemma wedge1_skew {F : Type*} [CommRing F] {m : ℕ} (η ξ : Omega1 F m) :
    wedge1 η ξ = -wedge1 ξ η := by
  funext a b α
  simp only [wedge1, Pi.neg_apply, Pi.sub_apply]
  rw [dpSeriesMul_comm (ξ a) (η b), dpSeriesMul_comm (ξ b) (η a)]
  ring

private def ex63FCross (F : Type*) [CommRing F] : DPSeries F 4 :=
  ∑ a ∈ Finset.Icc 1 4,
    dpSeriesMul (dpSeriesMonomial (dpPureVec (0 : Fin 4) a))
                (dpSeriesMonomial (dpPureVec (2 : Fin 4) (5 - a)))

private def ex63GCross (F : Type*) [CommRing F] : DPSeries F 4 :=
  ∑ b ∈ Finset.Icc 1 4,
    fun α => ((-1 : F) ^ b) *
      dpSeriesMonomial (Function.update (dpPureVec (1 : Fin 4) b) 3 (5 - b)) α

private lemma ex63_diff_formula {F : Type*} [CommRing F] :
    dpPullback2 (ex63Transvection F) (ex63Omega2 F) - ex63Omega2 F =
      wedge1 (extD0 (ex63FCross F)) (cohomGen1 5 (fun _ => 1) 1) +
      wedge1 (cohomGen1 5 (fun _ => 1) 2) (extD0 (ex63GCross F)) := by
  let n : Fin 4 → ℕ := fun _ => 1
  let y := ex63Transvection F
  have hy_max := ex63_inMaxIdeal (F := F)
  have hω_pull : dpPullback2 y (ex63Omega2 F) =
      wedge1 (dpPullback1 y (dxForm 0)) (dpPullback1 y (dxForm 1)) +
      wedge1 (dpPullback1 y (dxForm 2)) (dpPullback1 y (dxForm 3)) +
      wedge1 (dpPullback1 y (cohomGen1 5 n 0)) (dpPullback1 y (cohomGen1 5 n 1)) +
      wedge1 (dpPullback1 y (cohomGen1 5 n 2)) (dpPullback1 y (cohomGen1 5 n 3)) := by
    unfold ex63Omega2
    rw [dpPullback2_add, dpPullback2_add, dpPullback2_add,
        dpPullback2_wedge1 hy_max, dpPullback2_wedge1 hy_max,
        dpPullback2_wedge1 hy_max, dpPullback2_wedge1 hy_max]
  rw [hω_pull, (ex63_pullback1_dx0_dx3 (F := F)).1, (ex63_pullback1_dx0_dx3 (F := F)).2,
      (ex63_pullback1_fixed (F := F) 1 (Or.inl rfl)).1,
      (ex63_pullback1_fixed (F := F) 1 (Or.inl rfl)).2,
      (ex63_pullback1_fixed (F := F) 2 (Or.inr rfl)).1,
      (ex63_pullback1_fixed (F := F) 2 (Or.inr rfl)).2,
      ex63_pullback1_e0 (F := F), ex63_pullback1_e3 (F := F)]
  rw [wedge1_add_left, wedge1_sub_right, wedge1_add_left, wedge1_add_left,
      wedge1_add_right, wedge1_sub_right]
  funext a b α
  simp only [ex63Omega2, ex63FCross, ex63GCross, Pi.add_apply, Pi.sub_apply]
  ring

private lemma ex63_fCross_part {F : Type*} [CommRing F] (j : Fin 4) (α : Fin 4 → ℕ) :
    extD0 (ex63FCross F) j α =
    if j = 0 then
      if α 1 = 0 ∧ α 3 = 0 ∧ α 0 < 4 ∧ α 0 + α 2 = 4 then 1 else 0
    else if j = 2 then
      if α 1 = 0 ∧ α 3 = 0 ∧ 1 ≤ α 0 ∧ α 0 + α 2 = 4 then 1 else 0
    else 0 := by
  have hfCross_eq : ex63FCross F =
      ∑ a ∈ Finset.Icc 1 4, dpSeriesMonomial (Function.update (dpPureVec (0 : Fin 4) a) 2 (5 - a)) :=
    Finset.sum_congr rfl fun a _ => dpSeriesMul_pure_ne (by decide) a (5 - a)
  simp only [extD0, hfCross_eq, dpPartial, Finset.sum_apply, dpSeriesMonomial]
  have hIcc : (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_singleton]
  have hchk : ∀ (j : Fin 4) (a : ℕ),
      (Function.update α j (α j + 1) = Function.update (dpPureVec (0 : Fin 4) a) 2 (5 - a)) ↔
      (Function.update α j (α j + 1) 0 = a ∧ Function.update α j (α j + 1) 1 = 0 ∧
       Function.update α j (α j + 1) 2 = 5 - a ∧ Function.update α j (α j + 1) 3 = 0) := by
    intro j a; constructor
    · intro h; refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [dpPureVec] using congrFun h 0
      · simpa [dpPureVec] using congrFun h 1
      · simpa [dpPureVec] using congrFun h 2
      · simpa [dpPureVec] using congrFun h 3
    · rintro ⟨h0, h1, h2, h3⟩; funext l
      fin_cases l <;> simp [dpPureVec, h0, h1, h2, h3]
  fin_cases j <;> dsimp
  · simp only [hchk, Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true]
    by_cases hcond : α 1 = 0 ∧ α 3 = 0 ∧ α 0 < 4 ∧ α 0 + α 2 = 4
    · obtain ⟨h1, h3, h0lt, hsum⟩ := hcond
      have hcas : α 0 = 0 ∨ α 0 = 1 ∨ α 0 = 2 ∨ α 0 = 3 := by omega
      rcases hcas with h0 | h0 | h0 | h0 <;> (have h2 : α 2 = 4 - α 0 := by omega) <;>
        simp [h0, h1, h2, h3]
    · simp only [hcond, ↓reduceIte]
      have hno : ∀ a ∈ ({1, 2, 3, 4} : Finset ℕ),
          ¬(α 0 + 1 = a ∧ α 1 = 0 ∧ α 2 = 5 - a ∧ α 3 = 0) := by
        intro a ha ⟨ha0, h1, ha2, h3⟩; apply hcond
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> omega
      have h1 := hno 1 (by decide); have h2 := hno 2 (by decide)
      have h3 := hno 3 (by decide); have h4 := hno 4 (by decide)
      simp only [h1, h2, h3, h4, ↓reduceIte, add_zero]
  · simp only [hchk, Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true, ↓reduceIte, Nat.succ_ne_zero, false_and, and_false, add_zero]
  · simp only [hchk, Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true]
    by_cases hcond : α 1 = 0 ∧ α 3 = 0 ∧ 1 ≤ α 0 ∧ α 0 + α 2 = 4
    · obtain ⟨h1, h3, h0ge, hsum⟩ := hcond
      have hcas : α 0 = 1 ∨ α 0 = 2 ∨ α 0 = 3 ∨ α 0 = 4 := by omega
      rcases hcas with h0 | h0 | h0 | h0 <;> (have h2 : α 2 = 4 - α 0 := by omega) <;>
        simp [h0, h1, h2, h3]
    · simp only [hcond, ↓reduceIte]
      have hno : ∀ a ∈ ({1, 2, 3, 4} : Finset ℕ),
          ¬(α 0 = a ∧ α 1 = 0 ∧ α 2 + 1 = 5 - a ∧ α 3 = 0) := by
        intro a ha ⟨ha0, h1, ha2, h3⟩; apply hcond
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl | rfl <;> omega
      have h1 := hno 1 (by decide); have h2 := hno 2 (by decide)
      have h3 := hno 3 (by decide); have h4 := hno 4 (by decide)
      simp only [h1, h2, h3, h4, ↓reduceIte, add_zero]
  · simp only [hchk, Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true, ↓reduceIte, Nat.succ_ne_zero, and_false, add_zero]

private lemma ex63_gCross_part {F : Type*} [CommRing F] (j : Fin 4) (α : Fin 4 → ℕ) :
    extD0 (ex63GCross F) j α =
    if j = 1 then
      if α 0 = 0 ∧ α 2 = 0 ∧ α 1 < 4 ∧ α 1 + α 3 = 4 then (-1 : F) ^ (α 1 + 1) else 0
    else if j = 3 then
      if α 0 = 0 ∧ α 2 = 0 ∧ 1 ≤ α 1 ∧ α 1 + α 3 = 4 then (-1 : F) ^ (α 1) else 0
    else 0 := by
  simp only [extD0, ex63GCross, dpPartial, Finset.sum_apply, dpSeriesMonomial]
  have hIcc : (Finset.Icc 1 4 : Finset ℕ) = {1, 2, 3, 4} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
    or_self, not_false_eq_true, Finset.sum_singleton]
  have hchk : ∀ (j : Fin 4) (b : ℕ),
      (Function.update α j (α j + 1) = Function.update (dpPureVec (1 : Fin 4) b) 3 (5 - b)) ↔
      (Function.update α j (α j + 1) 0 = 0 ∧ Function.update α j (α j + 1) 1 = b ∧
       Function.update α j (α j + 1) 2 = 0 ∧ Function.update α j (α j + 1) 3 = 5 - b) := by
    intro j b; constructor
    · intro h; refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [dpPureVec] using congrFun h 0
      · simpa [dpPureVec] using congrFun h 1
      · simpa [dpPureVec] using congrFun h 2
      · simpa [dpPureVec] using congrFun h 3
    · rintro ⟨h0, h1, h2, h3⟩; funext l
      fin_cases l <;> simp [dpPureVec, h0, h1, h2, h3]
  fin_cases j <;> dsimp
  · simp only [hchk, Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true, ↓reduceIte, Nat.succ_ne_zero, false_and, mul_zero, add_zero]
  · simp only [hchk, Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true]
    by_cases hcond : α 0 = 0 ∧ α 2 = 0 ∧ α 1 < 4 ∧ α 1 + α 3 = 4
    · obtain ⟨h0, h2, h1lt, hsum⟩ := hcond
      have hcas : α 1 = 0 ∨ α 1 = 1 ∨ α 1 = 2 ∨ α 1 = 3 := by omega
      rcases hcas with h1 | h1 | h1 | h1 <;> (have h3 : α 3 = 4 - α 1 := by omega) <;>
        simp [h0, h1, h2, h3]
    · simp only [hcond, ↓reduceIte]
      have hno : ∀ b ∈ ({1, 2, 3, 4} : Finset ℕ),
          ¬(α 0 = 0 ∧ α 1 + 1 = b ∧ α 2 = 0 ∧ α 3 = 5 - b) := by
        intro b hb ⟨h0, hb1, h2, hb3⟩; apply hcond
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl | rfl <;> omega
      have h1 := hno 1 (by decide); have h2 := hno 2 (by decide)
      have h3 := hno 3 (by decide); have h4 := hno 4 (by decide)
      simp only [h1, h2, h3, h4, ↓reduceIte, mul_zero, add_zero]
  · simp only [hchk, Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true, ↓reduceIte, Nat.succ_ne_zero, false_and, and_false, mul_zero, add_zero]
  · simp only [hchk, Function.update_self, Function.update_of_ne, ne_eq, Fin.reduceEq,
      not_false_eq_true]
    by_cases hcond : α 0 = 0 ∧ α 2 = 0 ∧ 1 ≤ α 1 ∧ α 1 + α 3 = 4
    · obtain ⟨h0, h2, h1ge, hsum⟩ := hcond
      have hcas : α 1 = 1 ∨ α 1 = 2 ∨ α 1 = 3 ∨ α 1 = 4 := by omega
      rcases hcas with h1 | h1 | h1 | h1 <;> (have h3 : α 3 = 4 - α 1 := by omega) <;>
        simp [h0, h1, h2, h3]
    · simp only [hcond, ↓reduceIte]
      have hno : ∀ b ∈ ({1, 2, 3, 4} : Finset ℕ),
          ¬(α 0 = 0 ∧ α 1 = b ∧ α 2 = 0 ∧ α 3 + 1 = 5 - b) := by
        intro b hb ⟨h0, hb1, h2, hb3⟩; apply hcond
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl | rfl <;> omega
      have h1 := hno 1 (by decide); have h2 := hno 2 (by decide)
      have h3 := hno 3 (by decide); have h4 := hno 4 (by decide)
      simp only [h1, h2, h3, h4, ↓reduceIte, mul_zero, add_zero]

private lemma ex63_mul_pure4 {F : Type*} [CommRing F]
    (f : DPSeries F 4) (k : Fin 4) (hfk : ∀ β, f β ≠ 0 → β k = 0) (γ : Fin 4 → ℕ) :
    dpSeriesMul f (dpSeriesMonomial (dpPureVec k 4)) γ =
      if γ k = 4 then f (Function.update γ k 0) else 0 := by
  unfold dpSeriesMul
  by_cases hγk : γ k = 4
  · simp only [hγk, ↓reduceIte]
    let α₀ := Function.update γ k 0
    have hα₀_mem : α₀ ∈ dpBoxLe γ := by
      rw [mem_dpBoxLe]; intro i
      by_cases hik : i = k
      · subst hik; simp [α₀]
      · simp [α₀, Function.update_of_ne hik]
    rw [Finset.sum_eq_single α₀]
    · have hsub : (fun i => γ i - α₀ i) = dpPureVec k 4 := by
        funext i
        by_cases hik : i = k
        · subst hik; simp [α₀, dpPureVec, hγk]
        · simp [α₀, dpPureVec, Function.update_of_ne hik]
      have hprod : (∏ i : Fin 4, ((γ i).choose (α₀ i) : F)) = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        by_cases hik : i = k
        · subst hik; simp [α₀]
        · simp [α₀, Function.update_of_ne hik]
      simp [hsub, dpSeriesMonomial, hprod, α₀]
    · intro α hα hne
      by_cases hsub : (fun i => γ i - α i) = dpPureVec k 4
      · exfalso; apply hne
        have hαk : α k = 0 := by
          have := congrFun hsub k; simp [dpPureVec, hγk] at this
          have hle := mem_dpBoxLe.mp hα k
          omega
        funext i
        by_cases hik : i = k
        · subst hik; simp [α₀, hαk]
        · have hle := mem_dpBoxLe.mp hα i
          have := congrFun hsub i
          simp [dpPureVec, Function.update_of_ne hik] at this
          simp [α₀, Function.update_of_ne hik]; omega
      · simp [dpSeriesMonomial, hsub]
    · intro h; exact absurd hα₀_mem h
  · simp only [hγk, ↓reduceIte]
    refine Finset.sum_eq_zero fun α _ => ?_
    by_cases hfα : f α = 0
    · simp [hfα]
    · have hαk : α k = 0 := hfk α hfα
      have hne : (fun i => γ i - α i) ≠ dpPureVec k 4 := by
        intro h
        have := congrFun h k
        simp [dpPureVec, hαk] at this
        exact hγk this
      simp [dpSeriesMonomial, hne]

private lemma ex63_diff_entries {F : Type*} [CommRing F] :
    let diff := dpPullback2 (ex63Transvection F) (ex63Omega2 F) - ex63Omega2 F
    (∀ α, diff 0 1 α = if α 1 = 4 ∧ α 3 = 0 ∧ α 0 < 4 ∧ α 0 + α 2 = 4 then 1 else 0) ∧
    (∀ α, diff 1 2 α =
      (if α 1 = 4 ∧ α 3 = 0 ∧ 1 ≤ α 0 ∧ α 0 + α 2 = 4 then (-1 : F) else 0) +
      (if α 0 = 0 ∧ α 2 = 4 ∧ α 1 < 4 ∧ α 1 + α 3 = 4 then (-1 : F) ^ α 1 else 0)) ∧
    (∀ α, diff 2 3 α = if α 0 = 0 ∧ α 2 = 4 ∧ 1 ≤ α 1 ∧ α 1 + α 3 = 4 then (-1 : F) ^ α 1 else 0) ∧
    (∀ α, diff 0 2 α = 0) ∧ (∀ α, diff 0 3 α = 0) ∧ (∀ α, diff 1 3 α = 0) := by
  intro diff
  have hfc0 : ∀ β, extD0 (ex63FCross F) 0 β ≠ 0 → β 1 = 0 := by
    intro β h; rw [ex63_fCross_part] at h; by_contra hne; exact h (by simp [hne])
  have hfc2 : ∀ β, extD0 (ex63FCross F) 2 β ≠ 0 → β 1 = 0 := by
    intro β h; rw [ex63_fCross_part] at h; by_contra hne; exact h (by simp [hne])
  have hfc3 : ∀ β, extD0 (ex63FCross F) 3 β = 0 := fun β => by simp [ex63_fCross_part]
  have hgc0 : ∀ β, extD0 (ex63GCross F) 0 β = 0 := fun β => by simp [ex63_gCross_part]
  have hgc1 : ∀ β, extD0 (ex63GCross F) 1 β ≠ 0 → β 2 = 0 := by
    intro β h; rw [ex63_gCross_part] at h; by_contra hne; exact h (by simp [hne])
  have hgc3 : ∀ β, extD0 (ex63GCross F) 3 β ≠ 0 → β 2 = 0 := by
    intro β h; rw [ex63_gCross_part] at h; by_contra hne; exact h (by simp [hne])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro α
    change (dpPullback2 (ex63Transvection F) (ex63Omega2 F) - ex63Omega2 F) 0 1 α = _
    rw [ex63_diff_formula]
    simp only [Pi.add_apply, wedge1, cohomGen1, pow_one, Nat.reduceSub, Fin.reduceEq, ↓reduceIte,
      dpSeriesMul_zero_right, dpSeriesMul_zero_left, Pi.zero_apply, sub_zero, add_zero]
    rw [ex63_mul_pure4 (extD0 (ex63FCross F) 0) 1 hfc0 α]
    by_cases h1 : α 1 = 4
    · simp only [h1, ↓reduceIte, ex63_fCross_part, Function.update_self, Function.update_of_ne,
        ne_eq, Fin.reduceEq, not_false_eq_true, true_and]
    · simp [h1]
  · intro α
    change (dpPullback2 (ex63Transvection F) (ex63Omega2 F) - ex63Omega2 F) 1 2 α = _
    rw [ex63_diff_formula]
    simp only [Pi.add_apply, wedge1, cohomGen1, pow_one, Nat.reduceSub, Fin.reduceEq, ↓reduceIte,
      dpSeriesMul_zero_right, dpSeriesMul_zero_left, zero_sub,
      Pi.neg_apply]
    rw [ex63_mul_pure4 (extD0 (ex63FCross F) 2) 1 hfc2 α,
        dpSeriesMul_comm (dpSeriesMonomial (dpPureVec (2 : Fin 4) 4)),
        ex63_mul_pure4 (extD0 (ex63GCross F) 1) 2 hgc1 α]
    congr 1
    · by_cases h1 : α 1 = 4
      · simp only [h1, ↓reduceIte, ex63_fCross_part, Function.update_self, Function.update_of_ne,
          ne_eq, Fin.reduceEq, not_false_eq_true, true_and]
        split_ifs <;> simp
      · simp [h1]
    · by_cases h2 : α 2 = 4
      · simp only [h2, ↓reduceIte, ex63_gCross_part, Function.update_self, Function.update_of_ne,
          ne_eq, Fin.reduceEq, not_false_eq_true, true_and]
        split_ifs with hc
        · rw [pow_succ]; ring
        · simp
      · simp [h2]
  · intro α
    change (dpPullback2 (ex63Transvection F) (ex63Omega2 F) - ex63Omega2 F) 2 3 α = _
    rw [ex63_diff_formula]
    simp only [Pi.add_apply, wedge1, cohomGen1, pow_one, Nat.reduceSub, Fin.reduceEq, ↓reduceIte,
      dpSeriesMul_zero_right, dpSeriesMul_zero_left, Pi.zero_apply, sub_zero, zero_add]
    rw [dpSeriesMul_comm (dpSeriesMonomial (dpPureVec (2 : Fin 4) 4)),
        ex63_mul_pure4 (extD0 (ex63GCross F) 3) 2 hgc3 α]
    by_cases h2 : α 2 = 4
    · simp only [h2, ↓reduceIte, ex63_gCross_part, Function.update_self, Function.update_of_ne,
        ne_eq, Fin.reduceEq, not_false_eq_true, true_and]
    · simp [h2]
  · intro α
    change (dpPullback2 (ex63Transvection F) (ex63Omega2 F) - ex63Omega2 F) 0 2 α = 0
    rw [ex63_diff_formula]
    have h0 : extD0 (ex63GCross F) 0 = 0 := funext hgc0
    simp [wedge1, cohomGen1, h0, dpSeriesMul_zero_left, dpSeriesMul_zero_right]
  · intro α
    change (dpPullback2 (ex63Transvection F) (ex63Omega2 F) - ex63Omega2 F) 0 3 α = 0
    rw [ex63_diff_formula]
    simp [wedge1, cohomGen1, dpSeriesMul_zero_left, dpSeriesMul_zero_right]
  · intro α
    change (dpPullback2 (ex63Transvection F) (ex63Omega2 F) - ex63Omega2 F) 1 3 α = 0
    rw [ex63_diff_formula]
    have h3 : extD0 (ex63FCross F) 3 = 0 := funext hfc3
    simp [wedge1, cohomGen1, h3, dpSeriesMul_zero_left, dpSeriesMul_zero_right]

/-- **Example 6.3 (Non-Vanishing Divided-Power Cross-Terms)**: proof matching `Paper/Statements.lean`. -/
theorem ex_6_3_moser_cocycle_proof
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
       (box.filter fun α => diff p.1 p.2 α ≠ 0).image fun α => (p.1, p.2, α)).card = 16) := by
  intro n ω y fCross
  have hp5 : Nat.Prime 5 := by decide
  have hb6 := (lem_B_6_poly_coords_proof.{_, 0, 0, _} (F := F) hp5 (by decide) n (fun _ => Nat.one_pos)).2
    F (ex63Mat F) ex63Mat_inHeightLevi
  rw [← ex63Transvection_eq_linearHeightLift] at hb6
  have hinG : InDPAutGroup 5 n y := hb6.1
  have hpiM : piTildeM y = ex63Mat F := hb6.2.1
  have hpiU : piTildeU 5 n y = ex63Mat F := hb6.2.2.trans ex63_leviFrob_eq
  have hMatEq : ex63Mat F * ex63SympA F * (ex63Mat F).transpose = ex63SympA F := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four]
    fin_cases i <;> fin_cases j <;>
      (dsimp; simp [ex63Mat, ex63SympA])
  have hMstab : piTildeM y * constMatrix2 ω * (piTildeM y).transpose = constMatrix2 ω := by
    rw [hpiM, ex63_constMatrix2, hMatEq]
  have hUstab : piTildeU 5 n y * cohomMatrix2 5 n ω * (piTildeU 5 n y).transpose = cohomMatrix2 5 n ω := by
    rw [hpiU, ex63_cohomMatrix2, hMatEq]
  have he0 := ex63_pullback1_e0 (F := F)
  obtain ⟨hdiff_01, hdiff_12, hdiff_23, hdiff_02, hdiff_03, hdiff_13⟩ := ex63_diff_entries (F := F)
  let diff := dpPullback2 y ω - ω
  let box := Fintype.piFinset fun _ : Fin 4 => Finset.range 5
  have hne_ω : dpPullback2 y ω ≠ ω := by
    intro heq
    have h0 : diff 0 1 ![0, 4, 4, 0] = 0 := by simp [diff, heq]
    have h1 : diff 0 1 ![0, 4, 4, 0] = 1 := by
      change (dpPullback2 (ex63Transvection F) (ex63Omega2 F) - ex63Omega2 F) 0 1 ![0, 4, 4, 0] = 1
      rw [hdiff_01]; simp
    exact one_ne_zero (h1.symm.trans h0)
  have hneg1_pow_ne : ∀ k : ℕ, ((-1 : F) ^ k) ≠ 0 := fun k => pow_ne_zero k (by simp)
  have hcard16 :
      ((Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2).biUnion fun p =>
        (box.filter fun α => diff p.1 p.2 α ≠ 0).image fun α => (p.1, p.2, α)).card = 16 := by
    have hlt_eq : (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2) =
        {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
    rw [hlt_eq]
    have hbox_mem : ∀ α : Fin 4 → ℕ, α ∈ box ↔ ∀ i : Fin 4, α i < 5 := fun α => by
      simp [box, Fintype.mem_piFinset]
    have he02 : ((box.filter fun α => diff 0 2 α ≠ 0).image fun α => ((0 : Fin 4), (2 : Fin 4), α)) = ∅ := by
      simp [diff, y, ω, hdiff_02]
    have he03 : ((box.filter fun α => diff 0 3 α ≠ 0).image fun α => ((0 : Fin 4), (3 : Fin 4), α)) = ∅ := by
      simp [diff, y, ω, hdiff_03]
    have he13 : ((box.filter fun α => diff 1 3 α ≠ 0).image fun α => ((1 : Fin 4), (3 : Fin 4), α)) = ∅ := by
      simp [diff, y, ω, hdiff_13]
    simp only [Finset.biUnion_insert, Finset.singleton_biUnion, he02, he03, he13,
      Finset.empty_union]
    have hdisj1 : Disjoint
        ((box.filter fun α => diff 0 1 α ≠ 0).image fun α => ((0 : Fin 4), (1 : Fin 4), α))
        (((box.filter fun α => diff 1 2 α ≠ 0).image fun α => ((1 : Fin 4), (2 : Fin 4), α)) ∪
         ((box.filter fun α => diff 2 3 α ≠ 0).image fun α => ((2 : Fin 4), (3 : Fin 4), α))) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · rcases Finset.mem_image.mp hy1 with ⟨_, _, h⟩; simp at h
      · rcases Finset.mem_image.mp hy2 with ⟨_, _, h⟩; simp at h
    have hdisj2 : Disjoint
        ((box.filter fun α => diff 1 2 α ≠ 0).image fun α => ((1 : Fin 4), (2 : Fin 4), α))
        ((box.filter fun α => diff 2 3 α ≠ 0).image fun α => ((2 : Fin 4), (3 : Fin 4), α)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      rcases Finset.mem_image.mp hx with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨_, _, h⟩; simp at h
    rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2]
    have hinj : ∀ (a b : Fin 4), Function.Injective (fun α : Fin 4 → ℕ => (a, b, α)) :=
      fun _ _ _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2
    rw [Finset.card_image_of_injective _ (hinj 0 1),
        Finset.card_image_of_injective _ (hinj 1 2),
        Finset.card_image_of_injective _ (hinj 2 3)]
    have hc01 : (box.filter fun α => diff 0 1 α ≠ 0) =
        (Finset.range 4).image (fun a => ![a, 4, 4 - a, 0]) := by
      ext α
      simp only [Finset.mem_filter, hbox_mem, diff, y, ω, hdiff_01, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨_, hne⟩
        have hc : α 1 = 4 ∧ α 3 = 0 ∧ α 0 < 4 ∧ α 0 + α 2 = 4 := by
          by_contra hnot; exact hne (by simp [hnot])
        refine ⟨α 0, hc.2.2.1, ?_⟩
        funext l; fin_cases l <;> simp [hc.1, hc.2.1]; omega
      · rintro ⟨a, ha, rfl⟩
        refine ⟨fun i => by fin_cases i <;> simp <;> omega, ?_⟩
        have : a + (4 - a) = 4 := by omega
        simp [ha, this]
    have hc23 : (box.filter fun α => diff 2 3 α ≠ 0) =
        (Finset.Icc 1 4).image (fun b => ![0, b, 4, 4 - b]) := by
      ext α
      simp only [Finset.mem_filter, hbox_mem, diff, y, ω, hdiff_23, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨_, hne⟩
        have hc : α 0 = 0 ∧ α 2 = 4 ∧ 1 ≤ α 1 ∧ α 1 + α 3 = 4 := by
          by_contra hnot; exact hne (by simp [hnot])
        refine ⟨α 1, ⟨hc.2.2.1, by omega⟩, ?_⟩
        funext l; fin_cases l <;> simp [hc.1, hc.2.1]; omega
      · rintro ⟨b, ⟨hb1, hb4⟩, rfl⟩
        refine ⟨fun i => by fin_cases i <;> simp <;> omega, ?_⟩
        have : b + (4 - b) = 4 := by omega
        simp [hb1, this, hneg1_pow_ne]
    have hc12 : (box.filter fun α => diff 1 2 α ≠ 0) =
        ((Finset.Icc 1 4).image (fun a => ![a, 4, 4 - a, 0])) ∪
        ((Finset.range 4).image (fun c => ![0, c, 4, 4 - c])) := by
      ext α
      simp only [Finset.mem_filter, hbox_mem, diff, y, ω, hdiff_12, Finset.mem_union, Finset.mem_image,
        Finset.mem_Icc, Finset.mem_range]
      constructor
      · rintro ⟨_, hne⟩
        by_cases hc1 : α 1 = 4 ∧ α 3 = 0 ∧ 1 ≤ α 0 ∧ α 0 + α 2 = 4
        · left
          refine ⟨α 0, ⟨hc1.2.2.1, by omega⟩, ?_⟩
          funext l; fin_cases l <;> simp [hc1.1, hc1.2.1]; omega
        · right
          have hc2 : α 0 = 0 ∧ α 2 = 4 ∧ α 1 < 4 ∧ α 1 + α 3 = 4 := by
            by_contra hnot; exact hne (by simp [hc1, hnot])
          refine ⟨α 1, hc2.2.2.1, ?_⟩
          funext l; fin_cases l <;> simp [hc2.1, hc2.2.1]; omega
      · rintro (⟨a, ⟨ha1, ha4⟩, rfl⟩ | ⟨c, hc, rfl⟩)
        · refine ⟨fun i => by fin_cases i <;> simp <;> omega, ?_⟩
          have hsum : a + (4 - a) = 4 := by omega
          have hnot2 : ¬(a = 0 ∧ 4 - a = 4 ∧ (4 : ℕ) < 4 ∧ 4 + 0 = 4) := by omega
          simp [ha1, hsum]
        · refine ⟨fun i => by fin_cases i <;> simp <;> omega, ?_⟩
          have hsum : c + (4 - c) = 4 := by omega
          have hnot1 : ¬(c = 4 ∧ 4 - c = 0 ∧ 1 ≤ (0 : ℕ) ∧ 0 + 4 = 4) := by omega
          simp [hc, hsum, hneg1_pow_ne]
    have hdisj12 : Disjoint
        ((Finset.Icc 1 4).image (fun a => ![a, 4, 4 - a, 0]))
        ((Finset.range 4).image (fun c => ![0, c, 4, 4 - c])) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨c, _, heq⟩
      have h0 := congrFun heq 0
      simp only [Matrix.cons_val_zero] at h0
      have ha1 := (Finset.mem_Icc.mp ha).1
      omega
    rw [hc01, hc12, hc23, Finset.card_union_of_disjoint hdisj12]
    have hi01 : Function.Injective (fun a : ℕ => ![a, 4, 4 - a, 0]) := fun a b h => by
      simpa using congrFun h 0
    have hi23 : Function.Injective (fun b : ℕ => ![0, b, 4, 4 - b]) := fun a b h => by
      simpa using congrFun h 1
    rw [Finset.card_image_of_injective _ hi01,
        Finset.card_image_of_injective _ hi01,
        Finset.card_image_of_injective _ hi23,
        Finset.card_image_of_injective _ hi23]
    simp
  exact ⟨hinG, hMstab, hUstab, he0, hne_ω, hcard16⟩

end PremetStrade

end
