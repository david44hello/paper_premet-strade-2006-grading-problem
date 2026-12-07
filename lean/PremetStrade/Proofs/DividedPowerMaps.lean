/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import PremetStrade.Proofs.DividedPowerRing
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.MvPolynomial.Basic

@[expose] public section

namespace PremetStrade

/-! ### Ordinary Divided-Power Algebra Powers and Universal `ℤ`-Transfer -/

/-- Ordinary `r`-th power in `(O((m)), dpSeriesMul)`. -/
def dpSeriesPow {F : Type*} [CommRing F] {m : ℕ} (f : DPSeries F m) : ℕ → DPSeries F m
  | 0 => dpSeriesOne
  | r + 1 => dpSeriesMul (dpSeriesPow f r) f

lemma dpSeriesPow_zero {F : Type*} [CommRing F] {m : ℕ} (f : DPSeries F m) :
    dpSeriesPow f 0 = dpSeriesOne := rfl

lemma dpSeriesPow_succ {F : Type*} [CommRing F] {m : ℕ} (f : DPSeries F m) (r : ℕ) :
    dpSeriesPow f (r + 1) = dpSeriesMul (dpSeriesPow f r) f := rfl

lemma dpSeriesPow_one {F : Type*} [CommRing F] {m : ℕ} (f : DPSeries F m) :
    dpSeriesPow f 1 = f :=
  dpSeriesMul_one_left f

lemma dpSeriesPow_add {F : Type*} [CommRing F] {m : ℕ} (f : DPSeries F m) (a b : ℕ) :
    dpSeriesPow f (a + b) = dpSeriesMul (dpSeriesPow f a) (dpSeriesPow f b) := by
  induction b with
  | zero => simp [dpSeriesPow_zero, dpSeriesMul_one_right]
  | succ b ih =>
    rw [← Nat.add_assoc, dpSeriesPow_succ, dpSeriesPow_succ, ih, dpSeriesMul_assoc]

lemma dpSeriesPow_mul_exp {F : Type*} [CommRing F] {m : ℕ} (f : DPSeries F m) (a b : ℕ) :
    dpSeriesPow (dpSeriesPow f a) b = dpSeriesPow f (a * b) := by
  induction b with
  | zero => simp [dpSeriesPow_zero]
  | succ b ih =>
    rw [Nat.mul_succ, dpSeriesPow_succ, dpSeriesPow_add, ih]

lemma dpSeriesPow_smul {F : Type*} [CommRing F] {m : ℕ} (c : F) (f : DPSeries F m) (r : ℕ) :
    dpSeriesPow (fun α => c * f α) r = fun α => c ^ r * dpSeriesPow f r α := by
  induction r with
  | zero => funext α; simp [dpSeriesPow_zero]
  | succ r ih =>
    rw [dpSeriesPow_succ, ih, dpSeriesMul_smul_left, dpSeriesMul_smul_right]
    funext α; dsimp only; rw [dpSeriesPow_succ, pow_succ]; ring

/-- Fundamental factorial relation `r! • f^{(r)} = f^r` for `f ∈ m((m))`. -/
lemma factorial_mul_dpSeriesDivPow {F : Type*} [CommRing F] {m : ℕ}
    {f : DPSeries F m} (hf : InMaxIdeal f) (r : ℕ) :
    (fun α => (r.factorial : F) * dpSeriesDivPow f r α) = dpSeriesPow f r := by
  induction r with
  | zero => funext α; simp [dpSeriesDivPow_zero_r, dpSeriesPow_zero]
  | succ r ih =>
    rw [dpSeriesPow_succ, ← ih, dpSeriesMul_smul_left]
    have h1 := dpSeriesDivPow_mul f r 1
    rw [dpSeriesDivPow_one_r hf] at h1
    rw [h1]
    funext α; dsimp only
    rw [Nat.choose_succ_self_right, Nat.factorial_succ, Nat.cast_mul]
    ring

/-- Divisibility `(a!)^b * b! ∣ (a * b)!` for all `a ≥ 1, b ≥ 0`. -/
lemma compCoeff_dvd (a b : ℕ) (ha : 1 ≤ a) :
    a.factorial ^ b * b.factorial ∣ (a * b).factorial := by
  have h1 := dpMonPowCoeff_dvd (m := 1) (α := fun _ => a)
    (fun h => by have := congrFun h 0; simp at this; omega) b
  simpa [mul_comm] using h1

/-- Universal composition identity `(f^{(a)})^{(b)} = ((a*b)! / ((a!)^b * b!)) • f^{(a*b)}`
for `f ∈ m((m))`, `a ≥ 1`, over ANY commutative ring `F` (proved via universal `MvPolynomial ℤ` transfer). -/
lemma dpSeriesDivPow_comp {F : Type*} [CommRing F] {m : ℕ}
    {f : DPSeries F m} (hf : InMaxIdeal f) {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    dpSeriesDivPow (dpSeriesDivPow f a) b =
      fun γ => ((((a * b).factorial / (a.factorial ^ b * b.factorial)) : ℕ) : F) *
        dpSeriesDivPow f (a * b) γ := by
  let R := MvPolynomial (Fin m → ℕ) ℤ
  let U : DPSeries R m := fun α => if α = 0 then 0 else MvPolynomial.X α
  have hU_max : InMaxIdeal U := inMaxIdeal_iff.mpr (by simp [U])
  have hUa_max : InMaxIdeal (dpSeriesDivPow U a) := by
    have h := dpSeriesDivPow_inFiltration hU_max a
    rw [mul_one] at h
    intro α hα
    exact h α (lt_of_lt_of_le hα ha)
  let C : ℕ := (a * b).factorial / (a.factorial ^ b * b.factorial)
  have hC : C * (a.factorial ^ b * b.factorial) = (a * b).factorial :=
    Nat.div_mul_cancel (compCoeff_dvd a b ha)
  -- Prove the identity over the integral domain R of characteristic 0
  have hR : dpSeriesDivPow (dpSeriesDivPow U a) b =
      fun γ => (C : R) * dpSeriesDivPow U (a * b) γ := by
    have h1 := factorial_mul_dpSeriesDivPow hUa_max b
    have h2 := factorial_mul_dpSeriesDivPow hU_max a
    have h3 := factorial_mul_dpSeriesDivPow hU_max (a * b)
    have hlhs : (fun γ => ((a.factorial ^ b * b.factorial : ℕ) : R) *
          dpSeriesDivPow (dpSeriesDivPow U a) b γ) =
        dpSeriesPow U (a * b) := by
      have hmul : (fun γ => ((a.factorial : R) ^ b * (b.factorial : R)) *
            dpSeriesDivPow (dpSeriesDivPow U a) b γ) =
          dpSeriesPow (fun γ => (a.factorial : R) * dpSeriesDivPow U a γ) b := by
        rw [dpSeriesPow_smul, ← h1]
        funext γ; dsimp only; ring
      rw [h2, dpSeriesPow_mul_exp] at hmul
      funext γ
      have hγ := congrFun hmul γ
      rw [Nat.cast_mul, Nat.cast_pow]
      exact hγ
    funext γ
    have hpos : ((a.factorial ^ b * b.factorial : ℕ) : R) ≠ 0 := by
      exact Nat.cast_ne_zero.mpr
        (mul_ne_zero (pow_ne_zero _ (Nat.factorial_ne_zero a)) (Nat.factorial_ne_zero b))
    apply mul_left_cancel₀ hpos
    have hγ1 := congrFun hlhs γ
    have hγ3 := congrFun h3 γ
    rw [hγ1, ← hγ3, ← hC, Nat.cast_mul]
    ring
  -- Transfer from R to F via eval₂
  let ev : R →+* F := MvPolynomial.eval₂Hom (Int.castRingHom F) f
  have hevU : dpSeriesMap ev U = f := by
    funext α
    by_cases hα : α = 0
    · subst hα; simp [dpSeriesMap, U, inMaxIdeal_iff.mp hf]
    · simp only [dpSeriesMap, U, hα, ↓reduceIte, ev]
      exact MvPolynomial.eval₂_X _ _ _
  have hmap := congrArg (dpSeriesMap ev) hR
  rw [dpSeriesDivPow_map, dpSeriesDivPow_map, hevU] at hmap
  funext γ
  have hγ := congrFun hmap γ
  have hevC : ev (C : R) = (C : F) := map_natCast ev C
  have hdiv : ev (dpSeriesDivPow U (a * b) γ) = dpSeriesDivPow f (a * b) γ := by
    have := congrFun (dpSeriesDivPow_map ev U (a * b)) γ
    rw [hevU] at this; exact this
  simp only [dpSeriesMap, map_mul, hevC, hdiv] at hγ
  exact hγ

/-! ### Coordinate Substitution (`dpProdDivPow`, `dpApply`, `dpComp`) -/

lemma dpProdDivPow_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (y : Fin m → DPSeries R m) (α : Fin m → ℕ) :
    dpSeriesMap φ (dpProdDivPow y α) = dpProdDivPow (dpTupleMap φ y) α := by
  unfold dpProdDivPow
  suffices h : ∀ (L : List (Fin m)) (init : DPSeries R m),
      dpSeriesMap φ (L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y i) (α i))) init) =
        L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (dpTupleMap φ y i) (α i)))
          (dpSeriesMap φ init) by
    have h1 := h (List.finRange m) dpSeriesOne
    have hone : dpSeriesMap φ (dpSeriesOne (F := R) (m := m)) = dpSeriesOne := by
      funext γ; unfold dpSeriesMap dpSeriesOne; split_ifs <;> simp
    rw [hone] at h1; exact h1
  intro L
  induction L with
  | nil => intro _; rfl
  | cons a t ih =>
    intro init
    simp only [List.foldl_cons]
    rw [ih, dpSeriesMul_map, dpSeriesDivPow_map]
    rfl

lemma dpApply_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (y : Fin m → DPSeries R m) (f : DPSeries R m) :
    dpSeriesMap φ (dpApply y f) = dpApply (dpTupleMap φ y) (dpSeriesMap φ f) := by
  funext γ
  simp only [dpSeriesMap, dpApply, map_sum, map_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← dpProdDivPow_map φ y α]; rfl

lemma dpComp_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (y z : Fin m → DPSeries R m) :
    dpTupleMap φ (dpComp y z) = dpComp (dpTupleMap φ y) (dpTupleMap φ z) := by
  funext i
  exact dpApply_map φ y (z i)

lemma dpPullback1_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (y : Fin m → DPSeries R m) (η : Omega1 R m) :
    omega1Map φ (dpPullback1 y η) = dpPullback1 (dpTupleMap φ y) (omega1Map φ η) := by
  funext j γ
  simp only [omega1Map, dpSeriesMap, dpPullback1, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := congrFun (dpSeriesMul_map φ (dpApply y (η i)) (dpPartial j (y i))) γ
  rw [dpApply_map, dpPartial_map] at h
  exact h

lemma dpPullback2_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (y : Fin m → DPSeries R m) (ω : Omega2 R m) :
    omega2Map φ (dpPullback2 y ω) = dpPullback2 (dpTupleMap φ y) (omega2Map φ ω) := by
  funext a b γ
  simp only [omega2Map, dpSeriesMap, dpPullback2, Finset.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · have h := congrFun (dpSeriesMul_map φ (dpApply y (ω i j))
        (dpSeriesMul (dpPartial a (y i)) (dpPartial b (y j)) -
         dpSeriesMul (dpPartial b (y i)) (dpPartial a (y j)))) γ
    have hsub : dpSeriesMap φ
        (dpSeriesMul (dpPartial a (y i)) (dpPartial b (y j)) -
         dpSeriesMul (dpPartial b (y i)) (dpPartial a (y j))) =
        dpSeriesMul (dpPartial a (dpTupleMap φ y i)) (dpPartial b (dpTupleMap φ y j)) -
        dpSeriesMul (dpPartial b (dpTupleMap φ y i)) (dpPartial a (dpTupleMap φ y j)) := by
      funext δ
      simp only [dpSeriesMap, Pi.sub_apply, map_sub]
      rw [show φ (dpSeriesMul (dpPartial a (y i)) (dpPartial b (y j)) δ) =
            dpSeriesMul (dpSeriesMap φ (dpPartial a (y i))) (dpSeriesMap φ (dpPartial b (y j))) δ
            from congrFun (dpSeriesMul_map φ _ _) δ,
          show φ (dpSeriesMul (dpPartial b (y i)) (dpPartial a (y j)) δ) =
            dpSeriesMul (dpSeriesMap φ (dpPartial b (y i))) (dpSeriesMap φ (dpPartial a (y j))) δ
            from congrFun (dpSeriesMul_map φ _ _) δ]
      rfl
    rw [dpApply_map, hsub] at h
    exact h
  · simp

lemma dpProdDivPow_inFiltration {F : Type*} [CommRing F] {m : ℕ}
    {y : Fin m → DPSeries F m} (hy : ∀ i : Fin m, InMaxIdeal (y i)) (α : Fin m → ℕ) :
    InFiltration (dpTotalDeg α) (dpProdDivPow y α) := by
  unfold dpProdDivPow dpTotalDeg
  suffices h : ∀ (L : List (Fin m)) (k : ℕ) (init : DPSeries F m),
      InFiltration k init →
      InFiltration (k + (L.map α).sum)
        (L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y i) (α i))) init) by
    have h1 := h (List.finRange m) 0 dpSeriesOne (fun _ h0 => (Nat.not_lt_zero _ h0).elim)
    have hsum : ((List.finRange m).map α).sum = ∑ i : Fin m, α i := by
      rw [← Finset.sum_coe_sort (s := Finset.univ)]
      simp [Fin.sum_univ_def]
    rwa [zero_add, hsum] at h1
  intro L
  induction L with
  | nil => intro k init hinit; simpa using hinit
  | cons a t ih =>
    intro k init hinit
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    have ha : InFiltration (α a) (dpSeriesDivPow (y a) (α a)) := by
      simpa using dpSeriesDivPow_inFiltration (hy a) (α a)
    have hstep := ih (k + α a) _ (dpSeriesMul_inFiltration hinit ha)
    rwa [Nat.add_assoc] at hstep

lemma dpProdDivPow_foldl_shift {F : Type*} [CommRing F] {m : ℕ}
    (y : Fin m → DPSeries F m) (α : Fin m → ℕ) (L : List (Fin m)) (init : DPSeries F m) :
    L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y i) (α i))) init =
      dpSeriesMul init (L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y i) (α i))) dpSeriesOne) := by
  induction L generalizing init with
  | nil => simp [dpSeriesMul_one_right]
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [ih, ih (dpSeriesMul dpSeriesOne _), dpSeriesMul_one_left, dpSeriesMul_assoc]

lemma dpProdDivPow_zero {F : Type*} [CommRing F] {m : ℕ} (y : Fin m → DPSeries F m) :
    dpProdDivPow y 0 = dpSeriesOne := by
  unfold dpProdDivPow
  suffices h : ∀ L : List (Fin m),
      L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y i) 0)) dpSeriesOne = dpSeriesOne from
    h (List.finRange m)
  intro L
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [List.foldl_cons, dpSeriesDivPow_zero_r, dpSeriesMul_one_right]
    exact ih

lemma dpProdDivPow_unitVec {F : Type*} [CommRing F] {m : ℕ}
    {y : Fin m → DPSeries F m} (hy : ∀ i, InMaxIdeal (y i)) (j : Fin m) :
    dpProdDivPow y (dpUnitVec j) = y j := by
  unfold dpProdDivPow
  have hmem : j ∈ List.finRange m := List.mem_finRange j
  have hnd : (List.finRange m).Nodup := List.nodup_finRange m
  suffices h : ∀ (L : List (Fin m)), L.Nodup →
      L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y i) (dpUnitVec j i))) dpSeriesOne =
        if j ∈ L then y j else dpSeriesOne by
    simpa [hmem] using h (List.finRange m) hnd
  intro L hnd
  induction L with
  | nil => simp
  | cons a t ih =>
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.foldl_cons, List.mem_cons]
    rw [dpProdDivPow_foldl_shift, dpSeriesMul_one_left, ih hnd'.2]
    by_cases haj : a = j
    · subst haj
      simp only [dpUnitVec, Function.update_self, dpSeriesDivPow_one_r (hy a), hnd'.1, ↓reduceIte,
        dpSeriesMul_one_right, true_or]
    · have hne : dpUnitVec j a = 0 := by simp [dpUnitVec, Function.update_of_ne haj]
      rw [hne, dpSeriesDivPow_zero_r, dpSeriesMul_one_left]
      have hjne : j ≠ a := Ne.symm haj
      simp [hjne]

lemma dpProdDivPow_pureVec {F : Type*} [CommRing F] {m : ℕ}
    (y : Fin m → DPSeries F m) (j : Fin m) (r : ℕ) :
    dpProdDivPow y (dpPureVec j r) = dpSeriesDivPow (y j) r := by
  unfold dpProdDivPow
  have hmem : j ∈ List.finRange m := List.mem_finRange j
  have hnd : (List.finRange m).Nodup := List.nodup_finRange m
  suffices h : ∀ (L : List (Fin m)), L.Nodup →
      L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y i) (dpPureVec j r i))) dpSeriesOne =
        if j ∈ L then dpSeriesDivPow (y j) r else dpSeriesOne by
    simpa [hmem] using h (List.finRange m) hnd
  intro L hnd
  induction L with
  | nil => simp
  | cons a t ih =>
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.foldl_cons, List.mem_cons]
    rw [dpProdDivPow_foldl_shift, dpSeriesMul_one_left, ih hnd'.2]
    by_cases haj : a = j
    · subst haj
      simp only [dpPureVec, Function.update_self, hnd'.1, ↓reduceIte,
        dpSeriesMul_one_right, true_or]
    · have hne : dpPureVec j r a = 0 := by simp [dpPureVec, Function.update_of_ne haj]
      rw [hne, dpSeriesDivPow_zero_r, dpSeriesMul_one_left]
      have hjne : j ≠ a := Ne.symm haj
      simp [hjne]

/-- `dpProdDivPow` product rule: `y^{(α)} * y^{(β)} = (∏ choose(α_i + β_i, α_i)) • y^{(α + β)}`. -/
lemma dpProdDivPow_mul {F : Type*} [CommRing F] {m : ℕ}
    (y : Fin m → DPSeries F m) (α β : Fin m → ℕ) :
    dpSeriesMul (dpProdDivPow y α) (dpProdDivPow y β) =
      fun γ => (∏ i : Fin m, ((α i + β i).choose (α i) : F)) *
        dpProdDivPow y (fun i => α i + β i) γ := by
  unfold dpProdDivPow
  suffices h : ∀ (L : List (Fin m)),
      dpSeriesMul
        (L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y i) (α i))) dpSeriesOne)
        (L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y i) (β i))) dpSeriesOne) =
      fun γ => (L.map fun i => ((α i + β i).choose (α i) : F)).prod *
        (L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y i) (α i + β i))) dpSeriesOne) γ by
    have h1 := h (List.finRange m)
    have hprod : ((List.finRange m).map fun i => ((α i + β i).choose (α i) : F)).prod =
        ∏ i : Fin m, ((α i + β i).choose (α i) : F) := by
      simp [Fin.prod_univ_def]
    rwa [hprod] at h1
  intro L
  induction L with
  | nil => funext γ; simp [dpSeriesMul_one_left]
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [dpProdDivPow_foldl_shift y α t, dpProdDivPow_foldl_shift y β t,
        dpProdDivPow_foldl_shift y (fun i => α i + β i) t,
        dpSeriesMul_one_left, dpSeriesMul_one_left, dpSeriesMul_one_left]
    let A := dpSeriesDivPow (y a) (α a)
    let B := t.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y i) (α i))) dpSeriesOne
    let C := dpSeriesDivPow (y a) (β a)
    let D := t.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y i) (β i))) dpSeriesOne
    have h4 : dpSeriesMul (dpSeriesMul A B) (dpSeriesMul C D) =
        dpSeriesMul (dpSeriesMul A C) (dpSeriesMul B D) := by
      rw [dpSeriesMul_assoc, dpSeriesMul_assoc]
      congr 1
      rw [← dpSeriesMul_assoc, dpSeriesMul_comm B C, dpSeriesMul_assoc]
    show dpSeriesMul (dpSeriesMul A B) (dpSeriesMul C D) = _
    rw [h4]
    dsimp only [A, B, C, D]
    rw [dpSeriesDivPow_mul, ih, dpSeriesMul_smul_left, dpSeriesMul_smul_right]
    funext γ; dsimp only; ring

/-- `dpProdDivPow` on `dpIdMap` recovers `dpSeriesMonomial`. -/
lemma dpProdDivPow_id {F : Type*} [CommRing F] {m : ℕ} (α : Fin m → ℕ) :
    dpProdDivPow (dpIdMap (F := F) m) α = dpSeriesMonomial α := by
  have hvar : ∀ (i : Fin m) (r : ℕ),
      dpSeriesDivPow (dpSeriesVar (F := F) i) r = dpSeriesMonomial (dpPureVec i r) := by
    intro i r
    have h1 := dpSeriesDivPow_monomial (F := F) (1 : F) (α := dpUnitVec i)
      (fun h => by have := congrFun h i; simp [dpUnitVec] at this) r
    have hcoeff : dpMonPowCoeff (dpUnitVec i) r = 1 := by
      unfold dpMonPowCoeff
      have hnum : (∏ j : Fin m, (r * dpUnitVec i j).factorial) = r.factorial := by
        rw [Finset.prod_eq_single i]
        · simp [dpUnitVec]
        · intro j _ hj; simp [dpUnitVec, Function.update_of_ne hj]
        · intro h; exact (h (Finset.mem_univ i)).elim
      have hden : (∏ j : Fin m, (dpUnitVec i j).factorial ^ r) = 1 := by
        refine Finset.prod_eq_one fun j _ => ?_
        by_cases hji : j = i
        · subst hji; simp [dpUnitVec]
        · simp [dpUnitVec, Function.update_of_ne hji]
      rw [hnum, hden, mul_one]
      exact Nat.div_self (Nat.factorial_pos r)
    have hvec : (fun j : Fin m => r * dpUnitVec i j) = dpPureVec i r := by
      funext j
      by_cases hji : j = i
      · subst hji; simp [dpUnitVec, dpPureVec]
      · simp [dpUnitVec, dpPureVec, Function.update_of_ne hji]
    funext γ
    have h1γ := congrFun h1 γ
    simp only [hcoeff, hvec, one_pow, Nat.cast_one, mul_one] at h1γ
    exact h1γ
  unfold dpProdDivPow dpIdMap
  suffices h : ∀ (L : List (Fin m)), L.Nodup →
      L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (dpSeriesVar (F := F) i) (α i))) dpSeriesOne =
        dpSeriesMonomial (fun j => if j ∈ L then α j else 0) by
    have h1 := h (List.finRange m) (List.nodup_finRange m)
    have hfn : (fun j : Fin m => if j ∈ List.finRange m then α j else 0) = α := by
      funext j; simp [List.mem_finRange]
    rwa [hfn] at h1
  intro L hnd
  induction L with
  | nil => funext γ; simp only [List.foldl_nil, List.not_mem_nil, ↓reduceIte, dpSeriesOne, dpSeriesMonomial]; rfl
  | cons a t ih =>
    have hnd' := List.nodup_cons.mp hnd
    simp only [List.foldl_cons]
    rw [dpProdDivPow_foldl_shift, dpSeriesMul_one_left, ih hnd'.2, hvar a (α a),
        dpSeriesMul_monomial]
    have hprod : (∏ i : Fin m, ((dpPureVec a (α a) i + (if i ∈ t then α i else 0)).choose
        (dpPureVec a (α a) i) : F)) = 1 := by
      refine Finset.prod_eq_one fun i _ => ?_
      by_cases hia : i = a
      · subst hia; simp [dpPureVec, hnd'.1]
      · simp [dpPureVec, Function.update_of_ne hia]
    have hadd : (fun i : Fin m => dpPureVec a (α a) i + (if i ∈ t then α i else 0)) =
        fun i => if i ∈ a :: t then α i else 0 := by
      funext i
      by_cases hia : i = a
      · subst hia; simp [dpPureVec, hnd'.1]
      · simp [dpPureVec, hia]
    funext γ
    rw [hprod, hadd]; rfl

/-! ### `dpApply` Ring-Homomorphism and Functoriality Laws -/

lemma dpApply_zero {F : Type*} [CommRing F] {m : ℕ} (y : Fin m → DPSeries F m) :
    dpApply y 0 = 0 := by
  funext γ; simp [dpApply]

lemma dpApply_add {F : Type*} [CommRing F] {m : ℕ}
    (y : Fin m → DPSeries F m) (f g : DPSeries F m) :
    dpApply y (f + g) = dpApply y f + dpApply y g := by
  funext γ
  simp only [dpApply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dpApply_neg {F : Type*} [CommRing F] {m : ℕ}
    (y : Fin m → DPSeries F m) (f : DPSeries F m) :
    dpApply y (-f) = -dpApply y f := by
  funext γ; simp [dpApply, Finset.sum_neg_distrib]

lemma dpApply_sub {F : Type*} [CommRing F] {m : ℕ}
    (y : Fin m → DPSeries F m) (f g : DPSeries F m) :
    dpApply y (f - g) = dpApply y f - dpApply y g := by
  rw [sub_eq_add_neg, dpApply_add, dpApply_neg, sub_eq_add_neg]

lemma dpApply_smul {F : Type*} [CommRing F] {m : ℕ}
    (y : Fin m → DPSeries F m) (c : F) (f : DPSeries F m) :
    dpApply y (fun α => c * f α) = fun γ => c * dpApply y f γ := by
  funext γ
  simp only [dpApply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by ring

lemma dpApply_sum {F : Type*} [CommRing F] {m : ℕ} {ι : Type*}
    (y : Fin m → DPSeries F m) (s : Finset ι) (f : ι → DPSeries F m) :
    dpApply y (∑ i ∈ s, f i) = ∑ i ∈ s, dpApply y (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dpApply_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, dpApply_add, ih, Finset.sum_insert ha]

lemma dpApply_one {F : Type*} [CommRing F] {m : ℕ} (y : Fin m → DPSeries F m) :
    dpApply y dpSeriesOne = dpSeriesOne := by
  funext γ
  unfold dpApply dpSeriesOne
  rw [Finset.sum_eq_single (0 : Fin m → ℕ)]
  · simp [dpProdDivPow_zero, dpSeriesOne]
  · intro α _ hα; simp [hα]
  · intro h0; exact (h0 (mem_dpBoxDeg.mpr (by simp [dpTotalDeg_zero]))).elim

lemma dpApply_monomial {F : Type*} [CommRing F] {m : ℕ}
    {y : Fin m → DPSeries F m} (hy : ∀ i, InMaxIdeal (y i)) (α : Fin m → ℕ) :
    dpApply y (dpSeriesMonomial α) = dpProdDivPow y α := by
  funext γ
  unfold dpApply dpSeriesMonomial
  by_cases hdeg : dpTotalDeg α ≤ dpTotalDeg γ
  · rw [Finset.sum_eq_single α]
    · simp
    · intro β _ hβ; simp [hβ]
    · intro hnot; exact (hnot (mem_dpBoxDeg.mpr hdeg)).elim
  · have hzero : dpProdDivPow y α γ = 0 :=
      dpProdDivPow_inFiltration hy α γ (Nat.lt_of_not_ge hdeg)
    rw [hzero]
    refine Finset.sum_eq_zero fun β hβ => ?_
    have hne : β ≠ α := fun h => hdeg (h ▸ mem_dpBoxDeg.mp hβ)
    simp [hne]

lemma dpApply_var {F : Type*} [CommRing F] {m : ℕ}
    {y : Fin m → DPSeries F m} (hy : ∀ i, InMaxIdeal (y i)) (j : Fin m) :
    dpApply y (dpSeriesVar j) = y j := by
  unfold dpSeriesVar
  rw [dpApply_monomial hy, dpProdDivPow_unitVec hy]

lemma dpApply_id {F : Type*} [CommRing F] {m : ℕ} (f : DPSeries F m) :
    dpApply (dpIdMap m) f = f := by
  funext γ
  unfold dpApply
  rw [Finset.sum_eq_single γ]
  · simp [dpProdDivPow_id, dpSeriesMonomial]
  · intro α _ hα
    rw [dpProdDivPow_id]
    simp [dpSeriesMonomial, Ne.symm hα]
  · intro hnot; exact (hnot (mem_dpBoxDeg.mpr (le_refl _))).elim

lemma dpApply_inFiltration {F : Type*} [CommRing F] {m k : ℕ}
    {y : Fin m → DPSeries F m} (_hy : ∀ i, InMaxIdeal (y i))
    {f : DPSeries F m} (hf : InFiltration k f) :
    InFiltration k (dpApply y f) := by
  intro γ hγ
  unfold dpApply
  refine Finset.sum_eq_zero fun α hα => ?_
  have hle := mem_dpBoxDeg.mp hα
  rw [hf α (lt_of_le_of_lt hle hγ), zero_mul]

/-- `dpApply y` is a ring homomorphism `O((m)) → O((m))` whenever `y_i ∈ m((m))`. -/
lemma dpApply_mul {F : Type*} [CommRing F] {m : ℕ}
    {y : Fin m → DPSeries F m} (hy : ∀ i, InMaxIdeal (y i)) (f g : DPSeries F m) :
    dpApply y (dpSeriesMul f g) = dpSeriesMul (dpApply y f) (dpApply y g) := by
  funext γ
  -- Truncate f and g to degree ≤ |γ|
  let d := dpTotalDeg γ
  have hmul_rhs : dpSeriesMul (dpApply y f) (dpApply y g) γ =
      ∑ α ∈ dpBoxDeg m d, ∑ β ∈ dpBoxDeg m d,
        f α * g β * dpSeriesMul (dpProdDivPow y α) (dpProdDivPow y β) γ := by
    have htr : ∀ (u : DPSeries F m) (δ : Fin m → ℕ), (∀ i, δ i ≤ γ i) →
        dpApply y u δ = ∑ α ∈ dpBoxDeg m d, u α * dpProdDivPow y α δ := by
      intro u δ hδ
      have hdegδ : dpTotalDeg δ ≤ d := Finset.sum_le_sum fun i _ => hδ i
      unfold dpApply
      refine Finset.sum_subset (fun α hα => mem_dpBoxDeg.mpr (le_trans (mem_dpBoxDeg.mp hα) hdegδ)) ?_
      intro α _ hnot
      have hgt : dpTotalDeg δ < dpTotalDeg α :=
        Nat.lt_of_not_ge (fun h => hnot (mem_dpBoxDeg.mpr h))
      rw [dpProdDivPow_inFiltration hy α δ hgt, mul_zero]
    calc dpSeriesMul (dpApply y f) (dpApply y g) γ
        = dpSeriesMul (∑ α ∈ dpBoxDeg m d, fun δ => f α * dpProdDivPow y α δ)
                      (∑ β ∈ dpBoxDeg m d, fun δ => g β * dpProdDivPow y β δ) γ := by
            unfold dpSeriesMul
            refine Finset.sum_congr rfl fun δ hδ => ?_
            have hle := mem_dpBoxLe.mp hδ
            rw [htr f δ hle, htr g (fun i => γ i - δ i) (fun i => Nat.sub_le _ _)]
            simp only [Finset.sum_apply]
      _ = ∑ α ∈ dpBoxDeg m d, ∑ β ∈ dpBoxDeg m d,
            f α * g β * dpSeriesMul (dpProdDivPow y α) (dpProdDivPow y β) γ := by
            rw [dpSeriesMul_sum_left]
            simp_rw [dpSeriesMul_sum_right, dpSeriesMul_smul_left, dpSeriesMul_smul_right]
            simp only [Finset.sum_apply]
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  rw [hmul_rhs]
  simp_rw [dpProdDivPow_mul]
  -- Now expand LHS dpApply y (dpSeriesMul f g) γ
  unfold dpApply dpSeriesMul
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  -- Map (δ, α) with |δ| ≤ d, α ≤ δ  <->  (α, β = δ - α) with |α| + |β| ≤ d
  have hdrop : ∑ p ∈ (dpBoxDeg m d).sigma (fun _ => dpBoxDeg m d),
        f p.1 * g p.2 *
          ((∏ i : Fin m, ((p.1 i + p.2 i).choose (p.1 i) : F)) *
            dpProdDivPow y (fun i => p.1 i + p.2 i) γ) =
      ∑ p ∈ ((dpBoxDeg m d).sigma (fun _ => dpBoxDeg m d)).filter
          (fun p => dpTotalDeg p.1 + dpTotalDeg p.2 ≤ d),
        f p.1 * g p.2 *
          ((∏ i : Fin m, ((p.1 i + p.2 i).choose (p.1 i) : F)) *
            dpProdDivPow y (fun i => p.1 i + p.2 i) γ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro ⟨α, β⟩ _ hnot
    simp only [Finset.mem_filter, not_and] at hnot
    have hgt : d < dpTotalDeg (fun i => α i + β i) := by
      rw [dpTotalDeg_add]
      exact Nat.lt_of_not_ge (fun h => hnot (by assumption) h)
    rw [dpProdDivPow_inFiltration hy _ γ hgt, mul_zero, mul_zero]
  rw [hdrop]
  refine Finset.sum_bij (fun p _ => ⟨p.2, fun i => p.1 i - p.2 i⟩) ?_ ?_ ?_ ?_
  · intro ⟨δ, α⟩ hp
    simp only [Finset.mem_sigma, mem_dpBoxDeg, mem_dpBoxLe, Finset.mem_filter] at hp ⊢
    have hdeg : dpTotalDeg α + dpTotalDeg (fun i => δ i - α i) = dpTotalDeg δ := by
      rw [← dpTotalDeg_add]; congr 1; funext i; exact Nat.add_sub_of_le (hp.2 i)
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro ⟨δ₁, α₁⟩ h₁ ⟨δ₂, α₂⟩ h₂ heq
    simp only [Finset.mem_sigma, mem_dpBoxLe] at h₁ h₂
    have hα : α₁ = α₂ := congrArg Sigma.fst heq
    subst hα
    have hsub : (fun i => δ₁ i - α₁ i) = fun i => δ₂ i - α₁ i := eq_of_heq (Sigma.mk.inj heq).2
    have hδ : δ₁ = δ₂ := funext fun i => by
      have hi := congrFun hsub i; have := h₁.2 i; have := h₂.2 i; omega
    subst hδ; rfl
  · intro ⟨α, β⟩ hp
    simp only [Finset.mem_filter, Finset.mem_sigma, mem_dpBoxDeg] at hp
    refine ⟨⟨fun i => α i + β i, α⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, mem_dpBoxDeg, mem_dpBoxLe, dpTotalDeg_add]
      exact ⟨hp.2, fun i => Nat.le_add_right _ _⟩
    · ext i <;> simp
  · intro ⟨δ, α⟩ hp
    simp only [Finset.mem_sigma, mem_dpBoxLe] at hp
    have hadd : (fun i => α i + (δ i - α i)) = δ := funext fun i => Nat.add_sub_of_le (hp.2 i)
    rw [hadd]
    have hch : (∏ i : Fin m, ((δ i).choose (α i) : F)) =
        ∏ i : Fin m, ((α i + (δ i - α i)).choose (α i) : F) := by
      refine Finset.prod_congr rfl fun i _ => by rw [Nat.add_sub_of_le (hp.2 i)]
    rw [← hch]; ring

lemma dpApply_pow {F : Type*} [CommRing F] {m : ℕ}
    {y : Fin m → DPSeries F m} (hy : ∀ i, InMaxIdeal (y i)) (f : DPSeries F m) (r : ℕ) :
    dpApply y (dpSeriesPow f r) = dpSeriesPow (dpApply y f) r := by
  induction r with
  | zero => exact dpApply_one y
  | succ r ih => rw [dpSeriesPow_succ, dpSeriesPow_succ, dpApply_mul hy, ih]

/-- `dpApply y` is a divided-power homomorphism `ψ(f^{(r)}) = (ψ(f))^{(r)}` over EVERY commutative ring `F`. -/
lemma dpApply_divPow {F : Type*} [CommRing F] {m : ℕ}
    {y : Fin m → DPSeries F m} (hy : ∀ i, InMaxIdeal (y i))
    {f : DPSeries F m} (hf : InMaxIdeal f) (r : ℕ) :
    dpApply y (dpSeriesDivPow f r) = dpSeriesDivPow (dpApply y f) r := by
  let R := MvPolynomial ((Fin m × (Fin m → ℕ)) ⊕ (Fin m → ℕ)) ℤ
  let Y : Fin m → DPSeries R m := fun i α =>
    if α = 0 then 0 else MvPolynomial.X (Sum.inl (i, α))
  let U : DPSeries R m := fun α =>
    if α = 0 then 0 else MvPolynomial.X (Sum.inr α)
  have hY : ∀ i, InMaxIdeal (Y i) := fun i => inMaxIdeal_iff.mpr (by simp [Y])
  have hU : InMaxIdeal U := inMaxIdeal_iff.mpr (by simp [U])
  have hYU : InMaxIdeal (dpApply Y U) := dpApply_inFiltration hY hU
  have hR : dpApply Y (dpSeriesDivPow U r) = dpSeriesDivPow (dpApply Y U) r := by
    have h1 := factorial_mul_dpSeriesDivPow hU r
    have h2 := factorial_mul_dpSeriesDivPow hYU r
    have h3 : (fun γ => (r.factorial : R) * dpApply Y (dpSeriesDivPow U r) γ) =
        dpApply Y (dpSeriesPow U r) := by
      rw [← dpApply_smul, h1]
    rw [dpApply_pow hY, ← h2] at h3
    funext γ
    have hne : (r.factorial : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
    exact mul_left_cancel₀ hne (congrFun h3 γ)
  let ev : R →+* F := MvPolynomial.eval₂Hom (Int.castRingHom F) fun s =>
    match s with
    | Sum.inl (i, α) => y i α
    | Sum.inr α => f α
  have hevY : dpTupleMap ev Y = y := by
    funext i α
    by_cases hα : α = 0
    · subst hα; simp [dpTupleMap, dpSeriesMap, Y, inMaxIdeal_iff.mp (hy i)]
    · simp only [dpTupleMap, dpSeriesMap, Y, hα, ↓reduceIte, ev]
      exact MvPolynomial.eval₂_X _ _ _
  have hevU : dpSeriesMap ev U = f := by
    funext α
    by_cases hα : α = 0
    · subst hα; simp [dpSeriesMap, U, inMaxIdeal_iff.mp hf]
    · simp only [dpSeriesMap, U, hα, ↓reduceIte, ev]
      exact MvPolynomial.eval₂_X _ _ _
  have hmap := congrArg (dpSeriesMap ev) hR
  rw [dpApply_map, dpSeriesDivPow_map, dpSeriesDivPow_map, dpApply_map, hevY, hevU] at hmap
  exact hmap

/-- Composition law `dpApply y (dpApply z f) = dpApply (dpComp y z) f`. -/
lemma dpApply_comp {F : Type*} [CommRing F] {m : ℕ}
    {y z : Fin m → DPSeries F m} (hy : ∀ i, InMaxIdeal (y i)) (hz : ∀ i, InMaxIdeal (z i))
    (f : DPSeries F m) :
    dpApply y (dpApply z f) = dpApply (dpComp y z) f := by
  have hprod : ∀ α : Fin m → ℕ, dpApply y (dpProdDivPow z α) = dpProdDivPow (dpComp y z) α := by
    intro α
    unfold dpProdDivPow
    suffices h : ∀ (L : List (Fin m)) (init : DPSeries F m),
        dpApply y (L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (z i) (α i))) init) =
        L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (dpComp y z i) (α i))) (dpApply y init) by
      have h1 := h (List.finRange m) dpSeriesOne
      rwa [dpApply_one] at h1
    intro L
    induction L with
    | nil => intro _; rfl
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih, dpApply_mul hy, dpApply_divPow hy (hz a)]
      rfl
  funext γ
  have htr : ∀ δ : Fin m → ℕ, dpTotalDeg δ ≤ dpTotalDeg γ →
      dpApply z f δ = (∑ α ∈ dpBoxDeg m (dpTotalDeg γ), fun β => f α * dpProdDivPow z α β) δ := by
    intro δ hδ
    simp only [dpApply, Finset.sum_apply]
    refine Finset.sum_subset (fun α hα => mem_dpBoxDeg.mpr (le_trans (mem_dpBoxDeg.mp hα) hδ)) ?_
    intro α _ hnot
    have hgt : dpTotalDeg δ < dpTotalDeg α :=
      Nat.lt_of_not_ge (fun h => hnot (mem_dpBoxDeg.mpr h))
    rw [dpProdDivPow_inFiltration hz α δ hgt, mul_zero]
  calc dpApply y (dpApply z f) γ
      = dpApply y (∑ α ∈ dpBoxDeg m (dpTotalDeg γ), fun β => f α * dpProdDivPow z α β) γ := by
          conv_lhs => unfold dpApply
          conv_rhs => unfold dpApply
          refine Finset.sum_congr rfl fun δ hδ => ?_
          congr 1
          exact htr δ (mem_dpBoxDeg.mp hδ)
    _ = ∑ α ∈ dpBoxDeg m (dpTotalDeg γ), f α * dpApply y (dpProdDivPow z α) γ := by
          rw [dpApply_sum]
          simp only [Finset.sum_apply]
          refine Finset.sum_congr rfl fun α _ => by rw [dpApply_smul]
    _ = dpApply (dpComp y z) f γ := by
          conv_rhs => unfold dpApply
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [hprod α]

lemma dpComp_assoc {F : Type*} [CommRing F] {m : ℕ}
    {x y z : Fin m → DPSeries F m} (hx : ∀ i, InMaxIdeal (x i)) (hy : ∀ i, InMaxIdeal (y i)) :
    dpComp x (dpComp y z) = dpComp (dpComp x y) z := by
  funext i; exact dpApply_comp hx hy (z i)

lemma dpComp_id_left {F : Type*} [CommRing F] {m : ℕ} (y : Fin m → DPSeries F m) :
    dpComp (dpIdMap m) y = y := by
  funext i; exact dpApply_id (y i)

lemma dpComp_id_right {F : Type*} [CommRing F] {m : ℕ}
    {y : Fin m → DPSeries F m} (hy : ∀ i, InMaxIdeal (y i)) :
    dpComp y (dpIdMap m) = y := by
  funext i; exact dpApply_var hy i

/-! ### Chain Rule, Exterior Derivative, and `dpPullback1` / `dpPullback2` Laws -/

/-- Chain rule: `∂_j(ψ(f)) = ∑_i ψ(∂_i f) * ∂_j(y_i)` (i.e. `dpPullback1 y (extD0 f) = extD0 (dpApply y f)`). -/
lemma dpPullback1_extD0 {F : Type*} [CommRing F] {m : ℕ}
    {y : Fin m → DPSeries F m} (hy : ∀ i, InMaxIdeal (y i)) (f : DPSeries F m) :
    dpPullback1 y (extD0 f) = extD0 (dpApply y f) := by
  -- First prove chain rule on a single monomial product dpProdDivPow y α
  have hprod : ∀ (j : Fin m) (α : Fin m → ℕ),
      dpPartial j (dpProdDivPow y α) =
        ∑ i : Fin m, if 0 < α i then
          dpSeriesMul (dpProdDivPow y (Function.update α i (α i - 1))) (dpPartial j (y i))
        else 0 := by
    intro j α
    unfold dpProdDivPow
    suffices h : ∀ (L : List (Fin m)), L.Nodup →
        dpPartial j (L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y i) (α i))) dpSeriesOne) =
        ∑ i : Fin m, if i ∈ L ∧ 0 < α i then
          dpSeriesMul
            (L.foldl (fun acc k => dpSeriesMul acc (dpSeriesDivPow (y k) (Function.update α i (α i - 1) k))) dpSeriesOne)
            (dpPartial j (y i))
        else 0 by
      have h1 := h (List.finRange m) (List.nodup_finRange m)
      simpa [List.mem_finRange] using h1
    intro L hnd
    induction L with
    | nil => simp [dpPartial_one]
    | cons a t ih =>
      have hnd' := List.nodup_cons.mp hnd
      simp only [List.foldl_cons]
      rw [dpProdDivPow_foldl_shift, dpSeriesMul_one_left, dpPartial_mul, ih hnd'.2]
      -- Simplify the two terms
      have ht_upd : ∀ i : Fin m, i ∈ t →
          (a :: t).foldl (fun acc k => dpSeriesMul acc (dpSeriesDivPow (y k) (Function.update α i (α i - 1) k))) dpSeriesOne =
          dpSeriesMul (dpSeriesDivPow (y a) (α a))
            (t.foldl (fun acc k => dpSeriesMul acc (dpSeriesDivPow (y k) (Function.update α i (α i - 1) k))) dpSeriesOne) := by
        intro i hi
        have hai : a ≠ i := fun h => hnd'.1 (h ▸ hi)
        simp only [List.foldl_cons]
        rw [dpProdDivPow_foldl_shift, dpSeriesMul_one_left, Function.update_of_ne hai]
      have ha_upd :
          (a :: t).foldl (fun acc k => dpSeriesMul acc (dpSeriesDivPow (y k) (Function.update α a (α a - 1) k))) dpSeriesOne =
          dpSeriesMul (dpSeriesDivPow (y a) (α a - 1))
            (t.foldl (fun acc k => dpSeriesMul acc (dpSeriesDivPow (y k) (α k))) dpSeriesOne) := by
        simp only [List.foldl_cons]
        rw [dpProdDivPow_foldl_shift, dpSeriesMul_one_left, Function.update_self]
        congr 1
        have hcongr : ∀ (M : List (Fin m)) (init : DPSeries F m), a ∉ M →
            M.foldl (fun acc k => dpSeriesMul acc (dpSeriesDivPow (y k) (Function.update α a (α a - 1) k))) init =
            M.foldl (fun acc k => dpSeriesMul acc (dpSeriesDivPow (y k) (α k))) init := by
          intro M
          induction M with
          | nil => intro _ _; rfl
          | cons b s ihM =>
            intro init hnot
            have hba : b ≠ a := fun h => hnot (h ▸ List.mem_cons_self ..)
            simp only [List.foldl_cons, Function.update_of_ne hba]
            exact ihM _ (fun hm => hnot (List.mem_cons_of_mem b hm))
        exact hcongr t dpSeriesOne hnd'.1
      have hterm_a :
          dpSeriesMul (dpPartial j (dpSeriesDivPow (y a) (α a)))
            (t.foldl (fun acc k => dpSeriesMul acc (dpSeriesDivPow (y k) (α k))) dpSeriesOne) =
          if 0 < α a then
            dpSeriesMul
              ((a :: t).foldl (fun acc k => dpSeriesMul acc (dpSeriesDivPow (y k) (Function.update α a (α a - 1) k))) dpSeriesOne)
              (dpPartial j (y a))
          else 0 := by
        cases hαa : α a with
        | zero => simp [dpSeriesDivPow_zero_r, dpPartial_one, dpSeriesMul_zero_left]
        | succ k =>
          simp only [Nat.succ_pos, ↓reduceIte]
          rw [hαa] at ha_upd
          rw [ha_upd, Nat.add_sub_cancel, dpPartial_divPow j (hy a) k]
          rw [dpSeriesMul_assoc, dpSeriesMul_comm (dpPartial j (y a))]
      rw [hterm_a, dpSeriesMul_sum_right]
      symm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      congr 1
      · simp
      · symm
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        simp only [hnd'.1, false_and, ↓reduceIte, dpSeriesMul_zero_right, zero_add]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hia : i ≠ a := Finset.ne_of_mem_erase hi
        simp only [List.mem_cons, hia, false_or]
        split_ifs with h
        · rw [Function.update_of_ne (Ne.symm hia), dpSeriesMul_one_left,
              dpProdDivPow_foldl_shift y (Function.update α i (α i - 1)) t (dpSeriesDivPow (y a) (α a)),
              dpSeriesMul_assoc]
        · simp [dpSeriesMul_zero_right]
  -- Now sum over α in dpBoxDeg m (|γ| + 1)
  funext j γ
  simp only [dpPullback1, extD0, dpPartial, Finset.sum_apply]
  set γ' := Function.update γ j (γ j + 1)
  have hdegγ' : dpTotalDeg γ' = dpTotalDeg γ + 1 := by
    unfold dpTotalDeg
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ γ (Finset.mem_univ j)]
    simp only [γ', Function.update_self]
    have hrest : ∑ i ∈ Finset.univ.erase j, Function.update γ j (γ j + 1) i =
        ∑ i ∈ Finset.univ.erase j, γ i :=
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    rw [hrest]; omega
  -- Evaluate RHS: dpApply y f γ' = ∑_{α ∈ dpBoxDeg m (|γ| + 1)} f α * ∂_j(dpProdDivPow y α) γ
  have hrhs : dpApply y f γ' =
      ∑ α ∈ dpBoxDeg m (dpTotalDeg γ + 1),
        f α * (∑ i : Fin m, if 0 < α i then
          dpSeriesMul (dpProdDivPow y (Function.update α i (α i - 1))) (dpPartial j (y i)) γ
        else 0) := by
    unfold dpApply
    rw [hdegγ']
    refine Finset.sum_congr rfl fun α _ => ?_
    congr 1
    have hp := congrFun (hprod j α) γ
    simp only [dpPartial, Finset.sum_apply, apply_ite (fun f : DPSeries F m => f γ),
      Pi.zero_apply] at hp
    exact hp
  rw [hrhs]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hlhs_i : dpSeriesMul (dpApply y (dpPartial i f)) (dpPartial j (y i)) γ =
      ∑ β ∈ dpBoxDeg m (dpTotalDeg γ),
        f (Function.update β i (β i + 1)) * dpSeriesMul (dpProdDivPow y β) (dpPartial j (y i)) γ := by
    have htr : ∀ δ ∈ dpBoxLe γ,
        dpApply y (dpPartial i f) δ =
          (∑ β ∈ dpBoxDeg m (dpTotalDeg γ), fun ζ => dpPartial i f β * dpProdDivPow y β ζ) δ := by
      intro δ hδ
      have hdegδ : dpTotalDeg δ ≤ dpTotalDeg γ := Finset.sum_le_sum fun k _ => mem_dpBoxLe.mp hδ k
      simp only [dpApply, Finset.sum_apply]
      refine Finset.sum_subset (fun β hβ => mem_dpBoxDeg.mpr (le_trans (mem_dpBoxDeg.mp hβ) hdegδ)) ?_
      intro β _ hnot
      have hgt : dpTotalDeg δ < dpTotalDeg β :=
        Nat.lt_of_not_ge (fun h => hnot (mem_dpBoxDeg.mpr h))
      rw [dpProdDivPow_inFiltration hy β δ hgt, mul_zero]
    calc dpSeriesMul (dpApply y (dpPartial i f)) (dpPartial j (y i)) γ
        = dpSeriesMul (∑ β ∈ dpBoxDeg m (dpTotalDeg γ), fun ζ => dpPartial i f β * dpProdDivPow y β ζ)
            (dpPartial j (y i)) γ := by
          unfold dpSeriesMul
          refine Finset.sum_congr rfl fun δ hδ => by rw [htr δ hδ]
      _ = ∑ β ∈ dpBoxDeg m (dpTotalDeg γ),
            f (Function.update β i (β i + 1)) * dpSeriesMul (dpProdDivPow y β) (dpPartial j (y i)) γ := by
          rw [dpSeriesMul_sum_left]
          simp_rw [dpSeriesMul_smul_left]
          simp only [Finset.sum_apply, dpPartial]
  rw [hlhs_i]
  -- Bijection β ∈ dpBoxDeg m |γ|  <->  α = update β i (β i + 1) ∈ (dpBoxDeg m (|γ| + 1)).filter (0 < α i)
  have hfilt : (∑ α ∈ dpBoxDeg m (dpTotalDeg γ + 1),
        f α * if 0 < α i then dpSeriesMul (dpProdDivPow y (Function.update α i (α i - 1))) (dpPartial j (y i)) γ else 0) =
      ∑ α ∈ (dpBoxDeg m (dpTotalDeg γ + 1)).filter (fun α => 0 < α i),
        f α * dpSeriesMul (dpProdDivPow y (Function.update α i (α i - 1))) (dpPartial j (y i)) γ := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun α _ => by split_ifs <;> ring
  rw [hfilt]
  refine Finset.sum_bij (fun β _ => Function.update β i (β i + 1)) ?_ ?_ ?_ ?_
  · intro β hβ
    simp only [Finset.mem_filter, mem_dpBoxDeg] at hβ ⊢
    have hdegβ : dpTotalDeg (Function.update β i (β i + 1)) = dpTotalDeg β + 1 := by
      unfold dpTotalDeg
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase _ β (Finset.mem_univ i)]
      simp only [Function.update_self]
      have hrest : ∑ k ∈ Finset.univ.erase i, Function.update β i (β i + 1) k =
          ∑ k ∈ Finset.univ.erase i, β k :=
        Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
      rw [hrest]; omega
    exact ⟨by omega, by simp⟩
  · intro β₁ _ β₂ _ heq
    funext k
    have hk := congrFun heq k
    by_cases hki : k = i
    · subst hki; simp only [Function.update_self] at hk; omega
    · simpa [Function.update_of_ne hki] using hk
  · intro α hα
    simp only [Finset.mem_filter, mem_dpBoxDeg] at hα
    refine ⟨Function.update α i (α i - 1), ?_, ?_⟩
    · rw [mem_dpBoxDeg]
      have hdegα : dpTotalDeg (Function.update α i (α i - 1)) + 1 = dpTotalDeg α := by
        unfold dpTotalDeg
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
            ← Finset.add_sum_erase _ α (Finset.mem_univ i)]
        simp only [Function.update_self]
        have hrest : ∑ k ∈ Finset.univ.erase i, Function.update α i (α i - 1) k =
            ∑ k ∈ Finset.univ.erase i, α k :=
          Finset.sum_congr rfl fun k hk => Function.update_of_ne (Finset.ne_of_mem_erase hk) _ _
        rw [hrest]; have := hα.2; omega
      omega
    · funext k
      by_cases hki : k = i
      · subst hki; simp only [Function.update_self]; have := hα.2; omega
      · simp [Function.update_of_ne hki]
  · intro β _
    have hback : Function.update (Function.update β i (β i + 1)) i (Function.update β i (β i + 1) i - 1) = β := by
      funext k
      by_cases hki : k = i
      · subst hki; simp
      · simp [Function.update_of_ne hki]
    rw [hback]

lemma extD1_extD0 {F : Type*} [CommRing F] {m : ℕ} (f : DPSeries F m) :
    extD1 (extD0 f) = 0 := by
  funext i j
  simp only [extD1, extD0, Pi.zero_apply]
  rw [dpPartial_comm, sub_self]

lemma isAltOmega2_extD1 {F : Type*} [CommRing F] {m : ℕ} (η : Omega1 F m) :
    IsAltOmega2 (extD1 η) := by
  refine ⟨fun i => by funext α; simp [extD1], fun i j => by funext α; simp [extD1]⟩

lemma isClosed2_extD1 {F : Type*} [CommRing F] {m : ℕ} (η : Omega1 F m) :
    IsClosed2 (extD1 η) := by
  intro i j k
  simp only [extD1, dpPartial_sub]
  rw [dpPartial_comm j i (η k), dpPartial_comm k i (η j), dpPartial_comm k j (η i)]
  funext α; simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]; ring

lemma isAltOmega2_wedge1 {F : Type*} [CommRing F] {m : ℕ} (η ξ : Omega1 F m) :
    IsAltOmega2 (wedge1 η ξ) := by
  refine ⟨fun i => by simp [wedge1], fun i j => by simp [wedge1]⟩

lemma isAltOmega2_dpPullback2 {F : Type*} [CommRing F] {m : ℕ}
    (y : Fin m → DPSeries F m) (ω : Omega2 F m) :
    IsAltOmega2 (dpPullback2 y ω) := by
  refine ⟨fun a => ?_, fun a b => ?_⟩
  · funext α; simp [dpPullback2, dpSeriesMul_zero_right]
  · funext α
    simp only [dpPullback2, Pi.neg_apply, Finset.sum_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · have h : dpSeriesMul (dpApply y (ω i j))
          (dpSeriesMul (dpPartial b (y i)) (dpPartial a (y j)) -
           dpSeriesMul (dpPartial a (y i)) (dpPartial b (y j))) =
        -dpSeriesMul (dpApply y (ω i j))
          (dpSeriesMul (dpPartial a (y i)) (dpPartial b (y j)) -
           dpSeriesMul (dpPartial b (y i)) (dpPartial a (y j))) := by
        rw [← dpSeriesMul_neg_right, neg_sub]
      rw [h]; rfl
    · simp

/-- `dpPullback2 y (extD1 η) = extD1 (dpPullback1 y η)` (commutativity of pullback with `d`). -/
lemma dpPullback2_extD1 {F : Type*} [CommRing F] {m : ℕ}
    {y : Fin m → DPSeries F m} (hy : ∀ i, InMaxIdeal (y i)) (η : Omega1 F m) :
    dpPullback2 y (extD1 η) = extD1 (dpPullback1 y η) := by
  funext a b
  -- Expand RHS extD1 (dpPullback1 y η) a b
  simp only [extD1, dpPullback1, dpPartial_sum]
  have hrhs_term : ∀ i : Fin m,
      dpPartial a (dpSeriesMul (dpApply y (η i)) (dpPartial b (y i))) -
      dpPartial b (dpSeriesMul (dpApply y (η i)) (dpPartial a (y i))) =
      ∑ k : Fin m, dpSeriesMul (dpApply y (dpPartial k (η i)))
        (dpSeriesMul (dpPartial a (y k)) (dpPartial b (y i)) -
         dpSeriesMul (dpPartial b (y k)) (dpPartial a (y i))) := by
    intro i
    rw [dpPartial_mul, dpPartial_mul, dpPartial_comm a b (y i)]
    have hca := congrFun (congrFun (dpPullback1_extD0 hy (η i)) a)
    have hcb := congrFun (congrFun (dpPullback1_extD0 hy (η i)) b)
    have hpa : dpPartial a (dpApply y (η i)) =
        ∑ k : Fin m, dpSeriesMul (dpApply y (dpPartial k (η i))) (dpPartial a (y k)) := by
      funext α; exact (hca α).symm
    have hpb : dpPartial b (dpApply y (η i)) =
        ∑ k : Fin m, dpSeriesMul (dpApply y (dpPartial k (η i))) (dpPartial b (y k)) := by
      funext α; exact (hcb α).symm
    rw [hpa, hpb, dpSeriesMul_sum_left, dpSeriesMul_sum_left]
    -- Cancel dpApply y (η i) * ∂_b ∂_a (y i)
    funext α
    simp only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply]
    have hsub : (∑ k : Fin m, dpSeriesMul (dpSeriesMul (dpApply y (dpPartial k (η i))) (dpPartial a (y k))) (dpPartial b (y i)) α) -
        (∑ k : Fin m, dpSeriesMul (dpSeriesMul (dpApply y (dpPartial k (η i))) (dpPartial b (y k))) (dpPartial a (y i)) α) =
        ∑ k : Fin m, dpSeriesMul (dpApply y (dpPartial k (η i)))
          (dpSeriesMul (dpPartial a (y k)) (dpPartial b (y i)) -
           dpSeriesMul (dpPartial b (y k)) (dpPartial a (y i))) α := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dpSeriesMul_sub_right, dpSeriesMul_assoc, dpSeriesMul_assoc]; rfl
    rw [← hsub]; ring
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun i _ => hrhs_term i]
  -- Pair (k, i) with (i, k) in the double sum to match dpPullback2 (i < j)
  unfold dpPullback2
  funext α
  simp only [Finset.sum_apply, extD1]
  have hpair :
      (∑ i : Fin m, ∑ k : Fin m,
        dpSeriesMul (dpApply y (dpPartial k (η i)))
          (dpSeriesMul (dpPartial a (y k)) (dpPartial b (y i)) -
           dpSeriesMul (dpPartial b (y k)) (dpPartial a (y i))) α) =
      ∑ k : Fin m, ∑ i : Fin m,
        if k < i then
          dpSeriesMul (dpApply y (dpPartial k (η i) - dpPartial i (η k)))
            (dpSeriesMul (dpPartial a (y k)) (dpPartial b (y i)) -
             dpSeriesMul (dpPartial b (y k)) (dpPartial a (y i))) α
        else 0 := by
    rw [Finset.sum_comm]
    -- Split double sum into k < i, k = i (zero), and i < k
    have hsplit : ∀ k i : Fin m,
        dpSeriesMul (dpApply y (dpPartial k (η i)))
          (dpSeriesMul (dpPartial a (y k)) (dpPartial b (y i)) -
           dpSeriesMul (dpPartial b (y k)) (dpPartial a (y i))) α =
        (if k < i then
          dpSeriesMul (dpApply y (dpPartial k (η i)))
            (dpSeriesMul (dpPartial a (y k)) (dpPartial b (y i)) -
             dpSeriesMul (dpPartial b (y k)) (dpPartial a (y i))) α else 0) +
        (if i < k then
          dpSeriesMul (dpApply y (dpPartial k (η i)))
            (dpSeriesMul (dpPartial a (y k)) (dpPartial b (y i)) -
             dpSeriesMul (dpPartial b (y k)) (dpPartial a (y i))) α else 0) := by
      intro k i
      rcases lt_trichotomy k i with hlt | rfl | hgt
      · have hnot : ¬(i < k) := not_lt.mpr (le_of_lt hlt)
        simp only [hlt, hnot, ↓reduceIte, add_zero]
      · have h0 : dpSeriesMul (dpPartial a (y k)) (dpPartial b (y k)) -
            dpSeriesMul (dpPartial b (y k)) (dpPartial a (y k)) = 0 := by
          rw [dpSeriesMul_comm (dpPartial b (y k)), sub_self]
        simp [h0, dpSeriesMul_zero_right]
      · have hnot : ¬(k < i) := not_lt.mpr (le_of_lt hgt)
        simp only [hgt, hnot, ↓reduceIte, zero_add]
    rw [Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => hsplit k i]
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun k i => if i < k then _ else 0)]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · have hswap :
          dpSeriesMul (dpApply y (dpPartial i (η k)))
            (dpSeriesMul (dpPartial a (y i)) (dpPartial b (y k)) -
             dpSeriesMul (dpPartial b (y i)) (dpPartial a (y k))) =
          -dpSeriesMul (dpApply y (dpPartial i (η k)))
            (dpSeriesMul (dpPartial a (y k)) (dpPartial b (y i)) -
             dpSeriesMul (dpPartial b (y k)) (dpPartial a (y i))) := by
        rw [← dpSeriesMul_neg_right, neg_sub]
        congr 1
        rw [dpSeriesMul_comm (dpPartial a (y i)), dpSeriesMul_comm (dpPartial b (y i))]
      rw [hswap, dpApply_sub, dpSeriesMul_sub_left]
      simp only [Pi.sub_apply, Pi.neg_apply]; ring
    · simp
  simp only [apply_ite (fun f : DPSeries F m => f α), Pi.zero_apply]
  exact hpair.symm

/-- `dpPullback2 y (wedge1 η ξ) = wedge1 (dpPullback1 y η) (dpPullback1 y ξ)`. -/
lemma dpPullback2_wedge1 {F : Type*} [CommRing F] {m : ℕ}
    {y : Fin m → DPSeries F m} (hy : ∀ i, InMaxIdeal (y i)) (η ξ : Omega1 F m) :
    dpPullback2 y (wedge1 η ξ) = wedge1 (dpPullback1 y η) (dpPullback1 y ξ) := by
  funext a b α
  simp only [wedge1, dpPullback1, dpPullback2, Pi.sub_apply]
  rw [dpSeriesMul_sum_left, dpSeriesMul_sum_left]
  simp_rw [dpSeriesMul_sum_right]
  simp only [Finset.sum_apply]
  have hterm : ∀ i j : Fin m,
      dpSeriesMul (dpSeriesMul (dpApply y (η i)) (dpPartial a (y i)))
                  (dpSeriesMul (dpApply y (ξ j)) (dpPartial b (y j))) -
      dpSeriesMul (dpSeriesMul (dpApply y (η i)) (dpPartial b (y i)))
                  (dpSeriesMul (dpApply y (ξ j)) (dpPartial a (y j))) =
      dpSeriesMul (dpApply y (dpSeriesMul (η i) (ξ j)))
        (dpSeriesMul (dpPartial a (y i)) (dpPartial b (y j)) -
         dpSeriesMul (dpPartial b (y i)) (dpPartial a (y j))) := by
    intro i j
    rw [dpApply_mul hy, dpSeriesMul_sub_right]
    congr 1
    · rw [dpSeriesMul_assoc, dpSeriesMul_assoc]; congr 1
      rw [← dpSeriesMul_assoc, dpSeriesMul_comm (dpPartial a (y i)), dpSeriesMul_assoc]
    · rw [dpSeriesMul_assoc, dpSeriesMul_assoc]; congr 1
      rw [← dpSeriesMul_assoc, dpSeriesMul_comm (dpPartial b (y i)), dpSeriesMul_assoc]
  have hrhs :
      (∑ i : Fin m, ∑ j : Fin m,
        dpSeriesMul (dpSeriesMul (dpApply y (η i)) (dpPartial a (y i)))
                    (dpSeriesMul (dpApply y (ξ j)) (dpPartial b (y j))) α) -
      (∑ i : Fin m, ∑ j : Fin m,
        dpSeriesMul (dpSeriesMul (dpApply y (η i)) (dpPartial b (y i)))
                    (dpSeriesMul (dpApply y (ξ j)) (dpPartial a (y j))) α) =
      ∑ i : Fin m, ∑ j : Fin m,
        dpSeriesMul (dpApply y (dpSeriesMul (η i) (ξ j)))
          (dpSeriesMul (dpPartial a (y i)) (dpPartial b (y j)) -
           dpSeriesMul (dpPartial b (y i)) (dpPartial a (y j))) α := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => congrFun (hterm i j) α
  rw [hrhs]
  -- Split double sum into i < j, i = j (zero), j < i
  have hsplit : ∀ i j : Fin m,
      dpSeriesMul (dpApply y (dpSeriesMul (η i) (ξ j)))
        (dpSeriesMul (dpPartial a (y i)) (dpPartial b (y j)) -
         dpSeriesMul (dpPartial b (y i)) (dpPartial a (y j))) α =
      (if i < j then
        dpSeriesMul (dpApply y (dpSeriesMul (η i) (ξ j)))
          (dpSeriesMul (dpPartial a (y i)) (dpPartial b (y j)) -
           dpSeriesMul (dpPartial b (y i)) (dpPartial a (y j))) α else 0) +
      (if j < i then
        dpSeriesMul (dpApply y (dpSeriesMul (η i) (ξ j)))
          (dpSeriesMul (dpPartial a (y i)) (dpPartial b (y j)) -
           dpSeriesMul (dpPartial b (y i)) (dpPartial a (y j))) α else 0) := by
    intro i j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt, not_lt.mpr (le_of_lt hlt)]
    · have h0 : dpSeriesMul (dpPartial a (y i)) (dpPartial b (y i)) -
          dpSeriesMul (dpPartial b (y i)) (dpPartial a (y i)) = 0 := by
        rw [dpSeriesMul_comm (dpPartial b (y i)), sub_self]
      simp [h0, dpSeriesMul_zero_right]
    · have hnot : ¬(i < j) := not_lt.mpr (le_of_lt hgt)
      simp only [hgt, hnot, ↓reduceIte, zero_add]
  symm
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j]
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => if j < i then _ else 0)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · have hswap :
        dpSeriesMul (dpApply y (dpSeriesMul (η j) (ξ i)))
          (dpSeriesMul (dpPartial a (y j)) (dpPartial b (y i)) -
           dpSeriesMul (dpPartial b (y j)) (dpPartial a (y i))) =
        -dpSeriesMul (dpApply y (dpSeriesMul (η j) (ξ i)))
          (dpSeriesMul (dpPartial a (y i)) (dpPartial b (y j)) -
           dpSeriesMul (dpPartial b (y i)) (dpPartial a (y j))) := by
      rw [← dpSeriesMul_neg_right, neg_sub]
      congr 1
      rw [dpSeriesMul_comm (dpPartial a (y j)), dpSeriesMul_comm (dpPartial b (y j))]
    rw [hswap, dpApply_sub, dpSeriesMul_sub_left]
    simp only [Pi.sub_apply, Pi.neg_apply]; ring
  · simp

lemma dpPullback2_add {F : Type*} [CommRing F] {m : ℕ}
    (y : Fin m → DPSeries F m) (ω₁ ω₂ : Omega2 F m) :
    dpPullback2 y (ω₁ + ω₂) = dpPullback2 y ω₁ + dpPullback2 y ω₂ := by
  funext a b α
  simp only [dpPullback2, Pi.add_apply, Finset.sum_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [dpApply_add, dpSeriesMul_add_left]; rfl
  · simp

lemma dpPullback2_sub {F : Type*} [CommRing F] {m : ℕ}
    (y : Fin m → DPSeries F m) (ω₁ ω₂ : Omega2 F m) :
    dpPullback2 y (ω₁ - ω₂) = dpPullback2 y ω₁ - dpPullback2 y ω₂ := by
  funext a b α
  simp only [dpPullback2, Pi.sub_apply, Finset.sum_apply]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [dpApply_sub, dpSeriesMul_sub_left]; rfl
  · simp

lemma dpPullback2_smul {F : Type*} [CommRing F] {m : ℕ}
    (y : Fin m → DPSeries F m) (c : F) (ω : Omega2 F m) :
    dpPullback2 y (fun i j α => c * ω i j α) = fun a b α => c * dpPullback2 y ω a b α := by
  funext a b α
  simp only [dpPullback2, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [dpApply_smul, dpSeriesMul_smul_left]
  · simp

/-- Pullback functoriality on `1`-forms: `dpPullback1 y (dpPullback1 z η) = dpPullback1 (dpComp y z) η`. -/
lemma dpPullback1_comp {F : Type*} [CommRing F] {m : ℕ}
    {y z : Fin m → DPSeries F m} (hy : ∀ i, InMaxIdeal (y i)) (hz : ∀ i, InMaxIdeal (z i))
    (η : Omega1 F m) :
    dpPullback1 y (dpPullback1 z η) = dpPullback1 (dpComp y z) η := by
  funext j
  simp only [dpPullback1, dpApply_sum, dpSeriesMul_sum_left]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hchain : dpPartial j (dpComp y z k) =
      ∑ i : Fin m, dpSeriesMul (dpApply y (dpPartial i (z k))) (dpPartial j (y i)) := by
    funext α; exact (congrFun (congrFun (dpPullback1_extD0 hy (z k)) j) α).symm
  rw [hchain, dpSeriesMul_sum_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dpApply_mul hy, dpApply_comp hy hz, dpSeriesMul_assoc]

/-- Pullback functoriality on alternating `2`-forms: `dpPullback2 y (dpPullback2 z ω) = dpPullback2 (dpComp y z) ω`. -/
lemma dpPullback2_comp {F : Type*} [CommRing F] {m : ℕ}
    {y z : Fin m → DPSeries F m} (hy : ∀ i, InMaxIdeal (y i)) (hz : ∀ i, InMaxIdeal (z i))
    (ω : Omega2 F m) :
    dpPullback2 y (dpPullback2 z ω) = dpPullback2 (dpComp y z) ω := by
  -- Express dpPullback2 z ω as ∑_{i < j} (dpApply z (ω i j)) • wedge1 (extD0 (z i)) (extD0 (z j))
  have hdecomp : ∀ (u : Fin m → DPSeries F m) (τ : Omega2 F m),
      dpPullback2 u τ =
        fun a b => ∑ i : Fin m, ∑ j : Fin m,
          if i < j then dpSeriesMul (dpApply u (τ i j)) (wedge1 (extD0 (u i)) (extD0 (u j)) a b)
          else 0 := by
    intro u τ; funext a b; rfl
  -- Pull back a single term f • wedge1 ξ₁ ξ₂
  have hsingle : ∀ (f : DPSeries F m) (ξ₁ ξ₂ : Omega1 F m),
      dpPullback2 y (fun a b => dpSeriesMul f (wedge1 ξ₁ ξ₂ a b)) =
        fun a b => dpSeriesMul (dpApply y f) (wedge1 (dpPullback1 y ξ₁) (dpPullback1 y ξ₂) a b) := by
    intro f ξ₁ ξ₂
    have h1 := dpPullback2_wedge1 hy (fun k => dpSeriesMul f (ξ₁ k)) ξ₂
    have hwl : wedge1 (fun k => dpSeriesMul f (ξ₁ k)) ξ₂ =
        fun a b => dpSeriesMul f (wedge1 ξ₁ ξ₂ a b) := by
      funext a b
      simp only [wedge1, dpSeriesMul_sub_right, dpSeriesMul_assoc]
    have hpl : dpPullback1 y (fun k => dpSeriesMul f (ξ₁ k)) =
        fun j => dpSeriesMul (dpApply y f) (dpPullback1 y ξ₁ j) := by
      funext j
      simp only [dpPullback1, dpSeriesMul_sum_right]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [dpApply_mul hy, dpSeriesMul_assoc]
    rw [hwl, hpl] at h1
    rw [h1]
    funext a b
    simp only [wedge1, dpSeriesMul_sub_right, dpSeriesMul_assoc]
  -- Linearity of dpPullback2 over Finset.sum
  have hsum2 : ∀ (s : Finset (Fin m)) (F2 : Fin m → Omega2 F m),
      dpPullback2 y (fun a b => ∑ k ∈ s, F2 k a b) =
        fun a b => ∑ k ∈ s, dpPullback2 y (F2 k) a b := by
    intro s F2
    classical
    induction s using Finset.induction_on with
    | empty => funext a b α; simp [dpPullback2, dpApply_zero, dpSeriesMul_zero_left]
    | insert x s hx ih =>
      have heq : (fun a b => ∑ k ∈ insert x s, F2 k a b) = F2 x + (fun a b => ∑ k ∈ s, F2 k a b) := by
        funext a b; exact Finset.sum_insert hx
      rw [heq, dpPullback2_add, ih]
      funext a b
      change dpPullback2 y (F2 x) a b + ∑ k ∈ s, dpPullback2 y (F2 k) a b = _
      exact (Finset.sum_insert (f := fun k => dpPullback2 y (F2 k) a b) hx).symm
  rw [hdecomp z ω]
  let Fi : Fin m → Omega2 F m := fun i a b => ∑ j : Fin m,
      if i < j then dpSeriesMul (dpApply z (ω i j)) (wedge1 (extD0 (z i)) (extD0 (z j)) a b) else 0
  have houter := hsum2 Finset.univ Fi
  trans (fun (a b : Fin m) => ∑ i : Fin m, dpPullback2 y (Fi i) a b)
  · exact houter
  · rw [hdecomp (dpComp y z) ω]
    funext a b
    refine Finset.sum_congr rfl fun i _ => ?_
    let Fij : Fin m → Omega2 F m := fun j a b =>
        if i < j then dpSeriesMul (dpApply z (ω i j)) (wedge1 (extD0 (z i)) (extD0 (z j)) a b) else 0
    have hinner := congrFun (congrFun (hsum2 Finset.univ Fij) a) b
    trans (∑ j : Fin m, dpPullback2 y (Fij j) a b)
    · exact hinner
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i < j
      · have hFij : Fij j = fun a b => dpSeriesMul (dpApply z (ω i j)) (wedge1 (extD0 (z i)) (extD0 (z j)) a b) := by
          funext a' b'; simp [Fij, hij]
        rw [hFij]
        simp only [hij, ↓reduceIte]
        have hs := congrFun (congrFun (hsingle (dpApply z (ω i j)) (extD0 (z i)) (extD0 (z j))) a) b
        rw [hs, dpApply_comp hy hz, dpPullback1_extD0 hy (z i), dpPullback1_extD0 hy (z j)]
        rfl
      · have hFij : Fij j = 0 := by funext a' b'; simp [Fij, hij]
        rw [hFij]
        simp only [hij, ↓reduceIte]
        funext α; simp [dpPullback2, dpApply_zero, dpSeriesMul_zero_left]

lemma dpPullback2_id {F : Type*} [CommRing F] {m : ℕ}
    {ω : Omega2 F m} (hAlt : IsAltOmega2 ω) :
    dpPullback2 (dpIdMap m) ω = ω := by
  funext a b
  unfold dpPullback2
  have hpar : ∀ (i c : Fin m), dpPartial c (dpSeriesVar (F := F) i) =
      if c = i then dpSeriesOne else 0 := by
    intro i c; funext α
    unfold dpPartial dpSeriesVar dpSeriesMonomial dpSeriesOne
    by_cases hci : c = i
    · subst hci
      have heq : (Function.update α c (α c + 1) = dpUnitVec c) ↔ α = 0 := by
        constructor
        · intro h; funext k
          have hk := congrFun h k
          by_cases hkc : k = c
          · subst hkc; simp [dpUnitVec] at hk; exact hk
          · simpa [dpUnitVec, Function.update_of_ne hkc] using hk
        · intro h; subst h; funext k
          by_cases hkc : k = c
          · subst hkc; simp [dpUnitVec]
          · simp [dpUnitVec, Function.update_of_ne hkc]
      simp [heq]
    · have hne : Function.update α c (α c + 1) ≠ dpUnitVec i := by
        intro h
        have hc := congrFun h c
        simp [dpUnitVec, Function.update_of_ne hci] at hc
      simp [hci, hne]
  simp only [dpApply_id]
  unfold dpIdMap
  simp_rw [hpar]
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · have hne : b ≠ a := ne_of_gt hlt
        simp [hlt, hne, dpSeriesMul_one_right, dpSeriesMul_zero_left]
      · intro j _ hjb
        by_cases h1 : a < j <;> by_cases h2 : b = j <;> by_cases h3 : b = a <;> by_cases h4 : a = j <;>
          simp_all [dpSeriesMul_zero_right]
      · intro h; exact (h (Finset.mem_univ b)).elim
    · intro i _ hia
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h1 : i < j <;> by_cases h2 : a = i <;> by_cases h3 : b = j <;>
        by_cases h4 : b = i <;> by_cases h5 : a = j <;>
        simp_all [dpSeriesMul_zero_left, dpSeriesMul_zero_right]
      exact (not_lt.mpr (le_of_lt hlt) h1).elim
    · intro h; exact (h (Finset.mem_univ a)).elim
  · rw [hAlt.1 a]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs <;> simp [dpSeriesMul_zero_left, dpSeriesMul_zero_right]
  · rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single a]
      · have hne : a ≠ b := ne_of_gt hgt
        simp [hgt, hne, dpSeriesMul_one_right, dpSeriesMul_zero_left, dpSeriesMul_neg_right, hAlt.2 a b]
      · intro j _ hja
        by_cases h1 : b < j <;> by_cases h2 : a = j <;> by_cases h3 : a = b <;> by_cases h4 : b = j <;>
          simp_all [dpSeriesMul_zero_right]
      · intro h; exact (h (Finset.mem_univ a)).elim
    · intro i _ hib
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases h1 : i < j <;> by_cases h2 : a = i <;> by_cases h3 : b = j <;>
        by_cases h4 : b = i <;> by_cases h5 : a = j <;>
        simp_all [dpSeriesMul_zero_left, dpSeriesMul_zero_right]
      exact (not_lt.mpr (le_of_lt hgt) h1).elim
    · intro h; exact (h (Finset.mem_univ b)).elim

end PremetStrade

end
