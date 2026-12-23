/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import PremetStrade.Defs.DividedPower
public import PremetStrade.Defs.ExternalInputs
public import PremetStrade.Proofs.DividedPowerBasics
public import PremetStrade.Proofs.DiagTorus
public import PremetStrade.Proofs.TransitivityH

@[expose] public section

namespace PremetStrade

open Lane2

/-! ### Degree Lower Bounds and Truncation Properties for `dpSeriesDivPow` and `dpApply` -/

private lemma dpTotalDeg_zero {m : ℕ} : dpTotalDeg (0 : Fin m → ℕ) = 0 := by
  simp [dpTotalDeg]

private lemma dpTotalDeg_eq_zero_iff {m : ℕ} {α : Fin m → ℕ} :
    dpTotalDeg α = 0 ↔ α = 0 := by
  constructor
  · intro h; ext i
    exact (Finset.sum_eq_zero_iff.mp h) i (Finset.mem_univ i)
  · rintro rfl; exact dpTotalDeg_zero

private lemma dpTotalDeg_add {m : ℕ} (α β : Fin m → ℕ) :
    dpTotalDeg (fun i => α i + β i) = dpTotalDeg α + dpTotalDeg β := by
  simp [dpTotalDeg, Finset.sum_add_distrib]

private lemma dpTotalDeg_sub_add {m : ℕ} {α γ : Fin m → ℕ} (h : ∀ i, α i ≤ γ i) :
    dpTotalDeg α + dpTotalDeg (fun i => γ i - α i) = dpTotalDeg γ := by
  unfold dpTotalDeg
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (h i)

private lemma dpTotalDeg_le_of_le {m : ℕ} {α γ : Fin m → ℕ} (h : ∀ i, α i ≤ γ i) :
    dpTotalDeg α ≤ dpTotalDeg γ :=
  Finset.sum_le_sum fun i _ => h i

private lemma dpTotalDeg_nsmul {m : ℕ} (k : ℕ) (α : Fin m → ℕ) :
    dpTotalDeg (fun i => k * α i) = k * dpTotalDeg α := by
  simp [dpTotalDeg, Finset.mul_sum]

private lemma dpTotalDeg_unitVec {m : ℕ} (j : Fin m) :
    dpTotalDeg (dpUnitVec j) = 1 := by
  unfold dpTotalDeg dpUnitVec
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Function.update_of_ne hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma dpTotalDeg_update_succ {m : ℕ} (β : Fin m → ℕ) (j : Fin m) :
    dpTotalDeg (Function.update β j (β j + 1)) = dpTotalDeg β + 1 := by
  unfold dpTotalDeg
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  simp only [Function.update_self]
  have hrest : ∑ i ∈ Finset.univ.erase j, Function.update β j (β j + 1) i =
      ∑ i ∈ Finset.univ.erase j, β i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  rw [hrest]; omega

private lemma dpTotalDeg_eq_one_iff {m : ℕ} {α : Fin m → ℕ} :
    dpTotalDeg α = 1 ↔ ∃ j : Fin m, α = dpUnitVec j := by
  constructor
  · intro h
    have hex : ∃ j : Fin m, α j ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : α = 0 := funext hall
      rw [h0, dpTotalDeg_zero] at h; omega
    rcases hex with ⟨j, hj⟩
    refine ⟨j, ?_⟩
    have hsplit : α j + ∑ i ∈ Finset.univ.erase j, α i = 1 := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ j)]; exact h
    have haj : α j = 1 := by omega
    have hrest : ∑ i ∈ Finset.univ.erase j, α i = 0 := by omega
    ext i
    by_cases hij : i = j
    · subst hij; simp [dpUnitVec, haj]
    · simp only [dpUnitVec, Function.update_of_ne hij, Pi.zero_apply]
      exact (Finset.sum_eq_zero_iff.mp hrest) i (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
  · rintro ⟨j, rfl⟩; exact dpTotalDeg_unitVec j

private lemma exists_update_succ_of_pos {m : ℕ} {γ : Fin m → ℕ} (h : 0 < dpTotalDeg γ) :
    ∃ (j : Fin m) (β : Fin m → ℕ), dpTotalDeg β + 1 = dpTotalDeg γ ∧
      γ = Function.update β j (β j + 1) := by
  have hex : ∃ j : Fin m, 0 < γ j := by
    by_contra hall; push Not at hall
    have h0 : γ = 0 := funext fun j => Nat.eq_zero_of_le_zero (hall j)
    rw [h0, dpTotalDeg_zero] at h; omega
  rcases hex with ⟨j, hj⟩
  let β : Fin m → ℕ := Function.update γ j (γ j - 1)
  have hγ : γ = Function.update β j (β j + 1) := by
    ext i
    by_cases hij : i = j
    · subst hij; simp only [β, Function.update_self]; omega
    · simp [β, Function.update_of_ne hij]
  refine ⟨j, β, ?_, hγ⟩
  have := dpTotalDeg_update_succ β j
  rw [← hγ] at this
  exact this.symm

private lemma dpMonPowCoeff_zero {m : ℕ} (α : Fin m → ℕ) : dpMonPowCoeff α 0 = 1 := by
  simp [dpMonPowCoeff]

private lemma p23_dpPartial_one {F : Type*} [CommRing F] {m : ℕ} (j : Fin m) :
    dpPartial j (dpSeriesOne (F := F) (m := m)) = 0 := by
  ext α; unfold dpPartial dpSeriesOne
  have hne : Function.update α j (α j + 1) ≠ 0 := by
    intro h; have := congrFun h j; simp at this
  simp [hne]

private lemma dpMonPowCoeff_one {m : ℕ} (α : Fin m → ℕ) : dpMonPowCoeff α 1 = 1 := by
  unfold dpMonPowCoeff
  simp only [one_mul, Nat.factorial_one, pow_one]
  exact Nat.div_self (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.factorial_ne_zero (α i)))

private lemma p23_dpMonPowCoeff_unitVec {m : ℕ} (j : Fin m) (r : ℕ) :
    dpMonPowCoeff (dpUnitVec j) r = 1 := by
  unfold dpMonPowCoeff
  have hnum : (∏ i : Fin m, (r * dpUnitVec j i).factorial) = r.factorial := by
    rw [Finset.prod_eq_single j]
    · simp [dpUnitVec]
    · intro i _ hij; simp [dpUnitVec, Function.update_of_ne hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hden : (∏ i : Fin m, (dpUnitVec j i).factorial ^ r) = 1 := by
    apply Finset.prod_eq_one; intro i _
    by_cases hij : i = j
    · subst hij; simp [dpUnitVec]
    · simp [dpUnitVec, Function.update_of_ne hij]
  rw [hnum, hden, mul_one]
  exact Nat.div_self (Nat.factorial_pos r)

private lemma dpMonoDivPowSeq_zero_eval {F : Type*} [CommRing F] {m : ℕ} (c : F) (α : Fin m → ℕ) :
    dpMonoDivPowSeq c α 0 = dpSeriesOne := by
  ext γ; unfold dpMonoDivPowSeq dpSeriesOne
  have hz : (fun _ : Fin m => (0 : ℕ)) = 0 := rfl
  simp [dpMonPowCoeff_zero, hz]

private lemma dpMonoDivPowSeq_zero_coeff {F : Type*} [CommRing F] {m : ℕ} (α : Fin m → ℕ) :
    dpMonoDivPowSeq (0 : F) α = dpCauchyOne := by
  ext r γ
  cases r with
  | zero =>
    rw [dpMonoDivPowSeq_zero_eval]; simp [dpCauchyOne]
  | succ r =>
    simp [dpMonoDivPowSeq, dpCauchyOne, zero_pow (Nat.succ_ne_zero r)]

private lemma p23_dpCauchyMul_one_right {F : Type*} [CommRing F] {m : ℕ} (A : ℕ → DPSeries F m) :
    dpCauchyMul A dpCauchyOne = A := by
  ext r γ; unfold dpCauchyMul
  rw [Finset.sum_eq_single r]
  · simp [dpCauchyOne, dpSeriesMul_one_right]
  · intro k hk hkr
    have hne : r - k ≠ 0 := by rw [Finset.mem_range] at hk; omega
    simp [dpCauchyOne, hne, dpSeriesMul_zero_r]
  · intro hr; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hr

private lemma p23_dpSeriesMul_inFiltration {F : Type*} [CommRing F] {m : ℕ}
    {d₁ d₂ : ℕ} {f g : DPSeries F m} (hf : InFiltration d₁ f) (hg : InFiltration d₂ g) :
    InFiltration (d₁ + d₂) (dpSeriesMul f g) := by
  intro γ hγ; unfold dpSeriesMul
  apply Finset.sum_eq_zero; intro α hα
  have hle := mem_dpBoxLe.mp hα
  have htot := dpTotalDeg_sub_add hle
  by_cases h1 : dpTotalDeg α < d₁
  · rw [hf α h1, zero_mul, zero_mul]
  · have h2 : dpTotalDeg (fun i => γ i - α i) < d₂ := by omega
    rw [hg _ h2, mul_zero, zero_mul]

private lemma dpFoldl_eval_zero {F : Type*} [CommRing F] {m : ℕ} (f : DPSeries F m)
    (L : List (Fin m → ℕ)) :
    (L.foldl (fun acc α => dpCauchyMul acc (dpMonoDivPowSeq (f α) α)) dpCauchyOne) 0 = dpSeriesOne := by
  have hgen : ∀ (A : ℕ → DPSeries F m), A 0 = dpSeriesOne →
      (L.foldl (fun acc α => dpCauchyMul acc (dpMonoDivPowSeq (f α) α)) A) 0 = dpSeriesOne := by
    induction L with
    | nil => intro A hA; exact hA
    | cons α rest ih =>
      intro A hA
      apply ih
      unfold dpCauchyMul
      simp [dpMonoDivPowSeq_zero_eval, hA, dpSeriesMul_one_left]
  exact hgen dpCauchyOne (by simp [dpCauchyOne])

private lemma dpSeriesDivPow_zero {F : Type*} [CommRing F] {m : ℕ} (f : DPSeries F m) :
    dpSeriesDivPow f 0 = dpSeriesOne := by
  ext γ; unfold dpSeriesDivPow
  rw [dpFoldl_eval_zero]

private lemma dpSeriesDivPow_one_of_maxIdeal {F : Type*} [CommRing F] {m : ℕ}
    {f : DPSeries F m} (hf : InMaxIdeal f) :
    dpSeriesDivPow f 1 = f := by
  have hfold : ∀ (L : List (Fin m → ℕ)), L.Nodup → (∀ α ∈ L, α ≠ 0) →
      (L.foldl (fun acc α => dpCauchyMul acc (dpMonoDivPowSeq (f α) α)) dpCauchyOne) 1 =
        fun β => if β ∈ L then f β else 0 := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _ _; ext β; simp [dpCauchyOne]
    | append_singleton L α ih =>
      intro hnd hne
      have hndL : L.Nodup := (List.nodup_append.mp hnd).1
      have hnotmem : α ∉ L := fun h => (List.nodup_append.mp hnd).2.2 α h α List.mem_cons_self rfl
      have hneL : ∀ x ∈ L, x ≠ 0 := fun x hx => hne x (List.mem_append_left _ hx)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set A := L.foldl (fun acc x => dpCauchyMul acc (dpMonoDivPowSeq (f x) x)) dpCauchyOne
      have hA0 : A 0 = dpSeriesOne := dpFoldl_eval_zero f L
      have hA1 : A 1 = fun β => if β ∈ L then f β else 0 := ih hndL hneL
      ext β
      unfold dpCauchyMul
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.sub_zero, Nat.sub_self, Pi.add_apply, hA0, hA1,
        dpMonoDivPowSeq_zero_eval, dpSeriesMul_one_left, dpSeriesMul_one_right]
      have hm1 : dpMonoDivPowSeq (f α) α 1 β = if β = α then f α else 0 := by
        unfold dpMonoDivPowSeq
        simp [dpMonPowCoeff_one]
      rw [hm1]
      by_cases hβα : β = α
      · subst hβα; simp [hnotmem]
      · simp [hβα]
  ext γ; unfold dpSeriesDivPow
  set L := (boxList γ).filter fun α => decide (α ≠ 0)
  have hnd : L.Nodup := (nodup_boxList γ).filter _
  have hne : ∀ α ∈ L, α ≠ 0 := fun α hα => of_decide_eq_true (List.mem_filter.mp hα).2
  rw [hfold L hnd hne]
  by_cases hγ0 : γ = 0
  · subst hγ0
    have hnot : (0 : Fin m → ℕ) ∉ L := fun h => hne 0 h rfl
    have hf0 : f 0 = 0 := hf 0 (by rw [dpTotalDeg_zero]; exact Nat.one_pos)
    simp [hnot, hf0]
  · have hmem : γ ∈ L := List.mem_filter.mpr ⟨(mem_boxList γ γ).mpr (fun _ => le_rfl), decide_eq_true hγ0⟩
    simp [hmem]

private lemma dpProdDivPow_zero {F : Type*} [CommRing F] {m : ℕ}
    (y : Fin m → DPSeries F m) :
    dpProdDivPow y 0 = dpSeriesOne := by
  unfold dpProdDivPow
  have hgen : ∀ (L : List (Fin m)),
      L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y i) 0)) dpSeriesOne = dpSeriesOne := by
    intro L; induction L using List.reverseRecOn with
    | nil => rfl
    | append_singleton L i ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, dpSeriesDivPow_zero, dpSeriesMul_one_right]
  exact hgen (List.finRange m)

private lemma dpProdDivPow_unitVec {F : Type*} [CommRing F] {m : ℕ}
    {y : Fin m → DPSeries F m} (hy : ∀ r, InMaxIdeal (y r)) (j : Fin m) :
    dpProdDivPow y (dpUnitVec j) = y j := by
  unfold dpProdDivPow
  have hgen : ∀ (L : List (Fin m)), L.Nodup →
      L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y i) (dpUnitVec j i))) dpSeriesOne =
        if j ∈ L then y j else dpSeriesOne := by
    intro L; induction L using List.reverseRecOn with
    | nil => intro _; simp
    | append_singleton L i ih =>
      intro hnd
      have hndL : L.Nodup := (List.nodup_append.mp hnd).1
      have hnot : i ∉ L := fun h => (List.nodup_append.mp hnd).2.2 i h i List.mem_cons_self rfl
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih hndL]
      by_cases hij : i = j
      · subst hij
        simp only [hnot, ↓reduceIte, List.mem_append, List.mem_singleton, or_true]
        simp only [dpUnitVec, Function.update_self, dpSeriesDivPow_one_of_maxIdeal (hy i),
          dpSeriesMul_one_left]
      · have h0 : dpUnitVec j i = 0 := by unfold dpUnitVec; rw [Function.update_of_ne hij]; rfl
        rw [h0, dpSeriesDivPow_zero, dpSeriesMul_one_right]
        simp [Ne.symm hij]
  rw [hgen (List.finRange m) (List.nodup_finRange m)]
  simp [List.mem_finRange]

private lemma dpApply_var {F : Type*} [CommRing F] {m : ℕ}
    {y : Fin m → DPSeries F m} (hy : ∀ r, InMaxIdeal (y r)) (j : Fin m) :
    dpApply y (dpSeriesVar j) = y j := by
  ext γ; unfold dpApply
  by_cases hγ0 : γ = 0
  · subst hγ0
    have hy0 : y j 0 = 0 := hy j 0 (by rw [dpTotalDeg_zero]; exact Nat.one_pos)
    rw [dpTotalDeg_zero, hy0]
    apply Finset.sum_eq_zero; intro α hα
    have hα0 : α = 0 := by
      have hle : dpTotalDeg α ≤ 0 := (Finset.mem_filter.mp hα).2
      exact dpTotalDeg_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)
    subst hα0
    have hne : (0 : Fin m → ℕ) ≠ dpUnitVec j := by
      intro h; have := congrFun h j; simp [dpUnitVec] at this
    simp [dpSeriesVar, dpSeriesMonomial, hne]
  · have hdeg : 1 ≤ dpTotalDeg γ := by
      by_contra hlt; exact hγ0 (dpTotalDeg_eq_zero_iff.mp (by omega))
    have hmem : dpUnitVec j ∈ dpBoxDeg m (dpTotalDeg γ) := by
      rw [dpBoxDeg, Finset.mem_filter]
      refine ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_, by rw [dpTotalDeg_unitVec]; exact hdeg⟩
      by_cases hij : i = j
      · subst hij; simp [dpUnitVec]; omega
      · simp [dpUnitVec, Function.update_of_ne hij]
    rw [Finset.sum_eq_single (dpUnitVec j)]
    · simp [dpSeriesVar, dpSeriesMonomial, dpProdDivPow_unitVec hy j]
    · intro α _ hα; simp [dpSeriesVar, dpSeriesMonomial, hα]
    · intro hn; exact absurd hmem hn

private lemma dpApply_linear_add {F : Type*} [CommRing F] {m : ℕ}
    (y : Fin m → DPSeries F m) (f g : DPSeries F m) :
    dpApply y (f + g) = dpApply y f + dpApply y g := by
  ext γ; unfold dpApply
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma dpApply_linear_sub {F : Type*} [CommRing F] {m : ℕ}
    (y : Fin m → DPSeries F m) (f g : DPSeries F m) :
    dpApply y (f - g) = dpApply y f - dpApply y g := by
  ext γ; unfold dpApply
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma dpApply_id {F : Type*} [CommRing F] {m : ℕ} (f : DPSeries F m) :
    dpApply (dpIdMap (F := F) m) f = f := by
  have hdiag : dpIdMap (F := F) m = diagMap (fun _ => (0 : ℤ)) (1 : Fˣ) := by
    funext i; ext α; unfold dpIdMap dpSeriesVar dpSeriesMonomial diagMap
    simp
  rw [hdiag, dpApply_diagMap]
  ext α; simp [diagApply]

/-! ### Degree Lower Bound and Exact Linear-Part Agreement -/

/-- Pure linear part `∑_j f(ε_j) x_j` of a divided-power series `f`. -/
private def linPart {F : Type*} [Zero F] {m : ℕ} (f : DPSeries F m) : DPSeries F m :=
  fun α => if dpTotalDeg α = 1 then f α else 0

private lemma dpFoldl_deg_and_linPart {F : Type*} [CommRing F] {m : ℕ} (f : DPSeries F m)
    (L : List (Fin m → ℕ)) (hne : ∀ α ∈ L, α ≠ 0) :
    let A := L.foldl (fun acc α => dpCauchyMul acc (dpMonoDivPowSeq (f α) α)) dpCauchyOne
    let B := L.foldl (fun acc α => dpCauchyMul acc (dpMonoDivPowSeq (linPart f α) α)) dpCauchyOne
    (∀ k, InFiltration k (A k)) ∧
    (∀ k, InFiltration k (B k)) ∧
    (∀ k β, dpTotalDeg β = k → A k β = B k β) := by
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨?_, ?_, fun _ _ _ => rfl⟩
    · intro k β hβ; cases k with
      | zero => omega
      | succ k => simp [dpCauchyOne]
    · intro k β hβ; cases k with
      | zero => omega
      | succ k => simp [dpCauchyOne]
  | append_singleton L α ih =>
    have hneL : ∀ x ∈ L, x ≠ 0 := fun x hx => hne x (List.mem_append_left _ hx)
    have hα0 : α ≠ 0 := hne α (List.mem_append_right _ List.mem_cons_self)
    have hαdeg : 1 ≤ dpTotalDeg α := by
      by_contra hlt; exact hα0 (dpTotalDeg_eq_zero_iff.mp (by omega))
    rcases ih hneL with ⟨hAfilt, hBfilt, hABeq⟩
    dsimp only
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_append, List.foldl_cons, List.foldl_nil]
    set A := L.foldl (fun acc x => dpCauchyMul acc (dpMonoDivPowSeq (f x) x)) dpCauchyOne
    set B := L.foldl (fun acc x => dpCauchyMul acc (dpMonoDivPowSeq (linPart f x) x)) dpCauchyOne
    have hMonoFilt : ∀ (c : F) (r : ℕ), InFiltration (r * dpTotalDeg α) (dpMonoDivPowSeq c α r) := by
      intro c r β hβ; unfold dpMonoDivPowSeq
      have hne' : β ≠ fun i => r * α i := fun h => by
        rw [h, dpTotalDeg_nsmul] at hβ; omega
      simp [hne']
    have hA' : ∀ k, InFiltration k (dpCauchyMul A (dpMonoDivPowSeq (f α) α) k) := by
      intro k β hβ; unfold dpCauchyMul
      rw [Finset.sum_apply]; apply Finset.sum_eq_zero; intro c hc
      rw [Finset.mem_range] at hc
      have hmul := p23_dpSeriesMul_inFiltration (hAfilt c) (hMonoFilt (f α) (k - c))
      apply hmul β
      have : k - c ≤ (k - c) * dpTotalDeg α := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have hB' : ∀ k, InFiltration k (dpCauchyMul B (dpMonoDivPowSeq (linPart f α) α) k) := by
      intro k β hβ; unfold dpCauchyMul
      rw [Finset.sum_apply]; apply Finset.sum_eq_zero; intro c hc
      rw [Finset.mem_range] at hc
      have hmul := p23_dpSeriesMul_inFiltration (hBfilt c) (hMonoFilt (linPart f α) (k - c))
      apply hmul β
      have : k - c ≤ (k - c) * dpTotalDeg α := Nat.le_mul_of_pos_right _ (by omega)
      omega
    refine ⟨hA', hB', ?_⟩
    intro k β hβ
    by_cases hdeg1 : dpTotalDeg α = 1
    · have hlin : linPart f α = f α := by simp [linPart, hdeg1]
      rw [hlin]
      unfold dpCauchyMul; simp only [Finset.sum_apply]
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [Finset.mem_range] at hc
      unfold dpSeriesMul
      refine Finset.sum_congr rfl fun δ hδ => ?_
      have hle := mem_dpBoxLe.mp hδ
      have htot := dpTotalDeg_sub_add hle
      by_cases hδlt : dpTotalDeg δ < c
      · rw [hAfilt c δ hδlt, hBfilt c δ hδlt]
      · by_cases hδeq : dpTotalDeg δ = c
        · rw [hABeq c δ hδeq]
        · have hgt : dpTotalDeg (fun i => β i - δ i) < (k - c) * dpTotalDeg α := by
            rw [hdeg1, mul_one]; omega
          rw [hMonoFilt (f α) (k - c) _ hgt, mul_zero, zero_mul, mul_zero, zero_mul]
    · have hdeg2 : 2 ≤ dpTotalDeg α := by omega
      have hlin0 : linPart f α = 0 := by simp [linPart, hdeg1]
      rw [hlin0, dpMonoDivPowSeq_zero_coeff, p23_dpCauchyMul_one_right]
      unfold dpCauchyMul; rw [Finset.sum_apply, Finset.sum_eq_single k]
      · rw [Nat.sub_self, dpMonoDivPowSeq_zero_eval, dpSeriesMul_one_right]
        exact hABeq k β hβ
      · intro c hc hck
        rw [Finset.mem_range] at hc
        have hmul := p23_dpSeriesMul_inFiltration (hAfilt c) (hMonoFilt (f α) (k - c))
        apply hmul β
        have : 2 * (k - c) ≤ (k - c) * dpTotalDeg α := by
          rw [mul_comm]; exact Nat.mul_le_mul_left (k - c) hdeg2
        omega
      · intro hk; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hk

private lemma dpSeriesDivPow_inFiltration {F : Type*} [CommRing F] {m : ℕ}
    (f : DPSeries F m) (r : ℕ) : InFiltration r (dpSeriesDivPow f r) := by
  intro γ hγ; unfold dpSeriesDivPow
  set L := (boxList γ).filter fun α => decide (α ≠ 0)
  have hne : ∀ α ∈ L, α ≠ 0 := fun α hα => of_decide_eq_true (List.mem_filter.mp hα).2
  exact (dpFoldl_deg_and_linPart f L hne).1 r γ hγ

private lemma dpSeriesDivPow_eq_linPart_at_deg {F : Type*} [CommRing F] {m : ℕ}
    (f : DPSeries F m) {r : ℕ} {γ : Fin m → ℕ} (hγ : dpTotalDeg γ = r) :
    dpSeriesDivPow f r γ = dpSeriesDivPow (linPart f) r γ := by
  unfold dpSeriesDivPow
  set L := (boxList γ).filter fun α => decide (α ≠ 0)
  have hne : ∀ α ∈ L, α ≠ 0 := fun α hα => of_decide_eq_true (List.mem_filter.mp hα).2
  exact (dpFoldl_deg_and_linPart f L hne).2.2 r γ hγ

private lemma dpProdDivPow_inFiltration {F : Type*} [CommRing F] {m : ℕ}
    (y : Fin m → DPSeries F m) (α : Fin m → ℕ) :
    InFiltration (dpTotalDeg α) (dpProdDivPow y α) := by
  unfold dpProdDivPow
  have hgen : ∀ (L : List (Fin m)), L.Nodup →
      InFiltration (∑ i ∈ L.toFinset, α i)
        (L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y i) (α i))) dpSeriesOne) := by
    intro L; induction L using List.reverseRecOn with
    | nil =>
      intro _ γ hγ; simp at hγ
    | append_singleton L i ih =>
      intro hnd
      have hndL : L.Nodup := (List.nodup_append.mp hnd).1
      have hnot : i ∉ L := fun h => (List.nodup_append.mp hnd).2.2 i h i List.mem_cons_self rfl
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hset : (L ++ [i]).toFinset = insert i L.toFinset := by
        ext x; simp
      rw [hset, Finset.sum_insert (by simpa using hnot), add_comm]
      exact p23_dpSeriesMul_inFiltration (ih hndL) (dpSeriesDivPow_inFiltration (y i) (α i))
  have h := hgen (List.finRange m) (List.nodup_finRange m)
  have huniv : (List.finRange m).toFinset = Finset.univ := by ext x; simp
  rw [huniv] at h
  exact h

private lemma dpProdDivPow_eq_linPart_at_deg {F : Type*} [CommRing F] {m : ℕ}
    (y : Fin m → DPSeries F m) {α γ : Fin m → ℕ} (hdeg : dpTotalDeg γ = dpTotalDeg α) :
    dpProdDivPow y α γ = dpProdDivPow (fun i => linPart (y i)) α γ := by
  unfold dpProdDivPow
  have hgen : ∀ (L : List (Fin m)), L.Nodup →
      let P := L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y i) (α i))) dpSeriesOne
      let Q := L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (linPart (y i)) (α i))) dpSeriesOne
      InFiltration (∑ i ∈ L.toFinset, α i) P ∧
      InFiltration (∑ i ∈ L.toFinset, α i) Q ∧
      ∀ β, dpTotalDeg β = ∑ i ∈ L.toFinset, α i → P β = Q β := by
    intro L; induction L using List.reverseRecOn with
    | nil =>
      intro _; refine ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ => rfl⟩
    | append_singleton L i ih =>
      intro hnd
      have hndL : L.Nodup := (List.nodup_append.mp hnd).1
      have hnot : i ∉ L := fun h => (List.nodup_append.mp hnd).2.2 i h i List.mem_cons_self rfl
      rcases ih hndL with ⟨hPf, hQf, hPQ⟩
      dsimp only
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
      set P := L.foldl (fun acc r => dpSeriesMul acc (dpSeriesDivPow (y r) (α r))) dpSeriesOne
      set Q := L.foldl (fun acc r => dpSeriesMul acc (dpSeriesDivPow (linPart (y r)) (α r))) dpSeriesOne
      have hset : (L ++ [i]).toFinset = insert i L.toFinset := by ext x; simp
      rw [hset, Finset.sum_insert (by simpa using hnot), add_comm]
      refine ⟨p23_dpSeriesMul_inFiltration hPf (dpSeriesDivPow_inFiltration (y i) (α i)),
              p23_dpSeriesMul_inFiltration hQf (dpSeriesDivPow_inFiltration (linPart (y i)) (α i)), ?_⟩
      intro β hβ; unfold dpSeriesMul
      refine Finset.sum_congr rfl fun δ hδ => ?_
      have hle := mem_dpBoxLe.mp hδ
      have htot := dpTotalDeg_sub_add hle
      by_cases h1 : dpTotalDeg δ < ∑ r ∈ L.toFinset, α r
      · rw [hPf δ h1, hQf δ h1]; simp
      · by_cases h2 : dpTotalDeg δ = ∑ r ∈ L.toFinset, α r
        · have h3 : dpTotalDeg (fun r => β r - δ r) = α i := by omega
          rw [hPQ δ h2, dpSeriesDivPow_eq_linPart_at_deg (y i) h3]
        · have h3 : dpTotalDeg (fun r => β r - δ r) < α i := by omega
          rw [dpSeriesDivPow_inFiltration (y i) (α i) _ h3,
              dpSeriesDivPow_inFiltration (linPart (y i)) (α i) _ h3]; simp
  have h := (hgen (List.finRange m) (List.nodup_finRange m)).2.2 γ
  have huniv : (List.finRange m).toFinset = Finset.univ := by ext x; simp
  rw [huniv] at h
  exact h hdeg

/-! ### Exact Closed Form and Injectivity on Homogeneous Degree `d` -/

private lemma dpSeriesDivPow_linPart_eval {F : Type*} [CommRing F] {m : ℕ}
    (f : DPSeries F m) (r : ℕ) (γ : Fin m → ℕ) :
    dpSeriesDivPow (linPart f) r γ =
      if dpTotalDeg γ = r then ∏ j : Fin m, (f (dpUnitVec j)) ^ (γ j) else 0 := by
  have hfold : ∀ (L : List (Fin m → ℕ)), L.Nodup → (∀ α ∈ L, α ≠ 0) →
      ∀ k β,
        (L.foldl (fun acc α => dpCauchyMul acc (dpMonoDivPowSeq (linPart f α) α)) dpCauchyOne) k β =
        if dpTotalDeg β = k ∧ (∀ j : Fin m, dpUnitVec j ∉ L → β j = 0) then
          ∏ j : Fin m, (f (dpUnitVec j)) ^ (β j)
        else 0 := by
    intro L; induction L using List.reverseRecOn with
    | nil =>
      intro _ _ k β
      by_cases h : dpTotalDeg β = k ∧ ∀ j : Fin m, β j = 0
      · have hβ0 : β = 0 := funext h.2
        subst hβ0
        have hk0 : k = 0 := by rw [← h.1, dpTotalDeg_zero]
        subst hk0
        simp [dpCauchyOne, dpSeriesOne, dpTotalDeg_zero]
      · simp only [List.foldl_nil, List.not_mem_nil, not_false_eq_true, forall_const]
        rw [ite_eq_right_iff.mpr (fun hc => absurd hc h)]
        cases k with
        | zero =>
          have hβne : β ≠ 0 := fun h0 => h ⟨by rw [h0, dpTotalDeg_zero], fun j => by simp [h0]⟩
          simp [dpCauchyOne, dpSeriesOne, hβne]
        | succ k => simp [dpCauchyOne]
    | append_singleton L α ih =>
      intro hnd hne k β
      have hndL : L.Nodup := (List.nodup_append.mp hnd).1
      have hnot : α ∉ L := fun h => (List.nodup_append.mp hnd).2.2 α h α List.mem_cons_self rfl
      have hneL : ∀ x ∈ L, x ≠ 0 := fun x hx => hne x (List.mem_append_left _ hx)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      set A := L.foldl (fun acc x => dpCauchyMul acc (dpMonoDivPowSeq (linPart f x) x)) dpCauchyOne
      have hA := ih hndL hneL
      by_cases hdeg1 : dpTotalDeg α = 1
      · rcases dpTotalDeg_eq_one_iff.mp hdeg1 with ⟨j₀, rfl⟩
        have hlin : linPart f (dpUnitVec j₀) = f (dpUnitVec j₀) := by
          simp [linPart, dpTotalDeg_unitVec]
        rw [hlin]
        unfold dpCauchyMul; rw [Finset.sum_apply]
        have hterm : ∀ c ∈ Finset.range (k + 1),
            dpSeriesMul (A c) (dpMonoDivPowSeq (f (dpUnitVec j₀)) (dpUnitVec j₀) (k - c)) β =
            if k - c = β j₀ ∧ dpTotalDeg β = k ∧
                (∀ j : Fin m, dpUnitVec j ∉ L ++ [dpUnitVec j₀] → β j = 0) then
              ∏ j : Fin m, (f (dpUnitVec j)) ^ (β j)
            else 0 := by
          intro c hc
          rw [Finset.mem_range] at hc
          unfold dpSeriesMul
          let δ₀ : Fin m → ℕ := Function.update β j₀ 0
          have hδ₀_le : δ₀ ∈ dpBoxLe β := mem_dpBoxLe.mpr fun j => by
            by_cases hj : j = j₀ <;> [subst hj; skip] <;> simp [δ₀, Function.update_of_ne, *]
          have hchoose : (∏ j : Fin m, ((β j).choose (δ₀ j) : F)) = 1 := by
            apply Finset.prod_eq_one; intro j _
            by_cases hj : j = j₀
            · subst hj; simp [δ₀]
            · simp [δ₀, Function.update_of_ne hj]
          have hsub_eq : (fun j => β j - δ₀ j) = fun j => (β j₀) * dpUnitVec j₀ j := by
            ext j; by_cases hj : j = j₀
            · subst hj; simp [δ₀, dpUnitVec]
            · simp [δ₀, dpUnitVec, Function.update_of_ne hj]
          have hdeg_δ₀ : dpTotalDeg δ₀ + β j₀ = dpTotalDeg β := by
            unfold dpTotalDeg
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
                ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
            have hr : ∑ j ∈ Finset.univ.erase j₀, δ₀ j = ∑ j ∈ Finset.univ.erase j₀, β j :=
              Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
            simp only [δ₀, Function.update_self, zero_add, hr]; omega
          rw [Finset.sum_eq_single δ₀]
          · rw [hA c δ₀, hchoose, mul_one, hsub_eq]
            unfold dpMonoDivPowSeq
            rw [p23_dpMonPowCoeff_unitVec, Nat.cast_one, mul_one]
            by_cases hkc : k - c = β j₀
            · have hvec : (fun j => β j₀ * dpUnitVec j₀ j) = fun j => (k - c) * dpUnitVec j₀ j := by
                rw [hkc]
              rw [ite_eq_left_iff.mpr (fun h => absurd hvec h)]
              have hiff : (dpTotalDeg δ₀ = c ∧ ∀ j, dpUnitVec j ∉ L → δ₀ j = 0) ↔
                  (dpTotalDeg β = k ∧ ∀ j, dpUnitVec j ∉ L ++ [dpUnitVec j₀] → β j = 0) := by
                constructor
                · rintro ⟨hd, hall⟩
                  refine ⟨by omega, fun j hj => ?_⟩
                  have hj1 : dpUnitVec j ∉ L := fun h => hj (List.mem_append_left _ h)
                  have hjne : j ≠ j₀ := fun h => hj (by subst h; exact List.mem_append_right _ List.mem_cons_self)
                  have := hall j hj1
                  simpa [δ₀, Function.update_of_ne hjne] using this
                · rintro ⟨hd, hall⟩
                  refine ⟨by omega, fun j hj => ?_⟩
                  by_cases hjne : j = j₀
                  · subst hjne; simp [δ₀]
                  · have hmem : dpUnitVec j ∉ L ++ [dpUnitVec j₀] := by
                      intro hm; rcases List.mem_append.mp hm with hmL | hm1
                      · exact hj hmL
                      · have heq := List.mem_singleton.mp hm1
                        have := congrFun heq j; simp [dpUnitVec, Function.update_of_ne hjne] at this
                    simpa [δ₀, Function.update_of_ne hjne] using hall j hmem
              by_cases h1 : dpTotalDeg δ₀ = c ∧ ∀ j, dpUnitVec j ∉ L → δ₀ j = 0
              · have h2 : k - c = β j₀ ∧ dpTotalDeg β = k ∧
                    ∀ j, dpUnitVec j ∉ L ++ [dpUnitVec j₀] → β j = 0 := ⟨hkc, hiff.mp h1⟩
                rw [ite_eq_left_iff.mpr (fun h => absurd h1 h),
                    ite_eq_left_iff.mpr (fun h => absurd h2 h)]
                rw [hkc, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀),
                    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
                simp only [δ₀, Function.update_self, pow_zero, one_mul, mul_comm (f (dpUnitVec j₀) ^ β j₀)]
                congr 1
                refine Finset.prod_congr rfl fun j hj => ?_
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
              · have h2 : ¬(k - c = β j₀ ∧ dpTotalDeg β = k ∧
                    ∀ j, dpUnitVec j ∉ L ++ [dpUnitVec j₀] → β j = 0) := fun h => h1 (hiff.mpr h.2)
                rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
                    ite_eq_right_iff.mpr (fun h => absurd h h2), zero_mul]
            · have hvec : (fun j => β j₀ * dpUnitVec j₀ j) ≠ fun j => (k - c) * dpUnitVec j₀ j := by
                intro h; have := congrFun h j₀; simp [dpUnitVec] at this; exact hkc this.symm
              rw [ite_eq_right_iff.mpr (fun h => absurd h hvec), mul_zero,
                ite_eq_right_iff.mpr (fun h => absurd h.1 hkc)]
          · intro δ hδ hδne
            have hle := mem_dpBoxLe.mp hδ
            by_cases hδj : δ j₀ = 0
            · have hsubne : (fun j => β j - δ j) ≠ fun j => (k - c) * dpUnitVec j₀ j := by
                intro h; apply hδne; ext j
                by_cases hj : j = j₀
                · subst hj; simp [δ₀, hδj]
                · have hj1 := congrFun h j
                  simp only [dpUnitVec, Function.update_of_ne hj, Pi.zero_apply, mul_zero] at hj1
                  have hlej := hle j
                  simp only [δ₀, Function.update_of_ne hj]; omega
              simp [dpMonoDivPowSeq, hsubne]
            · rw [hA c δ, ite_eq_right_iff.mpr (fun h => absurd (h.2 j₀ hnot) hδj), zero_mul, zero_mul]
          · intro hn; exact absurd hδ₀_le hn
        rw [Finset.sum_congr rfl hterm]
        by_cases hcond : dpTotalDeg β = k ∧ ∀ j : Fin m, dpUnitVec j ∉ L ++ [dpUnitVec j₀] → β j = 0
        · have hbjle : β j₀ ≤ k := by
            rw [← hcond.1]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j₀)
          rw [Finset.sum_eq_single (k - β j₀)]
          · have hsub : k - (k - β j₀) = β j₀ := by omega
            simp [hsub, hcond]
          · intro c hc hne_c
            rw [Finset.mem_range] at hc
            have hne' : k - c ≠ β j₀ := by omega
            simp [hne']
          · intro hn; exact absurd (Finset.mem_range.mpr (by omega)) hn
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)]
          apply Finset.sum_eq_zero; intro c _
          exact ite_eq_right_iff.mpr (fun h => absurd h.2 hcond)
      · have hlin0 : linPart f α = 0 := by simp [linPart, hdeg1]
        rw [hlin0, dpMonoDivPowSeq_zero_coeff, p23_dpCauchyMul_one_right, hA k β]
        have hiff : (∀ j : Fin m, dpUnitVec j ∉ L → β j = 0) ↔
            (∀ j : Fin m, dpUnitVec j ∉ L ++ [α] → β j = 0) := by
          refine forall_congr' fun j => ?_
          have hne_u : dpUnitVec j ≠ α := fun h => hdeg1 (by rw [← h, dpTotalDeg_unitVec])
          simp [hne_u]
        simp [hiff]
  unfold dpSeriesDivPow
  set L := (boxList γ).filter fun α => decide (α ≠ 0)
  have hnd : L.Nodup := (nodup_boxList γ).filter _
  have hne : ∀ α ∈ L, α ≠ 0 := fun α hα => of_decide_eq_true (List.mem_filter.mp hα).2
  rw [hfold L hnd hne r γ]
  have hauto : ∀ j : Fin m, dpUnitVec j ∉ L → γ j = 0 := by
    intro j hj
    by_contra hnz
    have hmem : dpUnitVec j ∈ L := by
      refine List.mem_filter.mpr ⟨(mem_boxList γ (dpUnitVec j)).mpr fun i => ?_, decide_eq_true ?_⟩
      · by_cases hij : i = j
        · subst hij; simp [dpUnitVec]; omega
        · simp [dpUnitVec, Function.update_of_ne hij]
      · intro h0; have := congrFun h0 j; simp [dpUnitVec] at this
    exact hj hmem
  by_cases hr : dpTotalDeg γ = r
  · rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hr, hauto⟩ h),
        ite_eq_left_iff.mpr (fun h => absurd hr h)]
  · simp [hr]

private lemma dpPartial_dpSeriesDivPow_linPart {F : Type*} [CommRing F] {m : ℕ}
    (f : DPSeries F m) (u : Fin m) (a : ℕ) :
    dpPartial u (dpSeriesDivPow (linPart f) a) =
      if a = 0 then 0 else fun β => f (dpUnitVec u) * dpSeriesDivPow (linPart f) (a - 1) β := by
  ext β; unfold dpPartial
  rw [dpSeriesDivPow_linPart_eval, dpTotalDeg_update_succ]
  cases a with
  | zero => simp
  | succ a =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      dpSeriesDivPow_linPart_eval]
    by_cases hdeg : dpTotalDeg β = a
    · simp only [hdeg, ↓reduceIte]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ u),
          Function.update_self, pow_succ', mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    · simp [hdeg]

private lemma dpPartial_dpProdDivPow_linPart {F : Type*} [CommRing F] {m : ℕ}
    (y : Fin m → DPSeries F m) (u : Fin m) (α : Fin m → ℕ) :
    dpPartial u (dpProdDivPow (fun i => linPart (y i)) α) =
      fun β => ∑ i : Fin m,
        if α i = 0 then 0
        else y i (dpUnitVec u) * dpProdDivPow (fun r => linPart (y r)) (Function.update α i (α i - 1)) β := by
  unfold dpProdDivPow
  have hgen : ∀ (L : List (Fin m)), L.Nodup →
      dpPartial u (L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (linPart (y i)) (α i))) dpSeriesOne) =
      fun β => ∑ i ∈ L.toFinset,
        if α i = 0 then 0
        else y i (dpUnitVec u) *
          (L.foldl (fun acc r => dpSeriesMul acc (dpSeriesDivPow (linPart (y r))
            (Function.update α i (α i - 1) r))) dpSeriesOne) β := by
    intro L; induction L using List.reverseRecOn with
    | nil =>
      intro _; ext β; simp [p23_dpPartial_one]
    | append_singleton L i ih =>
      intro hnd
      have hndL : L.Nodup := (List.nodup_append.mp hnd).1
      have hnot : i ∉ L := fun h => (List.nodup_append.mp hnd).2.2 i h i List.mem_cons_self rfl
      have hset : (L ++ [i]).toFinset = insert i L.toFinset := by ext x; simp
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, dpPartial_mul,
          ih hndL, dpPartial_dpSeriesDivPow_linPart]
      ext β
      rw [hset, Finset.sum_insert (by simpa using hnot)]
      have hleft : dpSeriesMul (fun γ => ∑ r ∈ L.toFinset,
          if α r = 0 then 0
          else y r (dpUnitVec u) *
            (L.foldl (fun acc s => dpSeriesMul acc (dpSeriesDivPow (linPart (y s))
              (Function.update α r (α r - 1) s))) dpSeriesOne) γ)
          (dpSeriesDivPow (linPart (y i)) (α i)) β =
          ∑ r ∈ L.toFinset,
            if α r = 0 then 0
            else y r (dpUnitVec u) *
              ((L ++ [i]).foldl (fun acc s => dpSeriesMul acc (dpSeriesDivPow (linPart (y s))
                (Function.update α r (α r - 1) s))) dpSeriesOne) β := by
        have hfn : (fun γ => ∑ r ∈ L.toFinset,
            if α r = 0 then 0
            else y r (dpUnitVec u) *
              (L.foldl (fun acc s => dpSeriesMul acc (dpSeriesDivPow (linPart (y s))
                (Function.update α r (α r - 1) s))) dpSeriesOne) γ) =
            ∑ r ∈ L.toFinset, (if α r = 0 then (0 : DPSeries F m)
              else fun γ => y r (dpUnitVec u) *
                (L.foldl (fun acc s => dpSeriesMul acc (dpSeriesDivPow (linPart (y s))
                  (Function.update α r (α r - 1) s))) dpSeriesOne) γ) := by
          ext γ; simp only [Finset.sum_apply]; refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs <;> rfl
        rw [hfn, dpSeriesMul_sum_left, Finset.sum_apply]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hri : i ≠ r := fun h => hnot (h ▸ List.mem_toFinset.mp hr)
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Function.update_of_ne hri]
        split_ifs
        · simp [dpSeriesMul_zero_l]
        · rw [dpSeriesMul_smul_left]
      have hright : dpSeriesMul
          (L.foldl (fun acc r => dpSeriesMul acc (dpSeriesDivPow (linPart (y r)) (α r))) dpSeriesOne)
          (if α i = 0 then 0 else fun γ => y i (dpUnitVec u) * dpSeriesDivPow (linPart (y i)) (α i - 1) γ) β =
          if α i = 0 then 0
          else y i (dpUnitVec u) *
            ((L ++ [i]).foldl (fun acc s => dpSeriesMul acc (dpSeriesDivPow (linPart (y s))
              (Function.update α i (α i - 1) s))) dpSeriesOne) β := by
        have hL_eq : L.foldl (fun acc s => dpSeriesMul acc (dpSeriesDivPow (linPart (y s))
            (Function.update α i (α i - 1) s))) dpSeriesOne =
            L.foldl (fun acc s => dpSeriesMul acc (dpSeriesDivPow (linPart (y s)) (α s))) dpSeriesOne := by
          have hcong : ∀ (M : List (Fin m)), i ∉ M → ∀ init,
              M.foldl (fun acc s => dpSeriesMul acc (dpSeriesDivPow (linPart (y s))
                (Function.update α i (α i - 1) s))) init =
              M.foldl (fun acc s => dpSeriesMul acc (dpSeriesDivPow (linPart (y s)) (α s))) init := by
            intro M; induction M with
            | nil => intro _ _; rfl
            | cons s rest ihM =>
              intro hni init
              have hsi : s ≠ i := fun h => hni (h ▸ List.mem_cons_self)
              have hrest : i ∉ rest := fun h => hni (List.mem_cons_of_mem _ h)
              simp only [List.foldl_cons, Function.update_of_ne hsi]
              exact ihM hrest _
          exact hcong L hnot dpSeriesOne
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, hL_eq, Function.update_self]
        split_ifs
        · simp [dpSeriesMul_zero_r]
        · rw [dpSeriesMul_smul_right]
      rw [Pi.add_apply, hleft, hright, add_comm]
  have h := hgen (List.finRange m) (List.nodup_finRange m)
  have huniv : (List.finRange m).toFinset = Finset.univ := by ext x; simp
  rw [huniv] at h
  exact h

private lemma dpApply_homog_eq_linPart {F : Type*} [CommRing F] {m : ℕ}
    (y : Fin m → DPSeries F m) {d : ℕ} {h : DPSeries F m} (hh : InFiltration d h)
    {β : Fin m → ℕ} (hβ : dpTotalDeg β = d) :
    dpApply y h β = dpApply (fun i => linPart (y i)) h β := by
  unfold dpApply
  refine Finset.sum_congr rfl fun α hα => ?_
  have hle : dpTotalDeg α ≤ d := by rw [← hβ]; exact (Finset.mem_filter.mp hα).2
  by_cases hlt : dpTotalDeg α < d
  · rw [hh α hlt, zero_mul, zero_mul]
  · have heq : dpTotalDeg β = dpTotalDeg α := by omega
    rw [dpProdDivPow_eq_linPart_at_deg y heq]

private lemma dpApply_homog_injective {F : Type*} [Field F] {m : ℕ}
    (y : Fin m → DPSeries F m) (hdet : IsUnit (linearMatrix y).det) :
    ∀ (d : ℕ) (h : DPSeries F m), InFiltration d h →
      (∀ β, dpTotalDeg β = d → dpApply y h β = 0) →
      ∀ α, dpTotalDeg α = d → h α = 0 := by
  -- Invertibility of linearMatrix y
  let M : Matrix (Fin m) (Fin m) F := linearMatrix y
  have hM_mul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  intro d
  induction d with
  | zero =>
    intro h _ hzero α hα
    have hα0 : α = 0 := dpTotalDeg_eq_zero_iff.mp hα
    subst hα0
    have h0 := hzero 0 dpTotalDeg_zero
    unfold dpApply at h0
    rw [dpTotalDeg_zero, Finset.sum_eq_single (0 : Fin m → ℕ)] at h0
    · simpa [dpProdDivPow_zero, dpSeriesOne] using h0
    · intro β hβ hβ0
      have hle : dpTotalDeg β ≤ 0 := (Finset.mem_filter.mp hβ).2
      exact absurd (dpTotalDeg_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)) hβ0
    · intro hn
      have hmem : (0 : Fin m → ℕ) ∈ dpBoxDeg m 0 := by
        rw [dpBoxDeg, Finset.mem_filter]
        exact ⟨Fintype.mem_piFinset.mpr fun _ => Finset.mem_range.mpr Nat.one_pos, by rw [dpTotalDeg_zero]⟩
      exact absurd hmem hn
  | succ d ih =>
    intro h hh hzero
    -- For each u, g_u := ∑ i, M i u • ∂_i h vanishes under dpApply (linPart y) at degree d!
    have hg_zero : ∀ (u : Fin m) (α' : Fin m → ℕ), dpTotalDeg α' = d →
        (∑ i : Fin m, M i u * dpPartial i h α') = 0 := by
      intro u
      let g : DPSeries F m := fun α' => ∑ i : Fin m, M i u * dpPartial i h α'
      have hg_filt : InFiltration d g := by
        intro α' hα'
        apply Finset.sum_eq_zero; intro i _
        have hdi : dpPartial i h α' = 0 := hh _ (by rw [dpTotalDeg_update_succ]; omega)
        rw [hdi, mul_zero]
      apply ih g hg_filt
      intro γ hγ
      rw [dpApply_homog_eq_linPart y hg_filt hγ]
      have hpart0 : dpPartial u (dpApply (fun r => linPart (y r)) h) γ = 0 := by
        unfold dpPartial
        have hdeg1 : dpTotalDeg (Function.update γ u (γ u + 1)) = d + 1 := by
          rw [dpTotalDeg_update_succ, hγ]
        rw [← dpApply_homog_eq_linPart y hh hdeg1]
        exact hzero _ hdeg1
      rw [← hpart0]
      -- Show dpApply (linPart y) g γ = dpPartial u (dpApply (linPart y) h) γ
      have hbox_eq : ∀ α' ∈ dpBoxDeg m d,
          (dpTotalDeg α' = d →
            g α' * dpProdDivPow (fun r => linPart (y r)) α' γ =
            ∑ i : Fin m, h (Function.update α' i (α' i + 1)) *
              (M i u * dpProdDivPow (fun r => linPart (y r)) α' γ)) := by
        intro α' _ _
        simp only [g, dpPartial, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => by ring
      -- Expand LHS
      unfold dpApply
      rw [hγ]
      have hlhs : (∑ α' ∈ dpBoxDeg m d, g α' * dpProdDivPow (fun r => linPart (y r)) α' γ) =
          ∑ α' ∈ dpBoxDeg m d, ∑ i : Fin m,
            if dpTotalDeg α' = d then
              h (Function.update α' i (α' i + 1)) * (M i u * dpProdDivPow (fun r => linPart (y r)) α' γ)
            else 0 := by
        refine Finset.sum_congr rfl fun α' hα' => ?_
        have hle : dpTotalDeg α' ≤ d := (Finset.mem_filter.mp hα').2
        by_cases heq : dpTotalDeg α' = d
        · simp only [heq, ↓reduceIte]; exact hbox_eq α' hα' heq
        · have hlt : dpTotalDeg α' < d := by omega
          rw [hg_filt α' hlt, zero_mul]
          symm; apply Finset.sum_eq_zero; intro i _; simp [heq]
      rw [hlhs]
      -- Expand RHS = dpPartial u (dpApply (linPart y) h) γ
      unfold dpPartial
      dsimp only
      rw [dpTotalDeg_update_succ, hγ]
      have hrhs : (∑ α ∈ dpBoxDeg m (d + 1),
            h α * dpProdDivPow (fun r => linPart (y r)) α (Function.update γ u (γ u + 1))) =
          ∑ α ∈ dpBoxDeg m (d + 1), ∑ i : Fin m,
            if dpTotalDeg α = d + 1 ∧ α i ≠ 0 then
              h α * (M i u * dpProdDivPow (fun r => linPart (y r)) (Function.update α i (α i - 1)) γ)
            else 0 := by
        refine Finset.sum_congr rfl fun α hα => ?_
        have hle : dpTotalDeg α ≤ d + 1 := (Finset.mem_filter.mp hα).2
        by_cases heq : dpTotalDeg α = d + 1
        · have hpu := congrFun (dpPartial_dpProdDivPow_linPart y u α) γ
          show h α * dpPartial u (dpProdDivPow (fun r => linPart (y r)) α) γ = _
          rw [hpu, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hai : α i = 0 <;> simp [heq, hai, M, linearMatrix]
        · have hlt : dpTotalDeg α < d + 1 := by omega
          rw [hh α hlt, zero_mul]
          symm; apply Finset.sum_eq_zero; intro i _; simp [heq]
      rw [hrhs, Finset.sum_comm, Finset.sum_comm (s := dpBoxDeg m (d + 1))]
      refine Finset.sum_congr rfl fun i _ => ?_
      -- Bijection α' ↔ Function.update α' i (α' i + 1)
      let S1 := (dpBoxDeg m d).filter fun α' => dpTotalDeg α' = d
      let S2 := (dpBoxDeg m (d + 1)).filter fun α => dpTotalDeg α = d + 1 ∧ α i ≠ 0
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun α' _ => Function.update α' i (α' i + 1)) ?_ ?_ ?_ ?_
      · intro α' hα'
        have hdeg' : dpTotalDeg α' = d := (Finset.mem_filter.mp hα').2
        rw [Finset.mem_filter]
        refine ⟨?_, by rw [dpTotalDeg_update_succ, hdeg'], by simp⟩
        rw [dpBoxDeg, Finset.mem_filter]
        refine ⟨Fintype.mem_piFinset.mpr fun r => Finset.mem_range.mpr ?_, by rw [dpTotalDeg_update_succ, hdeg']⟩
        have hrle : α' r ≤ d := by
          rw [← hdeg']; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
        by_cases hri : r = i
        · subst hri; simp; omega
        · simp [Function.update_of_ne hri]; omega
      · intro α₁ _ α₂ _ heq
        ext r
        have hr := congrFun heq r
        by_cases hri : r = i
        · subst hri; simp only [Function.update_self] at hr; omega
        · simpa [Function.update_of_ne hri] using hr
      · intro α hα
        rcases Finset.mem_filter.mp hα with ⟨_, hdeg, hai⟩
        let α' := Function.update α i (α i - 1)
        have hback : Function.update α' i (α' i + 1) = α := by
          ext r; by_cases hri : r = i
          · subst hri; simp only [α', Function.update_self]; omega
          · simp [α', Function.update_of_ne hri]
        have hdeg' : dpTotalDeg α' = d := by
          have := dpTotalDeg_update_succ α' i
          rw [hback, hdeg] at this; omega
        refine ⟨α', Finset.mem_filter.mpr ⟨?_, hdeg'⟩, hback⟩
        rw [dpBoxDeg, Finset.mem_filter]
        refine ⟨Fintype.mem_piFinset.mpr fun r => Finset.mem_range.mpr ?_, le_of_eq hdeg'⟩
        have hrle : α' r ≤ d := by
          rw [← hdeg']; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
        omega
      · intro α' _
        have hback : Function.update (Function.update α' i (α' i + 1)) i
            (Function.update α' i (α' i + 1) i - 1) = α' := by
          ext r; by_cases hri : r = i
          · subst hri; simp
          · simp [Function.update_of_ne hri]
        rw [hback]
    -- Invert M to get dpPartial r h α' = 0 for all r, dpTotalDeg α' = d
    intro α hα
    rcases exists_update_succ_of_pos (by omega : 0 < dpTotalDeg α) with ⟨r, α', hdeg', hαeq⟩
    have hdegd : dpTotalDeg α' = d := by omega
    have hinv : dpPartial r h α' = 0 := by
      have h1 : (∑ u : Fin m, M⁻¹ u r * (∑ i : Fin m, M i u * dpPartial i h α')) = 0 :=
        Finset.sum_eq_zero fun u _ => by rw [hg_zero u α' hdegd, mul_zero]
      have h2 : (∑ u : Fin m, M⁻¹ u r * (∑ i : Fin m, M i u * dpPartial i h α')) =
          ∑ i : Fin m, (∑ u : Fin m, M i u * M⁻¹ u r) * dpPartial i h α' := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => by ring
      rw [h2] at h1
      have h3 : ∀ i : Fin m, (∑ u : Fin m, M i u * M⁻¹ u r) = if i = r then 1 else 0 := fun i => by
        have := congrFun (congrFun hM_mul i) r
        simpa [Matrix.mul_apply, Matrix.one_apply] using this
      simp_rw [h3] at h1
      simpa using h1
    rw [hαeq]
    exact hinv

/-! ### Degree-`< k` Congruence and Degree-`k` Difference Formula for `dpApply` -/

private lemma dpSeriesDivPow_congr_lt {F : Type*} [CommRing F] {m : ℕ}
    {f₁ f₂ : DPSeries F m} {k : ℕ} (h : ∀ α, dpTotalDeg α < k → f₁ α = f₂ α)
    (a : ℕ) {γ : Fin m → ℕ} (hγ : dpTotalDeg γ < k) :
    dpSeriesDivPow f₁ a γ = dpSeriesDivPow f₂ a γ := by
  unfold dpSeriesDivPow
  set L := (boxList γ).filter fun α => decide (α ≠ 0)
  have hL : ∀ α ∈ L, f₁ α = f₂ α := fun α hα =>
    h α (lt_of_le_of_lt (dpTotalDeg_le_of_le ((mem_boxList γ α).mp (List.mem_filter.mp hα).1)) hγ)
  have hfold : ∀ (M : List (Fin m → ℕ)), (∀ α ∈ M, f₁ α = f₂ α) → ∀ init,
      M.foldl (fun acc α => dpCauchyMul acc (dpMonoDivPowSeq (f₁ α) α)) init =
      M.foldl (fun acc α => dpCauchyMul acc (dpMonoDivPowSeq (f₂ α) α)) init := by
    intro M; induction M with
    | nil => intro _ _; rfl
    | cons α rest ih =>
      intro hM init
      simp only [List.foldl_cons, hM α List.mem_cons_self]
      exact ih (fun x hx => hM x (List.mem_cons_of_mem _ hx)) _
  rw [hfold L hL]

private lemma dpProdDivPow_congr_lt {F : Type*} [CommRing F] {m : ℕ}
    {y₁ y₂ : Fin m → DPSeries F m} {k : ℕ}
    (h : ∀ r α, dpTotalDeg α < k → y₁ r α = y₂ r α)
    (α : Fin m → ℕ) {γ : Fin m → ℕ} (hγ : dpTotalDeg γ < k) :
    dpProdDivPow y₁ α γ = dpProdDivPow y₂ α γ := by
  unfold dpProdDivPow
  have hgen : ∀ (L : List (Fin m)) (β : Fin m → ℕ), dpTotalDeg β < k →
      (L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y₁ i) (α i))) dpSeriesOne) β =
      (L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y₂ i) (α i))) dpSeriesOne) β := by
    intro L; induction L using List.reverseRecOn with
    | nil => intro _ _; rfl
    | append_singleton L i ih =>
      intro β hβ
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
      show ∑ δ ∈ dpBoxLe β, _ = ∑ δ ∈ dpBoxLe β, _
      refine Finset.sum_congr rfl fun δ hδ => ?_
      have hle := mem_dpBoxLe.mp hδ
      have h1 : dpTotalDeg δ < k := lt_of_le_of_lt (dpTotalDeg_le_of_le hle) hβ
      have h2 : dpTotalDeg (fun r => β r - δ r) < k :=
        lt_of_le_of_lt (by have := dpTotalDeg_sub_add hle; omega) hβ
      rw [ih δ h1, dpSeriesDivPow_congr_lt (h i) (α i) h2]
  exact hgen (List.finRange m) γ hγ

private lemma dpApply_congr_lt {F : Type*} [CommRing F] {m : ℕ}
    {y₁ y₂ : Fin m → DPSeries F m} {k : ℕ}
    (h : ∀ r α, dpTotalDeg α < k → y₁ r α = y₂ r α)
    (f : DPSeries F m) {γ : Fin m → ℕ} (hγ : dpTotalDeg γ < k) :
    dpApply y₁ f γ = dpApply y₂ f γ := by
  unfold dpApply
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [dpProdDivPow_congr_lt h α hγ]

private lemma dpSeriesDivPow_congr_eq_of_ge_two {F : Type*} [CommRing F] {m : ℕ}
    {f₁ f₂ : DPSeries F m} {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ α, dpTotalDeg α < k → f₁ α = f₂ α)
    {a : ℕ} (ha : 2 ≤ a) {γ : Fin m → ℕ} (hγ : dpTotalDeg γ = k) :
    dpSeriesDivPow f₁ a γ = dpSeriesDivPow f₂ a γ := by
  unfold dpSeriesDivPow
  set L := (boxList γ).filter fun α => decide (α ≠ 0)
  have hne : ∀ α ∈ L, α ≠ 0 := fun α hα => of_decide_eq_true (List.mem_filter.mp hα).2
  have hleL : ∀ α ∈ L, dpTotalDeg α ≤ k := fun α hα =>
    hγ ▸ dpTotalDeg_le_of_le ((mem_boxList γ α).mp (List.mem_filter.mp hα).1)
  have hgen : ∀ (M : List (Fin m → ℕ)), (∀ α ∈ M, α ≠ 0) → (∀ α ∈ M, dpTotalDeg α ≤ k) →
      let A := M.foldl (fun acc α => dpCauchyMul acc (dpMonoDivPowSeq (f₁ α) α)) dpCauchyOne
      let B := M.foldl (fun acc α => dpCauchyMul acc (dpMonoDivPowSeq (f₂ α) α)) dpCauchyOne
      (∀ r β, dpTotalDeg β < k → A r β = B r β) ∧
      (∀ r, 2 ≤ r → ∀ β, dpTotalDeg β = k → A r β = B r β) := by
    intro M; induction M using List.reverseRecOn with
    | nil => intro _ _; exact ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩
    | append_singleton M α ih =>
      intro hneM hleM
      have hneM' : ∀ x ∈ M, x ≠ 0 := fun x hx => hneM x (List.mem_append_left _ hx)
      have hleM' : ∀ x ∈ M, dpTotalDeg x ≤ k := fun x hx => hleM x (List.mem_append_left _ hx)
      have hαne : α ≠ 0 := hneM α (List.mem_append_right _ List.mem_cons_self)
      have hαle : dpTotalDeg α ≤ k := hleM α (List.mem_append_right _ List.mem_cons_self)
      rcases ih hneM' hleM' with ⟨hIlt, hIeq⟩
      have hAfilt := (dpFoldl_deg_and_linPart f₁ M hneM').1
      have hBfilt := (dpFoldl_deg_and_linPart f₂ M hneM').1
      dsimp only
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
      set A := M.foldl (fun acc x => dpCauchyMul acc (dpMonoDivPowSeq (f₁ x) x)) dpCauchyOne
      set B := M.foldl (fun acc x => dpCauchyMul acc (dpMonoDivPowSeq (f₂ x) x)) dpCauchyOne
      by_cases hαlt : dpTotalDeg α < k
      · have hfeq : f₁ α = f₂ α := h α hαlt
        rw [hfeq]
        constructor
        · intro r β hβ; unfold dpCauchyMul; simp only [Finset.sum_apply]
          refine Finset.sum_congr rfl fun c _ => ?_
          unfold dpSeriesMul; refine Finset.sum_congr rfl fun δ hδ => ?_
          rw [hIlt c δ (lt_of_le_of_lt (dpTotalDeg_le_of_le (mem_dpBoxLe.mp hδ)) hβ)]
        · intro r hr β hβ; unfold dpCauchyMul; simp only [Finset.sum_apply]
          refine Finset.sum_congr rfl fun c hc => ?_
          rw [Finset.mem_range] at hc
          unfold dpSeriesMul; refine Finset.sum_congr rfl fun δ hδ => ?_
          have hle := mem_dpBoxLe.mp hδ
          have htot := dpTotalDeg_sub_add hle
          by_cases hδlt : dpTotalDeg δ < k
          · rw [hIlt c δ hδlt]
          · have hδeq : dpTotalDeg δ = k := by omega
            by_cases hcr : c = r
            · subst hcr; rw [hIeq c hr δ hδeq]
            · have hsub0 : (fun i => β i - δ i) = 0 := dpTotalDeg_eq_zero_iff.mp (by omega)
              have hne_z : (fun i => β i - δ i) ≠ fun i => (r - c) * α i := by
                intro heq; rw [hsub0] at heq
                have h0 := congrArg dpTotalDeg heq
                rw [dpTotalDeg_zero, dpTotalDeg_nsmul] at h0
                have hαpos : 0 < dpTotalDeg α := by
                  by_contra h0'; exact hαne (dpTotalDeg_eq_zero_iff.mp (by omega))
                have : 0 < (r - c) * dpTotalDeg α := Nat.mul_pos (by omega) hαpos
                omega
              simp [dpMonoDivPowSeq, hne_z]
      · have hαeq : dpTotalDeg α = k := by omega
        constructor
        · intro r β hβ; unfold dpCauchyMul; simp only [Finset.sum_apply]
          rw [Finset.sum_eq_single r, Finset.sum_eq_single r]
          · simp [dpMonoDivPowSeq_zero_eval, dpSeriesMul_one_right, hIlt r β hβ]
          · intro c hc hcr; rw [Finset.mem_range] at hc
            have hmul : InFiltration (c + (r - c) * dpTotalDeg α)
                (dpSeriesMul (B c) (dpMonoDivPowSeq (f₂ α) α (r - c))) :=
              p23_dpSeriesMul_inFiltration (hBfilt c) (fun δ hδ => by
                unfold dpMonoDivPowSeq
                have hne' : δ ≠ fun i => (r - c) * α i := fun h0 => by
                  rw [h0, dpTotalDeg_nsmul] at hδ; omega
                simp [hne'])
            apply hmul β
            have : 1 * k ≤ (r - c) * k := Nat.mul_le_mul_right k (by omega)
            rw [hαeq]; omega
          · intro hr; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hr
          · intro c hc hcr; rw [Finset.mem_range] at hc
            have hmul : InFiltration (c + (r - c) * dpTotalDeg α)
                (dpSeriesMul (A c) (dpMonoDivPowSeq (f₁ α) α (r - c))) :=
              p23_dpSeriesMul_inFiltration (hAfilt c) (fun δ hδ => by
                unfold dpMonoDivPowSeq
                have hne' : δ ≠ fun i => (r - c) * α i := fun h0 => by
                  rw [h0, dpTotalDeg_nsmul] at hδ; omega
                simp [hne'])
            apply hmul β
            have : 1 * k ≤ (r - c) * k := Nat.mul_le_mul_right k (by omega)
            rw [hαeq]; omega
          · intro hr; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hr
        · intro r hr β hβ; unfold dpCauchyMul; simp only [Finset.sum_apply]
          rw [Finset.sum_eq_single r, Finset.sum_eq_single r]
          · simp [dpMonoDivPowSeq_zero_eval, dpSeriesMul_one_right, hIeq r hr β hβ]
          · intro c hc hcr; rw [Finset.mem_range] at hc
            have hmul : InFiltration (c + (r - c) * dpTotalDeg α)
                (dpSeriesMul (B c) (dpMonoDivPowSeq (f₂ α) α (r - c))) :=
              p23_dpSeriesMul_inFiltration (hBfilt c) (fun δ hδ => by
                unfold dpMonoDivPowSeq
                have hne' : δ ≠ fun i => (r - c) * α i := fun h0 => by
                  rw [h0, dpTotalDeg_nsmul] at hδ; omega
                simp [hne'])
            apply hmul β
            rw [hαeq]
            by_cases hc0 : c = 0
            · subst hc0; rw [Nat.sub_zero]; have : 2 * k ≤ r * k := Nat.mul_le_mul_right k hr; omega
            · have : 1 * k ≤ (r - c) * k := Nat.mul_le_mul_right k (by omega); omega
          · intro hr'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hr'
          · intro c hc hcr; rw [Finset.mem_range] at hc
            have hmul : InFiltration (c + (r - c) * dpTotalDeg α)
                (dpSeriesMul (A c) (dpMonoDivPowSeq (f₁ α) α (r - c))) :=
              p23_dpSeriesMul_inFiltration (hAfilt c) (fun δ hδ => by
                unfold dpMonoDivPowSeq
                have hne' : δ ≠ fun i => (r - c) * α i := fun h0 => by
                  rw [h0, dpTotalDeg_nsmul] at hδ; omega
                simp [hne'])
            apply hmul β
            rw [hαeq]
            by_cases hc0 : c = 0
            · subst hc0; rw [Nat.sub_zero]; have : 2 * k ≤ r * k := Nat.mul_le_mul_right k hr; omega
            · have : 1 * k ≤ (r - c) * k := Nat.mul_le_mul_right k (by omega); omega
          · intro hr'; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hr'
  exact (hgen L hne hleL).2 a ha γ hγ

private lemma dpProdDivPow_congr_eq_of_deg_ge_two {F : Type*} [CommRing F] {m : ℕ}
    {y₁ y₂ : Fin m → DPSeries F m} {k : ℕ} (hk : 1 ≤ k)
    (h : ∀ r α, dpTotalDeg α < k → y₁ r α = y₂ r α)
    {α : Fin m → ℕ} (hα : 2 ≤ dpTotalDeg α) {γ : Fin m → ℕ} (hγ : dpTotalDeg γ = k) :
    dpProdDivPow y₁ α γ = dpProdDivPow y₂ α γ := by
  unfold dpProdDivPow
  have hgen : ∀ (L : List (Fin m)), L.Nodup →
      let P := L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y₁ i) (α i))) dpSeriesOne
      let Q := L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y₂ i) (α i))) dpSeriesOne
      InFiltration (∑ i ∈ L.toFinset, α i) P ∧
      InFiltration (∑ i ∈ L.toFinset, α i) Q ∧
      (∀ β, dpTotalDeg β < k → P β = Q β) ∧
      (2 ≤ ∑ i ∈ L.toFinset, α i → ∀ β, dpTotalDeg β = k → P β = Q β) := by
    intro L; induction L using List.reverseRecOn with
    | nil =>
      intro _; refine ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ => rfl, fun h => by simp at h⟩
    | append_singleton L i ih =>
      intro hnd
      have hndL : L.Nodup := (List.nodup_append.mp hnd).1
      have hnot : i ∉ L := fun h => (List.nodup_append.mp hnd).2.2 i h i List.mem_cons_self rfl
      rcases ih hndL with ⟨hPf, hQf, hIlt, hIeq⟩
      dsimp only
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_append, List.foldl_cons, List.foldl_nil]
      set P := L.foldl (fun acc r => dpSeriesMul acc (dpSeriesDivPow (y₁ r) (α r))) dpSeriesOne
      set Q := L.foldl (fun acc r => dpSeriesMul acc (dpSeriesDivPow (y₂ r) (α r))) dpSeriesOne
      have hset : (L ++ [i]).toFinset = insert i L.toFinset := by ext x; simp
      rw [hset, Finset.sum_insert (by simpa using hnot), add_comm]
      refine ⟨p23_dpSeriesMul_inFiltration hPf (dpSeriesDivPow_inFiltration (y₁ i) (α i)),
              p23_dpSeriesMul_inFiltration hQf (dpSeriesDivPow_inFiltration (y₂ i) (α i)), ?_, ?_⟩
      · intro β hβ; unfold dpSeriesMul
        refine Finset.sum_congr rfl fun δ hδ => ?_
        have hle := mem_dpBoxLe.mp hδ
        have h1 : dpTotalDeg δ < k := lt_of_le_of_lt (dpTotalDeg_le_of_le hle) hβ
        have h2 : dpTotalDeg (fun r => β r - δ r) < k :=
          lt_of_le_of_lt (by have := dpTotalDeg_sub_add hle; omega) hβ
        rw [hIlt δ h1, dpSeriesDivPow_congr_lt (h i) (α i) h2]
      · intro hsum β hβ; unfold dpSeriesMul
        refine Finset.sum_congr rfl fun δ hδ => ?_
        have hle := mem_dpBoxLe.mp hδ
        have htot := dpTotalDeg_sub_add hle
        by_cases hδlt : dpTotalDeg δ < k
        · by_cases hsublt : dpTotalDeg (fun r => β r - δ r) < k
          · rw [hIlt δ hδlt, dpSeriesDivPow_congr_lt (h i) (α i) hsublt]
          · have hsubeq : dpTotalDeg (fun r => β r - δ r) = k := by omega
            have hδ0 : dpTotalDeg δ = 0 := by omega
            by_cases hS0 : (∑ r ∈ L.toFinset, α r) = 0
            · have hai : 2 ≤ α i := by omega
              rw [hIlt δ hδlt, dpSeriesDivPow_congr_eq_of_ge_two hk (h i) hai hsubeq]
            · rw [hPf δ (by omega), hQf δ (by omega)]; simp
        · have hδeq : dpTotalDeg δ = k := by omega
          have hsub0 : dpTotalDeg (fun r => β r - δ r) = 0 := by omega
          by_cases hai0 : α i = 0
          · have hS2 : 2 ≤ ∑ r ∈ L.toFinset, α r := by omega
            rw [hIeq hS2 δ hδeq, hai0, dpSeriesDivPow_zero, dpSeriesDivPow_zero]
          · rw [dpSeriesDivPow_inFiltration (y₁ i) (α i) _ (by omega),
                dpSeriesDivPow_inFiltration (y₂ i) (α i) _ (by omega)]; simp
  have h := (hgen (List.finRange m) (List.nodup_finRange m)).2.2.2
  have huniv : (List.finRange m).toFinset = Finset.univ := by ext x; simp
  rw [huniv] at h
  exact h hα γ hγ

private lemma dpApply_sub_at_deg {F : Type*} [CommRing F] {m : ℕ}
    {y₁ y₂ : Fin m → DPSeries F m} (hy₁ : ∀ r, InMaxIdeal (y₁ r)) (hy₂ : ∀ r, InMaxIdeal (y₂ r))
    {k : ℕ} (hk : 1 ≤ k) (h : ∀ r α, dpTotalDeg α < k → y₁ r α = y₂ r α)
    (f : DPSeries F m) {γ : Fin m → ℕ} (hγ : dpTotalDeg γ = k) :
    dpApply y₁ f γ - dpApply y₂ f γ =
      ∑ r : Fin m, f (dpUnitVec r) * (y₁ r γ - y₂ r γ) := by
  unfold dpApply
  rw [← Finset.sum_sub_distrib]
  have hterm : ∀ α ∈ dpBoxDeg m (dpTotalDeg γ),
      f α * dpProdDivPow y₁ α γ - f α * dpProdDivPow y₂ α γ =
      if dpTotalDeg α = 1 then f α * (dpProdDivPow y₁ α γ - dpProdDivPow y₂ α γ) else 0 := by
    intro α _
    by_cases h0 : dpTotalDeg α = 0
    · have hα0 := dpTotalDeg_eq_zero_iff.mp h0; subst hα0
      simp [dpProdDivPow_zero]
    · by_cases h1 : dpTotalDeg α = 1
      · simp only [h1, ↓reduceIte]; ring
      · have h2 : 2 ≤ dpTotalDeg α := by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h h1), dpProdDivPow_congr_eq_of_deg_ge_two hk h h2 hγ, sub_self]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun r _ => dpUnitVec r) ?_ ?_ ?_ ?_
  · intro r _
    rw [Finset.mem_filter, dpBoxDeg, Finset.mem_filter]
    refine ⟨⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_,
      by rw [dpTotalDeg_unitVec, hγ]; exact hk⟩, dpTotalDeg_unitVec r⟩
    by_cases hir : i = r
    · subst hir; simp [dpUnitVec]; omega
    · simp [dpUnitVec, Function.update_of_ne hir]
  · intro r₁ _ r₂ _ heq
    by_contra hne
    have := congrFun heq r₁; simp [dpUnitVec, Function.update_of_ne hne] at this
  · intro α hα
    rcases dpTotalDeg_eq_one_iff.mp (Finset.mem_filter.mp hα).2 with ⟨r, rfl⟩
    exact ⟨r, Finset.mem_univ r, rfl⟩
  · intro r _
    rw [dpProdDivPow_unitVec hy₁ r, dpProdDivPow_unitVec hy₂ r]

/-! ### Top-Degree Action of a Transitive Derivation -/

private lemma dpDerivApply_filtration_top {F : Type*} [CommRing F] {m : ℕ}
    (D : DPDeriv F m) (j : Fin m) (hD0 : ∀ a, D a 0 = if a = j then 1 else 0)
    {k : ℕ} (hk : 1 ≤ k) {h : DPSeries F m} (hh : InFiltration k h)
    {β : Fin m → ℕ} (hβ : dpTotalDeg β = k - 1) :
    dpDerivApply D h β = h (Function.update β j (β j + 1)) := by
  unfold dpDerivApply
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · unfold dpSeriesMul
    rw [Finset.sum_eq_single (0 : Fin m → ℕ)]
    · simp [hD0 j, dpPartial]
    · intro δ hδ hδ0
      have hle := mem_dpBoxLe.mp hδ
      have htot := dpTotalDeg_sub_add hle
      have hδpos : 0 < dpTotalDeg δ := by
        by_contra h0; exact hδ0 (dpTotalDeg_eq_zero_iff.mp (by omega))
      have hlt : dpTotalDeg (Function.update (fun i => β i - δ i) j ((β j - δ j) + 1)) < k := by
        rw [dpTotalDeg_update_succ]; omega
      have h0 : dpPartial j h (fun i => β i - δ i) = 0 := hh _ hlt
      rw [h0, mul_zero, zero_mul]
    · intro hn; exact absurd (mem_dpBoxLe.mpr fun _ => Nat.zero_le _) hn
  · intro a _ haj
    unfold dpSeriesMul
    apply Finset.sum_eq_zero; intro δ hδ
    by_cases hδ0 : δ = 0
    · subst hδ0; simp [hD0 a, haj]
    · have hle := mem_dpBoxLe.mp hδ
      have htot := dpTotalDeg_sub_add hle
      have hδpos : 0 < dpTotalDeg δ := by
        by_contra h0; exact hδ0 (dpTotalDeg_eq_zero_iff.mp (by omega))
      have hlt : dpTotalDeg (Function.update (fun i => β i - δ i) a ((β a - δ a) + 1)) < k := by
        rw [dpTotalDeg_update_succ]; omega
      have h0 : dpPartial a h (fun i => β i - δ i) = 0 := hh _ hlt
      rw [h0, mul_zero, zero_mul]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma dpDerivApply_inFiltration_pred {F : Type*} [CommRing F] {m : ℕ}
    (D : DPDeriv F m) {k : ℕ} (hk : 1 ≤ k) {h : DPSeries F m} (hh : InFiltration k h) :
    InFiltration (k - 1) (dpDerivApply D h) := by
  intro β hβ; unfold dpDerivApply
  rw [Finset.sum_apply]; apply Finset.sum_eq_zero; intro a _
  unfold dpSeriesMul; apply Finset.sum_eq_zero; intro δ hδ
  have hle := mem_dpBoxLe.mp hδ
  have htot := dpTotalDeg_sub_add hle
  have hlt : dpTotalDeg (Function.update (fun i => β i - δ i) a ((β a - δ a) + 1)) < k := by
    rw [dpTotalDeg_update_succ]; omega
  rw [show dpPartial a h (fun i => β i - δ i) = 0 from hh _ hlt, mul_zero, zero_mul]

private lemma dpDerivApply_sub {F : Type*} [CommRing F] {m : ℕ}
    (D : DPDeriv F m) (f g : DPSeries F m) :
    dpDerivApply D (f - g) = dpDerivApply D f - dpDerivApply D g := by
  unfold dpDerivApply
  ext α; simp only [Pi.sub_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [dpPartial_sub, dpSeriesMul_sub_right]; rfl

private lemma isTruncated_zero_above_maxDeg {F : Type*} [Zero F] {p m : ℕ} {n : Fin m → ℕ}
    {f : DPSeries F m} (hf : IsTruncated p n f) {γ : Fin m → ℕ}
    (hγ : dpMaxDeg p n < dpTotalDeg γ) : f γ = 0 := by
  by_contra hne
  have hall : ∀ i : Fin m, γ i ≤ p ^ n i - 1 := fun i =>
    Nat.le_sub_one_of_lt (hf γ hne i)
  have hle : dpTotalDeg γ ≤ dpMaxDeg p n :=
    Finset.sum_le_sum fun i _ => hall i
  omega

/-! ### Core Uniqueness Theorem and Proof of Proposition 2.3 -/

private lemma prop23_uniqueness {F : Type*} [Field F] {p r : ℕ} [CharP F p]
    (hp : Nat.Prime p) (hp3 : 3 < p) (hr : 0 < r)
    (n : Fin (2 * r) → ℕ) (hn : ∀ i, 0 < n i)
    (ω : Omega2 F (2 * r)) (hω : IsFirstKindForm p n ω)
    (y₁ y₁Inv y₂ y₂Inv : Fin (2 * r) → DPSeries F (2 * r))
    (hy₁ : InDPAutGroup p n y₁) (hy₁Inv : InDPAutGroup p n y₁Inv)
    (hy₂ : InDPAutGroup p n y₂) (hy₂Inv : InDPAutGroup p n y₂Inv)
    (h12 : dpComp y₁ y₁Inv = dpIdMap (2 * r))
    (h22 : dpComp y₂ y₂Inv = dpIdMap (2 * r))
    (hconj : ∀ D, InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p n ω)) D →
      dpConjDeriv y₁ y₁Inv D = dpConjDeriv y₂ y₂Inv D) :
    y₁ = y₂ := by
  have hTrans := transitivity_h1 hp hp3 hr n hn ω hω
  let M1Inv : Matrix (Fin (2 * r)) (Fin (2 * r)) F := linearMatrix y₁Inv
  have hM1Inv_mul : M1Inv⁻¹ * M1Inv = 1 := Matrix.nonsing_inv_mul M1Inv hy₁Inv.2.1
  have hind : ∀ k : ℕ, 1 ≤ k →
      (∀ i, InFiltration k (y₁Inv i - y₂Inv i)) ∧ (∀ i, InFiltration k (y₁ i - y₂ i)) := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _
      cases k with
      | zero =>
        constructor
        · intro i α hα
          have h0 : dpTotalDeg α = 0 := by omega
          have hα0 := dpTotalDeg_eq_zero_iff.mp h0
          subst hα0; show y₁Inv i 0 - y₂Inv i 0 = 0
          rw [(hy₁Inv.1 i).1 0 (by rw [dpTotalDeg_zero]; exact Nat.one_pos),
              (hy₂Inv.1 i).1 0 (by rw [dpTotalDeg_zero]; exact Nat.one_pos), sub_self]
        · intro i α hα
          have h0 : dpTotalDeg α = 0 := by omega
          have hα0 := dpTotalDeg_eq_zero_iff.mp h0
          subst hα0; show y₁ i 0 - y₂ i 0 = 0
          rw [(hy₁.1 i).1 0 (by rw [dpTotalDeg_zero]; exact Nat.one_pos),
              (hy₂.1 i).1 0 (by rw [dpTotalDeg_zero]; exact Nat.one_pos), sub_self]
      | succ k =>
        set m := k + 1
        have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.succ_ne_zero k)
        rcases ih hm with ⟨hInv_lt, hY_lt⟩
        have hY_eq : ∀ u α, dpTotalDeg α < m → y₁ u α = y₂ u α := fun u α hα =>
          sub_eq_zero.mp (hY_lt u α hα)
        -- Step 1: InFiltration (m + 1) (y₁Inv i - y₂Inv i)
        have hInv_next : ∀ i, InFiltration (m + 1) (y₁Inv i - y₂Inv i) := by
          intro i γ hγ
          by_cases hlt : dpTotalDeg γ < m
          · exact hInv_lt i γ hlt
          · have hdeg : dpTotalDeg γ = m := by omega
            rcases exists_update_succ_of_pos (by omega : 0 < dpTotalDeg γ) with ⟨j, β, hβdeg, hγeq⟩
            have hβm : dpTotalDeg β = m - 1 := by omega
            rcases hTrans j with ⟨Dj, hDj, hDj0⟩
            let h := y₁Inv i - y₂Inv i
            let g := dpDerivApply Dj h
            have hg_filt : InFiltration (m - 1) g := dpDerivApply_inFiltration_pred Dj hm (hInv_lt i)
            have hg_app0 : ∀ δ, dpTotalDeg δ = m - 1 → dpApply y₂ g δ = 0 := by
              intro δ hδ
              have hδlt : dpTotalDeg δ < m := by omega
              have hc := congrFun (congrFun (hconj Dj hDj) i) δ
              unfold dpConjDeriv at hc
              rw [dpApply_congr_lt hY_eq _ hδlt] at hc
              have : dpApply y₂ (dpDerivApply Dj (y₁Inv i)) δ -
                  dpApply y₂ (dpDerivApply Dj (y₂Inv i)) δ = 0 := sub_eq_zero.mpr hc
              rw [← Pi.sub_apply, ← dpApply_linear_sub, ← dpDerivApply_sub] at this
              exact this
            have hg0 := dpApply_homog_injective y₂ hy₂.2.1 (m - 1) g hg_filt hg_app0 β hβm
            have htop := dpDerivApply_filtration_top Dj j hDj0 hm (hInv_lt i) hβm
            rw [hγeq, ← htop]
            exact hg0
        -- Step 2: InFiltration (m + 1) (y₁ i - y₂ i)
        have hY_next : ∀ u, InFiltration (m + 1) (y₁ u - y₂ u) := by
          intro u γ hγ
          by_cases hlt : dpTotalDeg γ < m
          · exact hY_lt u γ hlt
          · have hdeg : dpTotalDeg γ = m := by omega
            have hlin_sys : ∀ i : Fin (2 * r),
                (∑ s : Fin (2 * r), M1Inv i s * (y₁ s γ - y₂ s γ)) = 0 := by
              intro i
              have hc1 := congrFun (congrFun h12 i) γ
              have hc2 := congrFun (congrFun h22 i) γ
              unfold dpComp at hc1 hc2
              have hsame : dpApply y₂ (y₂Inv i) γ = dpApply y₂ (y₁Inv i) γ := by
                unfold dpApply
                refine Finset.sum_congr rfl fun α hα => ?_
                have hαle : dpTotalDeg α ≤ m := by rw [← hdeg]; exact (Finset.mem_filter.mp hα).2
                have hαeq : y₁Inv i α = y₂Inv i α := sub_eq_zero.mp (hInv_next i α (by omega))
                rw [hαeq]
              have hdiff : dpApply y₁ (y₁Inv i) γ - dpApply y₂ (y₁Inv i) γ = 0 := by
                rw [← hsame, hc1, hc2, sub_self]
              rw [dpApply_sub_at_deg (fun s => (hy₁.1 s).1) (fun s => (hy₂.1 s).1) hm hY_eq _ hdeg] at hdiff
              exact hdiff
            have hmul : (∑ i : Fin (2 * r), M1Inv⁻¹ u i *
                (∑ s : Fin (2 * r), M1Inv i s * (y₁ s γ - y₂ s γ))) = 0 :=
              Finset.sum_eq_zero fun i _ => by rw [hlin_sys i, mul_zero]
            have hrearr : (∑ i : Fin (2 * r), M1Inv⁻¹ u i *
                (∑ s : Fin (2 * r), M1Inv i s * (y₁ s γ - y₂ s γ))) =
                ∑ s : Fin (2 * r), (∑ i : Fin (2 * r), M1Inv⁻¹ u i * M1Inv i s) * (y₁ s γ - y₂ s γ) := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
            rw [hrearr] at hmul
            have h1 : ∀ s : Fin (2 * r), (∑ i : Fin (2 * r), M1Inv⁻¹ u i * M1Inv i s) = if u = s then 1 else 0 := by
              intro s; have := congrFun (congrFun hM1Inv_mul u) s
              simpa [Matrix.mul_apply, Matrix.one_apply] using this
            simp_rw [h1] at hmul
            simpa using hmul
        exact ⟨hInv_next, hY_next⟩
  funext i; ext γ
  by_cases hle : dpTotalDeg γ ≤ dpMaxDeg p n
  · exact sub_eq_zero.mp ((hind (dpMaxDeg p n + 1) (Nat.succ_pos _)).2 i γ (by omega))
  · have hgt : dpMaxDeg p n < dpTotalDeg γ := by omega
    rw [isTruncated_zero_above_maxDeg (hy₁.1 i).2 hgt,
        isTruncated_zero_above_maxDeg (hy₂.1 i).2 hgt]

/-- Proof of Proposition 2.3 (`prop_2_3_sep_aut`). -/
theorem prop_2_3_sep_aut_proof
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
                 φ D = dpConjDeriv y yInv D) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: ker(Ψ) = {id}
    intro y yInv hy hyInv hcomp1 _ hfix
    have hid_diag : dpIdMap (F := F) (2 * r) = diagMap (fun _ => (0 : ℤ)) (1 : Fˣ) := by
      funext i; ext α; simp [dpIdMap, dpSeriesVar, dpSeriesMonomial, diagMap]
    have hid_aut : InDPAutGroup p n (dpIdMap (F := F) (2 * r)) := by
      rw [hid_diag]; exact inDPAutGroup_diagMap (by omega) n hn _ 1
    have hid_comp : dpComp (dpIdMap (F := F) (2 * r)) (dpIdMap (2 * r)) = dpIdMap (2 * r) := by
      funext i; exact dpApply_id _
    have hid_conj : ∀ D : DPDeriv F (2 * r), dpConjDeriv (dpIdMap (2 * r)) (dpIdMap (2 * r)) D = D := by
      intro D
      have hneg0 : (fun i : Fin (2 * r) => -((fun _ : Fin (2 * r) => (0 : ℤ)) i)) = fun _ => 0 := by
        ext i; simp
      rw [hid_diag]
      have hstep : dpConjDeriv (diagMap (fun _ : Fin (2 * r) => (0 : ℤ)) (1 : Fˣ))
            (diagMap (fun _ => (0 : ℤ)) 1) D =
          dpConjDeriv (diagMap (fun _ => (0 : ℤ)) 1)
            (diagMap (fun i => -((fun _ => (0 : ℤ)) i)) 1) D := by rw [hneg0]
      rw [hstep, dpConjDeriv_diagMap]
      funext i; ext α; simp
    exact prop23_uniqueness hp hp3 hr n hn ω hω y yInv (dpIdMap (2 * r)) (dpIdMap (2 * r))
      hy hyInv hid_aut hid_aut hcomp1 hid_comp (fun D hD => by rw [hfix D hD, hid_conj D])
  · -- Part 2: ker(dΨ) = {0}
    intro E hE hcomm
    have hTrans := transitivity_h1 hp hp3 hr n hn ω hω
    have hind : ∀ k : ℕ, 1 ≤ k → ∀ i, InFiltration k (E i) := by
      intro k; induction k with
      | zero => intro h; omega
      | succ k ih =>
        intro _
        cases k with
        | zero => exact hE.2
        | succ k =>
          set m := k + 1
          have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (Nat.succ_ne_zero k)
          have hIH := ih hm
          intro i γ hγ
          by_cases hlt : dpTotalDeg γ < m
          · exact hIH i γ hlt
          · have hdeg : dpTotalDeg γ = m := by omega
            rcases exists_update_succ_of_pos (by omega : 0 < dpTotalDeg γ) with ⟨j, β, hβdeg, hγeq⟩
            have hβm : dpTotalDeg β = m - 1 := by omega
            rcases hTrans j with ⟨Dj, hDj, hDj0⟩
            have hbr := congrFun (congrFun (hcomm Dj hDj) i) β
            unfold dpDerivBracket at hbr
            have hlhs0 : dpDerivApply E (Dj i) β = 0 := by
              unfold dpDerivApply; rw [Finset.sum_apply]
              apply Finset.sum_eq_zero; intro a _
              unfold dpSeriesMul; apply Finset.sum_eq_zero; intro δ hδ
              have hδlt : dpTotalDeg δ < m := by
                have := dpTotalDeg_le_of_le (mem_dpBoxLe.mp hδ); omega
              rw [hIH a δ hδlt, zero_mul, zero_mul]
            have hrhs := dpDerivApply_filtration_top Dj j hDj0 hm (hIH i) hβm
            have hsub0 : dpDerivApply E (Dj i) β - dpDerivApply Dj (E i) β = 0 := hbr
            rw [hlhs0, hrhs, zero_sub, neg_eq_zero] at hsub0
            rw [hγeq]; exact hsub0
    funext i; ext γ
    by_cases hle : dpTotalDeg γ ≤ dpMaxDeg p n
    · exact hind (dpMaxDeg p n + 1) (Nat.succ_pos _) i γ (by omega)
    · exact isTruncated_zero_above_maxDeg (hE.1 i) (by omega)
  · -- Part 3: Kac-Skryabin ∃! uniqueness
    intro hKS φ hφ_mem hφ_add hφ_smul hφ_lie hφ_inv
    rcases hKS.surjective hp hp3 hr hn hω φ hφ_mem hφ_add hφ_smul hφ_lie hφ_inv with
      ⟨y, yInv, hy_stab, hyInv_aut, hc1, hc2, hφ_eq⟩
    refine ⟨y, ⟨hy_stab, yInv, hyInv_aut, hc1, hc2, hφ_eq⟩, ?_⟩
    rintro y' ⟨hy'_stab, y'Inv, hy'Inv_aut, hc1', _, hφ_eq'⟩
    exact prop23_uniqueness hp hp3 hr n hn ω hω y' y'Inv y yInv
      hy'_stab.1 hy'Inv_aut hy_stab.1 hyInv_aut hc1' hc1
      (fun D hD => by rw [← hφ_eq' D hD, hφ_eq D hD])

end PremetStrade

end