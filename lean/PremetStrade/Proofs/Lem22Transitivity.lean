/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import PremetStrade.Defs.DividedPower
public import PremetStrade.Defs.SkryabinForms
public import PremetStrade.Defs.ExternalInputs
public import PremetStrade.Proofs.Prop21
public import PremetStrade.Proofs.Thm12Lattice
public import PremetStrade.Proofs.DividedPowerBasics
public import PremetStrade.Proofs.DiagTorus
public import PremetStrade.Proofs.TransitivityH

@[expose] public section

namespace PremetStrade

open Lane2

/-! ### Helper Derivations for Explicit Appendix A Transitivity -/

private def basisDeriv {F : Type*} [CommRing F] {m : ℕ} (j : Fin m) : DPDeriv F m :=
  fun k => if k = j then dpSeriesOne else 0

private def singleDeriv {F : Type*} [CommRing F] {m : ℕ} (f : DPSeries F m) (j : Fin m) : DPDeriv F m :=
  fun k => if k = j then f else 0

private lemma dpSeriesOne_isTruncated {F : Type*} [CommRing F] {p m : ℕ} (hp : 0 < p)
    {n : Fin m → ℕ} : IsTruncated p n (dpSeriesOne (F := F) (m := m)) := by
  intro α hne i
  have hα : α = 0 := by by_contra h; exact hne (by simp [dpSeriesOne, h])
  rw [hα]; exact pow_pos hp (n i)

private lemma dpSeriesVar_isTruncated {F : Type*} [CommRing F] {p m : ℕ} (hp : 1 < p)
    {n : Fin m → ℕ} (hn : ∀ i, 0 < n i) (a : Fin m) :
    IsTruncated p n (dpSeriesVar (F := F) a) := by
  intro α hne i
  have hα : α = dpUnitVec a := by by_contra h; exact hne (by simp [dpSeriesVar, dpSeriesMonomial, h])
  subst hα; by_cases hia : i = a
  · subst hia; simp only [dpUnitVec, Function.update_self]
    calc 1 < p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n i := Nat.pow_le_pow_right (by omega) (hn i)
  · simp only [dpUnitVec, Function.update_of_ne hia, Pi.zero_apply]; exact pow_pos (by omega) (n i)

private lemma dpDerivApply_singleDeriv {F : Type*} [CommRing F] {m : ℕ}
    (f : DPSeries F m) (j : Fin m) (g : DPSeries F m) :
    dpDerivApply (singleDeriv f j) g = dpSeriesMul f (dpPartial j g) := by
  unfold dpDerivApply singleDeriv
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [hkj, dpSeriesMul_zero_l]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma dpSeriesMul_const0 {F : Type*} [CommRing F] {m : ℕ} (f g : DPSeries F m) :
    dpSeriesMul f g 0 = f 0 * g 0 := by
  unfold dpSeriesMul
  rw [Finset.sum_eq_single (0 : Fin m → ℕ)]
  · have hz : (fun _ : Fin m => (0 : ℕ)) = 0 := rfl
    simp [hz]
  · intro α hα hα0
    exfalso; apply hα0; ext i
    exact Nat.eq_zero_of_le_zero (mem_dpBoxLe.mp hα i)
  · intro hn; exact absurd (mem_dpBoxLe.mpr fun _ => le_rfl) hn

private lemma dpPartial_one {F : Type*} [CommRing F] {m : ℕ} (j : Fin m) :
    dpPartial j (dpSeriesOne (F := F) (m := m)) = 0 := by
  ext α; unfold dpPartial dpSeriesOne
  have hne : Function.update α j (α j + 1) ≠ 0 := by
    intro h; have := congrFun h j; simp at this
  simp [hne]

private lemma dpPartial_var_eq {F : Type*} [CommRing F] {m : ℕ} (r a : Fin m) :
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
    by_cases h1 : Function.update α r (α r + 1) = dpUnitVec r
    · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h),
          ite_eq_left_iff.mpr (fun h => absurd (hiff.mp h1) h)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
          ite_eq_right_iff.mpr (fun h => absurd h (mt hiff.mpr h1))]
  · simp only [hra, ↓reduceIte, Pi.zero_apply]
    have hne : Function.update α r (α r + 1) ≠ dpUnitVec a := by
      intro h; have := congrFun h r; simp [dpUnitVec, hra] at this
    simp [hne]

private lemma dpPartial_exp_eq {F : Type*} [CommRing F] {m : ℕ} (r i0 : Fin m) :
    dpPartial r (dpExp (F := F) i0) = if r = i0 then dpExp i0 else 0 := by
  ext α; unfold dpPartial dpExp
  by_cases hr : r = i0
  · subst hr; simp only [↓reduceIte]
    have hiff : (∀ j : Fin m, j ≠ r → Function.update α r (α r + 1) j = 0) ↔
        (∀ j : Fin m, j ≠ r → α j = 0) := by
      constructor <;> intro h j hj <;> simpa [hj] using h j hj
    by_cases h1 : ∀ j : Fin m, j ≠ r → Function.update α r (α r + 1) j = 0
    · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h),
          ite_eq_left_iff.mpr (fun h => absurd (hiff.mp h1) h)]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
          ite_eq_right_iff.mpr (fun h => absurd h (mt hiff.mpr h1))]
  · simp only [hr, ↓reduceIte, Pi.zero_apply]
    have hnot : ¬(∀ j : Fin m, j ≠ i0 → Function.update α r (α r + 1) j = 0) := by
      intro h; have := h r hr; simp at this
    simp [hnot]

/-! ### Appendix A: Contact Transitivity -/

lemma inContactAlg_unit_iff {F : Type*} [Field F] {p m : ℕ} [CharP F p] (hp : Nat.Prime p)
    {n : Fin m → ℕ} (hn : ∀ i, 0 < n i) {f : DPSeries F m}
    (hf : IsTruncated p n f) (hu : IsUnit (f 0)) (η : Omega1 F m) (D : DPDeriv F m) :
    InContactAlg p n (fun j => dpSeriesMul f (η j)) D ↔ InContactAlg p n η D := by
  rcases dpSeries_unit_inv hp hn hf hu with ⟨fInv, hfInv_tr, hffInv⟩
  have htr_D : InTruncDeriv p n D → IsTruncated p n (dpDerivApply D f) := by
    intro hD α hne i
    have hex : ∃ s : Fin m, dpSeriesMul (D s) (dpPartial s f) α ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (by simp [dpDerivApply, Finset.sum_apply, Finset.sum_eq_zero (fun s _ => hall s)])
    rcases hex with ⟨s, hs⟩
    exact dpSeriesMul_isTruncated hp (hD s) (dpPartial_isTruncated s hf) α hs i
  constructor
  · rintro ⟨hD, g, hg_tr, hlie⟩
    refine ⟨hD, g - dpSeriesMul fInv (dpDerivApply D f), ?_, ?_⟩
    · intro α hne i
      by_cases h1 : g α ≠ 0
      · exact hg_tr α h1 i
      · push Not at h1
        have h2 : dpSeriesMul fInv (dpDerivApply D f) α ≠ 0 := fun h0 => hne (by simp [h1, h0])
        exact dpSeriesMul_isTruncated hp hfInv_tr (htr_D hD) α h2 i
    · rw [dpLieDeriv1_smul] at hlie
      funext j
      have hj := congrFun hlie j
      have hmul := congrArg (dpSeriesMul fInv) hj
      dsimp only at hmul
      rw [dpSeriesMul_add_right, ← dpSeriesMul_assoc, ← dpSeriesMul_assoc,
        dpSeriesMul_comm fInv f, hffInv, dpSeriesMul_one_left] at hmul
      have hrhs : dpSeriesMul fInv (dpSeriesMul g (dpSeriesMul f (η j))) = dpSeriesMul g (η j) := by
        rw [← dpSeriesMul_assoc, dpSeriesMul_comm fInv g, dpSeriesMul_assoc g fInv,
          ← dpSeriesMul_assoc fInv f, dpSeriesMul_comm fInv f, hffInv, dpSeriesMul_one_left]
      rw [hrhs] at hmul
      rw [dpSeriesMul_sub_left]
      exact eq_sub_of_add_eq' hmul
  · rintro ⟨hD, g, hg_tr, hlie⟩
    refine ⟨hD, g + dpSeriesMul fInv (dpDerivApply D f), ?_, ?_⟩
    · intro α hne i
      by_cases h1 : g α ≠ 0
      · exact hg_tr α h1 i
      · push Not at h1
        have h2 : dpSeriesMul fInv (dpDerivApply D f) α ≠ 0 := fun h0 => hne (by simp [h1, h0])
        exact dpSeriesMul_isTruncated hp hfInv_tr (htr_D hD) α h2 i
    · rw [dpLieDeriv1_smul, hlie]
      funext j
      dsimp only
      have h1 : dpSeriesMul g (dpSeriesMul f (η j)) = dpSeriesMul f (dpSeriesMul g (η j)) := by
        rw [← dpSeriesMul_assoc, dpSeriesMul_comm g f, dpSeriesMul_assoc]
      have h2 : dpSeriesMul (dpSeriesMul fInv (dpDerivApply D f)) (dpSeriesMul f (η j)) =
          dpSeriesMul (dpDerivApply D f) (η j) := by
        rw [dpSeriesMul_comm fInv (dpDerivApply D f), dpSeriesMul_assoc, ← dpSeriesMul_assoc fInv f,
          dpSeriesMul_comm fInv f, hffInv, dpSeriesMul_one_left]
      rw [dpSeriesMul_add_left, h1, h2, add_comm]

theorem transitivity_contact {F : Type*} [Field F] {p r : ℕ} [CharP F p]
    (hp : Nat.Prime p) (hp3 : 3 < p) (_hr : 0 < r)
    (n : Fin (2 * r + 1) → ℕ) (hn : ∀ i, 0 < n i)
    (i0 : Fin (2 * r + 1)) (p1 p2 : Fin r → Fin (2 * r + 1)) (hPart : IsContactPartition i0 p1 p2)
    (f : DPSeries F (2 * r + 1)) (hf : IsTruncated p n f) (hu : IsUnit (f 0)) :
    IsTransitiveSubalg
      (InDerivedSubalg (InContactAlg p n (fun j => dpSeriesMul f (contactNormalOmega1 F i0 p1 p2 j)))) := by
  have heq_alg : InContactAlg p n (fun j => dpSeriesMul f (contactNormalOmega1 F i0 p1 p2 j)) =
      InContactAlg p n (contactNormalOmega1 F i0 p1 p2) :=
    funext fun D => propext (inContactAlg_unit_iff hp hn hf hu _ D)
  rw [heq_alg]
  set ω := contactNormalOmega1 F i0 p1 p2
  set w := contactPrimitiveWeights i0
  -- Euler derivation E = 2 x_{i0} ∂_{i0} + ∑_{j ≠ i0} x_j ∂_j satisfies L_E ω = 2 ω
  let E : DPDeriv F (2 * r + 1) := eulerDeriv w
  have hE_tr : InTruncDeriv p n E := by
    intro j α hne i
    have hα : α = dpUnitVec j := by by_contra h; exact hne (by simp [E, eulerDeriv, h])
    subst hα
    exact dpSeriesVar_isTruncated (by omega) hn j (dpUnitVec j)
      (by show (if dpUnitVec j = dpUnitVec j then (1 : F) else 0) ≠ 0; simp) i
  have hE_mem : InContactAlg p n ω E := by
    refine ⟨hE_tr, fun α => (2 : F) * dpSeriesOne α,
      fun α hne i => dpSeriesOne_isTruncated hp.pos α (fun h0 => hne (by show (2 : F) * dpSeriesOne α = 0; rw [h0, mul_zero])) i, ?_⟩
    have hE_var : ∀ a : Fin (2 * r + 1), dpDerivApply E (dpSeriesVar a) = fun α => (w a : F) * dpSeriesVar a α := by
      intro a; unfold dpDerivApply
      rw [Finset.sum_eq_single a]
      · rw [dpPartial_var_eq a a, ite_eq_left_iff.mpr (fun h => absurd rfl h), dpSeriesMul_one_right]
        ext α; by_cases h : α = dpUnitVec a <;> simp [E, eulerDeriv, dpSeriesVar, dpSeriesMonomial, h]
      · intro k _ hka; rw [dpPartial_var_eq k a, ite_eq_right_iff.mpr (fun h => absurd h hka), dpSeriesMul_zero_r]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hE_part : ∀ i k : Fin (2 * r + 1), dpPartial i (E k) =
        if i = k then fun α => (w k : F) * dpSeriesOne α else 0 := by
      intro i k
      have hEk : E k = fun α => (w k : F) * dpSeriesVar k α := by
        ext α; by_cases h : α = dpUnitVec k <;> simp [E, eulerDeriv, dpSeriesVar, dpSeriesMonomial, h]
      rw [hEk, dpPartial_smul, dpPartial_var_eq]
      by_cases hik : i = k
      · simp [hik]
      · ext α; simp [hik]
    -- Compute L_E ω directly using L_D(η) j = D(η j) + ∑_i η_i ∂_j(D_i)
    have hlie_formula : ∀ (D : DPDeriv F (2 * r + 1)) (η : Omega1 F (2 * r + 1)) (j : Fin (2 * r + 1)),
        dpLieDeriv1 D η j = dpDerivApply D (η j) + ∑ i : Fin (2 * r + 1), dpSeriesMul (η i) (dpPartial j (D i)) := by
      intro D η j
      unfold dpLieDeriv1 extD0 dpInterior1 dpInterior2 extD1 dpDerivApply
      simp_rw [dpPartial_sum, dpPartial_mul, dpSeriesMul_sub_right, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hcomm : (∑ i : Fin (2 * r + 1), dpSeriesMul (dpPartial j (D i)) (η i)) =
          ∑ i : Fin (2 * r + 1), dpSeriesMul (η i) (dpPartial j (D i)) :=
        Finset.sum_congr rfl fun i _ => dpSeriesMul_comm _ _
      rw [hcomm]; ext α; simp only [Pi.add_apply, Pi.sub_apply]; ring
    funext j
    rw [hlie_formula E ω j, dpSeriesMul_smul_left, dpSeriesMul_one_left]
    have hsumE : (∑ i : Fin (2 * r + 1), dpSeriesMul (ω i) (dpPartial j (E i))) =
        fun α => (w j : F) * ω j α := by
      rw [Finset.sum_eq_single j]
      · rw [hE_part j j, ite_eq_left_iff.mpr (fun h => absurd rfl h), dpSeriesMul_smul_right,
          dpSeriesMul_one_right]
      · intro i _ hij; rw [hE_part j i, ite_eq_right_iff.mpr (fun h => absurd h.symm hij),
          dpSeriesMul_zero_r]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsumE]
    by_cases hj0 : j = i0
    · subst hj0
      have hωj : ω j = dpSeriesOne := by
        unfold ω contactNormalOmega1 dxForm
        simp only [Pi.add_apply, ↓reduceIte, Finset.sum_apply]
        have hz : (∑ k : Fin r, (if j = p2 k then dpSeriesVar (F := F) (p1 k) else 0)) = 0 := by
          apply Finset.sum_eq_zero; intro k _
          simp [Ne.symm (hPart.1 k).2.1]
        rw [hz, add_zero]
      rw [hωj]
      have hD1 : dpDerivApply E (dpSeriesOne (F := F)) = 0 := by
        unfold dpDerivApply; apply Finset.sum_eq_zero; intro k _; rw [dpPartial_one, dpSeriesMul_zero_r]
      rw [hD1, zero_add]
      ext α; simp [w, contactPrimitiveWeights]
    · rcases hPart.2.2 j with rfl | ⟨k₀, rfl | rfl⟩
      · exact absurd rfl hj0
      · have hωj : ω (p1 k₀) = 0 := by
          unfold ω contactNormalOmega1 dxForm
          have h1 : p1 k₀ ≠ i0 := (hPart.1 k₀).1
          simp only [Pi.add_apply, h1, ↓reduceIte, zero_add, Finset.sum_apply]
          apply Finset.sum_eq_zero; intro k _
          by_cases hk : k = k₀
          · subst hk; simp [(hPart.1 k).2.2]
          · simp [(hPart.2.1 k₀ k (Ne.symm hk)).2.2]
        rw [hωj]; ext α; simp [dpDerivApply, dpPartial_zero, dpSeriesMul_zero_r]
      · have hωj : ω (p2 k₀) = dpSeriesVar (p1 k₀) := by
          unfold ω contactNormalOmega1 dxForm
          have h1 : p2 k₀ ≠ i0 := (hPart.1 k₀).2.1
          simp only [Pi.add_apply, h1, ↓reduceIte, zero_add, Finset.sum_apply]
          rw [Finset.sum_eq_single k₀]
          · simp
          · intro k _ hkk; simp [(hPart.2.1 k₀ k (Ne.symm hkk)).2.1]
          · intro hk; exact absurd (Finset.mem_univ k₀) hk
        rw [hωj, hE_var (p1 k₀)]
        have hw1 : w (p1 k₀) = 1 := by simp [w, contactPrimitiveWeights, (hPart.1 k₀).1]
        have hw2 : w (p2 k₀) = 1 := by simp [w, contactPrimitiveWeights, (hPart.1 k₀).2.1]
        rw [hw1, hw2]; ext α; simp [two_mul]
  have h2ne : (2 : F) ≠ 0 := by
    intro h2z; have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h2z)
    have := Nat.le_of_dvd (by omega) hdvd; omega
  have hContact_smul : ∀ (c : F) (D : DPDeriv F (2 * r + 1)),
      InContactAlg p n ω D → InContactAlg p n ω (fun j α => c * D j α) := by
    intro c D ⟨hD, g, hg_tr, hlie⟩
    refine ⟨fun j α hne => hD j α (fun h0 => hne (by simp [h0])), fun α => c * g α,
      fun α hne => hg_tr α (fun h0 => hne (by simp [h0])), ?_⟩
    funext j; ext α
    have hj := congrFun (congrFun hlie j) α
    unfold dpLieDeriv1 extD0 dpInterior1 dpInterior2 extD1 at hj ⊢
    simp only [dpSeriesMul_smul_left, dpPartial_sum, dpPartial_smul, Finset.sum_apply,
      Pi.add_apply, ← Finset.mul_sum] at hj ⊢
    calc c * (∑ x, dpPartial j (dpSeriesMul (D x) (ω x)) α) +
          c * (∑ i, dpSeriesMul (D i) (dpPartial i (ω j) - dpPartial j (ω i)) α)
        = c * ((∑ x, dpPartial j (dpSeriesMul (D x) (ω x)) α) +
            (∑ i, dpSeriesMul (D i) (dpPartial i (ω j) - dpPartial j (ω i)) α)) := by ring
      _ = c * dpSeriesMul g (ω j) α := by rw [hj]
  have hlie_formula : ∀ (D : DPDeriv F (2 * r + 1)) (η : Omega1 F (2 * r + 1)) (j : Fin (2 * r + 1)),
      dpLieDeriv1 D η j = dpDerivApply D (η j) + ∑ i : Fin (2 * r + 1), dpSeriesMul (η i) (dpPartial j (D i)) := by
    intro D η j
    unfold dpLieDeriv1 extD0 dpInterior1 dpInterior2 extD1 dpDerivApply
    simp_rw [dpPartial_sum, dpPartial_mul, dpSeriesMul_sub_right, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hcomm : (∑ i : Fin (2 * r + 1), dpSeriesMul (dpPartial j (D i)) (η i)) =
        ∑ i : Fin (2 * r + 1), dpSeriesMul (η i) (dpPartial j (D i)) :=
      Finset.sum_congr rfl fun i _ => dpSeriesMul_comm _ _
    rw [hcomm]; ext α; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hE_bracket_const : ∀ (D : DPDeriv F (2 * r + 1)),
      (∀ k, D k 0 = D k 0) →
      ∀ j, dpDerivBracket E D j 0 = -(w j : F) * D j 0 := by
    intro D _ j
    unfold dpDerivBracket
    show dpDerivApply E (D j) 0 - dpDerivApply D (E j) 0 = _
    have h1 : dpDerivApply E (D j) 0 = 0 := by
      unfold dpDerivApply; simp only [Finset.sum_apply]
      apply Finset.sum_eq_zero; intro k _
      have h0 : (0 : Fin (2 * r + 1) → ℕ) ≠ dpUnitVec k := by
        intro h; have := congrFun h k; simp [dpUnitVec] at this
      rw [dpSeriesMul_const0]; simp [E, eulerDeriv, h0]
    have h2 : dpDerivApply D (E j) 0 = (w j : F) * D j 0 := by
      unfold dpDerivApply; simp only [Finset.sum_apply]
      rw [Finset.sum_eq_single j]
      · have hEj : E j = fun α => (w j : F) * dpSeriesVar j α := by
          ext α; by_cases h : α = dpUnitVec j <;> simp [E, eulerDeriv, dpSeriesVar, dpSeriesMonomial, h]
        rw [hEj, dpPartial_smul, dpPartial_var_eq j j, ite_eq_left_iff.mpr (fun h => absurd rfl h),
          dpSeriesMul_smul_right, dpSeriesMul_one_right]
      · intro k _ hkj
        have hEj : E j = fun α => (w j : F) * dpSeriesVar j α := by
          ext α; by_cases h : α = dpUnitVec j <;> simp [E, eulerDeriv, dpSeriesVar, dpSeriesMonomial, h]
        rw [hEj, dpPartial_smul, dpPartial_var_eq k j, ite_eq_right_iff.mpr (fun h => absurd h hkj)]
        have hz : (fun α : Fin (2 * r + 1) → ℕ => (w j : F) * (0 : DPSeries F (2 * r + 1)) α) = 0 := by
          ext α; simp
        rw [hz, dpSeriesMul_zero_r]; rfl
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [h1, h2, zero_sub, neg_mul]
  intro j
  rcases hPart.2.2 j with hj0 | ⟨k₀, rfl | rfl⟩
  · subst j
    let B := basisDeriv (F := F) i0
    have hB_mem : InContactAlg p n ω B := by
      refine ⟨fun k => by unfold B basisDeriv; split_ifs <;> [exact dpSeriesOne_isTruncated hp.pos; exact fun _ h => absurd rfl h],
        0, fun _ h => absurd rfl h, ?_⟩
      funext a
      rw [hlie_formula B ω a, dpSeriesMul_zero_l]
      have hpB : ∀ i, dpPartial a (B i) = 0 := fun i => by
        unfold B basisDeriv; split_ifs <;> [exact dpPartial_one a; exact dpPartial_zero a]
      simp_rw [hpB, dpSeriesMul_zero_r, Finset.sum_const_zero, add_zero]
      rw [show B = singleDeriv dpSeriesOne i0 from rfl, dpDerivApply_singleDeriv, dpSeriesMul_one_left]
      have hωa : ω a = (if a = i0 then dpSeriesOne (F := F) else 0) +
          ∑ k : Fin r, (if a = p2 k then dpSeriesVar (p1 k) else 0) := by
        unfold ω contactNormalOmega1 dxForm; simp [Finset.sum_apply]
      rw [hωa, dpPartial_add, dpPartial_sum]
      have h1 : dpPartial i0 (if a = i0 then dpSeriesOne (F := F) else 0) = 0 := by
        split_ifs <;> [exact dpPartial_one i0; exact dpPartial_zero i0]
      have h2 : (∑ k : Fin r, dpPartial i0 (if a = p2 k then dpSeriesVar (F := F) (p1 k) else 0)) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        split_ifs
        · rw [dpPartial_var_eq, ite_eq_right_iff.mpr (fun h => absurd h.symm (hPart.1 k).1)]
        · exact dpPartial_zero i0
      rw [h1, h2, add_zero]
    refine ⟨dpDerivBracket (fun k α => (-(2 : F))⁻¹ * E k α) B,
      ⟨1, fun _ => fun k α => (-(2 : F))⁻¹ * E k α, fun _ => B,
        fun _ => ⟨hContact_smul _ _ hE_mem, hB_mem⟩, by funext k; simp⟩, ?_⟩
    intro i
    have hsc : dpDerivBracket (fun k α => (-(2 : F))⁻¹ * E k α) B i 0 =
        (-(2 : F))⁻¹ * dpDerivBracket E B i 0 := by
      unfold dpDerivBracket dpDerivApply
      simp only [Pi.sub_apply, Finset.sum_apply, dpSeriesMul_smul_left, dpPartial_smul,
        dpSeriesMul_smul_right, ← Finset.mul_sum]; ring
    rw [hsc, hE_bracket_const B (fun _ => rfl) i]
    by_cases hi : i = i0
    · subst hi
      have hw : (w i : F) = 2 := by simp [w, contactPrimitiveWeights]
      rw [hw]
      simp only [B, basisDeriv, ↓reduceIte, dpSeriesOne, mul_one]
      exact inv_mul_cancel₀ (neg_ne_zero.mpr h2ne)
    · simp [B, basisDeriv, hi]
  · -- j = p1 k₀: B = ∂_{p1 k₀} - x_{p2 k₀} ∂_{i0} ∈ K, [-E, B] has const term ∂_{p1 k₀}
    let B : DPDeriv F (2 * r + 1) := basisDeriv (p1 k₀) - singleDeriv (dpSeriesVar (p2 k₀)) i0
    have hB_mem : InContactAlg p n ω B := by
      refine ⟨fun k α hne a => ?_, 0, fun _ h => absurd rfl h, ?_⟩
      · by_cases h1 : basisDeriv (F := F) (p1 k₀) k α ≠ 0
        · unfold basisDeriv at h1; split_ifs at h1
          · exact dpSeriesOne_isTruncated hp.pos α h1 a
          · exact absurd rfl h1
        · push Not at h1
          have h2 : singleDeriv (dpSeriesVar (F := F) (p2 k₀)) i0 k α ≠ 0 :=
            fun h0 => hne (by show basisDeriv (F := F) (p1 k₀) k α - singleDeriv (dpSeriesVar (p2 k₀)) i0 k α = 0; simp [h1, h0])
          unfold singleDeriv at h2; split_ifs at h2
          · exact dpSeriesVar_isTruncated (by omega) hn (p2 k₀) α h2 a
          · exact absurd rfl h2
      · funext a
        rw [hlie_formula B ω a, dpSeriesMul_zero_l]
        have hB_deriv : ∀ g : DPSeries F (2 * r + 1),
            dpDerivApply B g = dpPartial (p1 k₀) g - dpSeriesMul (dpSeriesVar (p2 k₀)) (dpPartial i0 g) := by
          intro g
          have h1 : dpDerivApply B g = dpDerivApply (singleDeriv dpSeriesOne (p1 k₀)) g -
              dpDerivApply (singleDeriv (dpSeriesVar (p2 k₀)) i0) g := by
            unfold dpDerivApply B basisDeriv singleDeriv
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun s _ => dpSeriesMul_sub_left _ _ _
          rw [h1, dpDerivApply_singleDeriv, dpDerivApply_singleDeriv, dpSeriesMul_one_left]
        rw [hB_deriv]
        have hpB : ∀ i, dpPartial a (B i) = if i = i0 ∧ a = p2 k₀ then -dpSeriesOne else 0 := by
          intro i
          unfold B basisDeriv singleDeriv
          show dpPartial a ((if i = p1 k₀ then dpSeriesOne (F := F) else 0) -
            (if i = i0 then dpSeriesVar (p2 k₀) else 0)) = _
          rw [dpPartial_sub]
          have h1 : dpPartial a (if i = p1 k₀ then dpSeriesOne (F := F) else 0) = 0 := by
            split_ifs <;> [exact dpPartial_one a; exact dpPartial_zero a]
          rw [h1, zero_sub]
          by_cases hi : i = i0
          · subst hi; simp only [↓reduceIte, dpPartial_var_eq, true_and]
            by_cases ha : a = p2 k₀ <;> simp [ha]
          · simp [hi, dpPartial_zero]
        simp_rw [hpB]
        have hsum_i : (∑ i : Fin (2 * r + 1), dpSeriesMul (ω i) (if i = i0 ∧ a = p2 k₀ then -dpSeriesOne else 0)) =
            if a = p2 k₀ then -dpSeriesOne else 0 := by
          rw [Finset.sum_eq_single i0]
          · have hω0 : ω i0 = dpSeriesOne := by
              unfold ω contactNormalOmega1 dxForm
              simp only [Pi.add_apply, ↓reduceIte, Finset.sum_apply]
              have hz : (∑ k : Fin r, (if i0 = p2 k then dpSeriesVar (F := F) (p1 k) else 0)) = 0 := by
                apply Finset.sum_eq_zero; intro k _; simp [Ne.symm (hPart.1 k).2.1]
              rw [hz, add_zero]
            rw [hω0]
            by_cases ha : a = p2 k₀
            · simp [ha, dpSeriesMul_neg_right, dpSeriesMul_one_left]
            · simp [ha, dpSeriesMul_zero_r]
          · intro i _ hi0; simp [hi0, dpSeriesMul_zero_r]
          · intro hi0; exact absurd (Finset.mem_univ i0) hi0
        rw [hsum_i]
        have hωa : ω a = (if a = i0 then dpSeriesOne (F := F) else 0) +
            ∑ k : Fin r, (if a = p2 k then dpSeriesVar (p1 k) else 0) := by
          unfold ω contactNormalOmega1 dxForm; simp [Finset.sum_apply]
        have hpart_i0 : dpPartial i0 (ω a) = 0 := by
          rw [hωa, dpPartial_add, dpPartial_sum]
          have h1 : dpPartial i0 (if a = i0 then dpSeriesOne (F := F) else 0) = 0 := by
            split_ifs <;> [exact dpPartial_one i0; exact dpPartial_zero i0]
          have h2 : (∑ k : Fin r, dpPartial i0 (if a = p2 k then dpSeriesVar (F := F) (p1 k) else 0)) = 0 := by
            apply Finset.sum_eq_zero; intro k _
            split_ifs <;> [rw [dpPartial_var_eq, ite_eq_right_iff.mpr (fun h => absurd h.symm (hPart.1 k).1)]; exact dpPartial_zero i0]
          rw [h1, h2, add_zero]
        have hpart_p1 : dpPartial (p1 k₀) (ω a) = if a = p2 k₀ then dpSeriesOne else 0 := by
          rw [hωa, dpPartial_add, dpPartial_sum]
          have h1 : dpPartial (p1 k₀) (if a = i0 then dpSeriesOne (F := F) else 0) = 0 := by
            split_ifs <;> [exact dpPartial_one _; exact dpPartial_zero _]
          rw [h1, zero_add, Finset.sum_eq_single k₀]
          · by_cases ha : a = p2 k₀
            · simp [ha, dpPartial_var_eq]
            · simp [ha, dpPartial_zero]
          · intro k _ hkk
            split_ifs
            · rw [dpPartial_var_eq, ite_eq_right_iff.mpr (fun h => absurd h (hPart.2.1 k₀ k (Ne.symm hkk)).1)]
            · exact dpPartial_zero _
          · intro hk; exact absurd (Finset.mem_univ k₀) hk
        rw [hpart_i0, hpart_p1, dpSeriesMul_zero_r, sub_zero]
        by_cases ha : a = p2 k₀ <;> simp [ha]
    refine ⟨dpDerivBracket (fun k α => (-1 : F) * E k α) B,
      ⟨1, fun _ => fun k α => (-1 : F) * E k α, fun _ => B,
        fun _ => ⟨hContact_smul _ _ hE_mem, hB_mem⟩, by funext k; simp⟩, ?_⟩
    intro i
    have hsc : dpDerivBracket (fun k α => (-1 : F) * E k α) B i 0 = (-1 : F) * dpDerivBracket E B i 0 := by
      unfold dpDerivBracket dpDerivApply
      simp only [Pi.sub_apply, Finset.sum_apply, dpSeriesMul_smul_left, dpPartial_smul,
        dpSeriesMul_smul_right, ← Finset.mul_sum]; ring
    rw [hsc, hE_bracket_const B (fun _ => rfl) i]
    have hB0 : B i 0 = if i = p1 k₀ then 1 else 0 := by
      unfold B basisDeriv singleDeriv
      show (if i = p1 k₀ then dpSeriesOne (F := F) else 0) 0 -
        (if i = i0 then dpSeriesVar (p2 k₀) else 0) 0 = _
      have hvar0 : dpSeriesVar (F := F) (p2 k₀) 0 = 0 := by
        have h0 : (0 : Fin (2 * r + 1) → ℕ) ≠ dpUnitVec (p2 k₀) := by
          intro h; have := congrFun h (p2 k₀); simp [dpUnitVec] at this
        simp [dpSeriesVar, dpSeriesMonomial, h0]
      have hsub : (if i = i0 then dpSeriesVar (F := F) (p2 k₀) else 0) 0 = 0 := by
        split_ifs <;> [exact hvar0; rfl]
      rw [hsub, sub_zero]
      split_ifs <;> simp [dpSeriesOne]
    rw [hB0]
    by_cases hi : i = p1 k₀
    · subst hi
      have hw : (w (p1 k₀) : F) = 1 := by simp [w, contactPrimitiveWeights, (hPart.1 k₀).1]
      rw [hw]; simp
    · simp [hi]
  · -- j = p2 k₀: B = ∂_{p2 k₀} ∈ K, [-E, B] = ∂_{p2 k₀}
    let B := basisDeriv (F := F) (p2 k₀)
    have hB_mem : InContactAlg p n ω B := by
      refine ⟨fun k => by unfold B basisDeriv; split_ifs <;> [exact dpSeriesOne_isTruncated hp.pos; exact fun _ h => absurd rfl h],
        0, fun _ h => absurd rfl h, ?_⟩
      funext a
      rw [hlie_formula B ω a, dpSeriesMul_zero_l]
      have hpB : ∀ i, dpPartial a (B i) = 0 := fun i => by
        unfold B basisDeriv; split_ifs <;> [exact dpPartial_one a; exact dpPartial_zero a]
      simp_rw [hpB, dpSeriesMul_zero_r, Finset.sum_const_zero, add_zero]
      rw [show B = singleDeriv dpSeriesOne (p2 k₀) from rfl, dpDerivApply_singleDeriv, dpSeriesMul_one_left]
      have hωa : ω a = (if a = i0 then dpSeriesOne (F := F) else 0) +
          ∑ k : Fin r, (if a = p2 k then dpSeriesVar (p1 k) else 0) := by
        unfold ω contactNormalOmega1 dxForm; simp [Finset.sum_apply]
      rw [hωa, dpPartial_add, dpPartial_sum]
      have h1 : dpPartial (p2 k₀) (if a = i0 then dpSeriesOne (F := F) else 0) = 0 := by
        split_ifs <;> [exact dpPartial_one _; exact dpPartial_zero _]
      have h2 : (∑ k : Fin r, dpPartial (p2 k₀) (if a = p2 k then dpSeriesVar (F := F) (p1 k) else 0)) = 0 := by
        apply Finset.sum_eq_zero; intro k _
        split_ifs
        · by_cases hk : k = k₀
          · subst hk; rw [dpPartial_var_eq, ite_eq_right_iff.mpr (fun h => absurd h.symm (hPart.1 k).2.2)]
          · rw [dpPartial_var_eq, ite_eq_right_iff.mpr (fun h => absurd h.symm (hPart.2.1 k k₀ hk).2.2)]
        · exact dpPartial_zero _
      rw [h1, h2, add_zero]
    refine ⟨dpDerivBracket (fun k α => (-1 : F) * E k α) B,
      ⟨1, fun _ => fun k α => (-1 : F) * E k α, fun _ => B,
        fun _ => ⟨hContact_smul _ _ hE_mem, hB_mem⟩, by funext k; simp⟩, ?_⟩
    intro i
    have hsc : dpDerivBracket (fun k α => (-1 : F) * E k α) B i 0 = (-1 : F) * dpDerivBracket E B i 0 := by
      unfold dpDerivBracket dpDerivApply
      simp only [Pi.sub_apply, Finset.sum_apply, dpSeriesMul_smul_left, dpPartial_smul,
        dpSeriesMul_smul_right, ← Finset.mul_sum]; ring
    rw [hsc, hE_bracket_const B (fun _ => rfl) i]
    by_cases hi : i = p2 k₀
    · subst hi
      have hw : (w (p2 k₀) : F) = 1 := by simp [w, contactPrimitiveWeights, (hPart.1 k₀).2.1]
      rw [hw]; simp [B, basisDeriv, dpSeriesOne]
    · simp [B, basisDeriv, hi]

/-! ### Appendix A: Special Orbits 1, 2, 3 Transitivity -/

private lemma exists_ne_fin {m : ℕ} (hm : 2 ≤ m) (j : Fin m) : ∃ k : Fin m, k ≠ j := by
  by_cases h0 : j.val = 0
  · exact ⟨⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
  · exact ⟨⟨0, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩

private lemma exists_two_ne_fin {m : ℕ} (hm : 3 ≤ m) (i0 : Fin m) :
    ∃ k l : Fin m, k ≠ i0 ∧ l ≠ i0 ∧ k ≠ l := by
  by_cases h0 : i0.val = 0
  · refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩
    all_goals intro h; have := congrArg Fin.val h; dsimp at this; omega
  · by_cases h1 : i0.val = 1
    · refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩
      all_goals intro h; have := congrArg Fin.val h; dsimp at this; omega
    · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_, ?_⟩
      all_goals intro h; have := congrArg Fin.val h; dsimp at this; omega

private lemma exists_third_fin {m : ℕ} (hm : 3 ≤ m) (i0 j : Fin m) :
    ∃ k : Fin m, k ≠ i0 ∧ k ≠ j := by
  rcases exists_two_ne_fin hm i0 with ⟨k, l, hk0, hl0, hkl⟩
  by_cases hkj : k = j
  · exact ⟨l, hl0, fun h => hkl (hkj.trans h.symm)⟩
  · exact ⟨k, hk0, hkj⟩

theorem transitivity_special_123 {F : Type*} [Field F] {p m : ℕ} [CharP F p]
    (hp : Nat.Prime p) (hp3 : 3 < p) (hm : 3 ≤ m)
    (n : Fin m → ℕ) (hn : ∀ i, 0 < n i) :
    IsTransitiveSubalg (InDerivedSubalg (InSpecialAlg (F := F) p n (specialOrbit1Factor F m))) ∧
    IsTransitiveSubalg (InDerivedSubalg (InSpecialAlg (F := F) p n (specialOrbit2Factor F p n))) ∧
    (∀ i0 : Fin m,
      IsTransitiveSubalg (InDerivedSubalg (InSpecialAlg (F := F) p n (specialOrbit3Factor F i0)))) := by
  have hp1 : 1 < p := by omega
  have hdiv_single : ∀ (f : DPSeries F m) (j : Fin m), dpDivergence (singleDeriv f j) = dpPartial j f := by
    intro f j; unfold dpDivergence singleDeriv
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj, dpPartial_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  refine ⟨?_, ?_, ?_⟩
  · -- Orbit 1: volFactor = 1
    intro j
    rcases exists_ne_fin (by omega) j with ⟨k, hkj⟩
    let A := singleDeriv (-dpSeriesVar (F := F) k) j
    let B := basisDeriv (F := F) k
    have hA_mem : InSpecialAlg p n (specialOrbit1Factor F m) A := by
      refine ⟨fun r => by unfold A singleDeriv; split_ifs; exact fun α hne => dpSeriesVar_isTruncated hp1 hn k α (by simpa using hne); exact fun _ h => absurd rfl h, ?_⟩
      unfold specialOrbit1Factor
      rw [hdiv_single, dpDerivApply_singleDeriv, dpPartial_one, dpSeriesMul_zero_r, zero_add]
      have hneg : dpPartial j (-dpSeriesVar (F := F) k) = 0 := by
        ext α; show -(dpPartial j (dpSeriesVar k) α) = 0
        rw [dpPartial_var_eq j k, ite_eq_right_iff.mpr (fun h => absurd h.symm hkj)]; simp
      rw [hneg, dpSeriesMul_zero_r]
    have hB_mem : InSpecialAlg p n (specialOrbit1Factor F m) B := by
      refine ⟨fun r => by unfold B basisDeriv; split_ifs <;> [exact dpSeriesOne_isTruncated hp.pos; exact fun _ h => absurd rfl h], ?_⟩
      unfold specialOrbit1Factor
      rw [show B = singleDeriv dpSeriesOne k from rfl, hdiv_single, dpDerivApply_singleDeriv,
        dpPartial_one, dpSeriesMul_zero_r, add_zero]
    refine ⟨dpDerivBracket A B, ⟨1, fun _ => A, fun _ => B, fun _ => ⟨hA_mem, hB_mem⟩, by funext r; simp⟩, ?_⟩
    intro i
    unfold dpDerivBracket
    show dpDerivApply A (B i) 0 - dpDerivApply B (A i) 0 = _
    rw [dpDerivApply_singleDeriv, show B = singleDeriv dpSeriesOne k from rfl, dpDerivApply_singleDeriv,
      dpSeriesMul_one_left]
    have h1 : dpPartial j (singleDeriv (dpSeriesOne (F := F)) k i) = 0 := by
      unfold singleDeriv; split_ifs <;> [exact dpPartial_one j; exact dpPartial_zero j]
    rw [h1, dpSeriesMul_zero_r, Pi.zero_apply, zero_sub]
    unfold A singleDeriv
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      have hpk : dpPartial k (-dpSeriesVar (F := F) k) = -dpSeriesOne := by
        ext α; show -(dpPartial k (dpSeriesVar k) α) = _
        rw [dpPartial_var_eq k k, ite_eq_left_iff.mpr (fun h => absurd rfl h)]; rfl
      rw [hpk]; simp [dpSeriesOne]
    · simp [hij, dpPartial_zero]
  · -- Orbit 2: volFactor = 1 - x^{(δ_n)}
    intro j
    rcases exists_ne_fin (by omega) j with ⟨k, hkj⟩
    let top := dpTopIndex p n
    have htop_tr : IsTruncated p n (dpSeriesMonomial (F := F) top) := by
      intro α hne i
      have hα : α = top := by by_contra h; exact hne (by simp [dpSeriesMonomial, h])
      subst hα; simp only [top, dpTopIndex]; exact Nat.sub_lt (pow_pos hp.pos _) Nat.one_pos
    have hxk_top : dpSeriesMul (dpSeriesVar (F := F) k) (dpPartial j (dpSeriesMonomial top)) = 0 := by
      -- Since x_k * x^{(δ_n - ε_j)} has k-coordinate p^{n_k} ≥ p^{n_k} while both factors are truncated!
      have htr := dpSeriesMul_isTruncated hp (dpSeriesVar_isTruncated hp1 hn k)
        (dpPartial_isTruncated j htop_tr)
      ext γ
      by_cases h0 : dpSeriesMul (dpSeriesVar (F := F) k) (dpPartial j (dpSeriesMonomial top)) γ = 0
      · exact h0
      · exfalso
        have hbox := htr γ h0 k
        unfold dpSeriesMul at h0
        have hex : ∃ α ∈ dpBoxLe γ,
            dpSeriesVar (F := F) k α * dpPartial j (dpSeriesMonomial top) (fun r => γ r - α r) *
              ∏ r : Fin m, ((γ r).choose (α r) : F) ≠ 0 := by
          by_contra hall; push Not at hall; exact h0 (Finset.sum_eq_zero hall)
        rcases hex with ⟨α, hle, hterm⟩
        have hα : α = dpUnitVec k := by
          by_contra hne; exact hterm (by simp [dpSeriesVar, dpSeriesMonomial, hne])
        have hsub : Function.update (fun r => γ r - α r) j ((γ j - α j) + 1) = top := by
          by_contra hne; exact hterm (by simp [dpPartial, dpSeriesMonomial, hne])
        have hgk := congrFun hsub k
        simp only [Function.update_of_ne hkj, hα, dpUnitVec, Function.update_self, top, dpTopIndex] at hgk
        have hlek := mem_dpBoxLe.mp hle k
        simp only [hα, dpUnitVec, Function.update_self] at hlek
        have hpk : 0 < p ^ n k := pow_pos hp.pos (n k)
        omega
    have htop_top : dpSeriesMul (dpSeriesMonomial (F := F) top) (dpPartial k (dpSeriesMonomial top)) = 0 := by
      have htr := dpSeriesMul_isTruncated hp htop_tr (dpPartial_isTruncated k htop_tr)
      ext γ
      by_cases h0 : dpSeriesMul (dpSeriesMonomial (F := F) top) (dpPartial k (dpSeriesMonomial top)) γ = 0
      · exact h0
      · exfalso
        have hbox := htr γ h0 j
        unfold dpSeriesMul at h0
        have hex : ∃ α ∈ dpBoxLe γ,
            dpSeriesMonomial (F := F) top α * dpPartial k (dpSeriesMonomial top) (fun r => γ r - α r) *
              ∏ r : Fin m, ((γ r).choose (α r) : F) ≠ 0 := by
          by_contra hall; push Not at hall; exact h0 (Finset.sum_eq_zero hall)
        rcases hex with ⟨α, hle, hterm⟩
        have hα : α = top := by by_contra hne; exact hterm (by simp [dpSeriesMonomial, hne])
        have hsub : Function.update (fun r => γ r - α r) k ((γ k - α k) + 1) = top := by
          by_contra hne; exact hterm (by simp [dpPartial, dpSeriesMonomial, hne])
        have hgj := congrFun hsub j
        simp only [Function.update_of_ne (Ne.symm hkj), hα, top, dpTopIndex] at hgj
        have hlej := mem_dpBoxLe.mp hle j
        simp only [hα, top, dpTopIndex] at hlej
        have hpj : 2 ≤ p ^ n j := by
          calc 2 ≤ p := by omega
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ n j := Nat.pow_le_pow_right hp.pos (hn j)
        omega
    let A := singleDeriv (-dpSeriesVar (F := F) k) j
    let B := singleDeriv (dpSeriesOne + dpSeriesMonomial (F := F) top) k
    have hA_mem : InSpecialAlg p n (specialOrbit2Factor F p n) A := by
      refine ⟨fun r => by unfold A singleDeriv; split_ifs; exact fun α hne => dpSeriesVar_isTruncated hp1 hn k α (by simpa using hne); exact fun _ h => absurd rfl h, ?_⟩
      rw [hdiv_single, dpDerivApply_singleDeriv]
      have hdiv0 : dpPartial j (-dpSeriesVar (F := F) k) = 0 := by
        ext α; show -(dpPartial j (dpSeriesVar k) α) = 0
        rw [dpPartial_var_eq j k, ite_eq_right_iff.mpr (fun h => absurd h.symm hkj)]; simp
      rw [hdiv0, dpSeriesMul_zero_r, add_zero]
      unfold specialOrbit2Factor
      rw [dpPartial_sub, dpPartial_one, zero_sub, dpSeriesMul_neg_left, dpSeriesMul_neg_right, neg_neg, hxk_top]
    have hB_mem : InSpecialAlg p n (specialOrbit2Factor F p n) B := by
      refine ⟨fun r => by
        unfold B singleDeriv; split_ifs
        · intro α hne a
          by_cases h1 : dpSeriesOne (F := F) α ≠ 0
          · exact dpSeriesOne_isTruncated hp.pos α h1 a
          · push Not at h1
            exact htop_tr α (fun h0 => hne (by simp [h1, h0])) a
        · exact fun _ h => absurd rfl h, ?_⟩
      rw [hdiv_single, dpDerivApply_singleDeriv]
      unfold specialOrbit2Factor
      rw [dpPartial_add, dpPartial_sub, dpPartial_one, zero_add, zero_sub,
        dpSeriesMul_neg_right, dpSeriesMul_add_left, dpSeriesMul_sub_left,
        dpSeriesMul_one_left, htop_top]
      ext α; simp
    refine ⟨dpDerivBracket A B, ⟨1, fun _ => A, fun _ => B, fun _ => ⟨hA_mem, hB_mem⟩, by funext r; simp⟩, ?_⟩
    intro i
    unfold dpDerivBracket
    show dpDerivApply A (B i) 0 - dpDerivApply B (A i) 0 = _
    rw [dpDerivApply_singleDeriv, dpDerivApply_singleDeriv]
    have h1 : dpPartial j (B i) 0 = 0 := by
      unfold B singleDeriv; split_ifs
      · rw [dpPartial_add, dpPartial_one, zero_add]
        unfold dpPartial dpSeriesMonomial
        have hne : Function.update (0 : Fin m → ℕ) j 1 ≠ top := by
          intro h; have := congrFun h k
          simp only [Function.update_of_ne hkj, Pi.zero_apply, top, dpTopIndex] at this
          have hpk : 2 ≤ p ^ n k := by
            calc 2 ≤ p := by omega
              _ = p ^ 1 := (pow_one p).symm
              _ ≤ p ^ n k := Nat.pow_le_pow_right hp.pos (hn k)
          omega
        simp [hne]
      · rfl
    have hvar0 : dpSeriesVar (F := F) k 0 = 0 := by
      have h0 : (0 : Fin m → ℕ) ≠ dpUnitVec k := by
        intro h; have := congrFun h k; simp [dpUnitVec] at this
      simp [dpSeriesVar, dpSeriesMonomial, h0]
    rw [dpSeriesMul_const0, dpSeriesMul_const0, Pi.neg_apply, hvar0, neg_zero, zero_mul, zero_sub]
    have htop0 : dpSeriesMonomial (F := F) top 0 = 0 := by
      have h0 : (0 : Fin m → ℕ) ≠ top := by
        intro h; have := congrFun h k; simp only [Pi.zero_apply, top, dpTopIndex] at this
        have hpk : 2 ≤ p ^ n k := by
          calc 2 ≤ p := by omega
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ n k := Nat.pow_le_pow_right hp.pos (hn k)
        omega
      simp [dpSeriesMonomial, h0]
    by_cases hij : i = j
    · subst hij
      have hpk : dpPartial k (A i) = -dpSeriesOne := by
        ext α; simp only [A, singleDeriv, ↓reduceIte]
        show -(dpPartial k (dpSeriesVar k) α) = _
        rw [dpPartial_var_eq k k, ite_eq_left_iff.mpr (fun h => absurd rfl h)]; rfl
      rw [hpk]; simp [dpSeriesOne, htop0]
    · have hpk : dpPartial k (A i) = 0 := by simp [A, singleDeriv, hij, dpPartial_zero]
      rw [hpk]; simp [hij]
  · -- Orbit 3: volFactor = exp(x_{i0})
    intro i0 j
    by_cases hji : j = i0
    · subst hji
      rcases exists_two_ne_fin hm j with ⟨k, l, hkj, hlj, hkl⟩
      let xkxl := dpSeriesMul (dpSeriesVar (F := F) k) (dpSeriesVar l)
      let A : DPDeriv F m := singleDeriv (-dpSeriesVar k) j + singleDeriv xkxl l
      let B := basisDeriv (F := F) k
      have hxkxl_tr : IsTruncated p n xkxl :=
        dpSeriesMul_isTruncated hp (dpSeriesVar_isTruncated hp1 hn k) (dpSeriesVar_isTruncated hp1 hn l)
      have hA_mem : InSpecialAlg p n (specialOrbit3Factor F j) A := by
        refine ⟨fun r α hne a => ?_, ?_⟩
        · by_cases h1 : singleDeriv (-dpSeriesVar (F := F) k) j r α ≠ 0
          · unfold singleDeriv at h1; split_ifs at h1
            · exact dpSeriesVar_isTruncated hp1 hn k α (by simpa using h1) a
            · exact absurd rfl h1
          · push Not at h1
            have h2 : singleDeriv xkxl l r α ≠ 0 := fun h0 => hne (by simp [A, h1, h0])
            unfold singleDeriv at h2; split_ifs at h2
            · exact hxkxl_tr α h2 a
            · exact absurd rfl h2
        · have hDA : dpDerivApply A (dpExp (F := F) j) = dpSeriesMul (-dpSeriesVar k) (dpExp j) := by
            unfold dpDerivApply
            rw [Finset.sum_eq_single j]
            · rw [dpPartial_exp_eq j j, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
              have hAj : A j = -dpSeriesVar k := by simp [A, singleDeriv, Ne.symm hlj]
              rw [hAj]
            · intro r _ hrj; rw [dpPartial_exp_eq r j, ite_eq_right_iff.mpr (fun h => absurd h hrj), dpSeriesMul_zero_r]
            · intro hj; exact absurd (Finset.mem_univ j) hj
          have hdivA : dpDivergence A = dpSeriesVar (F := F) k := by
            have hadd : dpDivergence A = dpDivergence (singleDeriv (-dpSeriesVar (F := F) k) j) +
                dpDivergence (singleDeriv xkxl l) := by
              unfold dpDivergence A; simp_rw [Pi.add_apply, dpPartial_add, Finset.sum_add_distrib]
            rw [hadd, hdiv_single, hdiv_single]
            have h1 : dpPartial j (-dpSeriesVar (F := F) k) = 0 := by
              ext α; show -(dpPartial j (dpSeriesVar k) α) = 0
              rw [dpPartial_var_eq j k, ite_eq_right_iff.mpr (fun h => absurd h.symm hkj)]; simp
            have h2 : dpPartial l xkxl = dpSeriesVar (F := F) k := by
              unfold xkxl
              rw [dpPartial_mul, dpPartial_var_eq l k, ite_eq_right_iff.mpr (fun h => absurd h.symm hkl),
                dpSeriesMul_zero_l, zero_add, dpPartial_var_eq l l,
                ite_eq_left_iff.mpr (fun h => absurd rfl h), dpSeriesMul_one_right]
            rw [h1, h2, zero_add]
          unfold specialOrbit3Factor
          rw [hDA, hdivA, dpSeriesMul_neg_left, dpSeriesMul_comm (dpExp j), neg_add_cancel]
      have hB_mem : InSpecialAlg p n (specialOrbit3Factor F j) B := by
        refine ⟨fun r => by unfold B basisDeriv; split_ifs <;> [exact dpSeriesOne_isTruncated hp.pos; exact fun _ h => absurd rfl h], ?_⟩
        rw [show B = singleDeriv dpSeriesOne k from rfl, hdiv_single, dpDerivApply_singleDeriv,
          dpPartial_one, dpSeriesMul_zero_r, add_zero]
        unfold specialOrbit3Factor
        rw [dpPartial_exp_eq k j, ite_eq_right_iff.mpr (fun h => absurd h hkj), dpSeriesMul_zero_r]
      refine ⟨dpDerivBracket A B, ⟨1, fun _ => A, fun _ => B, fun _ => ⟨hA_mem, hB_mem⟩, by funext r; simp⟩, ?_⟩
      intro i
      unfold dpDerivBracket
      show dpDerivApply A (B i) 0 - dpDerivApply B (A i) 0 = _
      have h1 : dpDerivApply A (B i) = 0 := by
        unfold dpDerivApply B basisDeriv; apply Finset.sum_eq_zero; intro r _
        split_ifs <;> [rw [dpPartial_one, dpSeriesMul_zero_r]; rw [dpPartial_zero, dpSeriesMul_zero_r]]
      rw [h1, Pi.zero_apply, zero_sub, show B = singleDeriv dpSeriesOne k from rfl,
        dpDerivApply_singleDeriv, dpSeriesMul_one_left]
      by_cases hij : i = j
      · subst hij
        have hAi : A i = -dpSeriesVar (F := F) k := by simp [A, singleDeriv, Ne.symm hlj]
        rw [hAi]
        have hpk : dpPartial k (-dpSeriesVar (F := F) k) = -dpSeriesOne := by
          ext α; show -(dpPartial k (dpSeriesVar k) α) = _
          rw [dpPartial_var_eq k k, ite_eq_left_iff.mpr (fun h => absurd rfl h)]; rfl
        rw [hpk]; simp [dpSeriesOne]
      · by_cases hil : i = l
        · subst hil
          have hAi : A i = xkxl := by simp [A, singleDeriv, hij]
          rw [hAi]
          have hpk : dpPartial k xkxl = dpSeriesVar (F := F) i := by
            unfold xkxl; rw [dpPartial_mul, dpPartial_var_eq k k, ite_eq_left_iff.mpr (fun h => absurd rfl h),
              dpSeriesMul_one_left, dpPartial_var_eq k i, ite_eq_right_iff.mpr (fun h => absurd h hkl),
              dpSeriesMul_zero_r, add_zero]
          rw [hpk]
          have h0 : (0 : Fin m → ℕ) ≠ dpUnitVec i := by
            intro h; have := congrFun h i; simp [dpUnitVec] at this
          simp [hij, dpSeriesVar, dpSeriesMonomial, h0]
        · have hAi : A i = 0 := by simp [A, singleDeriv, hij, hil]
          rw [hAi, dpPartial_zero]; simp [hij]
    · rcases exists_third_fin hm i0 j with ⟨k, hki0, hkj⟩
      let A := singleDeriv (-dpSeriesVar (F := F) k) j
      let B := basisDeriv (F := F) k
      have hA_mem : InSpecialAlg p n (specialOrbit3Factor F i0) A := by
        refine ⟨fun r => by unfold A singleDeriv; split_ifs; exact fun α hne => dpSeriesVar_isTruncated hp1 hn k α (by simpa using hne); exact fun _ h => absurd rfl h, ?_⟩
        rw [hdiv_single, dpDerivApply_singleDeriv]
        have hdiv0 : dpPartial j (-dpSeriesVar (F := F) k) = 0 := by
          ext α; show -(dpPartial j (dpSeriesVar k) α) = 0
          rw [dpPartial_var_eq j k, ite_eq_right_iff.mpr (fun h => absurd h.symm hkj)]; simp
        unfold specialOrbit3Factor
        rw [hdiv0, dpSeriesMul_zero_r, add_zero, dpPartial_exp_eq j i0,
          ite_eq_right_iff.mpr (fun h => absurd h hji), dpSeriesMul_zero_r]
      have hB_mem : InSpecialAlg p n (specialOrbit3Factor F i0) B := by
        refine ⟨fun r => by unfold B basisDeriv; split_ifs <;> [exact dpSeriesOne_isTruncated hp.pos; exact fun _ h => absurd rfl h], ?_⟩
        rw [show B = singleDeriv dpSeriesOne k from rfl, hdiv_single, dpDerivApply_singleDeriv,
          dpPartial_one, dpSeriesMul_zero_r, add_zero]
        unfold specialOrbit3Factor
        rw [dpPartial_exp_eq k i0, ite_eq_right_iff.mpr (fun h => absurd h hki0), dpSeriesMul_zero_r]
      refine ⟨dpDerivBracket A B, ⟨1, fun _ => A, fun _ => B, fun _ => ⟨hA_mem, hB_mem⟩, by funext r; simp⟩, ?_⟩
      intro i
      unfold dpDerivBracket
      show dpDerivApply A (B i) 0 - dpDerivApply B (A i) 0 = _
      rw [dpDerivApply_singleDeriv, show B = singleDeriv dpSeriesOne k from rfl, dpDerivApply_singleDeriv,
        dpSeriesMul_one_left]
      have h1 : dpPartial j (singleDeriv (dpSeriesOne (F := F)) k i) = 0 := by
        unfold singleDeriv; split_ifs <;> [exact dpPartial_one j; exact dpPartial_zero j]
      rw [h1, dpSeriesMul_zero_r, Pi.zero_apply, zero_sub]
      unfold A singleDeriv
      by_cases hij : i = j
      · subst hij; simp only [↓reduceIte]
        have hpk : dpPartial k (-dpSeriesVar (F := F) k) = -dpSeriesOne := by
          ext α; show -(dpPartial k (dpSeriesVar k) α) = _
          rw [dpPartial_var_eq k k, ite_eq_left_iff.mpr (fun h => absurd rfl h)]; rfl
        rw [hpk]; simp [dpSeriesOne]
      · simp [hij, dpPartial_zero]

/-! ### Full Proof of Lemma 2.2 -/

/-- Proof of Lemma 2.2 (`lem_2_2_faithful`). -/
theorem lem_2_2_faithful_proof
    {F : Type*} [Field F] [Infinite F] {p : ℕ} [CharP F p] (hp : Nat.Prime p) (hp3 : 3 < p) :
    (∀ {m : ℕ} (n : Fin m → ℕ) (w : Fin m → ℤ) (t : Fˣ),
      (∀ i, 0 < n i) →
      InDPAutGroup p n (diagMap w t) ∧
      (∀ f : DPSeries F m, dpApply (diagMap w t) f = diagApply w t f) ∧
      (∀ ω : Omega2 F m, IsAltOmega2 ω → dpPullback2 (diagMap w t) ω = diagApply2 w t ω)) ∧
    (∀ {m : ℕ} (n : Fin m → ℕ) (L : DPDeriv F m → Prop) (w : Fin m → ℤ),
      (∀ i, 0 < n i) →
      IsTransitiveSubalg L →
      (∀ D, L D → InTruncDeriv p n D) →
      (∀ (t : Fˣ) (D : DPDeriv F m), L D → L (dpConjDeriv (diagMap w t) (diagMap (fun i => -w i) t) D)) →
      (∃ i : Fin m, w i ≠ 0) →
      (∃ (t : Fˣ) (D : DPDeriv F m), L D ∧
        dpConjDeriv (diagMap w t) (diagMap (fun i => -w i) t) D ≠ D) ∧
      (IsPrimitiveWeights w →
        (∀ t : Fˣ, (∀ D, L D → dpConjDeriv (diagMap w t) (diagMap (fun i => -w i) t) D = D) → t = 1) ∧
        (∃ D : DPDeriv F m, L D ∧ dpDerivBracket (eulerDeriv w) D ≠ 0))) ∧
    (∀ (m : ℕ) (n : Fin m → ℕ), (∀ i, 0 < n i) → IsTransitiveSubalg (InTruncDeriv (F := F) p n)) ∧
    (∀ (r : ℕ) (_ : 0 < r) (n : Fin (2 * r + 1) → ℕ) (_ : ∀ i, 0 < n i)
       (i0 : Fin (2 * r + 1)) (p1 p2 : Fin r → Fin (2 * r + 1))
       (_ : IsContactPartition i0 p1 p2) (f : DPSeries F (2 * r + 1))
       (_ : IsTruncated p n f) (_ : IsUnit (f 0)),
      IsTransitiveSubalg
        (InDerivedSubalg (InContactAlg p n (fun j => dpSeriesMul f (contactNormalOmega1 F i0 p1 p2 j))))) ∧
    (∀ (m : ℕ) (_ : 3 ≤ m) (n : Fin m → ℕ), (∀ i, 0 < n i) →
      IsTransitiveSubalg (InDerivedSubalg (InSpecialAlg (F := F) p n (specialOrbit1Factor F m))) ∧
      IsTransitiveSubalg (InDerivedSubalg (InSpecialAlg (F := F) p n (specialOrbit2Factor F p n))) ∧
      (∀ i0 : Fin m,
        IsTransitiveSubalg (InDerivedSubalg (InSpecialAlg (F := F) p n (specialOrbit3Factor F i0))))) ∧
    (∀ (r : ℕ) (_ : 0 < r) (n : Fin (2 * r) → ℕ) (ω : Omega2 F (2 * r)),
      (∀ i, 0 < n i) → IsFirstKindForm p n ω →
      IsTransitiveSubalg (InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p n ω)))) ∧
    (∀ (r : ℕ) (_ : 0 < r) (n : Fin (2 * r) → ℕ) (_ : ∀ i, 0 < n i)
       (i0 : Fin (2 * r)) (p1 p2 : Fin r → Fin (2 * r)) (_ : IsPairPartition p1 p2),
      IsTransitiveSubalg
        (InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p n (ham2NormalOmega2 F i0 p1 p2))))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m n w t hn
    exact ⟨inDPAutGroup_diagMap (by omega) n hn w t, dpApply_diagMap w t,
      fun ω halt => dpPullback2_diagMap w t halt⟩
  · intro m n L w _ hTrans _ _ ⟨i₀, hi₀⟩
    constructor
    · rcases exists_unit_zpow_ne_one (F := F) (neg_ne_zero.mpr hi₀) with ⟨t, ht⟩
      rcases hTrans i₀ with ⟨D, hDL, hD0⟩
      refine ⟨t, D, hDL, fun heq => ht ?_⟩
      have h0 := congrFun (congrFun heq i₀) 0
      rw [dpConjDeriv_diagMap] at h0
      simp only [Pi.zero_apply, Nat.cast_zero, mul_zero, Finset.sum_const_zero, zero_sub,
        hD0 i₀, ↓reduceIte, mul_one] at h0
      exact Units.ext h0
    · intro hPrim
      constructor
      · intro t hfix
        have hall : ∀ i : Fin m, t ^ (w i) = 1 := by
          intro i
          rcases hTrans i with ⟨D, hDL, hD0⟩
          have h0 := congrFun (congrFun (hfix D hDL) i) 0
          rw [dpConjDeriv_diagMap] at h0
          simp only [Pi.zero_apply, Nat.cast_zero, mul_zero, Finset.sum_const_zero, zero_sub,
            hD0 i, ↓reduceIte, mul_one] at h0
          have hneg : t ^ (-w i) = 1 := Units.ext h0
          rw [zpow_neg] at hneg
          exact inv_eq_one.mp hneg
        have hg := units_zpow_eq_one_of_gcd hall
        rw [hPrim, pow_one] at hg
        exact hg
      · have hnotall : ∃ i : Fin m, ¬((p : ℤ) ∣ w i) := by
          by_contra hall; push Not at hall
          have hdvd : p ∣ weightGcd w := by
            unfold weightGcd
            apply Finset.dvd_gcd; intro i _
            exact Int.natCast_dvd.mp (hall i)
          rw [hPrim] at hdvd
          have := Nat.le_of_dvd Nat.one_pos hdvd
          omega
        rcases hnotall with ⟨i, hi⟩
        rcases hTrans i with ⟨D, hDL, hD0⟩
        refine ⟨D, hDL, fun h0 => hi ?_⟩
        have hval := congrFun (congrFun h0 i) 0
        unfold dpDerivBracket dpDerivApply at hval
        simp only [Pi.sub_apply, Pi.zero_apply, Finset.sum_apply] at hval
        have hleft : (∑ j : Fin m, dpSeriesMul (eulerDeriv (F := F) w j) (dpPartial j (D i)) 0) = 0 := by
          apply Finset.sum_eq_zero; intro j _
          have h0ne : (0 : Fin m → ℕ) ≠ dpUnitVec j := by
            intro h; have := congrFun h j; simp [dpUnitVec] at this
          rw [dpSeriesMul_const0]; simp [eulerDeriv, h0ne]
        have hright : (∑ j : Fin m, dpSeriesMul (D j) (dpPartial j (eulerDeriv (F := F) w i)) 0) = (w i : F) := by
          rw [Finset.sum_eq_single i]
          · have hEi : eulerDeriv (F := F) w i = fun α => (w i : F) * dpSeriesVar i α := by
              ext α; by_cases h : α = dpUnitVec i <;> simp [eulerDeriv, dpSeriesVar, dpSeriesMonomial, h]
            rw [hEi, dpPartial_smul, dpPartial_var_eq i i,
              ite_eq_left_iff.mpr (fun h => absurd rfl h), dpSeriesMul_smul_right,
              dpSeriesMul_one_right]
            show (w i : F) * D i 0 = (w i : F)
            rw [hD0 i]; simp
          · intro j _ hji
            have hEi : eulerDeriv (F := F) w i = fun α => (w i : F) * dpSeriesVar i α := by
              ext α; by_cases h : α = dpUnitVec i <;> simp [eulerDeriv, dpSeriesVar, dpSeriesMonomial, h]
            rw [hEi, dpPartial_smul, dpPartial_var_eq j i, ite_eq_right_iff.mpr (fun h => absurd h hji)]
            have hz : (fun α : Fin m → ℕ => (w i : F) * (0 : DPSeries F m) α) = 0 := by ext α; simp
            rw [hz, dpSeriesMul_zero_r]; rfl
          · intro hi'; exact absurd (Finset.mem_univ i) hi'
        rw [hleft, hright, zero_sub, neg_eq_zero] at hval
        exact (CharP.intCast_eq_zero_iff F p (w i)).mp hval
  · intro m n _ j
    refine ⟨basisDeriv j, fun k => by unfold basisDeriv; split_ifs <;> [exact dpSeriesOne_isTruncated hp.pos; exact fun _ h => absurd rfl h], ?_⟩
    intro i; unfold basisDeriv; split_ifs <;> simp [dpSeriesOne]
  · intro r hr n hn i0 p1 p2 hPart f hf hu
    exact transitivity_contact hp hp3 hr n hn i0 p1 p2 hPart f hf hu
  · intro m hm n hn
    exact transitivity_special_123 hp hp3 hm n hn
  · intro r hr n ω hn hω
    exact transitivity_h1 hp hp3 hr n hn ω hω
  · intro r hr n hn i0 p1 p2 hPart
    exact transitivity_h2 hp hp3 hr n hn i0 p1 p2 hPart

end PremetStrade

end
