/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import PremetStrade.Defs.DividedPower
public import PremetStrade.Defs.SkryabinForms
public import PremetStrade.Defs.ExternalInputs
public import PremetStrade.Proofs.Prop21
public import PremetStrade.Proofs.Thm31
public import PremetStrade.Proofs.DividedPowerBasics
public import PremetStrade.Proofs.DiagTorus
public import PremetStrade.Proofs.TransitivityH
public import PremetStrade.Proofs.Lem22Transitivity

@[expose] public section

namespace PremetStrade

open Lane2

/-! ### Diagonal Torus Equivariance of Special, Contact, Hamiltonian, and Derived Subalgebras -/

private lemma t24_dpSeriesMul_const0 {F : Type*} [CommRing F] {m : ℕ} (f g : DPSeries F m) :
    dpSeriesMul f g 0 = f 0 * g 0 := by
  unfold dpSeriesMul
  rw [Finset.sum_eq_single (0 : Fin m → ℕ)]
  · have hz : (fun _ : Fin m => (0 : ℕ)) = 0 := rfl
    simp [hz]
  · intro α hα hα0
    exfalso; apply hα0; ext i
    exact Nat.eq_zero_of_le_zero (mem_dpBoxLe.mp hα i)
  · intro hn; exact absurd (mem_dpBoxLe.mpr fun _ => le_rfl) hn

private lemma t24_dpPartial_one {F : Type*} [CommRing F] {m : ℕ} (j : Fin m) :
    dpPartial j (dpSeriesOne (F := F) (m := m)) = 0 := by
  ext α; unfold dpPartial dpSeriesOne
  have hne : Function.update α j (α j + 1) ≠ 0 := by
    intro h; have := congrFun h j; simp at this
  simp [hne]

private lemma t24_dpSeriesOne_isTruncated {F : Type*} [CommRing F] {p m : ℕ} (hp : 0 < p)
    {n : Fin m → ℕ} : IsTruncated p n (dpSeriesOne (F := F)) := by
  intro α hne i
  have hα : α = 0 := by by_contra h; exact hne (by simp [dpSeriesOne, h])
  subst hα; exact pow_pos hp (n i)

private lemma t24_dpDerivApply_smul_right {F : Type*} [CommRing F] {m : ℕ}
    (E : DPDeriv F m) (c : F) (f : DPSeries F m) :
    dpDerivApply E (fun α => c * f α) = fun α => c * dpDerivApply E f α := by
  unfold dpDerivApply
  simp_rw [dpPartial_smul, dpSeriesMul_smul_right]
  ext α; simp only [Finset.sum_apply, Finset.mul_sum]

private lemma t24_list_mul_sum {F : Type*} [CommRing F] (c : F) (L : List F) :
    c * L.sum = (L.map (c * ·)).sum := by
  induction L with
  | nil => simp
  | cons a rest ih => simp [mul_add, ih]

private lemma t24_list_sum_mul {F : Type*} [CommRing F] (L : List F) (c : F) :
    L.sum * c = (L.map (· * c)).sum := by
  induction L with
  | nil => simp
  | cons a rest ih => simp [add_mul, ih]

private lemma dpSeriesMul_diagApply {F : Type*} [CommRing F] {m : ℕ}
    (w : Fin m → ℤ) (t : Fˣ) (f g : DPSeries F m) :
    dpSeriesMul (diagApply w t f) (diagApply w t g) = diagApply w t (dpSeriesMul f g) := by
  ext γ
  unfold dpSeriesMul diagApply
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hle := mem_dpBoxLe.mp hα
  have hsum : (∑ i : Fin m, w i * (α i : ℤ)) + (∑ i : Fin m, w i * ((γ i - α i : ℕ) : ℤ)) =
      ∑ i : Fin m, w i * (γ i : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsub : ((γ i - α i : ℕ) : ℤ) = (γ i : ℤ) - (α i : ℤ) := Int.ofNat_sub (hle i)
    rw [hsub]; ring
  calc (((t ^ (∑ i, w i * (α i : ℤ)) : Fˣ) : F) * f α) *
          (((t ^ (∑ i, w i * ((γ i - α i : ℕ) : ℤ)) : Fˣ) : F) * g (fun i => γ i - α i)) *
          ∏ i, ((γ i).choose (α i) : F)
      = (((t ^ (∑ i, w i * (α i : ℤ)) : Fˣ) : F) *
          ((t ^ (∑ i, w i * ((γ i - α i : ℕ) : ℤ)) : Fˣ) : F)) *
          (f α * g (fun i => γ i - α i) * ∏ i, ((γ i).choose (α i) : F)) := by ring
    _ = ((t ^ (∑ i, w i * (γ i : ℤ)) : Fˣ) : F) *
          (f α * g (fun i => γ i - α i) * ∏ i, ((γ i).choose (α i) : F)) := by
          rw [← Units.val_mul, ← zpow_add, hsum]

private lemma dpPartial_diagApply {F : Type*} [CommRing F] {m : ℕ}
    (w : Fin m → ℤ) (t : Fˣ) (j : Fin m) (f : DPSeries F m) :
    dpPartial j (diagApply w t f) =
      fun α => ((t ^ (w j) : Fˣ) : F) * diagApply w t (dpPartial j f) α := by
  ext α
  unfold dpPartial diagApply
  have hsum : (∑ i : Fin m, w i * ((Function.update α j (α j + 1) i : ℕ) : ℤ)) =
      w j + ∑ i : Fin m, w i * (α i : ℤ) := by
    have hpt : ∀ i : Fin m,
        w i * ((Function.update α j (α j + 1) i : ℕ) : ℤ) =
        (if i = j then w j else 0) + w i * (α i : ℤ) := by
      intro i
      by_cases hij : i = j
      · subst hij; simp only [Function.update_self, Nat.cast_add, Nat.cast_one, ↓reduceIte]; ring
      · simp [hij]
    simp_rw [hpt, Finset.sum_add_distrib]
    simp
  rw [hsum, zpow_add, Units.val_mul, mul_assoc]

private lemma dpDerivApply_diagConj {F : Type*} [CommRing F] {m : ℕ}
    (w : Fin m → ℤ) (t : Fˣ) (D : DPDeriv F m) (f : DPSeries F m) :
    dpDerivApply (dpConjDeriv (diagMap w t) (diagMap (fun i => -w i) t) D) (diagApply w t f) =
      diagApply w t (dpDerivApply D f) := by
  unfold dpDerivApply
  rw [dpConjDeriv_diagMap]
  have hsum : (∑ j : Fin m, dpSeriesMul
      (fun α => ((t ^ ((∑ r, w r * (α r : ℤ)) - w j) : Fˣ) : F) * D j α)
      (dpPartial j (diagApply w t f))) =
      ∑ j : Fin m, diagApply w t (dpSeriesMul (D j) (dpPartial j f)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [dpPartial_diagApply, dpSeriesMul_smul_right]
    have hDj : (fun α => ((t ^ ((∑ r, w r * (α r : ℤ)) - w j) : Fˣ) : F) * D j α) =
        fun α => ((t ^ (-w j) : Fˣ) : F) * diagApply w t (D j) α := by
      ext α; unfold diagApply
      rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_comm, ← sub_eq_add_neg]
    rw [hDj, dpSeriesMul_smul_left, dpSeriesMul_diagApply]
    ext α
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one, one_mul]
  rw [hsum]
  ext α; simp [diagApply, Finset.mul_sum]

private lemma dpDerivBracket_diagConj {F : Type*} [CommRing F] {m : ℕ}
    (w : Fin m → ℤ) (t : Fˣ) (D₁ D₂ : DPDeriv F m) :
    dpDerivBracket
      (dpConjDeriv (diagMap w t) (diagMap (fun i => -w i) t) D₁)
      (dpConjDeriv (diagMap w t) (diagMap (fun i => -w i) t) D₂) =
    dpConjDeriv (diagMap w t) (diagMap (fun i => -w i) t) (dpDerivBracket D₁ D₂) := by
  funext j
  have hsub : ∀ D : DPDeriv F m,
      dpConjDeriv (diagMap w t) (diagMap (fun i => -w i) t) D j =
      fun α => ((t ^ (-w j) : Fˣ) : F) * diagApply w t (D j) α := by
    intro D; ext α; rw [dpConjDeriv_diagMap]; unfold diagApply
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_comm, ← sub_eq_add_neg]
  rw [hsub (dpDerivBracket D₁ D₂)]
  unfold dpDerivBracket
  rw [hsub D₁, hsub D₂, t24_dpDerivApply_smul_right, t24_dpDerivApply_smul_right,
    dpDerivApply_diagConj, dpDerivApply_diagConj]
  ext α; simp only [Pi.sub_apply, diagApply]; ring

lemma diagConj_preserves_derived {F : Type*} [CommRing F] {m : ℕ}
    (w : Fin m → ℤ) (S : DPDeriv F m → Prop)
    (hS : ∀ (t : Fˣ) (D : DPDeriv F m), S D → S (dpConjDeriv (diagMap w t) (diagMap (fun i => -w i) t) D)) :
    ∀ (t : Fˣ) (D : DPDeriv F m),
      InDerivedSubalg S D →
      InDerivedSubalg S (dpConjDeriv (diagMap w t) (diagMap (fun i => -w i) t) D) := by
  intro t D hD
  rcases hD with ⟨k, A, B, hAB, rfl⟩
  refine ⟨k, fun r => dpConjDeriv (diagMap w t) (diagMap (fun i => -w i) t) (A r),
    fun r => dpConjDeriv (diagMap w t) (diagMap (fun i => -w i) t) (B r),
    fun r => ⟨hS t _ (hAB r).1, hS t _ (hAB r).2⟩, ?_⟩
  funext j; ext α
  simp_rw [dpDerivBracket_diagConj, dpConjDeriv_diagMap]
  simp only [Finset.sum_apply, Finset.mul_sum]

lemma diagConj_preserves_trunc {F : Type*} [CommRing F] {p m : ℕ} {n : Fin m → ℕ}
    (w : Fin m → ℤ) (t : Fˣ) (D : DPDeriv F m) (hD : InTruncDeriv p n D) :
    InTruncDeriv p n (dpConjDeriv (diagMap w t) (diagMap (fun i => -w i) t) D) := by
  intro j α hne
  rw [dpConjDeriv_diagMap] at hne
  exact hD j α (fun h0 => hne (by simp [h0]))

lemma diagConj_preserves_special {F : Type*} [CommRing F] {p m : ℕ} {n : Fin m → ℕ}
    (w : Fin m → ℤ) (vol : DPSeries F m)
    (hVol : ∀ t : Fˣ, diagApply w t vol = vol) :
    ∀ (t : Fˣ) (D : DPDeriv F m),
      InSpecialAlg p n vol D →
      InSpecialAlg p n vol (dpConjDeriv (diagMap w t) (diagMap (fun i => -w i) t) D) := by
  intro t D ⟨hD, hsp⟩
  refine ⟨diagConj_preserves_trunc w t D hD, ?_⟩
  have hdiv : dpDivergence (dpConjDeriv (diagMap w t) (diagMap (fun i => -w i) t) D) =
      diagApply w t (dpDivergence D) := by
    unfold dpDivergence
    have hpt : ∀ j : Fin m,
        dpPartial j (dpConjDeriv (diagMap w t) (diagMap (fun i => -w i) t) D j) =
        diagApply w t (dpPartial j (D j)) := by
      intro j
      have hDj : dpConjDeriv (diagMap w t) (diagMap (fun i => -w i) t) D j =
          fun α => ((t ^ (-w j) : Fˣ) : F) * diagApply w t (D j) α := by
        ext α; rw [dpConjDeriv_diagMap]; unfold diagApply
        rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_comm, ← sub_eq_add_neg]
      rw [hDj, dpPartial_smul, dpPartial_diagApply]
      ext α; rw [← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_mul]
    simp_rw [hpt]
    ext α; simp [diagApply, Finset.mul_sum]
  rw [← hVol t, dpDerivApply_diagConj, hdiv, dpSeriesMul_diagApply]
  ext α
  have h0 := congrFun hsp α
  simp only [Pi.add_apply, Pi.zero_apply] at h0
  simp only [Pi.add_apply, diagApply, Pi.zero_apply]
  rw [← mul_add, h0, mul_zero]

lemma diagConj_preserves_contact {F : Type*} [Field F] {p m : ℕ} [CharP F p] (_hp : Nat.Prime p)
    {n : Fin m → ℕ} (_hn : ∀ i, 0 < n i) (w : Fin m → ℤ) (η : Omega1 F m) (c : ℤ)
    (hη : ∀ t : Fˣ, diagApply1 w t η = fun j α => ((t ^ c : Fˣ) : F) * η j α) :
    ∀ (t : Fˣ) (D : DPDeriv F m),
      InContactAlg p n η D →
      InContactAlg p n η (dpConjDeriv (diagMap w t) (diagMap (fun i => -w i) t) D) := by
  intro t D ⟨hD, g, hg_tr, hlie⟩
  refine ⟨diagConj_preserves_trunc w t D hD, diagApply w t g,
    fun α hne => hg_tr α (fun h0 => hne (by simp [diagApply, h0])), ?_⟩
  have hlie_formula : ∀ (E : DPDeriv F m) (ξ : Omega1 F m) (j : Fin m),
      dpLieDeriv1 E ξ j = dpDerivApply E (ξ j) + ∑ i : Fin m, dpSeriesMul (ξ i) (dpPartial j (E i)) := by
    intro E ξ j
    unfold dpLieDeriv1 extD0 dpInterior1 dpInterior2 extD1 dpDerivApply
    simp_rw [dpPartial_sum, dpPartial_mul, dpSeriesMul_sub_right, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hcomm : (∑ i : Fin m, dpSeriesMul (dpPartial j (E i)) (ξ i)) =
        ∑ i : Fin m, dpSeriesMul (ξ i) (dpPartial j (E i)) :=
      Finset.sum_congr rfl fun i _ => dpSeriesMul_comm _ _
    rw [hcomm]; ext α; simp only [Pi.add_apply, Pi.sub_apply]; ring
  funext j
  have hη_diag : ∀ i, diagApply w t (η i) = fun α => ((t ^ (c - w i) : Fˣ) : F) * η i α := by
    intro i; ext α
    have h1 := congrFun (congrFun (hη t) i) α
    unfold diagApply1 at h1
    unfold diagApply
    have hmul : ((t ^ w i : Fˣ) : F) * (((t ^ (∑ r, w r * (α r : ℤ)) : Fˣ) : F) * η i α) =
        ((t ^ c : Fˣ) : F) * η i α := by
      rw [← mul_assoc, ← Units.val_mul, ← zpow_add]; exact h1
    have hinv := congrArg (fun x => ((t ^ (-w i) : Fˣ) : F) * x) hmul
    simp only [← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel_left] at hinv
    rw [hinv, sub_eq_add_neg, add_comm]
  have hDj : ∀ i, dpConjDeriv (diagMap w t) (diagMap (fun k => -w k) t) D i =
      fun α => ((t ^ (-w i) : Fˣ) : F) * diagApply w t (D i) α := by
    intro i; ext α; rw [dpConjDeriv_diagMap]; unfold diagApply
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_comm, ← sub_eq_add_neg]
  have hEq : dpLieDeriv1 (dpConjDeriv (diagMap w t) (diagMap (fun k => -w k) t) D) η j =
      fun α => ((t ^ (w j - c) : Fˣ) : F) * diagApply w t (dpLieDeriv1 D η j) α := by
    rw [hlie_formula, hlie_formula]
    have h1 : dpDerivApply (dpConjDeriv (diagMap w t) (diagMap (fun k => -w k) t) D) (η j) =
        fun α => ((t ^ (w j - c) : Fˣ) : F) * diagApply w t (dpDerivApply D (η j)) α := by
      have hηj : η j = fun α => ((t ^ (w j - c) : Fˣ) : F) * diagApply w t (η j) α := by
        ext α; rw [hη_diag j, ← mul_assoc, ← Units.val_mul, ← zpow_add]
        have : w j - c + (c - w j) = 0 := by ring
        rw [this, zpow_zero, Units.val_one, one_mul]
      conv_lhs => rw [hηj]
      rw [t24_dpDerivApply_smul_right, dpDerivApply_diagConj]
    have h2 : (∑ i : Fin m, dpSeriesMul (η i) (dpPartial j (dpConjDeriv (diagMap w t) (diagMap (fun k => -w k) t) D i))) =
        fun α => ((t ^ (w j - c) : Fˣ) : F) * diagApply w t (∑ i : Fin m, dpSeriesMul (η i) (dpPartial j (D i))) α := by
      have hterm : ∀ i : Fin m,
          dpSeriesMul (η i) (dpPartial j (dpConjDeriv (diagMap w t) (diagMap (fun k => -w k) t) D i)) =
          fun α => ((t ^ (w j - c) : Fˣ) : F) * diagApply w t (dpSeriesMul (η i) (dpPartial j (D i))) α := by
        intro i
        have hηi : η i = fun α => ((t ^ (w i - c) : Fˣ) : F) * diagApply w t (η i) α := by
          ext α; rw [hη_diag i, ← mul_assoc, ← Units.val_mul, ← zpow_add]
          have : w i - c + (c - w i) = 0 := by ring
          rw [this, zpow_zero, Units.val_one, one_mul]
        conv_lhs => rw [hηi]
        rw [hDj i, dpPartial_smul, dpPartial_diagApply, dpSeriesMul_smul_left, dpSeriesMul_smul_right,
          dpSeriesMul_smul_right, dpSeriesMul_diagApply]
        ext α
        rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
        have hexp : w i - c + -w i + w j = w j - c := by ring
        rw [hexp]
      simp_rw [hterm]
      ext α; simp only [Finset.sum_apply, diagApply, Finset.mul_sum]
    rw [h1, h2]
    ext α; simp only [Pi.add_apply, diagApply]; ring
  rw [hEq, hlie]
  dsimp only
  rw [← dpSeriesMul_diagApply]
  ext α
  have hηj : diagApply w t (η j) = fun β => ((t ^ (c - w j) : Fˣ) : F) * η j β := hη_diag j
  rw [hηj, dpSeriesMul_smul_right]
  rw [← mul_assoc, ← Units.val_mul, ← zpow_add]
  have : w j - c + (c - w j) = 0 := by ring
  rw [this, zpow_zero, Units.val_one, one_mul]

lemma diagConj_preserves_hamiltonian {F : Type*} [CommRing F] {p m : ℕ} {n : Fin m → ℕ}
    (w : Fin m → ℤ) (ω : Omega2 F m) (c : ℤ)
    (hω : ∀ t : Fˣ, diagApply2 w t ω = fun i j α => ((t ^ c : Fˣ) : F) * ω i j α) :
    ∀ (t : Fˣ) (D : DPDeriv F m),
      InHamiltonianAlg p n ω D →
      InHamiltonianAlg p n ω (dpConjDeriv (diagMap w t) (diagMap (fun i => -w i) t) D) := by
  intro t D ⟨hD, hlie⟩
  refine ⟨diagConj_preserves_trunc w t D hD, ?_⟩
  have hω_diag : ∀ i j, diagApply w t (ω i j) = fun α => ((t ^ (c - w i - w j) : Fˣ) : F) * ω i j α := by
    intro i j; ext α
    have h1 := congrFun (congrFun (congrFun (hω t) i) j) α
    unfold diagApply2 at h1
    unfold diagApply
    have hmul : ((t ^ (w i + w j) : Fˣ) : F) * (((t ^ (∑ r, w r * (α r : ℤ)) : Fˣ) : F) * ω i j α) =
        ((t ^ c : Fˣ) : F) * ω i j α := by
      rw [← mul_assoc, ← Units.val_mul, ← zpow_add]; exact h1
    have hinv := congrArg (fun x => ((t ^ (-(w i + w j)) : Fˣ) : F) * x) hmul
    simp only [← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel_left] at hinv
    rw [hinv]
    have hexp : -(w i + w j) + c = c - w i - w j := by ring
    rw [hexp]
  have hDj : ∀ k, dpConjDeriv (diagMap w t) (diagMap (fun r => -w r) t) D k =
      fun α => ((t ^ (-w k) : Fˣ) : F) * diagApply w t (D k) α := by
    intro k; ext α; rw [dpConjDeriv_diagMap]; unfold diagApply
    rw [← mul_assoc, ← Units.val_mul, ← zpow_add, add_comm, ← sub_eq_add_neg]
  ext i j α
  have hEq : dpLieDeriv2 (dpConjDeriv (diagMap w t) (diagMap (fun r => -w r) t) D) ω i j =
      fun β => ((t ^ (w i + w j - c) : Fˣ) : F) * diagApply w t (dpLieDeriv2 D ω i j) β := by
    unfold dpLieDeriv2
    have h1 : dpDerivApply (dpConjDeriv (diagMap w t) (diagMap (fun r => -w r) t) D) (ω i j) =
        fun β => ((t ^ (w i + w j - c) : Fˣ) : F) * diagApply w t (dpDerivApply D (ω i j)) β := by
      have hωij : ω i j = fun β => ((t ^ (w i + w j - c) : Fˣ) : F) * diagApply w t (ω i j) β := by
        ext β; rw [hω_diag i j, ← mul_assoc, ← Units.val_mul, ← zpow_add]
        have : w i + w j - c + (c - w i - w j) = 0 := by ring
        rw [this, zpow_zero, Units.val_one, one_mul]
      conv_lhs => rw [hωij]
      rw [t24_dpDerivApply_smul_right, dpDerivApply_diagConj]
    have h2 : (∑ k : Fin m, dpSeriesMul (ω k j) (dpPartial i (dpConjDeriv (diagMap w t) (diagMap (fun r => -w r) t) D k))) =
        fun β => ((t ^ (w i + w j - c) : Fˣ) : F) * diagApply w t (∑ k : Fin m, dpSeriesMul (ω k j) (dpPartial i (D k))) β := by
      have hterm : ∀ k : Fin m,
          dpSeriesMul (ω k j) (dpPartial i (dpConjDeriv (diagMap w t) (diagMap (fun r => -w r) t) D k)) =
          fun β => ((t ^ (w i + w j - c) : Fˣ) : F) * diagApply w t (dpSeriesMul (ω k j) (dpPartial i (D k))) β := by
        intro k
        have hωkj : ω k j = fun β => ((t ^ (w k + w j - c) : Fˣ) : F) * diagApply w t (ω k j) β := by
          ext β; rw [hω_diag k j, ← mul_assoc, ← Units.val_mul, ← zpow_add]
          have : w k + w j - c + (c - w k - w j) = 0 := by ring
          rw [this, zpow_zero, Units.val_one, one_mul]
        conv_lhs => rw [hωkj]
        rw [hDj k, dpPartial_smul, dpPartial_diagApply, dpSeriesMul_smul_left, dpSeriesMul_smul_right,
          dpSeriesMul_smul_right, dpSeriesMul_diagApply]
        ext β
        rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
        have hexp : w k + w j - c + -w k + w i = w i + w j - c := by ring
        rw [hexp]
      simp_rw [hterm]
      ext β; simp only [Finset.sum_apply, diagApply, Finset.mul_sum]
    have h3 : (∑ k : Fin m, dpSeriesMul (ω i k) (dpPartial j (dpConjDeriv (diagMap w t) (diagMap (fun r => -w r) t) D k))) =
        fun β => ((t ^ (w i + w j - c) : Fˣ) : F) * diagApply w t (∑ k : Fin m, dpSeriesMul (ω i k) (dpPartial j (D k))) β := by
      have hterm : ∀ k : Fin m,
          dpSeriesMul (ω i k) (dpPartial j (dpConjDeriv (diagMap w t) (diagMap (fun r => -w r) t) D k)) =
          fun β => ((t ^ (w i + w j - c) : Fˣ) : F) * diagApply w t (dpSeriesMul (ω i k) (dpPartial j (D k))) β := by
        intro k
        have hωik : ω i k = fun β => ((t ^ (w i + w k - c) : Fˣ) : F) * diagApply w t (ω i k) β := by
          ext β; rw [hω_diag i k, ← mul_assoc, ← Units.val_mul, ← zpow_add]
          have : w i + w k - c + (c - w i - w k) = 0 := by ring
          rw [this, zpow_zero, Units.val_one, one_mul]
        conv_lhs => rw [hωik]
        rw [hDj k, dpPartial_smul, dpPartial_diagApply, dpSeriesMul_smul_left, dpSeriesMul_smul_right,
          dpSeriesMul_smul_right, dpSeriesMul_diagApply]
        ext β
        rw [← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
        have hexp : w i + w k - c + -w k + w j = w i + w j - c := by ring
        rw [hexp]
      simp_rw [hterm]
      ext β; simp only [Finset.sum_apply, diagApply, Finset.mul_sum]
    rw [h1, h2, h3]
    ext β; simp only [Pi.add_apply, diagApply]; ring
  rw [hEq, hlie]
  simp [diagApply]

/-! ### Lagrange Weight-Space Projection on Any `CartanLieIso` -/

private lemma exists_lagrange_chars {F : Type*} [Field F] [Infinite F]
    (d₀ : ℤ) (T : Finset ℤ) (hd₀ : d₀ ∉ T) :
    ∃ L : List (F × Fˣ),
      (L.map fun p => p.1 * ((p.2 ^ d₀ : Fˣ) : F)).sum = 1 ∧
      ∀ d ∈ T, (L.map fun p => p.1 * ((p.2 ^ d : Fˣ) : F)).sum = 0 := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨[(1, 1)], by simp, fun d hd => absurd hd (Finset.notMem_empty d)⟩
  | insert d T hdT ih =>
    have hd_ne : d₀ ≠ d := fun h => hd₀ (h ▸ Finset.mem_insert_self d T)
    have hd₀T : d₀ ∉ T := fun h => hd₀ (Finset.mem_insert_of_mem h)
    rcases ih hd₀T with ⟨L, hL1, hL0⟩
    rcases exists_unit_zpow_ne_one (F := F) (sub_ne_zero.mpr hd_ne) with ⟨u, hu⟩
    have hdiff_ne : ((u ^ d₀ : Fˣ) : F) - ((u ^ d : Fˣ) : F) ≠ 0 := by
      intro h0
      have hU : u ^ d₀ = u ^ d := Units.ext (sub_eq_zero.mp h0)
      apply hu; rw [zpow_sub, hU, mul_inv_cancel]
    let inv := (((u ^ d₀ : Fˣ) : F) - ((u ^ d : Fˣ) : F))⁻¹
    let L' : List (F × Fˣ) :=
      L.map (fun p => (inv * p.1, u * p.2)) ++
      L.map (fun p => (-inv * ((u ^ d : Fˣ) : F) * p.1, p.2))
    have heval : ∀ x : ℤ,
        (L'.map fun p => p.1 * ((p.2 ^ x : Fˣ) : F)).sum =
        inv * (((u ^ x : Fˣ) : F) - ((u ^ d : Fˣ) : F)) *
          (L.map fun p => p.1 * ((p.2 ^ x : Fˣ) : F)).sum := by
      intro x
      simp only [L', List.map_append, List.sum_append, List.map_map]
      have hA : (L.map (fun p : F × Fˣ => inv * p.1 * (((u * p.2) ^ x : Fˣ) : F))).sum =
          (inv * ((u ^ x : Fˣ) : F)) * (L.map fun p => p.1 * ((p.2 ^ x : Fˣ) : F)).sum := by
        rw [t24_list_mul_sum, List.map_map]
        congr 1; apply List.map_congr_left; intro p _
        simp only [Function.comp_apply, mul_zpow, Units.val_mul]; ring
      have hB : (L.map (fun p : F × Fˣ => -inv * ((u ^ d : Fˣ) : F) * p.1 * ((p.2 ^ x : Fˣ) : F))).sum =
          (-inv * ((u ^ d : Fˣ) : F)) * (L.map fun p => p.1 * ((p.2 ^ x : Fˣ) : F)).sum := by
        rw [t24_list_mul_sum, List.map_map]
        congr 1; apply List.map_congr_left; intro p _
        simp only [Function.comp_apply]; ring
      change (L.map (fun p : F × Fˣ => inv * p.1 * (((u * p.2) ^ x : Fˣ) : F))).sum +
          (L.map (fun p : F × Fˣ => -inv * ((u ^ d : Fˣ) : F) * p.1 * ((p.2 ^ x : Fˣ) : F))).sum = _
      rw [hA, hB]; ring
    refine ⟨L', ?_, ?_⟩
    · rw [heval d₀, hL1, mul_one]; exact inv_mul_cancel₀ hdiff_ne
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · rw [heval x, sub_self, mul_zero, zero_mul]
      · rw [heval x, hL0 x hxT, mul_zero]

/-- Any Lie algebra isomorphic to a transitive diagonal-torus-invariant subalgebra `sub ⊆ W(m; n)`
with `w ≠ 0` admits a nontrivial `G_m`-action and a nontrivial `ℤ`-grading. -/
theorem cartan_iso_to_gmAction
    {F L : Type*} [Field F] [Infinite F] [LieRing L] [LieAlgebra F L]
    {p m : ℕ} (n : Fin m → ℕ) (w : Fin m → ℤ) (sub : DPDeriv F m → Prop)
    (iso : CartanLieIso F L sub)
    (hTrunc : ∀ D, sub D → InTruncDeriv p n D)
    (hTrans : IsTransitiveSubalg sub)
    (hPres : ∀ (t : Fˣ) (D : DPDeriv F m), sub D →
      sub (dpConjDeriv (diagMap w t) (diagMap (fun i => -w i) t) D))
    (hw_ne : ∃ i : Fin m, w i ≠ 0) :
    HasNontrivialZGrading F L ∧ HasNontrivialGmAction F L := by
  classical
  let box : Finset (Fin m → ℕ) := Fintype.piFinset fun i : Fin m => Finset.range (p ^ n i)
  let wt : Fin m → (Fin m → ℕ) → ℤ := fun i α => (∑ r : Fin m, w r * (α r : ℤ)) - w i
  let S : Finset ℤ := (Finset.univ ×ˢ box).image fun q : Fin m × (Fin m → ℕ) => wt q.1 q.2
  let projD : ℤ → DPDeriv F m → DPDeriv F m := fun d D i α => if wt i α = d then D i α else 0
  have hmem_S : ∀ (D : DPDeriv F m) (i : Fin m) (α : Fin m → ℕ),
      InTruncDeriv p n D → D i α ≠ 0 → wt i α ∈ S := by
    intro D i α hD hne
    apply Finset.mem_image.mpr
    refine ⟨(i, α), Finset.mem_product.mpr ⟨Finset.mem_univ i, ?_⟩, rfl⟩
    rw [Fintype.mem_piFinset]
    intro j; exact Finset.mem_range.mpr (hD i α hne j)
  -- sub is closed under + and F-scalar multiplication (via iso)
  have hsub_add : ∀ D₁ D₂, sub D₁ → sub D₂ → sub (D₁ + D₂) := by
    intro D₁ D₂ h1 h2
    rcases iso.surjective D₁ h1 with ⟨x₁, rfl⟩
    rcases iso.surjective D₂ h2 with ⟨x₂, rfl⟩
    rw [← iso.map_add]; exact iso.mem _
  have hsub_smul : ∀ (c : F) (D : DPDeriv F m), sub D → sub (fun i α => c * D i α) := by
    intro c D hD
    rcases iso.surjective D hD with ⟨x, rfl⟩
    rw [← iso.map_smul]; exact iso.mem _
  have hsub_zero : sub 0 := by
    have h := hsub_smul 0 (iso.toFun 0) (iso.mem 0)
    have h0 : (fun i α => (0 : F) * iso.toFun 0 i α) = 0 := by funext i; ext α; simp
    rwa [h0] at h
  -- projD d preserves sub via Lagrange interpolation!
  have hproj_sub : ∀ d ∈ S, ∀ D : DPDeriv F m, sub D → sub (projD d D) := by
    intro d hd D hD
    rcases exists_lagrange_chars (F := F) d (S.erase d) (Finset.notMem_erase d S) with ⟨cs, hcs1, hcs0⟩
    let E : DPDeriv F m := fun i α =>
      (cs.map fun q : F × Fˣ => q.1 * dpConjDeriv (diagMap w q.2) (diagMap (fun k => -w k) q.2) D i α).sum
    have hE_sub : sub E := by
      have hfold : ∀ K : List (F × Fˣ),
          sub (fun i α => (K.map fun q : F × Fˣ =>
            q.1 * dpConjDeriv (diagMap w q.2) (diagMap (fun k => -w k) q.2) D i α).sum) := by
        intro K
        induction K with
        | nil => exact hsub_zero
        | cons q rest ih =>
          have hq := hsub_smul q.1 _ (hPres q.2 D hD)
          have hsum := hsub_add _ _ hq ih
          have heq : ((fun i α => q.1 * dpConjDeriv (diagMap w q.2) (diagMap (fun k => -w k) q.2) D i α) +
              fun i α => (rest.map fun q : F × Fˣ =>
                q.1 * dpConjDeriv (diagMap w q.2) (diagMap (fun k => -w k) q.2) D i α).sum) =
              fun i α => ((q :: rest).map fun q : F × Fˣ =>
                q.1 * dpConjDeriv (diagMap w q.2) (diagMap (fun k => -w k) q.2) D i α).sum := by
            funext i; ext α; simp
          rwa [heq] at hsum
      exact hfold cs
    have hE_eq : E = projD d D := by
      funext i; ext α
      unfold E projD
      simp_rw [dpConjDeriv_diagMap]
      have hpull : (cs.map fun q : F × Fˣ => q.1 * (((q.2 ^ wt i α : Fˣ) : F) * D i α)).sum =
          (cs.map fun q : F × Fˣ => q.1 * ((q.2 ^ wt i α : Fˣ) : F)).sum * D i α := by
        rw [t24_list_sum_mul, List.map_map]
        congr 1; apply List.map_congr_left; intro q _; simp [mul_assoc]
      change (cs.map fun q : F × Fˣ => q.1 * (((q.2 ^ wt i α : Fˣ) : F) * D i α)).sum = _
      rw [hpull]
      by_cases hD0 : D i α = 0
      · simp [hD0]
      · by_cases hwt : wt i α = d
        · rw [hwt, hcs1, one_mul, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        · rw [hcs0 (wt i α) (Finset.mem_erase.mpr ⟨hwt, hmem_S D i α (hTrunc D hD) hD0⟩),
            zero_mul, ite_eq_right_of_eq_false _ _ (eq_false hwt)]
    rwa [← hE_eq]
  -- Pull back σ_t and projD d to L via iso
  let invIso : (D : DPDeriv F m) → sub D → L := fun D hD => (iso.surjective D hD).choose
  have hto_inv : ∀ (D : DPDeriv F m) (hD : sub D), iso.toFun (invIso D hD) = D :=
    fun D hD => (iso.surjective D hD).choose_spec
  let act : Fˣ → (L →ₗ[F] L) := fun t =>
    { toFun := fun x => invIso _ (hPres t (iso.toFun x) (iso.mem x))
      map_add' := fun x y => iso.injective (by
        simp only [hto_inv, iso.map_add]
        funext i; ext α; simp [dpConjDeriv_diagMap, mul_add])
      map_smul' := fun c x => iso.injective (by
        simp only [RingHom.id_apply, hto_inv, iso.map_smul]
        funext i; ext α; simp [dpConjDeriv_diagMap]; ring) }
  let P : ℤ → (L →ₗ[F] L) := fun d =>
    if hd : d ∈ S then
      { toFun := fun x => invIso _ (hproj_sub d hd (iso.toFun x) (iso.mem x))
        map_add' := fun x y => iso.injective (by
          simp only [hto_inv, iso.map_add]
          funext i; ext α; unfold projD; by_cases h : wt i α = d <;> simp [h])
        map_smul' := fun c x => iso.injective (by
          simp only [RingHom.id_apply, hto_inv, iso.map_smul]
          funext i; ext α; unfold projD; by_cases h : wt i α = d <;> simp [h]) }
    else 0
  have hP_to : ∀ d ∈ S, ∀ x : L, iso.toFun (P d x) = projD d (iso.toFun x) := by
    intro d hd x; simp only [P, hd, ↓reduceDIte, LinearMap.coe_mk, AddHom.coe_mk]
    exact hto_inv _ (hproj_sub d hd (iso.toFun x) (iso.mem x))
  have hact_to : ∀ (t : Fˣ) (x : L),
      iso.toFun (act t x) = dpConjDeriv (diagMap w t) (diagMap (fun i => -w i) t) (iso.toFun x) :=
    fun t x => hto_inv _ (hPres t (iso.toFun x) (iso.mem x))
  have hto_zero : iso.toFun 0 = 0 := by
    funext i; ext α
    have := congrFun (congrFun (iso.map_smul 0 (0 : L)) i) α
    simpa using this
  have hto_sum : ∀ (T : Finset ℤ) (g : ℤ → L),
      iso.toFun (∑ d ∈ T, g d) = fun i α => ∑ d ∈ T, iso.toFun (g d) i α := by
    intro T g
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, hto_zero]; funext i; ext α; simp
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, iso.map_add, ih]
      funext i; ext α; simp [Finset.sum_insert ha]
  have hGm : HasNontrivialGmAction F L := by
    rcases hw_ne with ⟨i₀, hi₀⟩
    rcases hTrans i₀ with ⟨D₀, hD₀_sub, hD₀_0⟩
    rcases iso.surjective D₀ hD₀_sub with ⟨x₀, hx₀⟩
    have hD₀_ne : D₀ i₀ 0 ≠ 0 := by rw [hD₀_0 i₀, ite_eq_left_of_eq_true _ _ (eq_true rfl)]; exact one_ne_zero
    have hwt0 : wt i₀ 0 = -w i₀ := by simp [wt]
    have hmem0 : -w i₀ ∈ S := hwt0 ▸ hmem_S D₀ i₀ 0 (hTrunc D₀ hD₀_sub) hD₀_ne
    refine ⟨act, ?_, ?_, ?_, S, P, ?_, ?_, ?_, -w i₀, hmem0, neg_ne_zero.mpr hi₀, x₀, ?_⟩
    · intro t x y
      apply iso.injective
      rw [hact_to, iso.map_lie, iso.map_lie, hact_to, hact_to, dpDerivBracket_diagConj]
    · intro s t x
      apply iso.injective
      rw [hact_to, hact_to, hact_to]
      funext i; ext α; simp only [dpConjDeriv_diagMap, mul_zpow, Units.val_mul]; ring
    · intro x
      apply iso.injective
      rw [hact_to]
      funext i; ext α; simp [dpConjDeriv_diagMap]
    · intro x
      apply iso.injective
      rw [hto_sum]
      funext i; ext α
      rw [Finset.sum_congr rfl fun d hd => congrFun (congrFun (hP_to d hd x) i) α]
      by_cases hx0 : iso.toFun x i α = 0
      · simp [projD, hx0]
      · have hm : wt i α ∈ S := hmem_S _ i α (hTrunc _ (iso.mem x)) hx0
        rw [Finset.sum_eq_single (wt i α)]
        · simp [projD]
        · intro d _ hdw; simp [projD, Ne.symm hdw]
        · intro hn; exact absurd hm hn
    · intro d₁ hd₁ d₂ hd₂ x
      apply iso.injective
      rw [hP_to d₁ hd₁, hP_to d₂ hd₂]
      by_cases h12 : d₁ = d₂
      · subst h12; simp only [↓reduceIte, hP_to d₁ hd₁]
        funext i; ext α; unfold projD; split_ifs <;> rfl
      · simp only [h12, ↓reduceIte]
        rw [hto_zero]; funext i; ext α; unfold projD; split_ifs with h1 h2 <;> [exact absurd (h1.symm.trans h2) h12; rfl; rfl]
    · intro t x
      apply iso.injective
      rw [hact_to, hto_sum]
      funext i; ext α
      rw [dpConjDeriv_diagMap]
      by_cases hx0 : iso.toFun x i α = 0
      · simp only [hx0, mul_zero]
        symm; apply Finset.sum_eq_zero; intro d hd
        rw [iso.map_smul, hP_to d hd x]; simp [projD, hx0]
      · have hm : wt i α ∈ S := hmem_S _ i α (hTrunc _ (iso.mem x)) hx0
        symm
        rw [Finset.sum_eq_single (wt i α)]
        · rw [iso.map_smul, hP_to _ hm x]; simp [projD, wt]
        · intro d hd hdw; rw [iso.map_smul, hP_to d hd x]; simp [projD, Ne.symm hdw]
        · intro hn; exact absurd hm hn
    · intro hP0
      have h0 := congrArg iso.toFun hP0
      rw [hP_to (-w i₀) hmem0 x₀, hx₀, hto_zero] at h0
      have hval := congrFun (congrFun h0 i₀) 0
      simp only [projD, hwt0, ↓reduceIte, Pi.zero_apply] at hval
      exact hD₀_ne hval
  exact ⟨gmAction_to_zGrading hGm, hGm⟩

/-! ### Explicit Primitive Weight & Form-Scaling Verifications for Theorem 2.4 -/

private lemma weightGcd_eq_one_of_one {m : ℕ} {w : Fin m → ℤ} (i : Fin m) (hi : (w i).natAbs = 1) :
    IsPrimitiveWeights w := by
  unfold IsPrimitiveWeights weightGcd
  apply Nat.eq_one_of_dvd_one
  rw [← hi]
  exact Finset.gcd_dvd (Finset.mem_univ i)

private lemma specialOrbit2Raw_ne_zero {p m : ℕ} (hp2 : 2 < p) (hm : 2 ≤ m)
    (n : Fin m → ℕ) (hn : ∀ i, 0 < n i) :
    ∃ i : Fin m, specialOrbit2RawWeights p hm n i ≠ 0 := by
  refine ⟨⟨0, by omega⟩, ?_⟩
  unfold specialOrbit2RawWeights
  simp only [↓reduceIte]
  have h1 : 1 < p ^ n ⟨1, hm⟩ := by
    calc 1 < p := by omega
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n ⟨1, hm⟩ := Nat.pow_le_pow_right (by omega) (hn _)
  have h2 : (1 : ℤ) < (p : ℤ) ^ n ⟨1, hm⟩ := by exact_mod_cast h1
  have h3 : (p : ℤ) ^ n ⟨1, hm⟩ - 1 ≠ 0 := by omega
  simpa [Nat.cast_pow] using h3

/-- Proof of Theorem 2.4 (`thm_2_4_non_h1`). -/
theorem thm_2_4_non_h1_proof
    {F L : Type*} [Field F] [IsAlgClosed F] [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    {p : ℕ} [CharP F p] (hp : Nat.Prime p) (hp3 : 3 < p)
    (hClass : NonH1Classification F p L) :
    HasNontrivialZGrading F L ∧
    HasNontrivialGmAction F L ∧
    (∀ (m : ℕ), 0 < m → IsPrimitiveWeights (specialOrbit1Weights m)) ∧
    (∀ (r : ℕ) (_ : 0 < r) (i0 : Fin (2 * r + 1)) (p1 p2 : Fin r → Fin (2 * r + 1)),
      IsContactPartition i0 p1 p2 →
      IsPrimitiveWeights (contactPrimitiveWeights i0) ∧
      ∀ t : Fˣ, diagApply1 (contactPrimitiveWeights i0) t (contactNormalOmega1 F i0 p1 p2) =
        fun j α => ((t ^ (2 : ℤ) : Fˣ) : F) * contactNormalOmega1 F i0 p1 p2 j α) ∧
    (∀ (m : ℕ) (hm : 3 ≤ m) (n : Fin m → ℕ), (∀ i, 0 < n i) →
      let hm2 : 2 ≤ m := Nat.le_trans (Nat.le_succ 2) hm
      IsPrimitiveWeights (specialOrbit2Weights p hm2 n) ∧
      (∀ t : Fˣ, diagApply (specialOrbit2Weights p hm2 n) t (specialOrbit2Factor F p n) =
        specialOrbit2Factor F p n) ∧
      (∀ i0 j k : Fin m, j ≠ i0 → k ≠ i0 → j ≠ k →
        IsPrimitiveWeights (specialOrbit3Weights j k) ∧
        (∑ l : Fin m, specialOrbit3Weights j k l = 0) ∧
        ∀ t : Fˣ, diagApply (specialOrbit3Weights j k) t (specialOrbit3Factor F i0) =
          specialOrbit3Factor F i0)) ∧
    (∀ (r : ℕ) (_ : 0 < r) (i0 : Fin (2 * r)) (p1 p2 : Fin r → Fin (2 * r)),
      IsPairPartition p1 p2 →
      IsPrimitiveWeights (ham2PrimitiveWeights i0 p1 p2) ∧
      ∀ t : Fˣ, diagApply2 (ham2PrimitiveWeights i0 p1 p2) t (ham2NormalOmega2 F i0 p1 p2) =
        fun a b α => (t : F) * ham2NormalOmega2 F i0 p1 p2 a b α) := by
  have hWitt_prim : ∀ (m : ℕ), 0 < m → IsPrimitiveWeights (specialOrbit1Weights m) := fun m hm =>
    weightGcd_eq_one_of_one ⟨0, hm⟩ rfl
  have hContact_spec : ∀ (r : ℕ) (_ : 0 < r) (i0 : Fin (2 * r + 1)) (p1 p2 : Fin r → Fin (2 * r + 1)),
      IsContactPartition i0 p1 p2 →
      IsPrimitiveWeights (contactPrimitiveWeights i0) ∧
      ∀ t : Fˣ, diagApply1 (contactPrimitiveWeights i0) t (contactNormalOmega1 F i0 p1 p2) =
        fun j α => ((t ^ (2 : ℤ) : Fˣ) : F) * contactNormalOmega1 F i0 p1 p2 j α := by
    intro r hr i0 p1 p2 hPart
    constructor
    · exact weightGcd_eq_one_of_one (p1 ⟨0, hr⟩) (by simp [contactPrimitiveWeights, (hPart.1 ⟨0, hr⟩).1])
    · intro t; ext j α; unfold diagApply1 contactNormalOmega1 dxForm
      simp only [Pi.add_apply, Finset.sum_apply, mul_add, Finset.mul_sum]
      congr 1
      · by_cases hj : j = i0
        · subst hj; by_cases hα : α = 0
          · subst hα; simp [dpSeriesOne, contactPrimitiveWeights]
          · simp [dpSeriesOne, hα]
        · simp [hj]
      · refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hj : j = p2 k
        · subst hj
          by_cases hα : α = dpUnitVec (p1 k)
          · subst hα
            have hsum : ∑ i : Fin (2 * r + 1), contactPrimitiveWeights i0 i * (dpUnitVec (p1 k) i : ℤ) = 1 := by
              rw [Finset.sum_eq_single (p1 k)]
              · simp [dpUnitVec, contactPrimitiveWeights, (hPart.1 k).1]
              · intro i _ hi; simp [dpUnitVec, hi]
              · intro hk; exact absurd (Finset.mem_univ (p1 k)) hk
            have hw2 : contactPrimitiveWeights i0 (p2 k) = 1 := by
              simp [contactPrimitiveWeights, (hPart.1 k).2.1]
            simp [hw2, hsum]
          · simp [dpSeriesVar, dpSeriesMonomial, hα]
        · simp [hj]
  have hSpec_spec : ∀ (m : ℕ) (hm : 3 ≤ m) (n : Fin m → ℕ), (∀ i, 0 < n i) →
      let hm2 : 2 ≤ m := Nat.le_trans (Nat.le_succ 2) hm
      IsPrimitiveWeights (specialOrbit2Weights p hm2 n) ∧
      (∀ t : Fˣ, diagApply (specialOrbit2Weights p hm2 n) t (specialOrbit2Factor F p n) =
        specialOrbit2Factor F p n) ∧
      (∀ i0 j k : Fin m, j ≠ i0 → k ≠ i0 → j ≠ k →
        IsPrimitiveWeights (specialOrbit3Weights j k) ∧
        (∑ l : Fin m, specialOrbit3Weights j k l = 0) ∧
        ∀ t : Fˣ, diagApply (specialOrbit3Weights j k) t (specialOrbit3Factor F i0) =
          specialOrbit3Factor F i0) := by
    intro m hm n hn; dsimp only
    set hm2 : 2 ≤ m := Nat.le_trans (Nat.le_succ 2) hm
    have hp2 : 2 < p := by omega
    have hraw_ne := specialOrbit2Raw_ne_zero hp2 hm2 n hn
    refine ⟨weightGcd_primitiveVec hraw_ne, ?_, ?_⟩
    · intro t; ext α; unfold diagApply specialOrbit2Factor dpSeriesOne dpSeriesMonomial
      by_cases hα0 : α = 0
      · subst hα0; simp
      · by_cases htop : α = dpTopIndex p n
        · subst htop
          have hsum_raw : ∑ i : Fin m, specialOrbit2RawWeights p hm2 n i * (dpTopIndex p n i : ℤ) = 0 := by
            let i0 : Fin m := ⟨0, by omega⟩
            let i1 : Fin m := ⟨1, hm2⟩
            have hne01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
            have hrest0 : ∀ i ∈ (Finset.univ.erase i0).erase i1,
                specialOrbit2RawWeights p hm2 n i * (dpTopIndex p n i : ℤ) = 0 := by
              intro i hi
              have hi1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
              have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
              have hv0 : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
              have hv1 : i.val ≠ 1 := fun h => hi1 (Fin.ext h)
              simp [specialOrbit2RawWeights, hv0, hv1]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i1⟩),
                Finset.sum_eq_zero hrest0, add_zero]
            have hp0 : 1 ≤ p ^ n i0 := Nat.one_le_pow _ _ hp.pos
            have hp1 : 1 ≤ p ^ n i1 := Nat.one_le_pow _ _ hp.pos
            dsimp only [specialOrbit2RawWeights, dpTopIndex]
            have hi0 : i0.val = 0 := rfl
            have hi1 : i1.val = 1 := rfl
            have h0eq : (⟨0, Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hm2⟩ : Fin m) = i0 := rfl
            have h1eq : (⟨1, hm2⟩ : Fin m) = i1 := rfl
            simp only [hi0, hi1, h0eq, h1eq, ↓reduceIte, one_ne_zero, Nat.cast_sub hp0,
              Nat.cast_sub hp1, Nat.cast_pow, Nat.cast_one]
            ring
          have hsum_prim : ∑ i : Fin m, specialOrbit2Weights p hm2 n i * (dpTopIndex p n i : ℤ) = 0 := by
            have hgpos : 0 < weightGcd (specialOrbit2RawWeights p hm2 n) := weightGcd_pos_of_ne_zero hraw_ne
            apply Int.eq_of_mul_eq_mul_left (show (weightGcd (specialOrbit2RawWeights p hm2 n) : ℤ) ≠ 0 by omega)
            rw [mul_zero, Finset.mul_sum]
            rw [← hsum_raw]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [← mul_assoc]
            congr 1
            exact Int.mul_ediv_cancel' (weightGcd_dvd _ i)
          rw [hsum_prim, zpow_zero, Units.val_one, one_mul]
        · simp [hα0, htop]
    · intro i0 j k hji hki hjk
      refine ⟨weightGcd_eq_one_of_one j (by simp [specialOrbit3Weights]), ?_, ?_⟩
      · have hrest0 : ∀ l ∈ (Finset.univ.erase j).erase k, specialOrbit3Weights j k l = 0 := by
          intro l hl
          have hlk : l ≠ k := (Finset.mem_erase.mp hl).1
          have hlj : l ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          simp [specialOrbit3Weights, hlj, hlk]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩),
            Finset.sum_eq_zero hrest0, add_zero]
        simp [specialOrbit3Weights, Ne.symm hjk]
      · intro t; ext α; unfold diagApply specialOrbit3Factor dpExp
        by_cases hα : ∀ l : Fin m, l ≠ i0 → α l = 0
        · have hsum : ∑ l : Fin m, specialOrbit3Weights j k l * (α l : ℤ) = 0 := by
            apply Finset.sum_eq_zero; intro l _
            by_cases hl : l = i0
            · subst hl; simp [specialOrbit3Weights, Ne.symm hji, Ne.symm hki]
            · simp [hα l hl]
          rw [hsum, zpow_zero, Units.val_one, one_mul]
        · simp [hα]
  have hHam2_spec : ∀ (r : ℕ) (_ : 0 < r) (i0 : Fin (2 * r)) (p1 p2 : Fin r → Fin (2 * r)),
      IsPairPartition p1 p2 →
      IsPrimitiveWeights (ham2PrimitiveWeights i0 p1 p2) ∧
      ∀ t : Fˣ, diagApply2 (ham2PrimitiveWeights i0 p1 p2) t (ham2NormalOmega2 F i0 p1 p2) =
        fun a b α => (t : F) * ham2NormalOmega2 F i0 p1 p2 a b α := by
    intro r hr i0 p1 p2 hPart
    set w := ham2PrimitiveWeights i0 p1 p2
    have hwi0 : w i0 = 0 := by simp [w, ham2PrimitiveWeights]
    have hwpair : ∀ k : Fin r, w (p1 k) + w (p2 k) = 1 := by
      intro k
      by_cases h1 : p1 k = i0
      · have h2 : p2 k ≠ i0 := by rw [← h1]; exact (hPart.1 k).symm
        have hex : ∃ k', (p1 k' = i0 ∧ p2 k' = p2 k) ∨ (p2 k' = i0 ∧ p1 k' = p2 k) := ⟨k, Or.inl ⟨h1, rfl⟩⟩
        simp [w, ham2PrimitiveWeights, h1, h2, hex]
      · by_cases h2 : p2 k = i0
        · have hex : ∃ k', (p1 k' = i0 ∧ p2 k' = p1 k) ∨ (p2 k' = i0 ∧ p1 k' = p1 k) := ⟨k, Or.inr ⟨h2, rfl⟩⟩
          simp [w, ham2PrimitiveWeights, h1, h2, hex]
        · have hno1 : ¬∃ k', (p1 k' = i0 ∧ p2 k' = p1 k) ∨ (p2 k' = i0 ∧ p1 k' = p1 k) := by
            rintro ⟨k', ⟨h', hp'⟩ | ⟨h', hp'⟩⟩
            · by_cases hk : k' = k
              · subst k'; exact (hPart.1 k) hp'.symm
              · exact (hPart.2.1 k k' (Ne.symm hk)).2.2 hp'.symm
            · by_cases hk : k' = k
              · subst k'; exact h2 h'
              · exact (hPart.2.1 k' k hk).1 hp'
          have hno2 : ¬∃ k', (p1 k' = i0 ∧ p2 k' = p2 k) ∨ (p2 k' = i0 ∧ p1 k' = p2 k) := by
            rintro ⟨k', ⟨h', hp'⟩ | ⟨h', hp'⟩⟩
            · by_cases hk : k' = k
              · subst k'; exact h1 h'
              · exact (hPart.2.1 k' k hk).2.1 hp'
            · by_cases hk : k' = k
              · subst k'; exact (hPart.1 k) hp'
              · exact (hPart.2.1 k' k hk).2.2 hp'
          have hno3 : ¬∃ k', p1 k' = p2 k := by
            rintro ⟨k', hp'⟩
            by_cases hk : k' = k
            · subst k'; exact (hPart.1 k) hp'
            · exact (hPart.2.1 k' k hk).2.2 hp'
          have hex1 : ∃ k', p1 k' = p1 k := ⟨k, rfl⟩
          simp [w, ham2PrimitiveWeights, h1, h2, hno1, hno2, hno3, hex1]
    constructor
    · rcases hPart.2.2 i0 with ⟨k₀, h1 | h2⟩
      · have hw2 : w (p2 k₀) = 1 := by have := hwpair k₀; rw [← h1, hwi0] at this; omega
        exact weightGcd_eq_one_of_one (p2 k₀) (by rw [hw2]; rfl)
      · have hw1 : w (p1 k₀) = 1 := by have := hwpair k₀; rw [← h2, hwi0] at this; omega
        exact weightGcd_eq_one_of_one (p1 k₀) (by rw [hw1]; rfl)
    · intro t
      have hη_scale : ∀ j α, diagApply1 w t (fun j => dpSeriesMul (dpExp i0)
          (∑ k : Fin r, if j = p2 k then dpSeriesVar (p1 k) else 0)) j α =
          (t : F) * dpSeriesMul (dpExp i0)
            (∑ k : Fin r, if j = p2 k then dpSeriesVar (p1 k) else 0) α := by
        intro j α
        have hExp : diagApply w t (dpExp (F := F) i0) = dpExp i0 := by
          ext β; unfold diagApply dpExp
          by_cases hβ : ∀ l, l ≠ i0 → β l = 0
          · have hs : ∑ l : Fin (2 * r), w l * (β l : ℤ) = 0 := by
              apply Finset.sum_eq_zero; intro l _
              by_cases hl : l = i0 <;> [subst hl; skip]
              · simp [hwi0]
              · simp [hβ l hl]
            rw [hs, zpow_zero, Units.val_one, one_mul]
          · simp [hβ]
        have hθ : diagApply w t (∑ k : Fin r, if j = p2 k then dpSeriesVar (F := F) (p1 k) else 0) =
            fun β => ((t ^ (1 - w j) : Fˣ) : F) *
              (∑ k : Fin r, if j = p2 k then dpSeriesVar (F := F) (p1 k) else 0) β := by
          ext β; unfold diagApply
          simp only [Finset.sum_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hj : j = p2 k
          · subst hj
            by_cases hβ : β = dpUnitVec (p1 k)
            · subst hβ
              have hs : ∑ l : Fin (2 * r), w l * (dpUnitVec (p1 k) l : ℤ) = w (p1 k) := by
                rw [Finset.sum_eq_single (p1 k)]
                · simp [dpUnitVec]
                · intro l _ hl; simp [dpUnitVec, hl]
                · intro hn; exact absurd (Finset.mem_univ (p1 k)) hn
              have hwk : w (p1 k) = 1 - w (p2 k) := by linarith [hwpair k]
              simp [hs, hwk]
            · simp [dpSeriesVar, dpSeriesMonomial, hβ]
          · simp [hj]
        have hmul : diagApply w t (dpSeriesMul (dpExp i0)
            (∑ k : Fin r, if j = p2 k then dpSeriesVar (F := F) (p1 k) else 0)) =
            fun β => ((t ^ (1 - w j) : Fˣ) : F) * dpSeriesMul (dpExp i0)
              (∑ k : Fin r, if j = p2 k then dpSeriesVar (F := F) (p1 k) else 0) β := by
          rw [← dpSeriesMul_diagApply, hExp, hθ, dpSeriesMul_smul_right]
        unfold diagApply1
        have h1 := congrFun hmul α
        unfold diagApply at h1
        rw [zpow_add, Units.val_mul, mul_assoc, h1, ← mul_assoc, ← Units.val_mul, ← zpow_add]
        have : w j + (1 - w j) = 1 := by ring
        rw [this, zpow_one]
      -- extD1 commutes with diagApply1 → diagApply2
      ext a b α
      unfold ham2NormalOmega2 extD1 diagApply2
      set η : Omega1 F (2 * r) := fun j => dpSeriesMul (dpExp i0)
        (∑ k : Fin r, if j = p2 k then dpSeriesVar (p1 k) else 0)
      have hterm : ∀ i j : Fin (2 * r),
          ((t ^ (w i + w j + ∑ r, w r * (α r : ℤ)) : Fˣ) : F) * dpPartial i (η j) α =
          (t : F) * dpPartial i (η j) α := by
        intro i j
        have h1 := congrFun (dpPartial_diagApply w t i (η j)) α
        have h2 : diagApply w t (η j) = fun β => ((t ^ (1 - w j) : Fˣ) : F) * η j β := by
          ext β
          have h := hη_scale j β
          unfold diagApply1 at h
          have hmul : ((t ^ w j : Fˣ) : F) * (((t ^ (∑ r, w r * (β r : ℤ)) : Fˣ) : F) * η j β) =
              (t : F) * η j β := by
            rw [← mul_assoc, ← Units.val_mul, ← zpow_add]; exact h
          have hinv := congrArg (fun x => ((t ^ (-w j) : Fˣ) : F) * x) hmul
          simp only [← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel_left] at hinv
          unfold diagApply; rw [hinv, sub_eq_add_neg, add_comm, zpow_add, zpow_one, Units.val_mul]
        rw [h2, dpPartial_smul] at h1
        unfold diagApply at h1
        have hmul := congrArg (fun x => ((t ^ w j : Fˣ) : F) * x) h1.symm
        simp only [← mul_assoc, ← Units.val_mul, ← zpow_add] at hmul
        have he1 : w j + (w i + ∑ r, w r * (α r : ℤ)) = w i + w j + ∑ r, w r * (α r : ℤ) := by ring
        have he2 : w j + (1 - w j) = 1 := by ring
        rw [he1, he2, zpow_one] at hmul
        exact hmul
      simp only [Pi.sub_apply, mul_sub]
      rw [hterm a b, add_comm (w a) (w b), hterm b a]
  -- Now prove HasNontrivialZGrading F L ∧ HasNontrivialGmAction F L from hClass
  have hGradGm : HasNontrivialZGrading F L ∧ HasNontrivialGmAction F L := by
    have hlem22 := lem_2_2_faithful_proof (F := F) hp hp3
    have hderiv_tr : ∀ {m : ℕ} {n : Fin m → ℕ} (S : DPDeriv F m → Prop),
        (∀ D, S D → InTruncDeriv p n D) → ∀ D, InDerivedSubalg S D → InTruncDeriv p n D := by
      intro m n S hS D hD
      rcases hD with ⟨k, A, B, hAB, rfl⟩
      intro j α hne a
      have hex : ∃ s : Fin k, dpDerivBracket (A s) (B s) j α ≠ 0 := by
        by_contra hall; push Not at hall
        exact hne (by simp [Finset.sum_apply, Finset.sum_eq_zero (fun s _ => hall s)])
      rcases hex with ⟨s, hs⟩
      have hAB_tr : ∀ D₁ D₂ : DPDeriv F m, InTruncDeriv p n D₁ → InTruncDeriv p n D₂ →
          IsTruncated p n (dpDerivApply D₁ (D₂ j)) := by
        intro D₁ D₂ h1 h2 β hβ b
        have hex2 : ∃ u, dpSeriesMul (D₁ u) (dpPartial u (D₂ j)) β ≠ 0 := by
          by_contra hall; push Not at hall
          exact hβ (by simp [dpDerivApply, Finset.sum_apply, Finset.sum_eq_zero (fun u _ => hall u)])
        rcases hex2 with ⟨u, hu2⟩
        exact dpSeriesMul_isTruncated hp (h1 u) (dpPartial_isTruncated u (h2 j)) β hu2 b
      by_cases h1 : dpDerivApply (A s) (B s j) α ≠ 0
      · exact hAB_tr (A s) (B s) (hS _ (hAB s).1) (hS _ (hAB s).2) α h1 a
      · push Not at h1
        exact hAB_tr (B s) (A s) (hS _ (hAB s).2) (hS _ (hAB s).1) α
          (fun h2 => hs (by show dpDerivApply (A s) (B s j) α - dpDerivApply (B s) (A s j) α = 0; simp [h1, h2])) a
    rcases hClass.classify_non_h1 with hG | hW | hK | hS | hH2
    · exact ⟨hG, zGrading_to_gmAction hG⟩
    · rcases hW with ⟨m, hm, n, hn, ⟨iso⟩⟩
      exact cartan_iso_to_gmAction n (specialOrbit1Weights m) (InTruncDeriv p n) iso
        (fun _ h => h) (hlem22.2.2.1 m n hn) (fun t D hD => diagConj_preserves_trunc _ t D hD)
        ⟨⟨0, hm⟩, by simp [specialOrbit1Weights]⟩
    · rcases hK with ⟨r, hr, n, hn, i0, p1, p2, hPart, f, hf, hu, ⟨iso⟩⟩
      have heq_alg : InContactAlg p n (fun j => dpSeriesMul f (contactNormalOmega1 F i0 p1 p2 j)) =
          InContactAlg p n (contactNormalOmega1 F i0 p1 p2) :=
        funext fun D => propext (inContactAlg_unit_iff hp hn hf hu _ D)
      exact cartan_iso_to_gmAction n (contactPrimitiveWeights i0) _ iso
        (hderiv_tr _ (fun _ h => h.1))
        (hlem22.2.2.2.1 r hr n hn i0 p1 p2 hPart f hf hu)
        (by rw [heq_alg]; exact diagConj_preserves_derived _ _
              (diagConj_preserves_contact hp hn _ _ 2 (hContact_spec r hr i0 p1 p2 hPart).2))
        ⟨i0, by simp [contactPrimitiveWeights]⟩
    · rcases hS with ⟨m, hm, n, hn, hS1 | hS2 | ⟨i0, ⟨iso⟩⟩⟩
      · rcases hS1 with ⟨iso⟩
        exact cartan_iso_to_gmAction n (specialOrbit1Weights m) _ iso
          (hderiv_tr _ (fun _ h => h.1))
          (hlem22.2.2.2.2.1 m hm n hn).1
          (diagConj_preserves_derived _ _ (diagConj_preserves_special _ _ (fun t => by ext α; by_cases h : α = 0 <;> simp [diagApply, specialOrbit1Factor, dpSeriesOne, h])))
          ⟨⟨0, by omega⟩, by simp [specialOrbit1Weights]⟩
      · rcases hS2 with ⟨iso⟩
        set hm2 : 2 ≤ m := Nat.le_trans (Nat.le_succ 2) hm
        have hw_ne : ∃ i : Fin m, specialOrbit2Weights p hm2 n i ≠ 0 := by
          have hprim := (hSpec_spec m hm n hn).1
          by_contra hall; push Not at hall
          have h0 : weightGcd (specialOrbit2Weights p hm2 n) = 0 := by
            have heq : specialOrbit2Weights p hm2 n = fun _ => 0 := funext hall
            rw [heq]; exact weightGcd_zero m
          rw [hprim] at h0; omega
        exact cartan_iso_to_gmAction n (specialOrbit2Weights p hm2 n) _ iso
          (hderiv_tr _ (fun _ h => h.1))
          (hlem22.2.2.2.2.1 m hm n hn).2.1
          (diagConj_preserves_derived _ _ (diagConj_preserves_special _ _ (hSpec_spec m hm n hn).2.1))
          hw_ne
      · have hex_jk : ∃ j k : Fin m, j ≠ i0 ∧ k ≠ i0 ∧ j ≠ k := by
          by_cases h0 : i0.val = 0
          · exact ⟨⟨1, by omega⟩, ⟨2, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
              fun h => by have := congrArg Fin.val h; dsimp at this; omega,
              fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
          · by_cases h1 : i0.val = 1
            · exact ⟨⟨0, by omega⟩, ⟨2, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
            · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                fun h => by have := congrArg Fin.val h; dsimp at this; omega⟩
        rcases hex_jk with ⟨j, k, hji, hki, hjk⟩
        exact cartan_iso_to_gmAction n (specialOrbit3Weights j k) _ iso
          (hderiv_tr _ (fun _ h => h.1))
          ((hlem22.2.2.2.2.1 m hm n hn).2.2 i0)
          (diagConj_preserves_derived _ _ (diagConj_preserves_special _ _ ((hSpec_spec m hm n hn).2.2 i0 j k hji hki hjk).2.2))
          ⟨j, by simp [specialOrbit3Weights]⟩
    · rcases hH2 with ⟨r, hr, n, hn, i0, p1, p2, hPart, ⟨iso⟩⟩
      have hw_ne : ∃ a : Fin (2 * r), ham2PrimitiveWeights i0 p1 p2 a ≠ 0 := by
        have hprim := (hHam2_spec r hr i0 p1 p2 hPart).1
        by_contra hall; push Not at hall
        have h0 : weightGcd (ham2PrimitiveWeights i0 p1 p2) = 0 := by
          have heq : ham2PrimitiveWeights i0 p1 p2 = fun _ => 0 := funext hall
          rw [heq]; exact weightGcd_zero _
        rw [hprim] at h0; omega
      exact cartan_iso_to_gmAction n (ham2PrimitiveWeights i0 p1 p2) _ iso
        (hderiv_tr _ (hderiv_tr _ (fun _ h => h.1)))
        (hlem22.2.2.2.2.2.2 r hr n hn i0 p1 p2 hPart)
        (diagConj_preserves_derived _ _ (diagConj_preserves_derived _ _
          (diagConj_preserves_hamiltonian _ _ 1 (fun t => by simpa using (hHam2_spec r hr i0 p1 p2 hPart).2 t))))
        hw_ne
  exact ⟨hGradGm.1, hGradGm.2, hWitt_prim, hContact_spec, hSpec_spec, hHam2_spec⟩

/-! ### Proof of Main Theorem 1 (`thm_1_1_main1`) -/

private lemma isAlt_wedge1 {F : Type*} [CommRing F] {m : ℕ} (η ξ : Omega1 F m) :
    IsAltOmega2 (wedge1 η ξ) :=
  ⟨fun i => by unfold wedge1; exact sub_self _,
   fun i j => by unfold wedge1; ext α; simp only [Pi.sub_apply, Pi.neg_apply]; ring⟩

private lemma isAlt_add {F : Type*} [CommRing F] {m : ℕ} {ω₁ ω₂ : Omega2 F m}
    (h1 : IsAltOmega2 ω₁) (h2 : IsAltOmega2 ω₂) : IsAltOmega2 (ω₁ + ω₂) :=
  ⟨fun i => by show ω₁ i i + ω₂ i i = 0; rw [h1.1 i, h2.1 i, add_zero],
   fun i j => by show ω₁ j i + ω₂ j i = -(ω₁ i j + ω₂ i j); rw [h1.2 i j, h2.2 i j, neg_add]⟩

private lemma isAlt_sum {F : Type*} [CommRing F] {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Omega2 F m) (hf : ∀ x ∈ s, IsAltOmega2 (f x)) : IsAltOmega2 (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => rfl, fun _ _ => by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isAlt_add (hf a (Finset.mem_insert_self a s)) (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private lemma isClosed2_wedge_dx {F : Type*} [CommRing F] {m : ℕ} (a b : Fin m) :
    IsClosed2 (wedge1 (dxForm (F := F) a) (dxForm b)) := by
  intro i j k; ext α
  have hp' : ∀ r u v : Fin m, dpPartial r (wedge1 (dxForm (F := F) a) (dxForm b) u v) = 0 := by
    intro r u v; unfold wedge1 dxForm; rw [dpPartial_sub]
    have h1 : dpPartial r (dpSeriesMul (if u = a then dpSeriesOne (F := F) else 0)
        (if v = b then dpSeriesOne else 0)) = 0 := by
      by_cases hu : u = a <;> by_cases hv : v = b <;>
        simp [hu, hv, dpSeriesMul_one_left, dpSeriesMul_zero_l, dpSeriesMul_zero_r, t24_dpPartial_one, dpPartial_zero]
    have h2 : dpPartial r (dpSeriesMul (if v = a then dpSeriesOne (F := F) else 0)
        (if u = b then dpSeriesOne else 0)) = 0 := by
      by_cases hv : v = a <;> by_cases hu : u = b <;>
        simp [hu, hv, dpSeriesMul_one_left, dpSeriesMul_zero_l, dpSeriesMul_zero_r, t24_dpPartial_one, dpPartial_zero]
    rw [h1, h2, sub_self]
  rw [hp' i j k, hp' j i k, hp' k i j]; simp

private lemma isClosed2_wedge_cohomGen1 {F : Type*} [CommRing F] {p m : ℕ}
    (n : Fin m → ℕ) (a b : Fin m) :
    IsClosed2 (wedge1 (cohomGen1 (F := F) p n a) (cohomGen1 p n b)) := by
  intro i j k; ext α
  have hpart : ∀ r u v : Fin m, r ≠ a → r ≠ b →
      dpPartial r (wedge1 (cohomGen1 (F := F) p n a) (cohomGen1 p n b) u v) = 0 := by
    intro r u v hra hrb
    unfold wedge1 cohomGen1
    rw [dpPartial_sub, dpPartial_mul, dpPartial_mul]
    have hpa : ∀ s : Fin m, dpPartial r (if s = a then dpSeriesMonomial (F := F) (dpPureVec a (p ^ n a - 1)) else 0) = 0 := by
      intro s; split_ifs
      · ext β; unfold dpPartial dpSeriesMonomial
        have hne : Function.update β r (β r + 1) ≠ dpPureVec a (p ^ n a - 1) := by
          intro h; have := congrFun h r; simp [dpPureVec, hra] at this
        simp [hne]
      · exact dpPartial_zero r
    have hpb : ∀ s : Fin m, dpPartial r (if s = b then dpSeriesMonomial (F := F) (dpPureVec b (p ^ n b - 1)) else 0) = 0 := by
      intro s; split_ifs
      · ext β; unfold dpPartial dpSeriesMonomial
        have hne : Function.update β r (β r + 1) ≠ dpPureVec b (p ^ n b - 1) := by
          intro h; have := congrFun h r; simp [dpPureVec, hrb] at this
        simp [hne]
      · exact dpPartial_zero r
    rw [hpa, hpb, hpa, hpb]
    simp [dpSeriesMul_zero_l, dpSeriesMul_zero_r]
  have hvan : ∀ u v : Fin m, (u ≠ a ∧ u ≠ b) ∨ (v ≠ a ∧ v ≠ b) →
      wedge1 (cohomGen1 (F := F) p n a) (cohomGen1 p n b) u v = 0 := by
    intro u v h
    unfold wedge1 cohomGen1
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, dpSeriesMul_zero_l, dpSeriesMul_zero_r]
  by_cases hi : i = a ∨ i = b
  · by_cases hj : j = a ∨ j = b
    · by_cases hk : k = a ∨ k = b
      · have halt := isAlt_wedge1 (cohomGen1 (F := F) p n a) (cohomGen1 p n b)
        set ω := wedge1 (cohomGen1 (F := F) p n a) (cohomGen1 p n b)
        have hpair : i = j ∨ i = k ∨ j = k := by
          rcases hi with rfl | rfl <;> rcases hj with hje | hje <;> rcases hk with hke | hke
          all_goals first | exact Or.inl hje.symm | exact Or.inr (Or.inl hke.symm) | exact Or.inr (Or.inr (hje.trans hke.symm))
        rcases hpair with rfl | rfl | rfl
        · simp only [halt.1, dpPartial_zero, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]; ring
        · show dpPartial i (ω j i) α - dpPartial j (ω i i) α + dpPartial i (ω i j) α = 0
          rw [halt.1 i, halt.2 i j, dpPartial_zero]
          show -(dpPartial i (ω i j) α) - 0 + dpPartial i (ω i j) α = 0; ring
        · show dpPartial i (ω j j) α - dpPartial j (ω i j) α + dpPartial j (ω i j) α = 0
          rw [halt.1 j, dpPartial_zero]; simp
      · push Not at hk
        simp [hvan j k (Or.inr hk), hvan i k (Or.inr hk), hpart k i j hk.1 hk.2, dpPartial_zero]
    · push Not at hj
      simp [hvan j k (Or.inl hj), hpart j i k hj.1 hj.2, hvan i j (Or.inr hj), dpPartial_zero]
  · push Not at hi
    simp [hpart i j k hi.1 hi.2, hvan i k (Or.inl hi), hvan i j (Or.inl hi), dpPartial_zero]

/-! ### First-Kind Verification for Any `SkryabinNormalForm` -/

private lemma isAlt_smul {F : Type*} [CommRing F] {m : ℕ} (c : F) {ω : Omega2 F m}
    (h : IsAltOmega2 ω) : IsAltOmega2 (fun a b γ => c * ω a b γ) :=
  ⟨fun i => by ext γ; simp [h.1 i],
   fun i j => by ext γ; show c * ω j i γ = -(c * ω i j γ); rw [h.2 i j]; simp⟩

private lemma isAlt_directSum {F : Type*} [CommRing F] {m₁ m₂ : ℕ}
    {ω₁ : Omega2 F m₁} {ω₂ : Omega2 F m₂} (h1 : IsAltOmega2 ω₁) (h2 : IsAltOmega2 ω₂) :
    IsAltOmega2 (directSumOmega2 ω₁ ω₂) := by
  constructor
  · intro i; ext α; unfold directSumOmega2
    by_cases hi : i.val < m₁
    · simp only [hi, ↓reduceDIte, embedSeriesLeft, h1.1 ⟨i.val, hi⟩, Pi.zero_apply, ite_self]
    · simp only [hi, ↓reduceDIte, embedSeriesRight, h2.1 _, Pi.zero_apply, ite_self]
  · intro i j; ext α; unfold directSumOmega2
    by_cases hi : i.val < m₁ <;> by_cases hj : j.val < m₁
    · simp only [hi, hj, ↓reduceDIte, embedSeriesLeft, Pi.neg_apply]
      split_ifs <;> [rw [h1.2]; simp]
      rfl
    · simp [hi, hj]
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceDIte, embedSeriesRight, Pi.neg_apply]
      split_ifs <;> [rw [h2.2]; simp]
      rfl

private lemma isTruncated_add {F : Type*} [CommRing F] {p m : ℕ} {n : Fin m → ℕ}
    {f g : DPSeries F m} (hf : IsTruncated p n f) (hg : IsTruncated p n g) :
    IsTruncated p n (f + g) := fun α hne i => by
  by_cases h1 : f α ≠ 0
  · exact hf α h1 i
  · push Not at h1; exact hg α (fun h2 => hne (by show f α + g α = 0; simp [h1, h2])) i

private lemma isTruncated_sub {F : Type*} [CommRing F] {p m : ℕ} {n : Fin m → ℕ}
    {f g : DPSeries F m} (hf : IsTruncated p n f) (hg : IsTruncated p n g) :
    IsTruncated p n (f - g) := fun α hne i => by
  by_cases h1 : f α ≠ 0
  · exact hf α h1 i
  · push Not at h1; exact hg α (fun h2 => hne (by show f α - g α = 0; simp [h1, h2])) i

private lemma isTruncated2_add {F : Type*} [CommRing F] {p m : ℕ} {n : Fin m → ℕ}
    {ω₁ ω₂ : Omega2 F m} (h1 : IsTruncated2 p n ω₁) (h2 : IsTruncated2 p n ω₂) :
    IsTruncated2 p n (ω₁ + ω₂) := fun i j => isTruncated_add (h1 i j) (h2 i j)

private lemma isTruncated2_sum {F : Type*} [CommRing F] {p m : ℕ} {n : Fin m → ℕ}
    {ι : Type*} (s : Finset ι) (f : ι → Omega2 F m) (hf : ∀ x ∈ s, IsTruncated2 p n (f x)) :
    IsTruncated2 p n (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro i j α hne; exact absurd rfl hne
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isTruncated2_add (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private lemma isTruncated2_smul {F : Type*} [CommRing F] {p m : ℕ} {n : Fin m → ℕ}
    (c : F) {ω : Omega2 F m} (h : IsTruncated2 p n ω) :
    IsTruncated2 p n (fun a b γ => c * ω a b γ) := fun i j α hne =>
  h i j α (fun h0 => hne (by simp [h0]))

private lemma isTruncated2_wedge_dx {F : Type*} [CommRing F] {p m : ℕ} (hp : 0 < p)
    (n : Fin m → ℕ) (a b : Fin m) :
    IsTruncated2 p n (wedge1 (dxForm (F := F) a) (dxForm b)) := by
  intro i j; unfold wedge1 dxForm
  apply isTruncated_sub
  · by_cases hi : i = a <;> by_cases hj : j = b <;>
      simp [hi, hj, dpSeriesMul_one_left, dpSeriesMul_zero_l, dpSeriesMul_zero_r]
    · exact t24_dpSeriesOne_isTruncated hp
    all_goals exact fun _ h => absurd rfl h
  · by_cases hj : j = a <;> by_cases hi : i = b <;>
      simp [hi, hj, dpSeriesMul_one_left, dpSeriesMul_zero_l, dpSeriesMul_zero_r]
    · exact t24_dpSeriesOne_isTruncated hp
    all_goals exact fun _ h => absurd rfl h

private lemma isTruncated_cohomGen1 {F : Type*} [CommRing F] {p m : ℕ} (hp : 0 < p)
    (n : Fin m → ℕ) (a j : Fin m) :
    IsTruncated p n (cohomGen1 (F := F) p n a j) := by
  unfold cohomGen1; split_ifs
  · intro α hne r
    have hα : α = dpPureVec a (p ^ n a - 1) := by
      by_contra h; exact hne (by simp [dpSeriesMonomial, h])
    subst hα
    by_cases hra : r = a
    · subst hra; simp only [dpPureVec, Function.update_self]
      exact Nat.sub_lt (pow_pos hp _) Nat.one_pos
    · simp only [dpPureVec, Function.update_of_ne hra, Pi.zero_apply]
      exact pow_pos hp _
  · exact fun _ h => absurd rfl h

private lemma isTruncated2_wedge_cohomGen1 {F : Type*} [CommRing F] {p m : ℕ} [CharP F p]
    (hp : Nat.Prime p) (n : Fin m → ℕ) (a b : Fin m) :
    IsTruncated2 p n (wedge1 (cohomGen1 (F := F) p n a) (cohomGen1 p n b)) := fun i j =>
  isTruncated_sub
    (dpSeriesMul_isTruncated hp (isTruncated_cohomGen1 hp.pos n a i) (isTruncated_cohomGen1 hp.pos n b j))
    (dpSeriesMul_isTruncated hp (isTruncated_cohomGen1 hp.pos n a j) (isTruncated_cohomGen1 hp.pos n b i))

private lemma isTruncated2_directSum {F : Type*} [CommRing F] {p m₁ m₂ : ℕ} (hp : 0 < p)
    {n₁ : Fin m₁ → ℕ} {n₂ : Fin m₂ → ℕ} {ω₁ : Omega2 F m₁} {ω₂ : Omega2 F m₂}
    (h1 : IsTruncated2 p n₁ ω₁) (h2 : IsTruncated2 p n₂ ω₂) :
    IsTruncated2 p (Fin.append n₁ n₂) (directSumOmega2 ω₁ ω₂) := by
  intro a b α hne r
  unfold directSumOmega2 at hne
  by_cases ha : a.val < m₁
  · by_cases hb : b.val < m₁
    · simp only [ha, hb, ↓reduceDIte, embedSeriesLeft] at hne
      split_ifs at hne with hzero
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) r
        · simp only [Fin.append_left]
          exact h1 ⟨a.val, ha⟩ ⟨b.val, hb⟩ _ hne i
        · simp only [Fin.append_right, hzero j]
          exact pow_pos hp _
      · exact absurd rfl hne
    · simp [ha, hb] at hne
  · by_cases hb : b.val < m₁
    · simp [ha, hb] at hne
    · simp only [ha, hb, ↓reduceDIte, embedSeriesRight] at hne
      split_ifs at hne with hzero
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) r
        · simp only [Fin.append_left, hzero i]
          exact pow_pos hp _
        · simp only [Fin.append_right]
          exact h2 _ _ _ hne j
      · exact absurd rfl hne

private lemma isClosed2_add {F : Type*} [CommRing F] {m : ℕ} {ω₁ ω₂ : Omega2 F m}
    (h1 : IsClosed2 ω₁) (h2 : IsClosed2 ω₂) : IsClosed2 (ω₁ + ω₂) := by
  intro i j k; ext α
  have e1 := congrFun (h1 i j k) α
  have e2 := congrFun (h2 i j k) α
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at e1 e2
  show dpPartial i (ω₁ j k + ω₂ j k) α - dpPartial j (ω₁ i k + ω₂ i k) α +
      dpPartial k (ω₁ i j + ω₂ i j) α = 0
  simp only [dpPartial_add, Pi.add_apply]
  have : (dpPartial i (ω₁ j k) α + dpPartial i (ω₂ j k) α) -
      (dpPartial j (ω₁ i k) α + dpPartial j (ω₂ i k) α) +
      (dpPartial k (ω₁ i j) α + dpPartial k (ω₂ i j) α) =
      (dpPartial i (ω₁ j k) α - dpPartial j (ω₁ i k) α + dpPartial k (ω₁ i j) α) +
      (dpPartial i (ω₂ j k) α - dpPartial j (ω₂ i k) α + dpPartial k (ω₂ i j) α) := by ring
  rw [this, e1, e2, add_zero]

private lemma isClosed2_sum {F : Type*} [CommRing F] {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Omega2 F m) (hf : ∀ x ∈ s, IsClosed2 (f x)) : IsClosed2 (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro i j k; simp [dpPartial_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isClosed2_add (hf a (Finset.mem_insert_self a s))
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

private lemma isClosed2_smul {F : Type*} [CommRing F] {m : ℕ} (c : F) {ω : Omega2 F m}
    (h : IsClosed2 ω) : IsClosed2 (fun a b γ => c * ω a b γ) := by
  intro i j k; ext α
  have e := congrFun (h i j k) α
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at e
  show dpPartial i (fun γ => c * ω j k γ) α - dpPartial j (fun γ => c * ω i k γ) α +
      dpPartial k (fun γ => c * ω i j γ) α = 0
  simp only [dpPartial_smul]
  have : c * dpPartial i (ω j k) α - c * dpPartial j (ω i k) α + c * dpPartial k (ω i j) α =
      c * (dpPartial i (ω j k) α - dpPartial j (ω i k) α + dpPartial k (ω i j) α) := by ring
  rw [this, e, mul_zero]

private lemma dpPartial_embedSeriesLeft_lt {F : Type*} [CommRing F] {m₁ m₂ : ℕ}
    (f : DPSeries F m₁) (r : Fin (m₁ + m₂)) (hr : r.val < m₁) :
    dpPartial r (embedSeriesLeft (m₂ := m₂) f) = embedSeriesLeft (dpPartial ⟨r.val, hr⟩ f) := by
  ext α; unfold dpPartial embedSeriesLeft
  have hiff : (∀ j : Fin m₂, Function.update α r (α r + 1) (Fin.natAdd m₁ j) = 0) ↔
      (∀ j : Fin m₂, α (Fin.natAdd m₁ j) = 0) := by
    refine forall_congr' fun j => ?_
    have hne : Fin.natAdd m₁ j ≠ r := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    simp [Function.update_of_ne hne]
  by_cases h1 : ∀ j : Fin m₂, Function.update α r (α r + 1) (Fin.natAdd m₁ j) = 0
  · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h),
        ite_eq_left_iff.mpr (fun h => absurd (hiff.mp h1) h)]
    congr 1; ext i
    by_cases hi : i = ⟨r.val, hr⟩
    · subst hi
      have hcast : Fin.castAdd m₂ ⟨r.val, hr⟩ = r := Fin.ext rfl
      simp [hcast]
    · have hne : Fin.castAdd m₂ i ≠ r := fun h => hi (Fin.ext (by have := congrArg Fin.val h; simpa using this))
      simp [Function.update_of_ne hne, Function.update_of_ne hi]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
        ite_eq_right_iff.mpr (fun h => absurd h (mt hiff.mpr h1))]

private lemma dpPartial_embedSeriesLeft_ge {F : Type*} [CommRing F] {m₁ m₂ : ℕ}
    (f : DPSeries F m₁) (r : Fin (m₁ + m₂)) (hr : ¬(r.val < m₁)) :
    dpPartial r (embedSeriesLeft (m₂ := m₂) f) = 0 := by
  ext α; unfold dpPartial embedSeriesLeft
  have hnot : ¬(∀ j : Fin m₂, Function.update α r (α r + 1) (Fin.natAdd m₁ j) = 0) := by
    intro hall
    have h := hall ⟨r.val - m₁, by omega⟩
    have heq : Fin.natAdd m₁ ⟨r.val - m₁, by omega⟩ = r := Fin.ext (by simp; omega)
    rw [heq, Function.update_self] at h; omega
  simp [hnot]

private lemma dpPartial_embedSeriesRight_ge {F : Type*} [CommRing F] {m₁ m₂ : ℕ}
    (f : DPSeries F m₂) (r : Fin (m₁ + m₂)) (hr : ¬(r.val < m₁)) :
    dpPartial r (embedSeriesRight (m₁ := m₁) f) =
      embedSeriesRight (dpPartial ⟨r.val - m₁, by omega⟩ f) := by
  ext α; unfold dpPartial embedSeriesRight
  have hiff : (∀ i : Fin m₁, Function.update α r (α r + 1) (Fin.castAdd m₂ i) = 0) ↔
      (∀ i : Fin m₁, α (Fin.castAdd m₂ i) = 0) := by
    refine forall_congr' fun i => ?_
    have hne : Fin.castAdd m₂ i ≠ r := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    simp [Function.update_of_ne hne]
  by_cases h1 : ∀ i : Fin m₁, Function.update α r (α r + 1) (Fin.castAdd m₂ i) = 0
  · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h),
        ite_eq_left_iff.mpr (fun h => absurd (hiff.mp h1) h)]
    congr 1; ext j
    by_cases hj : j = ⟨r.val - m₁, by omega⟩
    · subst hj
      have hnat : Fin.natAdd m₁ ⟨r.val - m₁, by omega⟩ = r := Fin.ext (by simp; omega)
      simp [hnat]
    · have hne : Fin.natAdd m₁ j ≠ r := fun h => by
        have hval : m₁ + j.val = r.val := by simpa [Fin.val_natAdd] using congrArg Fin.val h
        exact hj (Fin.ext (by dsimp; omega))
      simp [Function.update_of_ne hne, Function.update_of_ne hj]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
        ite_eq_right_iff.mpr (fun h => absurd h (mt hiff.mpr h1))]

private lemma dpPartial_embedSeriesRight_lt {F : Type*} [CommRing F] {m₁ m₂ : ℕ}
    (f : DPSeries F m₂) (r : Fin (m₁ + m₂)) (hr : r.val < m₁) :
    dpPartial r (embedSeriesRight (m₁ := m₁) f) = 0 := by
  ext α; unfold dpPartial embedSeriesRight
  have hnot : ¬(∀ i : Fin m₁, Function.update α r (α r + 1) (Fin.castAdd m₂ i) = 0) := by
    intro hall
    have h := hall ⟨r.val, hr⟩
    have heq : Fin.castAdd m₂ ⟨r.val, hr⟩ = r := Fin.ext rfl
    rw [heq, Function.update_self] at h; omega
  simp [hnot]

private lemma isClosed2_directSum {F : Type*} [CommRing F] {m₁ m₂ : ℕ}
    {ω₁ : Omega2 F m₁} {ω₂ : Omega2 F m₂} (h1 : IsClosed2 ω₁) (h2 : IsClosed2 ω₂) :
    IsClosed2 (directSumOmega2 ω₁ ω₂) := by
  intro i j k; ext α
  show dpPartial i (directSumOmega2 ω₁ ω₂ j k) α -
       dpPartial j (directSumOmega2 ω₁ ω₂ i k) α +
       dpPartial k (directSumOmega2 ω₁ ω₂ i j) α = 0
  unfold directSumOmega2
  by_cases hi : i.val < m₁ <;> by_cases hj : j.val < m₁ <;> by_cases hk : k.val < m₁
  · simp only [hi, hj, hk, ↓reduceDIte, dpPartial_embedSeriesLeft_lt, embedSeriesLeft]
    by_cases hzero : ∀ b : Fin m₂, α (Fin.natAdd m₁ b) = 0
    · simp only [hzero, implies_true, ↓reduceIte]
      have e := congrFun (h1 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩) (fun a => α (Fin.castAdd m₂ a))
      simpa only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] using e
    · simp [hzero]
  · simp [hi, hj, hk, dpPartial_zero, dpPartial_embedSeriesLeft_ge]
  · simp [hi, hj, hk, dpPartial_zero, dpPartial_embedSeriesLeft_ge]
  · simp [hi, hj, hk, dpPartial_zero, dpPartial_embedSeriesRight_lt]
  · simp [hi, hj, hk, dpPartial_zero, dpPartial_embedSeriesLeft_ge]
  · simp [hi, hj, hk, dpPartial_zero, dpPartial_embedSeriesRight_lt]
  · simp [hi, hj, hk, dpPartial_zero, dpPartial_embedSeriesRight_lt]
  · simp only [hi, hj, hk, ↓reduceDIte]
    rw [dpPartial_embedSeriesRight_ge _ i hi, dpPartial_embedSeriesRight_ge _ j hj,
        dpPartial_embedSeriesRight_ge _ k hk]
    unfold embedSeriesRight
    by_cases hzero : ∀ a : Fin m₁, α (Fin.castAdd m₂ a) = 0
    · simp only [hzero, implies_true, ↓reduceIte]
      have e := congrFun (h2 ⟨i.val - m₁, by omega⟩ ⟨j.val - m₁, by omega⟩ ⟨k.val - m₁, by omega⟩)
        (fun b => α (Fin.natAdd m₁ b))
      simpa only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] using e
    · simp [hzero]

/-- Standard symplectic matrix `J_m` on `Fin (m + m)`. -/
private def stdSympMat (F : Type*) [CommRing F] (m : ℕ) :
    Matrix (Fin (m + m)) (Fin (m + m)) F :=
  fun a b =>
    if a.val < m ∧ b.val = a.val + m then 1
    else if b.val < m ∧ a.val = b.val + m then -1
    else 0

private lemma stdSympMat_mul_neg {F : Type*} [CommRing F] (m : ℕ) :
    stdSympMat F m * (-stdSympMat F m) = 1 := by
  ext a c
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply]
  by_cases ha : a.val < m
  · let b₀ : Fin (m + m) := ⟨a.val + m, by omega⟩
    rw [Finset.sum_eq_single b₀]
    · have h1 : stdSympMat F m a b₀ = 1 := by simp [stdSympMat, b₀, ha]
      rw [h1, one_mul]
      by_cases hac : a = c
      · subst hac
        have h2 : stdSympMat F m b₀ a = -1 := by
          have hnb : ¬(b₀.val < m) := by dsimp [b₀]; omega
          simp [stdSympMat, b₀, hnb, ha]
        rw [h2, neg_neg, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      · have h2 : stdSympMat F m b₀ c = 0 := by
          have hnb : ¬(b₀.val < m) := by dsimp [b₀]; omega
          have hnc : ¬(c.val < m ∧ b₀.val = c.val + m) := fun h =>
            hac (Fin.ext (by dsimp [b₀] at h; omega))
          simp [stdSympMat, hnb, hnc]
        rw [h2, neg_zero, ite_eq_right_iff.mpr (fun h => absurd h hac)]
    · intro b _ hbb₀
      have h1 : stdSympMat F m a b = 0 := by
        have hne1 : ¬(a.val < m ∧ b.val = a.val + m) := fun h => hbb₀ (Fin.ext h.2)
        have hne2 : ¬(b.val < m ∧ a.val = b.val + m) := fun h => by omega
        simp [stdSympMat, hne1, hne2]
      rw [h1, zero_mul]
    · intro hb; exact absurd (Finset.mem_univ b₀) hb
  · let b₀ : Fin (m + m) := ⟨a.val - m, by omega⟩
    rw [Finset.sum_eq_single b₀]
    · have h1 : stdSympMat F m a b₀ = -1 := by
        have hb0 : b₀.val < m := by dsimp [b₀]; omega
        have heq : a.val = b₀.val + m := by dsimp [b₀]; omega
        simp [stdSympMat, hb0, heq]
      rw [h1]
      by_cases hac : a = c
      · subst hac
        have h2 : stdSympMat F m b₀ a = 1 := by
          have hb0 : b₀.val < m := by dsimp [b₀]; omega
          have heq : a.val = b₀.val + m := by dsimp [b₀]; omega
          simp [stdSympMat, hb0, heq]
        rw [h2, ite_eq_left_iff.mpr (fun h => absurd rfl h)]; ring
      · have h2 : stdSympMat F m b₀ c = 0 := by
          have hb0 : b₀.val < m := by dsimp [b₀]; omega
          have hne1 : ¬(b₀.val < m ∧ c.val = b₀.val + m) := fun h =>
            hac (Fin.ext (by dsimp [b₀] at h; omega))
          have hne2 : ¬(c.val < m ∧ b₀.val = c.val + m) := fun h => by omega
          simp [stdSympMat, hne1, hne2]
        rw [h2, neg_zero, mul_zero, ite_eq_right_iff.mpr (fun h => absurd h hac)]
    · intro b _ hbb₀
      have h1 : stdSympMat F m a b = 0 := by
        have hne2 : ¬(b.val < m ∧ a.val = b.val + m) := fun h =>
          hbb₀ (Fin.ext (by dsimp [b₀]; omega))
        simp [stdSympMat, ha, hne2]
      rw [h1, zero_mul]
    · intro hb; exact absurd (Finset.mem_univ b₀) hb

private lemma constMatrix2_sum_dx {F : Type*} [CommRing F] (m : ℕ) :
    constMatrix2 (∑ j : Fin m, wedge1 (dxForm (F := F) (Fin.castAdd m j)) (dxForm (Fin.natAdd m j))) =
      stdSympMat F m := by
  ext a b; unfold constMatrix2 stdSympMat
  simp only [Finset.sum_apply]
  have hterm : ∀ j : Fin m,
      wedge1 (dxForm (F := F) (Fin.castAdd m j)) (dxForm (Fin.natAdd m j)) a b 0 =
      (if a = Fin.castAdd m j ∧ b = Fin.natAdd m j then 1 else 0) -
      (if b = Fin.castAdd m j ∧ a = Fin.natAdd m j then 1 else 0) := by
    intro j; unfold wedge1 dxForm
    show dpSeriesMul (if a = Fin.castAdd m j then dpSeriesOne (F := F) else 0)
        (if b = Fin.natAdd m j then dpSeriesOne else 0) 0 -
      dpSeriesMul (if b = Fin.castAdd m j then dpSeriesOne else 0)
        (if a = Fin.natAdd m j then dpSeriesOne else 0) 0 = _
    have h10 : dpSeriesOne (F := F) (m := m + m) 0 = 1 := by simp [dpSeriesOne]
    have hprod : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
        (if P then dpSeriesOne (F := F) (m := m + m) else 0) 0 *
        (if Q then dpSeriesOne (F := F) (m := m + m) else 0) 0 =
        if P ∧ Q then 1 else 0 := by
      intro P Q _ _; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ, h10]
    rw [t24_dpSeriesMul_const0, t24_dpSeriesMul_const0, hprod, hprod]
  simp_rw [hterm]
  by_cases ha : a.val < m
  · let j₀ : Fin m := ⟨a.val, ha⟩
    rw [Finset.sum_eq_single j₀]
    · have hna : a ≠ Fin.natAdd m j₀ := fun h => by have := congrArg Fin.val h; simp at this; omega
      have hca : a = Fin.castAdd m j₀ := Fin.ext rfl
      by_cases hb : b.val = a.val + m
      · have hnb : b = Fin.natAdd m j₀ := Fin.ext (by simp [j₀, hb])
        have hbc : b ≠ Fin.castAdd m j₀ := fun h => by have := congrArg Fin.val h; simp [j₀] at this; omega
        rw [ite_eq_left_iff.mpr (fun h => absurd ⟨hca, hnb⟩ h),
            ite_eq_right_iff.mpr (fun h => absurd h.1 hbc),
            ite_eq_left_iff.mpr (fun h => absurd ⟨ha, hb⟩ h), sub_zero]
      · have hnb : b ≠ Fin.natAdd m j₀ := fun h => hb (by have := congrArg Fin.val h; simp [j₀] at this; omega)
        have hnc : ¬(b.val < m ∧ a.val = b.val + m) := fun h => by omega
        rw [ite_eq_right_iff.mpr (fun h => absurd h.2 hnb),
            ite_eq_right_iff.mpr (fun h => absurd h.2 hna),
            ite_eq_right_iff.mpr (fun h => absurd h.2 hb),
            ite_eq_right_iff.mpr (fun h => absurd h hnc), sub_self]
    · intro j _ hjj₀
      have h1 : a ≠ Fin.castAdd m j := fun h => hjj₀ (Fin.ext (by have := congrArg Fin.val h; simp at this; exact this.symm))
      have h2 : a ≠ Fin.natAdd m j := fun h => by have := congrArg Fin.val h; simp at this; omega
      simp only [h1, h2, false_and, and_false, ↓reduceIte, sub_self]
    · intro hj; exact absurd (Finset.mem_univ j₀) hj
  · by_cases hb : b.val < m
    · let j₀ : Fin m := ⟨b.val, hb⟩
      rw [Finset.sum_eq_single j₀]
      · have hna : a ≠ Fin.castAdd m j₀ := fun h => ha (by have := congrArg Fin.val h; simp at this; omega)
        have hcb : b = Fin.castAdd m j₀ := Fin.ext rfl
        by_cases hab : a.val = b.val + m
        · have hnb : a = Fin.natAdd m j₀ := Fin.ext (by simp [j₀, hab])
          rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hna),
              ite_eq_left_iff.mpr (fun h => absurd ⟨hcb, hnb⟩ h),
              ite_eq_right_iff.mpr (fun h => absurd h.1 ha),
              ite_eq_left_iff.mpr (fun h => absurd ⟨hb, hab⟩ h), zero_sub]
        · have hnb : a ≠ Fin.natAdd m j₀ := fun h => hab (by have := congrArg Fin.val h; simp [j₀] at this; omega)
          rw [ite_eq_right_iff.mpr (fun h => absurd h.1 hna),
              ite_eq_right_iff.mpr (fun h => absurd h.2 hnb),
              ite_eq_right_iff.mpr (fun h => absurd h.1 ha),
              ite_eq_right_iff.mpr (fun h => absurd h.2 hab), sub_self]
      · intro j _ hjj₀
        have h1 : a ≠ Fin.castAdd m j := fun h => ha (by have := congrArg Fin.val h; simp at this; omega)
        have h2 : b ≠ Fin.castAdd m j := fun h => hjj₀ (Fin.ext (by have := congrArg Fin.val h; simp at this; exact this.symm))
        simp only [h1, h2, false_and, ↓reduceIte, sub_self]
      · intro hj; exact absurd (Finset.mem_univ j₀) hj
    · rw [Finset.sum_eq_zero]
      · simp [ha, hb]
      · intro j _
        have h1 : a ≠ Fin.castAdd m j := fun h => ha (by have := congrArg Fin.val h; simp at this; omega)
        have h2 : b ≠ Fin.castAdd m j := fun h => hb (by have := congrArg Fin.val h; simp at this; omega)
        simp only [h1, h2, false_and, ↓reduceIte, sub_self]

private lemma wedge_cohomGen1_zero {F : Type*} [CommRing F] {p m : ℕ} (hp2 : 1 < p)
    (n : Fin m → ℕ) (hn : ∀ i, 0 < n i) (u v a b : Fin m) :
    wedge1 (cohomGen1 (F := F) p n u) (cohomGen1 p n v) a b 0 = 0 := by
  have h0 : ∀ s r : Fin m, cohomGen1 (F := F) p n s r 0 = 0 := by
    intro s r; unfold cohomGen1; split_ifs
    · unfold dpSeriesMonomial
      have hne : (0 : Fin m → ℕ) ≠ dpPureVec s (p ^ n s - 1) := by
        intro h; have := congrFun h s
        simp only [Pi.zero_apply, dpPureVec, Function.update_self] at this
        have hp1 : 2 ≤ p ^ n s := by
          calc 2 ≤ p := hp2
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ n s := Nat.pow_le_pow_right (by omega) (hn s)
        omega
      simp [hne]
    · rfl
  unfold wedge1
  show dpSeriesMul (cohomGen1 (F := F) p n u a) (cohomGen1 p n v b) 0 -
       dpSeriesMul (cohomGen1 (F := F) p n u b) (cohomGen1 p n v a) 0 = 0
  rw [t24_dpSeriesMul_const0, t24_dpSeriesMul_const0]; simp [h0]

private lemma sum_flatTS {α : Type*} [AddCommMonoid α] {t s : ℕ} (hs : 0 < s)
    (f : Fin (t * s) → α) :
    (∑ a : Fin t, ∑ b : Fin s, f (flatTS a b)) = ∑ idx : Fin (t * s), f idx := by
  rw [← Fintype.sum_prod_type']
  let e : Fin t × Fin s ≃ Fin (t * s) :=
    { toFun := fun p => flatTS p.1 p.2
      invFun := fun idx =>
        (⟨idx.val / s, Nat.div_lt_of_lt_mul (Nat.mul_comm t s ▸ idx.isLt)⟩,
         ⟨idx.val % s, Nat.mod_lt idx.val hs⟩)
      left_inv := fun ⟨a, b⟩ => by
        ext
        · simp only [flatTS]
          rw [Nat.mul_comm a.val s, Nat.mul_add_div hs, Nat.div_eq_of_lt b.isLt, Nat.add_zero]
        · simp only [flatTS]
          rw [Nat.mul_comm a.val s, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
      right_inv := fun idx => by
        ext; simp only [flatTS]
        rw [Nat.mul_comm, Nat.div_add_mod] }
  exact Fintype.sum_equiv e (fun p => f (flatTS p.1 p.2)) f (fun _ => rfl)

private lemma skSummand_props {F : Type*} [CommRing F] {p : ℕ} [CharP F p] (hp : Nat.Prime p)
    (s : SkryabinSummand F) :
    (∃ r, 0 < r ∧ s.varCount = 2 * r) ∧
    (∀ i : Fin s.varCount, 0 < s.heights i) ∧
    IsAltOmega2 (s.omega2 p) ∧
    IsTruncated2 p s.heights (s.omega2 p) ∧
    IsClosed2 (s.omega2 p) ∧
    (∃ inv : Matrix (Fin s.varCount) (Fin s.varCount) F, constMatrix2 (s.omega2 p) * inv = 1) := by
  have hp1 : 1 < p := hp.one_lt
  cases s with
  | typeI b =>
    dsimp only [SkryabinSummand.varCount, SkryabinSummand.heights, SkryabinSummand.omega2]
    have hn : ∀ i : Fin (b.n + b.n), 0 < b.heights i := fun i =>
      Fin.addCases (fun j => by rw [TypeIBlock.heights, Fin.append_left]; exact b.hk j)
        (fun j => by rw [TypeIBlock.heights, Fin.append_right]; exact b.hl j) i
    refine ⟨⟨b.n, b.hn, by omega⟩, hn, ?_, ?_, ?_, ?_⟩
    · unfold TypeIBlock.omega2
      refine isAlt_add (isAlt_sum _ _ fun _ _ => isAlt_wedge1 _ _)
        (isAlt_sum _ _ fun j _ => by split_ifs; exact isAlt_wedge1 _ _; exact ⟨fun _ => rfl, fun _ _ => by simp⟩)
    · unfold TypeIBlock.omega2
      refine isTruncated2_add (isTruncated2_sum _ _ fun _ _ => isTruncated2_wedge_dx hp.pos _ _ _)
        (isTruncated2_sum _ _ fun j _ => by split_ifs; exact isTruncated2_wedge_cohomGen1 hp _ _ _; exact fun _ _ _ h => absurd rfl h)
    · unfold TypeIBlock.omega2
      refine isClosed2_add (isClosed2_sum _ _ fun _ _ => isClosed2_wedge_dx _ _)
        (isClosed2_sum _ _ fun j _ => by split_ifs; exact isClosed2_wedge_cohomGen1 _ _ _; exact fun _ _ _ => by simp [dpPartial_zero])
    · refine ⟨-stdSympMat F b.n, ?_⟩
      have hc : constMatrix2 (b.omega2 F p) = stdSympMat F b.n := by
        rw [← constMatrix2_sum_dx (F := F) b.n]
        ext a c; unfold constMatrix2 TypeIBlock.omega2
        simp only [Pi.add_apply, Finset.sum_apply]
        have h0 : (∑ j : Fin b.n, (if h : j.val + 1 < b.n then
            wedge1 (cohomGen1 (F := F) p b.heights (Fin.castAdd b.n j))
              (cohomGen1 p b.heights (Fin.natAdd b.n ⟨j.val + 1, h⟩)) else 0) a c 0) = 0 := by
          apply Finset.sum_eq_zero; intro j _; split_ifs
          · exact wedge_cohomGen1_zero hp1 b.heights hn _ _ a c
          · rfl
        rw [h0, add_zero]
      rw [hc]
      exact stdSympMat_mul_neg b.n
  | typeII b =>
    dsimp only [SkryabinSummand.varCount, SkryabinSummand.heights, SkryabinSummand.omega2]
    have hn : ∀ i : Fin (b.t * b.s + b.t * b.s), 0 < b.heights i := fun i =>
      Fin.addCases (fun j => by rw [TypeIIBlock.heights, Fin.append_left]; exact b.hk _)
        (fun j => by rw [TypeIIBlock.heights, Fin.append_right]; exact b.hl _) i
    refine ⟨⟨b.t * b.s, Nat.mul_pos b.ht b.hs, by omega⟩, hn, ?_, ?_, ?_, ?_⟩
    · unfold TypeIIBlock.omega2
      refine isAlt_add (isAlt_add (isAlt_add
        (isAlt_sum _ _ fun _ _ => isAlt_sum _ _ fun _ _ => isAlt_wedge1 _ _)
        (isAlt_sum _ _ fun _ _ => isAlt_sum _ _ fun _ _ => by split_ifs; exact isAlt_wedge1 _ _; exact ⟨fun _ => rfl, fun _ _ => by simp⟩))
        (isAlt_smul b.lam (isAlt_sum _ _ fun _ _ => isAlt_wedge1 _ _)))
        (isAlt_sum _ _ fun _ _ => by split_ifs; exact isAlt_wedge1 _ _; exact ⟨fun _ => rfl, fun _ _ => by simp⟩)
    · unfold TypeIIBlock.omega2
      refine isTruncated2_add (isTruncated2_add (isTruncated2_add
        (isTruncated2_sum _ _ fun _ _ => isTruncated2_sum _ _ fun _ _ => isTruncated2_wedge_dx hp.pos _ _ _)
        (isTruncated2_sum _ _ fun _ _ => isTruncated2_sum _ _ fun _ _ => by split_ifs; exact isTruncated2_wedge_cohomGen1 hp _ _ _; exact fun _ _ _ h => absurd rfl h))
        (isTruncated2_smul b.lam (isTruncated2_sum _ _ fun _ _ => isTruncated2_wedge_cohomGen1 hp _ _ _)))
        (isTruncated2_sum _ _ fun _ _ => by split_ifs; exact isTruncated2_wedge_cohomGen1 hp _ _ _; exact fun _ _ _ h => absurd rfl h)
    · unfold TypeIIBlock.omega2
      refine isClosed2_add (isClosed2_add (isClosed2_add
        (isClosed2_sum _ _ fun _ _ => isClosed2_sum _ _ fun _ _ => isClosed2_wedge_dx _ _)
        (isClosed2_sum _ _ fun _ _ => isClosed2_sum _ _ fun _ _ => by split_ifs; exact isClosed2_wedge_cohomGen1 _ _ _; exact fun _ _ _ => by simp [dpPartial_zero]))
        (isClosed2_smul b.lam (isClosed2_sum _ _ fun _ _ => isClosed2_wedge_cohomGen1 _ _ _)))
        (isClosed2_sum _ _ fun _ _ => by split_ifs; exact isClosed2_wedge_cohomGen1 _ _ _; exact fun _ _ _ => by simp [dpPartial_zero])
    · refine ⟨-stdSympMat F (b.t * b.s), ?_⟩
      have hc : constMatrix2 (b.omega2 p) = stdSympMat F (b.t * b.s) := by
        rw [← constMatrix2_sum_dx (F := F) (b.t * b.s)]
        ext a c; unfold constMatrix2 TypeIIBlock.omega2
        simp only [Pi.add_apply, Finset.sum_apply]
        have h1 : (∑ α : Fin b.t, ∑ β : Fin b.s,
            wedge1 (dxForm (F := F) (Fin.castAdd (b.t * b.s) (flatTS α β)))
              (dxForm (Fin.natAdd (b.t * b.s) (flatTS α β))) a c 0) =
            ∑ idx : Fin (b.t * b.s),
              wedge1 (dxForm (F := F) (Fin.castAdd (b.t * b.s) idx))
                (dxForm (Fin.natAdd (b.t * b.s) idx)) a c 0 :=
          sum_flatTS b.hs (fun idx => wedge1 (dxForm (F := F) (Fin.castAdd (b.t * b.s) idx))
            (dxForm (Fin.natAdd (b.t * b.s) idx)) a c 0)
        have h2 : (∑ α : Fin b.t, ∑ β : Fin b.s, (if h : α.val + 1 < b.t then
            wedge1 (cohomGen1 (F := F) p b.heights (Fin.castAdd (b.t * b.s) (flatTS α β)))
              (cohomGen1 p b.heights (Fin.natAdd (b.t * b.s) (flatTS ⟨α.val + 1, h⟩ β))) else 0) a c 0) = 0 := by
          apply Finset.sum_eq_zero; intro α _; apply Finset.sum_eq_zero; intro β _
          split_ifs; exact wedge_cohomGen1_zero hp1 b.heights hn _ _ a c; rfl
        let lastT : Fin b.t := ⟨b.t - 1, Nat.sub_lt b.ht Nat.one_pos⟩
        let firstT : Fin b.t := ⟨0, b.ht⟩
        have h3 : (∑ β : Fin b.s, wedge1 (cohomGen1 (F := F) p b.heights (Fin.castAdd (b.t * b.s) (flatTS lastT β)))
            (cohomGen1 p b.heights (Fin.natAdd (b.t * b.s) (flatTS firstT β))) a c 0) = 0 :=
          Finset.sum_eq_zero fun _ _ => wedge_cohomGen1_zero hp1 b.heights hn _ _ a c
        have h4 : (∑ β : Fin b.s, (if h : β.val + 1 < b.s then
            wedge1 (cohomGen1 (F := F) p b.heights (Fin.castAdd (b.t * b.s) (flatTS lastT β)))
              (cohomGen1 p b.heights (Fin.natAdd (b.t * b.s) (flatTS firstT ⟨β.val + 1, h⟩))) else 0) a c 0) = 0 := by
          apply Finset.sum_eq_zero; intro β _; split_ifs
          · exact wedge_cohomGen1_zero hp1 b.heights hn _ _ a c
          · rfl
        rw [h1, h2, h3, h4, mul_zero, add_zero, add_zero, add_zero]
      rw [hc]
      exact stdSympMat_mul_neg (b.t * b.s)
  | typeIII b =>
    dsimp only [SkryabinSummand.varCount, SkryabinSummand.heights, SkryabinSummand.omega2]
    have hn : ∀ i : Fin (b.t + b.t), 0 < b.heights i := fun i =>
      Fin.addCases (fun j => by rw [TypeIIIBlock.heights, Fin.append_left]; exact b.hk j)
        (fun j => by rw [TypeIIIBlock.heights, Fin.append_right]; exact b.hl j) i
    refine ⟨⟨b.t, b.ht, by omega⟩, hn, ?_, ?_, ?_, ?_⟩
    · unfold TypeIIIBlock.omega2
      exact isAlt_add (isAlt_sum _ _ fun _ _ => isAlt_wedge1 _ _)
        (isAlt_sum _ _ fun _ _ => isAlt_wedge1 _ _)
    · unfold TypeIIIBlock.omega2
      exact isTruncated2_add (isTruncated2_sum _ _ fun _ _ => isTruncated2_wedge_dx hp.pos _ _ _)
        (isTruncated2_sum _ _ fun _ _ => isTruncated2_wedge_cohomGen1 hp _ _ _)
    · unfold TypeIIIBlock.omega2
      exact isClosed2_add (isClosed2_sum _ _ fun _ _ => isClosed2_wedge_dx _ _)
        (isClosed2_sum _ _ fun _ _ => isClosed2_wedge_cohomGen1 _ _ _)
    · refine ⟨-stdSympMat F b.t, ?_⟩
      have hc : constMatrix2 (b.omega2 F p) = stdSympMat F b.t := by
        rw [← constMatrix2_sum_dx (F := F) b.t]
        ext a c; unfold constMatrix2 TypeIIIBlock.omega2
        simp only [Pi.add_apply, Finset.sum_apply]
        have h0 : (∑ α : Fin b.t, wedge1 (cohomGen1 (F := F) p b.heights (Fin.castAdd b.t α))
            (cohomGen1 p b.heights (Fin.natAdd b.t (cycIdx b.ht (α.val + 1)))) a c 0) = 0 :=
          Finset.sum_eq_zero fun _ _ => wedge_cohomGen1_zero hp1 b.heights hn _ _ a c
        rw [h0, add_zero]
      rw [hc]
      exact stdSympMat_mul_neg b.t

private def blockDiagMat {F : Type*} [Zero F] {m₁ m₂ : ℕ}
    (A : Matrix (Fin m₁) (Fin m₁) F) (B : Matrix (Fin m₂) (Fin m₂) F) :
    Matrix (Fin (m₁ + m₂)) (Fin (m₁ + m₂)) F :=
  fun a b =>
    if ha : a.val < m₁ then
      if hb : b.val < m₁ then A ⟨a.val, ha⟩ ⟨b.val, hb⟩ else 0
    else
      if hb : b.val < m₁ then 0
      else B ⟨a.val - m₁, by omega⟩ ⟨b.val - m₁, by omega⟩

private lemma constMatrix2_directSum {F : Type*} [Zero F] {m₁ m₂ : ℕ}
    (ω₁ : Omega2 F m₁) (ω₂ : Omega2 F m₂) :
    constMatrix2 (directSumOmega2 ω₁ ω₂) = blockDiagMat (constMatrix2 ω₁) (constMatrix2 ω₂) := by
  ext a b; unfold constMatrix2 directSumOmega2 blockDiagMat
  have hz1 : (fun _ : Fin m₁ => (0 : ℕ)) = 0 := rfl
  have hz2 : (fun _ : Fin m₂ => (0 : ℕ)) = 0 := rfl
  by_cases ha : a.val < m₁ <;> by_cases hb : b.val < m₁
  · simp [ha, hb, embedSeriesLeft, hz1]
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb, embedSeriesRight, hz2]

private lemma blockDiagMat_mul {F : Type*} [CommRing F] {m₁ m₂ : ℕ}
    (A₁ B₁ : Matrix (Fin m₁) (Fin m₁) F) (A₂ B₂ : Matrix (Fin m₂) (Fin m₂) F)
    (h1 : A₁ * B₁ = 1) (h2 : A₂ * B₂ = 1) :
    blockDiagMat A₁ A₂ * blockDiagMat B₁ B₂ = 1 := by
  ext a c
  simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_add]
  by_cases ha : a.val < m₁ <;> by_cases hc : c.val < m₁
  · have hright : (∑ j : Fin m₂, blockDiagMat A₁ A₂ a (Fin.natAdd m₁ j) *
        blockDiagMat B₁ B₂ (Fin.natAdd m₁ j) c) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      simp [blockDiagMat, ha]
    rw [hright, add_zero]
    have hleft : (∑ i : Fin m₁, blockDiagMat A₁ A₂ a (Fin.castAdd m₂ i) *
        blockDiagMat B₁ B₂ (Fin.castAdd m₂ i) c) = (A₁ * B₁) ⟨a.val, ha⟩ ⟨c.val, hc⟩ := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun i _ => ?_
      simp [blockDiagMat, ha, hc]
    rw [hleft, h1, Matrix.one_apply]
    by_cases hac : a = c
    · subst hac; simp
    · have hne : (⟨a.val, ha⟩ : Fin m₁) ≠ ⟨c.val, hc⟩ := fun h =>
        hac (Fin.ext (congrArg (Fin.val (n := m₁)) h))
      simp [hac, hne]
  · have hleft : (∑ i : Fin m₁, blockDiagMat A₁ A₂ a (Fin.castAdd m₂ i) *
        blockDiagMat B₁ B₂ (Fin.castAdd m₂ i) c) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      simp [blockDiagMat, hc]
    have hright : (∑ j : Fin m₂, blockDiagMat A₁ A₂ a (Fin.natAdd m₁ j) *
        blockDiagMat B₁ B₂ (Fin.natAdd m₁ j) c) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      simp [blockDiagMat, ha]
    have hac : a ≠ c := fun h => hc (h ▸ ha)
    rw [hleft, hright, add_zero, ite_eq_right_iff.mpr (fun h => absurd h hac)]
  · have hleft : (∑ i : Fin m₁, blockDiagMat A₁ A₂ a (Fin.castAdd m₂ i) *
        blockDiagMat B₁ B₂ (Fin.castAdd m₂ i) c) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      simp [blockDiagMat, ha]
    have hright : (∑ j : Fin m₂, blockDiagMat A₁ A₂ a (Fin.natAdd m₁ j) *
        blockDiagMat B₁ B₂ (Fin.natAdd m₁ j) c) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      simp [blockDiagMat, hc]
    have hac : a ≠ c := fun h => ha (h ▸ hc)
    rw [hleft, hright, add_zero, ite_eq_right_iff.mpr (fun h => absurd h hac)]
  · have hleft : (∑ i : Fin m₁, blockDiagMat A₁ A₂ a (Fin.castAdd m₂ i) *
        blockDiagMat B₁ B₂ (Fin.castAdd m₂ i) c) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      simp [blockDiagMat, ha]
    rw [hleft, zero_add]
    have hright : (∑ j : Fin m₂, blockDiagMat A₁ A₂ a (Fin.natAdd m₁ j) *
        blockDiagMat B₁ B₂ (Fin.natAdd m₁ j) c) =
        (A₂ * B₂) ⟨a.val - m₁, by omega⟩ ⟨c.val - m₁, by omega⟩ := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ => ?_
      simp [blockDiagMat, ha, hc]
    rw [hright, h2, Matrix.one_apply]
    by_cases hac : a = c
    · subst hac; simp
    · have hne : (⟨a.val - m₁, by omega⟩ : Fin m₂) ≠ ⟨c.val - m₁, by omega⟩ := fun h =>
        hac (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
      simp [hac, hne]

private lemma summandList_props {F : Type*} [CommRing F] {p : ℕ} [CharP F p] (hp : Nat.Prime p)
    (L : List (SkryabinSummand F)) :
    (∃ r, (L ≠ [] → 0 < r) ∧ summandListVars L = 2 * r) ∧
    (∀ i : Fin (summandListVars L), 0 < summandListHeights L i) ∧
    IsAltOmega2 (summandListOmega2 p L) ∧
    IsTruncated2 p (summandListHeights L) (summandListOmega2 p L) ∧
    IsClosed2 (summandListOmega2 p L) ∧
    (∃ inv : Matrix (Fin (summandListVars L)) (Fin (summandListVars L)) F,
      constMatrix2 (summandListOmega2 p L) * inv = 1) := by
  induction L with
  | nil =>
    refine ⟨⟨0, fun h => absurd rfl h, rfl⟩, fun i => i.elim0,
      ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0, fun i => i.elim0,
      ⟨1, by ext i; exact i.elim0⟩⟩
  | cons s rest ih =>
    dsimp only [summandListVars, summandListHeights, summandListOmega2]
    rcases skSummand_props (F := F) hp s with ⟨⟨r₁, hr₁, hvars₁⟩, hn₁, halt₁, htr₁, hcl₁, ⟨inv₁, hinv₁⟩⟩
    rcases ih with ⟨⟨r₂, _, hvars₂⟩, hn₂, halt₂, htr₂, hcl₂, ⟨inv₂, hinv₂⟩⟩
    refine ⟨⟨r₁ + r₂, fun _ => by omega, by omega⟩,
      fun i => Fin.addCases (fun a => by simp [hn₁ a])
        (fun b => by simp [Fin.append_right, hn₂ b]) i,
      isAlt_directSum halt₁ halt₂,
      isTruncated2_directSum hp.pos htr₁ htr₂,
      isClosed2_directSum hcl₁ hcl₂,
      ⟨blockDiagMat inv₁ inv₂, ?_⟩⟩
    rw [constMatrix2_directSum]
    exact blockDiagMat_mul _ _ _ _ hinv₁ hinv₂

lemma skNormalForm_isFirstKind {F : Type*} [CommRing F] {p : ℕ} [CharP F p] (hp : Nat.Prime p)
    (nf : SkryabinNormalForm F) :
    (∃ r, 0 < r ∧ nf.totalVars = 2 * r) ∧
    (∀ i : Fin nf.totalVars, 0 < nf.heights i) ∧
    IsFirstKindForm p nf.heights (nf.omega2 p) := by
  rcases summandList_props (F := F) hp nf.summands with ⟨⟨r, hr, hvars⟩, hn, halt, htr, hcl, ⟨inv, hinv⟩⟩
  have hdet : IsUnit (constMatrix2 (summandListOmega2 p nf.summands)).det :=
    isUnit_iff_exists_inv.mpr ⟨inv.det, by rw [← Matrix.det_mul, hinv, Matrix.det_one]⟩
  exact ⟨⟨r, hr nf.nonempty, hvars⟩, hn, halt, htr, hcl, hdet⟩

private lemma transitivity_h1_even {F : Type*} [Field F] {p m : ℕ} [CharP F p]
    (hp : Nat.Prime p) (hp3 : 3 < p) (hm : ∃ r, 0 < r ∧ m = 2 * r)
    (n : Fin m → ℕ) (hn : ∀ i, 0 < n i) (ω : Omega2 F m) (hFK : IsFirstKindForm p n ω) :
    IsTransitiveSubalg (InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p n ω))) := by
  rcases hm with ⟨r, hr, rfl⟩
  exact transitivity_h1 hp hp3 hr n hn ω hFK

private lemma inDerived_trunc {F : Type*} [CommRing F] {p m : ℕ} [CharP F p] (hp : Nat.Prime p)
    {n : Fin m → ℕ} {S : DPDeriv F m → Prop} (hS : ∀ D, S D → InTruncDeriv p n D) :
    ∀ D, InDerivedSubalg S D → InTruncDeriv p n D := by
  intro D hD
  rcases hD with ⟨k, A, B, hAB, rfl⟩
  intro j α hne a
  have hex : ∃ s : Fin k, dpDerivBracket (A s) (B s) j α ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne (by simp [Finset.sum_apply, Finset.sum_eq_zero (fun s _ => hall s)])
  rcases hex with ⟨s, hs⟩
  have hAB_tr : ∀ D₁ D₂ : DPDeriv F m, InTruncDeriv p n D₁ → InTruncDeriv p n D₂ →
      IsTruncated p n (dpDerivApply D₁ (D₂ j)) := by
    intro D₁ D₂ h1 h2 β hβ b
    have hex2 : ∃ u, dpSeriesMul (D₁ u) (dpPartial u (D₂ j)) β ≠ 0 := by
      by_contra hall; push Not at hall
      exact hβ (by simp [dpDerivApply, Finset.sum_apply, Finset.sum_eq_zero (fun u _ => hall u)])
    rcases hex2 with ⟨u, hu2⟩
    exact dpSeriesMul_isTruncated hp (h1 u) (dpPartial_isTruncated u (h2 j)) β hu2 b
  by_cases h1 : dpDerivApply (A s) (B s j) α ≠ 0
  · exact hAB_tr (A s) (B s) (hS _ (hAB s).1) (hS _ (hAB s).2) α h1 a
  · push Not at h1
    exact hAB_tr (B s) (A s) (hS _ (hAB s).2) (hS _ (hAB s).1) α
      (fun h2 => hs (by show dpDerivApply (A s) (B s j) α - dpDerivApply (B s) (A s j) α = 0; simp [h1, h2])) a

/-- Proof of Main Theorem 1 (`thm_1_1_main1`). -/
theorem thm_1_1_main1_proof
    {F L : Type*} [Field F] [IsAlgClosed F] [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    {p : ℕ} [CharP F p] (hp : Nat.Prime p) (hp3 : 3 < p)
    (hClass : PremetStradeClassification F p L) :
    HasNontrivialZGrading F L ∧
    HasNontrivialGmAction F L ∧
    (∀ aut : AutConnData F L, AlgebraicGroupStructure F L aut → ¬aut.IsUnipotent) ∧
    (∀ (nf : SkryabinNormalForm F),
      let w' := (thm31PrimitiveWeights p nf).1
      let H2 := InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p nf.heights (nf.omega2 p)))
      IsPrimitiveWeights w' ∧
      (∀ t : Fˣ, InDPAutGroup p nf.heights (diagMap w' t)) ∧
      (∀ (t : Fˣ) (D : DPDeriv F nf.totalVars), H2 D →
        H2 (dpConjDeriv (diagMap w' t) (diagMap (fun i => -w' i) t) D)) ∧
      (∀ t : Fˣ, (∀ D, H2 D → dpConjDeriv (diagMap w' t) (diagMap (fun i => -w' i) t) D = D) → t = 1) ∧
      (∃ D : DPDeriv F nf.totalVars, H2 D ∧ dpDerivBracket (eulerDeriv w') D ≠ 0)) := by
  have hMore : ∀ (nf : SkryabinNormalForm F),
      let w' := (thm31PrimitiveWeights p nf).1
      let H2 := InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p nf.heights (nf.omega2 p)))
      IsPrimitiveWeights w' ∧
      (∀ t : Fˣ, InDPAutGroup p nf.heights (diagMap w' t)) ∧
      (∀ (t : Fˣ) (D : DPDeriv F nf.totalVars), H2 D →
        H2 (dpConjDeriv (diagMap w' t) (diagMap (fun i => -w' i) t) D)) ∧
      (∀ t : Fˣ, (∀ D, H2 D → dpConjDeriv (diagMap w' t) (diagMap (fun i => -w' i) t) D = D) → t = 1) ∧
      (∃ D : DPDeriv F nf.totalVars, H2 D ∧ dpDerivBracket (eulerDeriv w') D ≠ 0) := by
    intro nf
    dsimp only
    set w' := (thm31PrimitiveWeights p nf).1
    set c' := (thm31PrimitiveWeights p nf).2
    set H2 := InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p nf.heights (nf.omega2 p)))
    have hthm31 := thm_3_1_h1_weights_proof (F := F) hp (by omega) nf
    have hPrim : IsPrimitiveWeights w' := hthm31.2.2.2.1
    have hScale : ∀ t : Fˣ, diagApply2 w' t (nf.omega2 p) =
        fun a b α => ((t ^ c' : Fˣ) : F) * nf.omega2 p a b α := hthm31.2.2.2.2.1
    rcases skNormalForm_isFirstKind (F := F) hp nf with ⟨heven, hn, hFK⟩
    have hTrans : IsTransitiveSubalg H2 :=
      transitivity_h1_even hp hp3 heven nf.heights hn (nf.omega2 p) hFK
    have hsub_tr : ∀ D, H2 D → InTruncDeriv p nf.heights D :=
      inDerived_trunc hp (inDerived_trunc hp (fun _ h => h.1))
    have hpres : ∀ (t : Fˣ) (D : DPDeriv F nf.totalVars), H2 D →
        H2 (dpConjDeriv (diagMap w' t) (diagMap (fun i => -w' i) t) D) :=
      diagConj_preserves_derived _ _ (diagConj_preserves_derived _ _
        (diagConj_preserves_hamiltonian _ _ c' hScale))
    have hw_ne : ∃ i : Fin nf.totalVars, w' i ≠ 0 := by
      by_contra hall; push Not at hall
      have h0 : weightGcd w' = 0 := by
        have heq : w' = fun _ => 0 := funext hall
        rw [heq]; exact weightGcd_zero _
      rw [hPrim] at h0; omega
    have hlem22 := lem_2_2_faithful_proof (F := F) hp hp3
    have hfaith := (hlem22.2.1 nf.heights H2 w' hn hTrans hsub_tr hpres hw_ne).2 hPrim
    exact ⟨hPrim, fun t => (hlem22.1 nf.heights w' t hn).1, hpres, hfaith.1, hfaith.2⟩
  have hGradGm : HasNontrivialZGrading F L ∧ HasNontrivialGmAction F L := by
    rcases hClass.classify with hG | hC
    · exact ⟨hG, zGrading_to_gmAction hG⟩
    · rcases hC with hW | hK | hS | hH2 | ⟨nf, ⟨iso⟩⟩
      · have h := thm_2_4_non_h1_proof hp hp3 ⟨Or.inr (Or.inl hW)⟩; exact ⟨h.1, h.2.1⟩
      · have h := thm_2_4_non_h1_proof hp hp3 ⟨Or.inr (Or.inr (Or.inl hK))⟩; exact ⟨h.1, h.2.1⟩
      · have h := thm_2_4_non_h1_proof hp hp3 ⟨Or.inr (Or.inr (Or.inr (Or.inl hS)))⟩; exact ⟨h.1, h.2.1⟩
      · have h := thm_2_4_non_h1_proof hp hp3 ⟨Or.inr (Or.inr (Or.inr (Or.inr hH2)))⟩; exact ⟨h.1, h.2.1⟩
      · rcases skNormalForm_isFirstKind (F := F) hp nf with ⟨heven, hn, hFK⟩
        have hM := hMore nf
        set w' := (thm31PrimitiveWeights p nf).1
        have hw_ne : ∃ i : Fin nf.totalVars, w' i ≠ 0 := by
          by_contra hall; push Not at hall
          have h0 : weightGcd w' = 0 := by
            have heq : w' = fun _ => 0 := funext hall
            rw [heq]; exact weightGcd_zero _
          rw [hM.1] at h0; omega
        exact cartan_iso_to_gmAction nf.heights w' _ iso
          (inDerived_trunc hp (inDerived_trunc hp (fun _ h => h.1)))
          (transitivity_h1_even hp hp3 heven nf.heights hn (nf.omega2 p) hFK)
          hM.2.2.1 hw_ne
  exact ⟨hGradGm.1, hGradGm.2, fun aut hAlg => hAlg.torus_iff_not_unipotent.mp hGradGm.2, hMore⟩

end PremetStrade

end
