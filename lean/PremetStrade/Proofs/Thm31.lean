/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import PremetStrade.Defs.SkryabinForms
public import PremetStrade.Proofs.Lemma51
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PremetStrade

/-! ### Diagonal Form-Weight Predicate `HasFormWeight` -/

/-- Every nonzero entry `(a, b, α)` of `ω` has exact `G_m`-weight `w a + w b + ∑ w_i α_i = c`. -/
def HasFormWeight {F : Type*} [Zero F] {m : ℕ} (w : Fin m → ℤ) (c : ℤ) (ω : Omega2 F m) : Prop :=
  ∀ (a b : Fin m) (α : Fin m → ℕ), ω a b α ≠ 0 → w a + w b + ∑ i : Fin m, w i * (α i : ℤ) = c

lemma HasFormWeight.diagApply2 {F : Type*} [CommRing F] {m : ℕ} {w : Fin m → ℤ} {c : ℤ}
    {ω : Omega2 F m} (hw : HasFormWeight w c ω) (t : Fˣ) :
    diagApply2 w t ω = fun a b α => ((t ^ c : Fˣ) : F) * ω a b α := by
  ext a b α
  unfold PremetStrade.diagApply2
  by_cases h : ω a b α = 0
  · simp [h]
  · rw [hw a b α h]

lemma HasFormWeight.div {F : Type*} [Zero F] {m : ℕ} {w : Fin m → ℤ} {c g : ℤ} {ω : Omega2 F m}
    (hg : g ≠ 0) (hdw : ∀ i, g ∣ w i) (hdc : g ∣ c) (hw : HasFormWeight w c ω) :
    HasFormWeight (fun i => w i / g) (c / g) ω := by
  intro a b α hne
  have h1 := hw a b α hne
  apply Int.eq_of_mul_eq_mul_left hg
  rw [mul_add, mul_add, Int.mul_ediv_cancel' (hdw a), Int.mul_ediv_cancel' (hdw b),
    Int.mul_ediv_cancel' hdc, Finset.mul_sum]
  have hsum : (∑ i : Fin m, g * (w i / g * (α i : ℤ))) = ∑ i : Fin m, w i * (α i : ℤ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, Int.mul_ediv_cancel' (hdw i)]
  rw [hsum]
  exact h1

lemma HasFormWeight.zero {F : Type*} [Zero F] {m : ℕ} (w : Fin m → ℤ) (c : ℤ) :
    HasFormWeight w c (0 : Omega2 F m) := by
  intro _ _ _ h; exact absurd rfl h

lemma HasFormWeight.add {F : Type*} [AddZeroClass F] {m : ℕ} {w : Fin m → ℤ} {c : ℤ}
    {ω₁ ω₂ : Omega2 F m} (h1 : HasFormWeight w c ω₁) (h2 : HasFormWeight w c ω₂) :
    HasFormWeight w c (ω₁ + ω₂) := by
  intro a b α hne
  by_cases h : ω₁ a b α = 0
  · apply h2 a b α
    intro h0; exact hne (by show ω₁ a b α + ω₂ a b α = 0; rw [h, h0, add_zero])
  · exact h1 a b α h

lemma HasFormWeight.smul {F : Type*} [CommRing F] {m : ℕ} {w : Fin m → ℤ} {c : ℤ}
    (lam : F) {ω : Omega2 F m} (hw : HasFormWeight w c ω) :
    HasFormWeight w c (fun a b α => lam * ω a b α) := by
  intro a b α hne
  apply hw a b α
  intro h0; exact hne (by simp [h0])

lemma HasFormWeight.sum {F : Type*} [AddCommMonoid F] {m : ℕ} {ι : Type*} (s : Finset ι)
    {w : Fin m → ℤ} {c : ℤ} {f : ι → Omega2 F m}
    (hf : ∀ x ∈ s, HasFormWeight w c (f x)) :
    HasFormWeight w c (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasFormWeight.zero w c
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun y hy => hf y (Finset.mem_insert_of_mem hy))

lemma HasFormWeight.zero_weights {F : Type*} [Zero F] {m : ℕ} (ω : Omega2 F m) :
    HasFormWeight (fun _ : Fin m => (0 : ℤ)) 0 ω := by
  intro _ _ _ _; simp

lemma HasFormWeight.directSum {F : Type*} [Zero F] {m₁ m₂ : ℕ}
    {w₁ : Fin m₁ → ℤ} {w₂ : Fin m₂ → ℤ} {c : ℤ}
    {ω₁ : Omega2 F m₁} {ω₂ : Omega2 F m₂}
    (h1 : HasFormWeight w₁ c ω₁) (h2 : HasFormWeight w₂ c ω₂) :
    HasFormWeight (Fin.append w₁ w₂) c (directSumOmega2 ω₁ ω₂) := by
  intro a b α hne
  unfold directSumOmega2 at hne
  split_ifs at hne with ha hb hb
  · unfold embedSeriesLeft at hne
    split_ifs at hne with hrest
    · have hw1 := h1 ⟨a.val, ha⟩ ⟨b.val, hb⟩ (fun i => α (Fin.castAdd m₂ i)) hne
      have ha' : a = Fin.castAdd m₂ ⟨a.val, ha⟩ := by ext; rfl
      have hb' : b = Fin.castAdd m₂ ⟨b.val, hb⟩ := by ext; rfl
      rw [ha', hb', Fin.append_left, Fin.append_left, Fin.sum_univ_add]
      have hsum2 : (∑ j : Fin m₂, Fin.append w₁ w₂ (Fin.natAdd m₁ j) * (α (Fin.natAdd m₁ j) : ℤ)) = 0 := by
        apply Finset.sum_eq_zero; intro j _; simp [hrest j]
      rw [hsum2, add_zero]
      simpa [Fin.append_left] using hw1
    · exact absurd rfl hne
  · exact absurd rfl hne
  · exact absurd rfl hne
  · unfold embedSeriesRight at hne
    split_ifs at hne with hleft
    · have ha_lt : a.val - m₁ < m₂ := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt ha) a.isLt
      have hb_lt : b.val - m₁ < m₂ := Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt hb) b.isLt
      have hw2 := h2 ⟨a.val - m₁, ha_lt⟩ ⟨b.val - m₁, hb_lt⟩ (fun j => α (Fin.natAdd m₁ j)) hne
      have ha' : a = Fin.natAdd m₁ ⟨a.val - m₁, ha_lt⟩ := by ext; simp; omega
      have hb' : b = Fin.natAdd m₁ ⟨b.val - m₁, hb_lt⟩ := by ext; simp; omega
      rw [ha', hb', Fin.append_right, Fin.append_right, Fin.sum_univ_add]
      have hsum1 : (∑ i : Fin m₁, Fin.append w₁ w₂ (Fin.castAdd m₂ i) * (α (Fin.castAdd m₂ i) : ℤ)) = 0 := by
        apply Finset.sum_eq_zero; intro i _; simp [hleft i]
      rw [hsum1, zero_add]
      simpa [Fin.append_right] using hw2
    · exact absurd rfl hne

private lemma dpSeriesMul_zero_left {F : Type*} [CommRing F] {m : ℕ} (g : DPSeries F m) :
    dpSeriesMul (0 : DPSeries F m) g = 0 := by
  ext γ; simp [dpSeriesMul]

private lemma dpSeriesMul_zero_right {F : Type*} [CommRing F] {m : ℕ} (f : DPSeries F m) :
    dpSeriesMul f (0 : DPSeries F m) = 0 := by
  ext γ; simp [dpSeriesMul]

private lemma dpSeriesMul_monomial_ne_zero {F : Type*} [CommRing F] {m : ℕ}
    {β₁ β₂ γ : Fin m → ℕ}
    (h : dpSeriesMul (dpSeriesMonomial (F := F) β₁) (dpSeriesMonomial β₂) γ ≠ 0) :
    γ = fun i => β₁ i + β₂ i := by
  unfold dpSeriesMul at h
  have hex : ∃ α ∈ dpBoxLe γ,
      dpSeriesMonomial (F := F) β₁ α * dpSeriesMonomial β₂ (fun i => γ i - α i) *
        ∏ i : Fin m, ((γ i).choose (α i) : F) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h (Finset.sum_eq_zero hall)
  rcases hex with ⟨α, hbox, hterm⟩
  have h1 : dpSeriesMonomial (F := F) β₁ α ≠ 0 := fun h0 => hterm (by simp [h0])
  have h2 : dpSeriesMonomial (F := F) β₂ (fun i => γ i - α i) ≠ 0 := fun h0 => hterm (by simp [h0])
  have hα : α = β₁ := by
    by_contra hne; exact h1 (by simp [dpSeriesMonomial, hne])
  have hsub : (fun i => γ i - α i) = β₂ := by
    by_contra hne; exact h2 (by simp [dpSeriesMonomial, hne])
  ext i
  have hle : α i ≤ γ i := by
    unfold dpBoxLe at hbox
    rw [Fintype.mem_piFinset] at hbox
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (hbox i))
  have hsub_i : γ i - α i = β₂ i := congrFun hsub i
  rw [← hα]
  omega

private lemma wedge1_monomial_cases {F : Type*} [CommRing F] {m : ℕ}
    {μi μj : Fin m → ℕ} {i j a b : Fin m} {α : Fin m → ℕ}
    (hne : wedge1 (fun k => if k = i then dpSeriesMonomial (F := F) μi else 0)
                  (fun k => if k = j then dpSeriesMonomial (F := F) μj else 0) a b α ≠ 0) :
    (a = i ∧ b = j ∧ dpSeriesMul (dpSeriesMonomial (F := F) μi) (dpSeriesMonomial μj) α ≠ 0) ∨
    (a = j ∧ b = i ∧ dpSeriesMul (dpSeriesMonomial (F := F) μi) (dpSeriesMonomial μj) α ≠ 0) := by
  unfold wedge1 at hne
  by_cases hai : a = i <;> by_cases hbj : b = j
  · refine Or.inl ⟨hai, hbj, fun h0 => hne ?_⟩
    subst hai; subst hbj
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab, h0, dpSeriesMul_zero_left]
  · by_cases haj : a = j <;> by_cases hbi : b = i
    · refine Or.inr ⟨haj, hbi, fun h0 => hne ?_⟩
      subst haj; subst hbi
      simp [hai, h0]
    · exfalso; apply hne; simp [hai, hbj, hbi, dpSeriesMul_zero_left, dpSeriesMul_zero_right]
    · exfalso; apply hne; simp [hai, hbi]
    · exfalso; apply hne; simp [hai, hbj, hbi, dpSeriesMul_zero_left, dpSeriesMul_zero_right]
  · by_cases haj : a = j <;> by_cases hbi : b = i
    · refine Or.inr ⟨haj, hbi, fun h0 => hne ?_⟩
      subst haj; subst hbi
      simp [hbj, h0]
    · exfalso; apply hne; simp [hbj, haj]
    · exfalso; apply hne; simp [hai, hbj, haj, dpSeriesMul_zero_left, dpSeriesMul_zero_right]
    · exfalso; apply hne; simp [hai, hbj, haj, dpSeriesMul_zero_left, dpSeriesMul_zero_right]
  · by_cases haj : a = j <;> by_cases hbi : b = i
    · refine Or.inr ⟨haj, hbi, fun h0 => hne ?_⟩
      subst haj; subst hbi
      simp [hai, h0, dpSeriesMul_zero_left]
    · exfalso; apply hne; simp [hai, hbj, hbi, dpSeriesMul_zero_left, dpSeriesMul_zero_right]
    · exfalso; apply hne; simp [hai, hbj, haj, dpSeriesMul_zero_right]
    · exfalso; apply hne; simp [hai, hbj, haj, dpSeriesMul_zero_right]

lemma HasFormWeight.wedge_dx {F : Type*} [CommRing F] {m : ℕ}
    (w : Fin m → ℤ) (i j : Fin m) :
    HasFormWeight w (w i + w j) (wedge1 (dxForm (F := F) i) (dxForm j)) := by
  intro a b α hne
  have hdx : ∀ k : Fin m, dxForm (F := F) k = fun r => if r = k then dpSeriesMonomial (0 : Fin m → ℕ) else 0 := by
    intro k; rfl
  rw [hdx i, hdx j] at hne
  rcases wedge1_monomial_cases hne with ⟨rfl, rfl, hmul⟩ | ⟨rfl, rfl, hmul⟩
  · have hα := dpSeriesMul_monomial_ne_zero hmul
    rw [hα]; simp
  · have hα := dpSeriesMul_monomial_ne_zero hmul
    rw [hα]; simp [add_comm]

lemma HasFormWeight.wedge_cohomGen1 {F : Type*} [CommRing F] {p m : ℕ} (hp : 0 < p)
    (n : Fin m → ℕ) (w : Fin m → ℤ) (i j : Fin m) :
    HasFormWeight w ((p : ℤ) ^ n i * w i + (p : ℤ) ^ n j * w j)
      (wedge1 (cohomGen1 (F := F) p n i) (cohomGen1 p n j)) := by
  intro a b α hne
  have hpi : 1 ≤ p ^ n i := Nat.one_le_pow _ _ hp
  have hpj : 1 ≤ p ^ n j := Nat.one_le_pow _ _ hp
  set μi := dpPureVec i (p ^ n i - 1)
  set μj := dpPureVec j (p ^ n j - 1)
  have hsum_pure : ∀ (k : Fin m) (r : ℕ), ∑ x : Fin m, w x * (dpPureVec k r x : ℤ) = w k * (r : ℤ) := by
    intro k r
    rw [Finset.sum_eq_single k]
    · simp [dpPureVec]
    · intro x _ hxk; simp [dpPureVec, hxk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hcalc : w i + w j + ∑ x : Fin m, w x * ((μi x + μj x : ℕ) : ℤ) =
      (p : ℤ) ^ n i * w i + (p : ℤ) ^ n j * w j := by
    have hsplit : (∑ x : Fin m, w x * ((μi x + μj x : ℕ) : ℤ)) =
        (∑ x : Fin m, w x * (μi x : ℤ)) + (∑ x : Fin m, w x * (μj x : ℤ)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      push_cast; ring
    rw [hsplit, hsum_pure, hsum_pure]
    have hpiZ : ((p ^ n i - 1 : ℕ) : ℤ) = (p : ℤ) ^ n i - 1 := by
      rw [Nat.cast_sub hpi]; push_cast; rfl
    have hpjZ : ((p ^ n j - 1 : ℕ) : ℤ) = (p : ℤ) ^ n j - 1 := by
      rw [Nat.cast_sub hpj]; push_cast; rfl
    rw [hpiZ, hpjZ]
    ring
  rcases wedge1_monomial_cases (μi := μi) (μj := μj) hne with ⟨rfl, rfl, hmul⟩ | ⟨rfl, rfl, hmul⟩
  · rw [dpSeriesMul_monomial_ne_zero hmul]; exact hcalc
  · rw [dpSeriesMul_monomial_ne_zero hmul, add_comm (w a) (w b)]; exact hcalc

/-! ### Subcase 3A: Explicit Strictly Symplectic Weights on Type I & Type II Blocks -/

lemma weights3A_u_pos {p t : ℕ} (hp : 0 < p) (k l : Fin t → ℕ) (α : Fin t) :
    0 < weights3A_u p k l α := by
  unfold weights3A_u
  exact pow_pos (by omega) _

lemma weights3A_u_step {p t : ℕ} (k l : Fin t → ℕ) (α : Fin t) (h : α.val + 1 < t) :
    (p : ℤ) ^ k α * weights3A_u p k l α =
      (p : ℤ) ^ l ⟨α.val + 1, h⟩ * weights3A_u p k l ⟨α.val + 1, h⟩ := by
  unfold weights3A_u
  rw [← pow_add, ← pow_add]
  congr 1
  let α1 : Fin t := ⟨α.val + 1, h⟩
  have hk : (∑ j : Fin t, if j.val < α.val + 1 then k j else 0) =
      k α + ∑ j : Fin t, if j.val < α.val then k j else 0 := by
    have hp : ∀ j : Fin t,
        (if j.val < α.val + 1 then k j else 0) =
        (if j = α then k j else 0) + (if j.val < α.val then k j else 0) := by
      intro j
      by_cases hj : j = α
      · subst hj; split_ifs <;> omega
      · have : j.val ≠ α.val := fun heq => hj (Fin.ext heq)
        split_ifs <;> omega
    simp_rw [hp, Finset.sum_add_distrib]
    simp
  have hl : (∑ j : Fin t, if α.val < j.val then l j else 0) =
      l α1 + ∑ j : Fin t, if α.val + 1 < j.val then l j else 0 := by
    have hp : ∀ j : Fin t,
        (if α.val < j.val then l j else 0) =
        (if j = α1 then l j else 0) + (if α.val + 1 < j.val then l j else 0) := by
      intro j
      by_cases hj : j = α1
      · subst hj; dsimp only [α1]; split_ifs <;> omega
      · have : j.val ≠ α.val + 1 := fun heq => hj (Fin.ext heq)
        split_ifs <;> omega
    simp_rw [hp, Finset.sum_add_distrib]
    simp [α1]
  dsimp only [α1] at hl ⊢
  omega

lemma weights3A_u_wrap {p t : ℕ} (ht : 0 < t) (k l : Fin t → ℕ)
    (hbal : ∑ j : Fin t, k j = ∑ j : Fin t, l j) :
    (p : ℤ) ^ k ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩ *
        weights3A_u p k l ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩ =
      (p : ℤ) ^ l ⟨0, ht⟩ * weights3A_u p k l ⟨0, ht⟩ := by
  unfold weights3A_u
  rw [← pow_add, ← pow_add]
  congr 1
  let lastT : Fin t := ⟨t - 1, Nat.sub_lt ht Nat.one_pos⟩
  let firstT : Fin t := ⟨0, ht⟩
  have hk : k lastT + ∑ j : Fin t, (if j.val < t - 1 then k j else 0) = ∑ j : Fin t, k j := by
    have hp : ∀ j : Fin t,
        k j = (if j = lastT then k j else 0) + (if j.val < t - 1 then k j else 0) := by
      intro j
      by_cases hj : j = lastT
      · subst hj; dsimp only [lastT]; split_ifs <;> omega
      · have : j.val ≠ t - 1 := fun heq => hj (Fin.ext heq)
        split_ifs <;> omega
    conv_rhs => rw [Finset.sum_congr rfl fun j _ => hp j, Finset.sum_add_distrib]
    simp
  have hl_zero : (∑ j : Fin t, if t - 1 < j.val then l j else 0) = 0 := by
    apply Finset.sum_eq_zero; intro j _; split_ifs with h <;> [omega; rfl]
  have hk_zero : (∑ j : Fin t, if j.val < 0 then k j else 0) = 0 := by
    apply Finset.sum_eq_zero; intro j _; simp
  have hl : l firstT + ∑ j : Fin t, (if 0 < j.val then l j else 0) = ∑ j : Fin t, l j := by
    have hp : ∀ j : Fin t,
        l j = (if j = firstT then l j else 0) + (if 0 < j.val then l j else 0) := by
      intro j
      by_cases hj : j = firstT
      · subst hj; dsimp only [firstT]; split_ifs <;> omega
      · have : j.val ≠ 0 := fun heq => hj (Fin.ext heq)
        split_ifs <;> omega
    conv_rhs => rw [Finset.sum_congr rfl fun j _ => hp j, Finset.sum_add_distrib]
    simp
  dsimp only [lastT, firstT] at hk hl ⊢
  omega

lemma TypeIBlock.hasFormWeight_3A {F : Type*} [CommRing F] {p : ℕ} (hp : 0 < p) (b : TypeIBlock) :
    HasFormWeight (b.weights3A p) 0 (b.omega2 F p) := by
  unfold TypeIBlock.omega2
  apply HasFormWeight.add
  · apply HasFormWeight.sum
    intro j _
    have h := HasFormWeight.wedge_dx (F := F) (b.weights3A p) (Fin.castAdd b.n j) (Fin.natAdd b.n j)
    have h0 : b.weights3A p (Fin.castAdd b.n j) + b.weights3A p (Fin.natAdd b.n j) = 0 := by
      simp only [TypeIBlock.weights3A, Fin.append_left, Fin.append_right, add_neg_cancel]
    rwa [h0] at h
  · apply HasFormWeight.sum
    intro j _
    split_ifs with hlt
    · have hw := HasFormWeight.wedge_cohomGen1 (F := F) hp b.heights (b.weights3A p)
        (Fin.castAdd b.n j) (Fin.natAdd b.n ⟨j.val + 1, hlt⟩)
      have h0 : (p : ℤ) ^ b.heights (Fin.castAdd b.n j) * b.weights3A p (Fin.castAdd b.n j) +
          (p : ℤ) ^ b.heights (Fin.natAdd b.n ⟨j.val + 1, hlt⟩) *
            b.weights3A p (Fin.natAdd b.n ⟨j.val + 1, hlt⟩) = 0 := by
        simp only [TypeIBlock.heights, TypeIBlock.weights3A, Fin.append_left, Fin.append_right]
        have hstep := weights3A_u_step (p := p) b.k b.l j hlt
        linarith
      rwa [h0] at hw
    · exact HasFormWeight.zero _ _

lemma flatTS_div {t s : ℕ} (α : Fin t) (β : Fin s) :
    (flatTS α β).val / s = α.val := by
  simp only [flatTS]
  have hs : 0 < s := Nat.lt_of_le_of_lt (Nat.zero_le _) β.isLt
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt β.isLt, Nat.zero_add]

lemma TypeIIBlock.hasFormWeight_3A {F : Type*} [CommRing F] {p : ℕ} (hp : 0 < p) (b : TypeIIBlock F) :
    HasFormWeight (b.weights3A p) 0 (b.omega2 p) := by
  unfold TypeIIBlock.omega2
  dsimp only
  have hxw : ∀ (α : Fin b.t) (β : Fin b.s),
      b.weights3A p (Fin.castAdd (b.t * b.s) (flatTS α β)) = weights3A_u p b.k b.l α := by
    intro α β
    simp only [TypeIIBlock.weights3A, Fin.append_left]
    congr 1; ext; exact flatTS_div α β
  have hyw : ∀ (α : Fin b.t) (β : Fin b.s),
      b.weights3A p (Fin.natAdd (b.t * b.s) (flatTS α β)) = -weights3A_u p b.k b.l α := by
    intro α β
    simp only [TypeIIBlock.weights3A, Fin.append_right]
    congr 2; ext; exact flatTS_div α β
  have hxh : ∀ (α : Fin b.t) (β : Fin b.s),
      b.heights (Fin.castAdd (b.t * b.s) (flatTS α β)) = b.k α := by
    intro α β
    simp only [TypeIIBlock.heights, Fin.append_left]
    congr 1; ext; exact flatTS_div α β
  have hyh : ∀ (α : Fin b.t) (β : Fin b.s),
      b.heights (Fin.natAdd (b.t * b.s) (flatTS α β)) = b.l α := by
    intro α β
    simp only [TypeIIBlock.heights, Fin.append_right]
    congr 1; ext; exact flatTS_div α β
  apply HasFormWeight.add
  · apply HasFormWeight.add
    · apply HasFormWeight.add
      · apply HasFormWeight.sum; intro α _; apply HasFormWeight.sum; intro β _
        have h := HasFormWeight.wedge_dx (F := F) (b.weights3A p)
          (Fin.castAdd (b.t * b.s) (flatTS α β)) (Fin.natAdd (b.t * b.s) (flatTS α β))
        rw [hxw, hyw, add_neg_cancel] at h; exact h
      · apply HasFormWeight.sum; intro α _; apply HasFormWeight.sum; intro β _
        split_ifs with hlt
        · have h := HasFormWeight.wedge_cohomGen1 (F := F) hp b.heights (b.weights3A p)
            (Fin.castAdd (b.t * b.s) (flatTS α β))
            (Fin.natAdd (b.t * b.s) (flatTS ⟨α.val + 1, hlt⟩ β))
          rw [hxh, hyh, hxw, hyw] at h
          have hstep := weights3A_u_step (p := p) b.k b.l α hlt
          have h0 : (p : ℤ) ^ b.k α * weights3A_u p b.k b.l α +
              (p : ℤ) ^ b.l ⟨α.val + 1, hlt⟩ * -weights3A_u p b.k b.l ⟨α.val + 1, hlt⟩ = 0 := by
            linarith
          rwa [h0] at h
        · exact HasFormWeight.zero _ _
    · apply HasFormWeight.smul
      apply HasFormWeight.sum; intro β _
      have h := HasFormWeight.wedge_cohomGen1 (F := F) hp b.heights (b.weights3A p)
        (Fin.castAdd (b.t * b.s) (flatTS ⟨b.t - 1, Nat.sub_lt b.ht Nat.one_pos⟩ β))
        (Fin.natAdd (b.t * b.s) (flatTS ⟨0, b.ht⟩ β))
      rw [hxh, hyh, hxw, hyw] at h
      have hwrap := weights3A_u_wrap (p := p) b.ht b.k b.l b.balanced
      have h0 : (p : ℤ) ^ b.k ⟨b.t - 1, Nat.sub_lt b.ht Nat.one_pos⟩ *
            weights3A_u p b.k b.l ⟨b.t - 1, Nat.sub_lt b.ht Nat.one_pos⟩ +
          (p : ℤ) ^ b.l ⟨0, b.ht⟩ * -weights3A_u p b.k b.l ⟨0, b.ht⟩ = 0 := by
        linarith
      rwa [h0] at h
  · apply HasFormWeight.sum; intro β _
    split_ifs with hlt
    · have h := HasFormWeight.wedge_cohomGen1 (F := F) hp b.heights (b.weights3A p)
        (Fin.castAdd (b.t * b.s) (flatTS ⟨b.t - 1, Nat.sub_lt b.ht Nat.one_pos⟩ β))
        (Fin.natAdd (b.t * b.s) (flatTS ⟨0, b.ht⟩ ⟨β.val + 1, hlt⟩))
      rw [hxh, hyh, hxw, hyw] at h
      have hwrap := weights3A_u_wrap (p := p) b.ht b.k b.l b.balanced
      have h0 : (p : ℤ) ^ b.k ⟨b.t - 1, Nat.sub_lt b.ht Nat.one_pos⟩ *
            weights3A_u p b.k b.l ⟨b.t - 1, Nat.sub_lt b.ht Nat.one_pos⟩ +
          (p : ℤ) ^ b.l ⟨0, b.ht⟩ * -weights3A_u p b.k b.l ⟨0, b.ht⟩ = 0 := by
        linarith
      rwa [h0] at h
    · exact HasFormWeight.zero _ _

/-! ### Subcase 3B: Explicit Telescoping Weights on Type III Blocks -/

lemma TypeIIIBlock.denomD_ne_zero {p : ℕ} (hp2 : 2 < p) (b : TypeIIIBlock) :
    b.denomD p ≠ 0 := by
  unfold TypeIIIBlock.denomD
  intro h
  have h1 : (p : ℤ) ^ (∑ i : Fin b.t, b.k i) = (p : ℤ) ^ (∑ i : Fin b.t, b.l i) := sub_eq_zero.mp h
  have h2 : p ^ (∑ i : Fin b.t, b.k i) = p ^ (∑ i : Fin b.t, b.l i) := by exact_mod_cast h1
  exact b.unbalanced ((Nat.pow_right_injective (by omega : 2 ≤ p)) h2)

/-- Cyclic sum invariance: `∑ r ∈ range t, f (cycIdx ht (β + r)) = ∑ i : Fin t, f i`. -/
private lemma sum_range_cycIdx {t : ℕ} (ht : 0 < t) (f : Fin t → ℕ) (β : ℕ) :
    ∑ r ∈ Finset.range t, f (cycIdx ht (β + r)) = ∑ i : Fin t, f i := by
  have h1 : ∑ r ∈ Finset.range t, f (cycIdx ht (β + r)) =
      ∑ r : Fin t, f (cycIdx ht (β + r.val)) := by
    rw [Fin.sum_univ_eq_sum_range (fun r => f (cycIdx ht (β + r))) t]
  rw [h1]
  let e : Fin t ≃ Fin t :=
    { toFun := fun r => cycIdx ht (β + r.val)
      invFun := fun i => ⟨(i.val + t - β % t) % t, Nat.mod_lt _ ht⟩
      left_inv := fun r => by
        ext
        simp only [cycIdx]
        have hlt : β % t < t := Nat.mod_lt β ht
        have h1 : (β + r.val) % t = (β % t + r.val) % t := by
          rw [Nat.add_mod]
          symm
          rw [Nat.add_mod, Nat.mod_mod]
        rw [h1]
        by_cases hc : β % t + r.val < t
        · rw [Nat.mod_eq_of_lt hc]
          have h2 : β % t + r.val + t - β % t = r.val + t := by omega
          rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
        · have hsub : (β % t + r.val) % t = β % t + r.val - t := by
            have h2 : β % t + r.val = (β % t + r.val - t) + t := by omega
            have h3 : β % t + r.val - t < t := by omega
            conv_lhs => rw [h2]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt h3]
          rw [hsub]
          have h4 : β % t + r.val - t + t - β % t = r.val := by omega
          rw [h4, Nat.mod_eq_of_lt r.isLt]
      right_inv := fun i => by
        ext
        simp only [cycIdx]
        have hlt : β % t < t := Nat.mod_lt β ht
        have h1 : (β + (i.val + t - β % t) % t) % t = (β % t + (i.val + t - β % t)) % t := by
          rw [Nat.add_mod, Nat.mod_mod]
          symm
          rw [Nat.add_mod, Nat.mod_mod]
        rw [h1]
        have h2 : β % t + (i.val + t - β % t) = i.val + t := by omega
        rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt] }
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private lemma sum_Icc_cycIdx_full {t : ℕ} (ht : 0 < t) (f : Fin t → ℕ) (β : Fin t) :
    f β + ∑ r ∈ Finset.Icc 1 (t - 1), f (cycIdx ht (β.val + r)) = ∑ i : Fin t, f i := by
  have hrange : Finset.range t = insert 0 (Finset.Icc 1 (t - 1)) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [← sum_range_cycIdx ht f β.val, hrange, Finset.sum_insert (by simp)]
  have h0 : cycIdx ht (β.val + 0) = β := by
    ext; simp [cycIdx, Nat.mod_eq_of_lt β.isLt]
  rw [h0]

lemma TypeIIIBlock.weights3B_telescope {p : ℕ} (b : TypeIIIBlock) (cTilde : ℤ) (β : Fin b.t) :
    (p : ℤ) ^ b.k β * b.weights3B_u p cTilde β -
      (p : ℤ) ^ b.l (cycIdx b.ht (β.val + 1)) * b.weights3B_u p cTilde (cycIdx b.ht (β.val + 1)) =
      cTilde * b.denomD p * (1 - (p : ℤ) ^ b.l (cycIdx b.ht (β.val + 1))) := by
  unfold TypeIIIBlock.weights3B_u TypeIIIBlock.denomD
  set β1 := cycIdx b.ht (β.val + 1)
  have hβ1_add : ∀ a : ℕ, cycIdx b.ht (β1.val + a) = cycIdx b.ht (β.val + 1 + a) := by
    intro a; ext; simp only [β1, cycIdx]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hrg : Finset.range b.t = Finset.range ((b.t - 1) + 1) :=
    congrArg Finset.range (show b.t = b.t - 1 + 1 by have := b.ht; omega)
  set S1 := ∑ j ∈ Finset.range (b.t - 1),
      (p : ℤ) ^ ((∑ r ∈ Finset.Icc 1 (j + 1), b.l (cycIdx b.ht (β.val + r))) +
                 (∑ r ∈ Finset.Icc (j + 2) (b.t - 1), b.k (cycIdx b.ht (β.val + r)))) *
      (1 - (p : ℤ) ^ b.l (cycIdx b.ht (β.val + (j + 1) + 1)))
  set S2 := ∑ j ∈ Finset.range (b.t - 1),
      (p : ℤ) ^ ((∑ r ∈ Finset.Icc 1 j, b.l (cycIdx b.ht (β1.val + r))) +
                 (∑ r ∈ Finset.Icc (j + 1) (b.t - 1), b.k (cycIdx b.ht (β1.val + r)))) *
      (1 - (p : ℤ) ^ b.l (cycIdx b.ht (β1.val + j + 1)))
  set T1 := (p : ℤ) ^ (∑ r ∈ Finset.Icc 1 (b.t - 1), b.k (cycIdx b.ht (β.val + r))) *
      (1 - (p : ℤ) ^ b.l β1)
  set T2 := (p : ℤ) ^ (∑ r ∈ Finset.Icc 1 (b.t - 1), b.l (cycIdx b.ht (β1.val + r))) *
      (1 - (p : ℤ) ^ b.l β1)
  have hsum1 :
      (∑ j ∈ Finset.range b.t,
        (p : ℤ) ^ ((∑ r ∈ Finset.Icc 1 j, b.l (cycIdx b.ht (β.val + r))) +
                   (∑ r ∈ Finset.Icc (j + 1) (b.t - 1), b.k (cycIdx b.ht (β.val + r)))) *
        (1 - (p : ℤ) ^ b.l (cycIdx b.ht (β.val + j + 1)))) = T1 + S1 := by
    rw [hrg, Finset.sum_range_succ', add_comm]
    congr 1
    simp [T1, β1]
  have hsum2 :
      (∑ j ∈ Finset.range b.t,
        (p : ℤ) ^ ((∑ r ∈ Finset.Icc 1 j, b.l (cycIdx b.ht (β1.val + r))) +
                   (∑ r ∈ Finset.Icc (j + 1) (b.t - 1), b.k (cycIdx b.ht (β1.val + r)))) *
        (1 - (p : ℤ) ^ b.l (cycIdx b.ht (β1.val + j + 1)))) = S2 + T2 := by
    rw [hrg, Finset.sum_range_succ]
    have hIcc_empty : Finset.Icc (b.t - 1 + 1) (b.t - 1) = ∅ := by
      ext r; simp
    have hcyc_wrap : cycIdx b.ht (β1.val + (b.t - 1) + 1) = β1 := by
      ext; simp only [cycIdx]
      have : β1.val + (b.t - 1) + 1 = β1.val + b.t := by have := b.ht; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt β1.isLt]
    simp only [hIcc_empty, Finset.sum_empty, Nat.add_zero, hcyc_wrap, T2, S2]
  have hmid : (p : ℤ) ^ b.k β * S1 = (p : ℤ) ^ b.l β1 * S2 := by
    simp only [S1, S2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]
    have hlast : cycIdx b.ht (β.val + (j + 1) + 1) = cycIdx b.ht (β1.val + j + 1) := by
      have h1 : β1.val + j + 1 = β1.val + (j + 1) := by omega
      rw [h1, hβ1_add (j + 1)]
      congr 1; omega
    rw [hlast]
    congr 2
    have hl_match : ∑ r ∈ Finset.Icc 1 (j + 1), b.l (cycIdx b.ht (β.val + r)) =
        b.l β1 + ∑ r ∈ Finset.Icc 1 j, b.l (cycIdx b.ht (β1.val + r)) := by
      have hIcc : Finset.Icc 1 (j + 1) = insert 1 ((Finset.Icc 1 j).image (· + 1)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]; constructor
        · intro ⟨h1, h2⟩
          by_cases hr : r = 1
          · exact Or.inl hr
          · exact Or.inr ⟨r - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨s, ⟨hs1, hs2⟩, rfl⟩) <;> omega
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_image]
      · congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hβ1_add r]
        congr 1; congr 1; omega
      · intro x _ y _ hxy; exact Nat.succ.inj hxy
    have hk_match : ∑ r ∈ Finset.Icc (j + 1) (b.t - 1), b.k (cycIdx b.ht (β1.val + r)) =
        b.k β + ∑ r ∈ Finset.Icc (j + 2) (b.t - 1), b.k (cycIdx b.ht (β.val + r)) := by
      have hIcc : Finset.Icc (j + 1) (b.t - 1) =
          insert (b.t - 1) ((Finset.Icc (j + 2) (b.t - 1)).image (· - 1)) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]; constructor
        · intro ⟨h1, h2⟩
          by_cases hr : r = b.t - 1
          · exact Or.inl hr
          · exact Or.inr ⟨r + 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨s, ⟨hs1, hs2⟩, rfl⟩) <;> omega
      have hnotmem : b.t - 1 ∉ (Finset.Icc (j + 2) (b.t - 1)).image (· - 1) := by
        simp only [Finset.mem_image, Finset.mem_Icc]; rintro ⟨s, ⟨_, hs2⟩, hse⟩; omega
      rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_image]
      · have hwrap : cycIdx b.ht (β1.val + (b.t - 1)) = β := by
          rw [hβ1_add (b.t - 1)]; ext; simp only [cycIdx]
          have : β.val + 1 + (b.t - 1) = β.val + b.t := by have := b.ht; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt β.isLt]
        rw [hwrap]
        congr 1
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_Icc] at hr
        rw [hβ1_add (r - 1)]
        congr 1; congr 1; omega
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy
        dsimp only at hxy
        omega
    omega
  rw [hsum1, hsum2]
  have hK : b.k β + ∑ r ∈ Finset.Icc 1 (b.t - 1), b.k (cycIdx b.ht (β.val + r)) = ∑ i : Fin b.t, b.k i :=
    sum_Icc_cycIdx_full b.ht b.k β
  have hL : b.l β1 + ∑ r ∈ Finset.Icc 1 (b.t - 1), b.l (cycIdx b.ht (β1.val + r)) = ∑ i : Fin b.t, b.l i :=
    sum_Icc_cycIdx_full b.ht b.l β1
  have hfirst : (p : ℤ) ^ b.k β * T1 = (p : ℤ) ^ (∑ i : Fin b.t, b.k i) * (1 - (p : ℤ) ^ b.l β1) := by
    simp only [T1, ← mul_assoc, ← pow_add, hK]
  have hlast : (p : ℤ) ^ b.l β1 * T2 = (p : ℤ) ^ (∑ i : Fin b.t, b.l i) * (1 - (p : ℤ) ^ b.l β1) := by
    simp only [T2, ← mul_assoc, ← pow_add, hL]
  calc (p : ℤ) ^ b.k β * (cTilde * (T1 + S1)) - (p : ℤ) ^ b.l β1 * (cTilde * (S2 + T2))
      = cTilde * (((p : ℤ) ^ b.k β * T1 + (p : ℤ) ^ b.k β * S1) -
          ((p : ℤ) ^ b.l β1 * S2 + (p : ℤ) ^ b.l β1 * T2)) := by ring
    _ = cTilde * (((p : ℤ) ^ (∑ i : Fin b.t, b.k i) * (1 - (p : ℤ) ^ b.l β1) + (p : ℤ) ^ b.l β1 * S2) -
          ((p : ℤ) ^ b.l β1 * S2 + (p : ℤ) ^ (∑ i : Fin b.t, b.l i) * (1 - (p : ℤ) ^ b.l β1))) := by
        rw [hfirst, hmid, hlast]
    _ = cTilde * ((p : ℤ) ^ (∑ i : Fin b.t, b.k i) - (p : ℤ) ^ (∑ i : Fin b.t, b.l i)) *
          (1 - (p : ℤ) ^ b.l β1) := by ring

lemma TypeIIIBlock.weights3B_edge {p : ℕ} (b : TypeIIIBlock) {c : ℤ} (hdvd : b.denomD p ∣ c)
    (β : Fin b.t) :
    (p : ℤ) ^ b.k β * b.weights3B_u p (c / b.denomD p) β +
      (p : ℤ) ^ b.l (cycIdx b.ht (β.val + 1)) *
        b.weights3B_v p c (c / b.denomD p) (cycIdx b.ht (β.val + 1)) = c := by
  unfold TypeIIIBlock.weights3B_v
  have htel := b.weights3B_telescope (p := p) (c / b.denomD p) β
  rw [Int.ediv_mul_cancel hdvd] at htel
  linarith

lemma TypeIIIBlock.hasFormWeight_3B {F : Type*} [CommRing F] {p : ℕ} (hp : 0 < p)
    (b : TypeIIIBlock) {c : ℤ} (hdvd : b.denomD p ∣ c) :
    HasFormWeight (b.weights3B p c) c (b.omega2 F p) := by
  unfold TypeIIIBlock.omega2
  apply HasFormWeight.add
  · apply HasFormWeight.sum; intro α _
    have h := HasFormWeight.wedge_dx (F := F) (b.weights3B p c) (Fin.castAdd b.t α) (Fin.natAdd b.t α)
    have h0 : b.weights3B p c (Fin.castAdd b.t α) + b.weights3B p c (Fin.natAdd b.t α) = c := by
      simp only [TypeIIIBlock.weights3B, Fin.append_left, Fin.append_right, TypeIIIBlock.weights3B_v]
      ring
    rwa [h0] at h
  · apply HasFormWeight.sum; intro α _
    have h := HasFormWeight.wedge_cohomGen1 (F := F) hp b.heights (b.weights3B p c)
      (Fin.castAdd b.t α) (Fin.natAdd b.t (cycIdx b.ht (α.val + 1)))
    have h0 : (p : ℤ) ^ b.heights (Fin.castAdd b.t α) * b.weights3B p c (Fin.castAdd b.t α) +
        (p : ℤ) ^ b.heights (Fin.natAdd b.t (cycIdx b.ht (α.val + 1))) *
          b.weights3B p c (Fin.natAdd b.t (cycIdx b.ht (α.val + 1))) = c := by
      simp only [TypeIIIBlock.heights, TypeIIIBlock.weights3B, Fin.append_left, Fin.append_right]
      exact b.weights3B_edge hdvd α
    rwa [h0] at h

/-- Homogeneous cycle rigidity for Type III: `p^{k_α} Δ_α = p^{l_{α+1}} Δ_{α+1} → Δ = 0`. -/
lemma TypeIIIBlock.homog_eq_zero {p : ℕ} (hp2 : 2 < p) (b : TypeIIIBlock) (Δ : Fin b.t → ℤ)
    (hrec : ∀ α : Fin b.t, (p : ℤ) ^ b.k α * Δ α =
      (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1)) * Δ (cycIdx b.ht (α.val + 1))) :
    ∀ α : Fin b.t, Δ α = 0 := by
  have hstep : ∀ (m : ℕ) (α : Fin b.t),
      (p : ℤ) ^ (∑ r ∈ Finset.range m, b.k (cycIdx b.ht (α.val + r))) * Δ α =
      (p : ℤ) ^ (∑ r ∈ Finset.range m, b.l (cycIdx b.ht (α.val + r + 1))) *
        Δ (cycIdx b.ht (α.val + m)) := by
    intro m
    induction m with
    | zero =>
      intro α; simp [cycIdx, Nat.mod_eq_of_lt α.isLt]
    | succ m ih =>
      intro α
      rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_add, pow_add]
      have h1 := ih α
      have h2 := hrec (cycIdx b.ht (α.val + m))
      have hcyc1 : cycIdx b.ht ((cycIdx b.ht (α.val + m)).val + 1) = cycIdx b.ht (α.val + (m + 1)) := by
        ext; simp only [cycIdx]
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      have hcyc2 : cycIdx b.ht (α.val + m + 1) = cycIdx b.ht (α.val + (m + 1)) := rfl
      rw [hcyc1] at h2
      rw [hcyc2]
      calc (p : ℤ) ^ (∑ r ∈ Finset.range m, b.k (cycIdx b.ht (α.val + r))) *
              (p : ℤ) ^ b.k (cycIdx b.ht (α.val + m)) * Δ α
          = (p : ℤ) ^ b.k (cycIdx b.ht (α.val + m)) *
              ((p : ℤ) ^ (∑ r ∈ Finset.range m, b.k (cycIdx b.ht (α.val + r))) * Δ α) := by ring
        _ = (p : ℤ) ^ b.k (cycIdx b.ht (α.val + m)) *
              ((p : ℤ) ^ (∑ r ∈ Finset.range m, b.l (cycIdx b.ht (α.val + r + 1))) *
                Δ (cycIdx b.ht (α.val + m))) := by rw [h1]
        _ = (p : ℤ) ^ (∑ r ∈ Finset.range m, b.l (cycIdx b.ht (α.val + r + 1))) *
              ((p : ℤ) ^ b.k (cycIdx b.ht (α.val + m)) * Δ (cycIdx b.ht (α.val + m))) := by ring
        _ = (p : ℤ) ^ (∑ r ∈ Finset.range m, b.l (cycIdx b.ht (α.val + r + 1))) *
              ((p : ℤ) ^ b.l (cycIdx b.ht (α.val + (m + 1))) * Δ (cycIdx b.ht (α.val + (m + 1)))) := by rw [h2]
        _ = (p : ℤ) ^ (∑ r ∈ Finset.range m, b.l (cycIdx b.ht (α.val + r + 1))) *
              (p : ℤ) ^ b.l (cycIdx b.ht (α.val + (m + 1))) * Δ (cycIdx b.ht (α.val + (m + 1))) := by ring
  intro α
  have ht_step := hstep b.t α
  have hK : ∑ r ∈ Finset.range b.t, b.k (cycIdx b.ht (α.val + r)) = ∑ i : Fin b.t, b.k i :=
    sum_range_cycIdx b.ht b.k α.val
  have hL : ∑ r ∈ Finset.range b.t, b.l (cycIdx b.ht (α.val + r + 1)) = ∑ i : Fin b.t, b.l i := by
    have : (∑ r ∈ Finset.range b.t, b.l (cycIdx b.ht (α.val + r + 1))) =
        ∑ r ∈ Finset.range b.t, b.l (cycIdx b.ht ((α.val + 1) + r)) := by
      refine Finset.sum_congr rfl fun r _ => by congr 2; omega
    rw [this]
    exact sum_range_cycIdx b.ht b.l (α.val + 1)
  have hwrap : cycIdx b.ht (α.val + b.t) = α := by
    ext; simp [cycIdx, Nat.add_mod_right, Nat.mod_eq_of_lt α.isLt]
  rw [hK, hL, hwrap] at ht_step
  have hmul : b.denomD p * Δ α = 0 := by
    unfold TypeIIIBlock.denomD; linarith
  exact (mul_eq_zero.mp hmul).resolve_left (b.denomD_ne_zero hp2)

lemma TypeIIIBlock.weights3B_unique {p : ℕ} (hp2 : 2 < p) (b : TypeIIIBlock) {c : ℤ}
    {u v : Fin b.t → ℤ}
    (huv : ∀ α : Fin b.t, u α + v α = c)
    (hedge : ∀ α : Fin b.t,
      (p : ℤ) ^ b.k α * u α + (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1)) * v (cycIdx b.ht (α.val + 1)) = c) :
    ∀ α : Fin b.t,
      b.denomD p * u α = c * b.weights3B_u p 1 α ∧
      b.denomD p * v α = c * (b.denomD p - b.weights3B_u p 1 α) := by
  have hΔ : ∀ α : Fin b.t, b.denomD p * u α - c * b.weights3B_u p 1 α = 0 := by
    apply b.homog_eq_zero hp2
    intro α
    have h1 := hedge α
    have hv := huv (cycIdx b.ht (α.val + 1))
    have htel := b.weights3B_telescope (p := p) 1 α
    have hv_eq : v (cycIdx b.ht (α.val + 1)) = c - u (cycIdx b.ht (α.val + 1)) := by linarith
    rw [hv_eq] at h1
    have hu_rec : (p : ℤ) ^ b.k α * u α - (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1)) * u (cycIdx b.ht (α.val + 1)) =
        c * (1 - (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1))) := by
      have : (p : ℤ) ^ b.k α * u α + (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1)) * c -
          (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1)) * u (cycIdx b.ht (α.val + 1)) = c := by
        linarith [show (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1)) * (c - u (cycIdx b.ht (α.val + 1))) =
          (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1)) * c -
          (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1)) * u (cycIdx b.ht (α.val + 1)) by ring]
      calc (p : ℤ) ^ b.k α * u α - (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1)) * u (cycIdx b.ht (α.val + 1))
          = c - (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1)) * c := by linarith
        _ = c * (1 - (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1))) := by ring
    have h1' : (p : ℤ) ^ b.k α * (b.denomD p * u α - c * b.weights3B_u p 1 α) -
        (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1)) *
          (b.denomD p * u (cycIdx b.ht (α.val + 1)) - c * b.weights3B_u p 1 (cycIdx b.ht (α.val + 1))) = 0 := by
      calc _ = b.denomD p * ((p : ℤ) ^ b.k α * u α -
                  (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1)) * u (cycIdx b.ht (α.val + 1))) -
                c * ((p : ℤ) ^ b.k α * b.weights3B_u p 1 α -
                  (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1)) * b.weights3B_u p 1 (cycIdx b.ht (α.val + 1))) := by ring
        _ = b.denomD p * (c * (1 - (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1)))) -
            c * (1 * b.denomD p * (1 - (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1)))) := by rw [hu_rec, htel]
        _ = 0 := by ring
    linarith
  intro α
  have hu : b.denomD p * u α = c * b.weights3B_u p 1 α := sub_eq_zero.mp (hΔ α)
  refine ⟨hu, ?_⟩
  have hv : v α = c - u α := by linarith [huv α]
  rw [hv, mul_sub, hu]; ring

/-! ### GCD / LCM Arithmetic Helpers -/

lemma weightGcd_dvd {m : ℕ} (w : Fin m → ℤ) (i : Fin m) :
    (weightGcd w : ℤ) ∣ w i := by
  have h1 : weightGcd w ∣ (w i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
  exact Int.natCast_dvd.mpr h1

lemma weightGcd_pos_of_ne_zero {m : ℕ} {w : Fin m → ℤ} (h : ∃ i, w i ≠ 0) :
    0 < weightGcd w := by
  rcases h with ⟨i, hi⟩
  apply Nat.pos_of_ne_zero
  intro h0
  have hdvd : weightGcd w ∣ (w i).natAbs := Finset.gcd_dvd (Finset.mem_univ i)
  rw [h0, zero_dvd_iff, Int.natAbs_eq_zero] at hdvd
  exact hi hdvd

lemma weightGcd_primitiveVec {m : ℕ} {w : Fin m → ℤ} (h : ∃ i, w i ≠ 0) :
    IsPrimitiveWeights (primitiveVec w) := by
  have hgpos : 0 < weightGcd w := weightGcd_pos_of_ne_zero h
  unfold IsPrimitiveWeights weightGcd primitiveVec
  have hmul : weightGcd w * (Finset.univ.gcd fun i : Fin m => (w i / (weightGcd w : ℤ)).natAbs) =
      weightGcd w := by
    have hpull := Finset.gcd_mul_left (s := (Finset.univ : Finset (Fin m)))
      (a := weightGcd w) (f := fun i : Fin m => (w i / (weightGcd w : ℤ)).natAbs)
    rw [normalize_eq] at hpull
    rw [← hpull]
    unfold weightGcd
    refine Finset.gcd_congr rfl fun i _ => ?_
    have hdvd := weightGcd_dvd w i
    have hnat : (w i).natAbs = weightGcd w * (w i / (weightGcd w : ℤ)).natAbs := by
      have heq : w i = (weightGcd w : ℤ) * (w i / (weightGcd w : ℤ)) := (Int.mul_ediv_cancel' hdvd).symm
      have := congrArg Int.natAbs heq
      simpa [Int.natAbs_mul] using this
    exact hnat.symm
  exact Nat.eq_of_mul_eq_mul_left hgpos (hmul.trans (mul_one _).symm)

lemma weightGcd_smul {m : ℕ} (k : ℤ) (w : Fin m → ℤ) :
    weightGcd (fun i => k * w i) = k.natAbs * weightGcd w := by
  unfold weightGcd
  have hpull := Finset.gcd_mul_left (s := (Finset.univ : Finset (Fin m)))
    (a := k.natAbs) (f := fun i : Fin m => (w i).natAbs)
  rw [normalize_eq] at hpull
  rw [← hpull]
  refine Finset.gcd_congr rfl fun i _ => ?_
  exact Int.natAbs_mul k (w i)

lemma weightGcd_append {m₁ m₂ : ℕ} (w₁ : Fin m₁ → ℤ) (w₂ : Fin m₂ → ℤ) :
    weightGcd (Fin.append w₁ w₂) = Nat.gcd (weightGcd w₁) (weightGcd w₂) := by
  unfold weightGcd
  apply Nat.dvd_antisymm
  · apply Nat.dvd_gcd
    · apply Finset.dvd_gcd; intro i _
      have := Finset.gcd_dvd (s := Finset.univ) (f := fun x : Fin (m₁ + m₂) => (Fin.append w₁ w₂ x).natAbs)
        (Finset.mem_univ (Fin.castAdd m₂ i))
      simpa only [Fin.append_left] using this
    · apply Finset.dvd_gcd; intro j _
      have := Finset.gcd_dvd (s := Finset.univ) (f := fun x : Fin (m₁ + m₂) => (Fin.append w₁ w₂ x).natAbs)
        (Finset.mem_univ (Fin.natAdd m₁ j))
      simpa only [Fin.append_right] using this
  · apply Finset.dvd_gcd; intro x _
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · simp only [Fin.append_left]
      exact dvd_trans (Nat.gcd_dvd_left _ _) (Finset.gcd_dvd (Finset.mem_univ i))
    · simp only [Fin.append_right]
      exact dvd_trans (Nat.gcd_dvd_right _ _) (Finset.gcd_dvd (Finset.mem_univ j))

lemma weightGcd_zero (m : ℕ) : weightGcd (fun _ : Fin m => (0 : ℤ)) = 0 := by
  unfold weightGcd
  apply Nat.eq_zero_of_zero_dvd
  apply Finset.dvd_gcd; intro _ _; exact dvd_zero 0

lemma TypeIIIBlock.weights3B_scale {p : ℕ} (b : TypeIIIBlock) {c : ℤ} (hdvd : b.denomD p ∣ c) :
    ∀ i : Fin (b.t + b.t),
      b.weights3B p c i = (c / b.denomD p) * b.weights3B p (b.denomD p) i := by
  intro i
  have h1 : b.denomD p / b.denomD p = 1 ∨ b.denomD p = 0 := by
    by_cases h0 : b.denomD p = 0
    · exact Or.inr h0
    · exact Or.inl (Int.ediv_self h0)
  rcases h1 with h1 | h0
  · refine Fin.addCases (fun α => ?_) (fun α => ?_) i
    · simp only [TypeIIIBlock.weights3B, Fin.append_left, TypeIIIBlock.weights3B_u]
      rw [h1]; ring
    · simp only [TypeIIIBlock.weights3B, Fin.append_right, TypeIIIBlock.weights3B_v,
        TypeIIIBlock.weights3B_u]
      rw [h1, one_mul, mul_sub, Int.ediv_mul_cancel hdvd]
  · rw [h0, zero_dvd_iff] at hdvd
    subst hdvd
    refine Fin.addCases (fun α => ?_) (fun α => ?_) i
    · simp only [TypeIIIBlock.weights3B, Fin.append_left, TypeIIIBlock.weights3B_u, Int.zero_ediv, zero_mul]
    · simp only [TypeIIIBlock.weights3B, Fin.append_right, TypeIIIBlock.weights3B_v,
        TypeIIIBlock.weights3B_u, Int.zero_ediv, zero_mul, sub_zero]

lemma TypeIIIBlock.cMin_spec {p : ℕ} (hp2 : 2 < p) (b : TypeIIIBlock) :
    0 < b.cMin p ∧
    b.cMin p * weightGcd (b.weights3B p ((b.denomD p).natAbs : ℤ)) = (b.denomD p).natAbs ∧
    (∀ c : ℤ,
      ((∃ u v : Fin b.t → ℤ,
        (∀ α : Fin b.t, u α + v α = c) ∧
        (∀ α : Fin b.t,
          (p : ℤ) ^ b.k α * u α +
          (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1)) * v (cycIdx b.ht (α.val + 1)) = c)) ↔
       ((b.cMin p : ℤ) ∣ c))) := by
  set D := b.denomD p
  have hDne : D ≠ 0 := b.denomD_ne_zero hp2
  set absD := D.natAbs
  have habsD_pos : 0 < absD := Int.natAbs_pos.mpr hDne
  set wD := b.weights3B p (absD : ℤ)
  have hsum_all : ∀ α : Fin b.t, wD (Fin.castAdd b.t α) + wD (Fin.natAdd b.t α) = (absD : ℤ) := by
    intro α
    simp only [wD, TypeIIIBlock.weights3B, Fin.append_left, Fin.append_right, TypeIIIBlock.weights3B_v]
    ring
  have hwD_ne : ∃ i, wD i ≠ 0 := by
    by_contra hall; push Not at hall
    have h1 := hall (Fin.castAdd b.t ⟨0, b.ht⟩)
    have h2 := hall (Fin.natAdd b.t ⟨0, b.ht⟩)
    have h0 := hsum_all ⟨0, b.ht⟩
    omega
  have hg_pos : 0 < weightGcd wD := weightGcd_pos_of_ne_zero hwD_ne
  have hg_dvd_absD : weightGcd wD ∣ absD := by
    have h1 : (weightGcd wD : ℤ) ∣ (absD : ℤ) := by
      rw [← hsum_all ⟨0, b.ht⟩]
      exact dvd_add (weightGcd_dvd wD _) (weightGcd_dvd wD _)
    exact Int.ofNat_dvd.mp h1
  have hcMin_mul : b.cMin p * weightGcd wD = absD := Nat.div_mul_cancel hg_dvd_absD
  have hcMin_pos : 0 < b.cMin p := by
    by_contra h0
    have heq : b.cMin p = 0 := by omega
    rw [heq, zero_mul] at hcMin_mul
    omega
  refine ⟨hcMin_pos, hcMin_mul, ?_⟩
  have hD_dvd_absD : D ∣ (absD : ℤ) := Int.dvd_natAbs.mpr (dvd_refl _)
  set wP := primitiveVec wD
  have hwP_prim : weightGcd wP = 1 := weightGcd_primitiveVec hwD_ne
  have hwP_mul : ∀ i, (weightGcd wD : ℤ) * wP i = wD i := fun i =>
    Int.mul_ediv_cancel' (weightGcd_dvd wD i)
  have hcMin_mulZ : (b.cMin p : ℤ) * (weightGcd wD : ℤ) = (absD : ℤ) := by exact_mod_cast hcMin_mul
  have hwP_sum : ∀ α : Fin b.t, wP (Fin.castAdd b.t α) + wP (Fin.natAdd b.t α) = (b.cMin p : ℤ) := by
    intro α
    apply Int.eq_of_mul_eq_mul_left (show (weightGcd wD : ℤ) ≠ 0 by omega)
    rw [mul_add, hwP_mul, hwP_mul, mul_comm (weightGcd wD : ℤ), hcMin_mulZ]
    exact hsum_all α
  have hwP_edge : ∀ α : Fin b.t,
      (p : ℤ) ^ b.k α * wP (Fin.castAdd b.t α) +
        (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1)) * wP (Fin.natAdd b.t (cycIdx b.ht (α.val + 1))) =
        (b.cMin p : ℤ) := by
    intro α
    apply Int.eq_of_mul_eq_mul_left (show (weightGcd wD : ℤ) ≠ 0 by omega)
    have hE := b.weights3B_edge (p := p) hD_dvd_absD α
    calc (weightGcd wD : ℤ) * ((p : ℤ) ^ b.k α * wP (Fin.castAdd b.t α) +
            (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1)) * wP (Fin.natAdd b.t (cycIdx b.ht (α.val + 1))))
        = (p : ℤ) ^ b.k α * ((weightGcd wD : ℤ) * wP (Fin.castAdd b.t α)) +
          (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1)) *
            ((weightGcd wD : ℤ) * wP (Fin.natAdd b.t (cycIdx b.ht (α.val + 1)))) := by ring
      _ = (p : ℤ) ^ b.k α * wD (Fin.castAdd b.t α) +
          (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1)) * wD (Fin.natAdd b.t (cycIdx b.ht (α.val + 1))) := by
          rw [hwP_mul, hwP_mul]
      _ = (absD : ℤ) := by
          simpa only [wD, TypeIIIBlock.weights3B, Fin.append_left, Fin.append_right] using hE
      _ = (weightGcd wD : ℤ) * (b.cMin p : ℤ) := by rw [← hcMin_mulZ, mul_comm]
  intro c
  constructor
  · rintro ⟨u, v, huv, hedge⟩
    have huniq_c := b.weights3B_unique hp2 huv hedge
    have huniq_P := b.weights3B_unique hp2 hwP_sum hwP_edge
    have hdiv_all : ∀ i : Fin (b.t + b.t), (b.cMin p : ℤ) ∣ c * wP i := by
      intro i
      refine Fin.addCases (fun α => ?_) (fun α => ?_) i
      · refine ⟨u α, ?_⟩
        apply Int.eq_of_mul_eq_mul_left hDne
        have h1 := (huniq_c α).1
        have h2 := (huniq_P α).1
        calc D * (c * wP (Fin.castAdd b.t α))
            = c * (D * wP (Fin.castAdd b.t α)) := by ring
          _ = c * ((b.cMin p : ℤ) * b.weights3B_u p 1 α) := by rw [h2]
          _ = (b.cMin p : ℤ) * (c * b.weights3B_u p 1 α) := by ring
          _ = (b.cMin p : ℤ) * (D * u α) := by rw [h1]
          _ = D * ((b.cMin p : ℤ) * u α) := by ring
      · refine ⟨v α, ?_⟩
        apply Int.eq_of_mul_eq_mul_left hDne
        have h1 := (huniq_c α).2
        have h2 := (huniq_P α).2
        calc D * (c * wP (Fin.natAdd b.t α))
            = c * (D * wP (Fin.natAdd b.t α)) := by ring
          _ = c * ((b.cMin p : ℤ) * (D - b.weights3B_u p 1 α)) := by rw [h2]
          _ = (b.cMin p : ℤ) * (c * (D - b.weights3B_u p 1 α)) := by ring
          _ = (b.cMin p : ℤ) * (D * v α) := by rw [h1]
          _ = D * ((b.cMin p : ℤ) * v α) := by ring
    have hnat : b.cMin p ∣ c.natAbs := by
      have hdvd_gcd : b.cMin p ∣ weightGcd (fun i => c * wP i) := by
        unfold weightGcd
        apply Finset.dvd_gcd; intro i _
        exact Int.natCast_dvd.mp (hdiv_all i)
      rw [weightGcd_smul, hwP_prim, mul_one] at hdvd_gcd
      exact hdvd_gcd
    exact Int.natCast_dvd.mpr hnat
  · rintro ⟨q, rfl⟩
    refine ⟨fun α => q * wP (Fin.castAdd b.t α), fun α => q * wP (Fin.natAdd b.t α), ?_, ?_⟩
    · intro α; rw [← mul_add, hwP_sum α, mul_comm]
    · intro α
      calc (p : ℤ) ^ b.k α * (q * wP (Fin.castAdd b.t α)) +
            (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1)) * (q * wP (Fin.natAdd b.t (cycIdx b.ht (α.val + 1))))
          = q * ((p : ℤ) ^ b.k α * wP (Fin.castAdd b.t α) +
              (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1)) *
                wP (Fin.natAdd b.t (cycIdx b.ht (α.val + 1)))) := by ring
        _ = q * (b.cMin p : ℤ) := by rw [hwP_edge α]
        _ = (b.cMin p : ℤ) * q := mul_comm _ _

private lemma gcd_div_eq_div_lcm {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (_hc : 0 < c)
    (hac : a ∣ c) (hbc : b ∣ c) :
    Nat.gcd (c / a) (c / b) = c / Nat.lcm a b := by
  have hlcm_pos : 0 < Nat.lcm a b := Nat.lcm_pos ha hb
  have hlcm_dvd : Nat.lcm a b ∣ c := Nat.lcm_dvd hac hbc
  set g := Nat.gcd (c / a) (c / b)
  apply Nat.dvd_antisymm
  · have ha' : g * a ∣ c := by
      rw [mul_comm]
      calc a * g ∣ a * (c / a) := Nat.mul_dvd_mul_left a (Nat.gcd_dvd_left _ _)
        _ = c := Nat.mul_div_cancel' hac
    have hb' : g * b ∣ c := by
      rw [mul_comm]
      calc b * g ∣ b * (c / b) := Nat.mul_dvd_mul_left b (Nat.gcd_dvd_right _ _)
        _ = c := Nat.mul_div_cancel' hbc
    have hg_dvd_c : g ∣ c := dvd_trans (dvd_mul_right g a) ha'
    have h1 : a ∣ c / g := (Nat.dvd_div_iff_mul_dvd hg_dvd_c).mpr ha'
    have h2 : b ∣ c / g := (Nat.dvd_div_iff_mul_dvd hg_dvd_c).mpr hb'
    have h3 : g * Nat.lcm a b ∣ c := (Nat.dvd_div_iff_mul_dvd hg_dvd_c).mp (Nat.lcm_dvd h1 h2)
    rw [mul_comm] at h3
    exact (Nat.dvd_div_iff_mul_dvd hlcm_dvd).mpr h3
  · apply Nat.dvd_gcd
    · rw [Nat.dvd_div_iff_mul_dvd hac]
      calc a * (c / Nat.lcm a b) ∣ Nat.lcm a b * (c / Nat.lcm a b) :=
            Nat.mul_dvd_mul_right (Nat.dvd_lcm_left a b) _
        _ = c := Nat.mul_div_cancel' hlcm_dvd
    · rw [Nat.dvd_div_iff_mul_dvd hbc]
      calc b * (c / Nat.lcm a b) ∣ Nat.lcm a b * (c / Nat.lcm a b) :=
            Nat.mul_dvd_mul_right (Nat.dvd_lcm_right a b) _
        _ = c := Nat.mul_div_cancel' hlcm_dvd

private lemma summandListLcmD_pos {F : Type*} [Zero F] {p : ℕ} (hp2 : 2 < p)
    (L : List (SkryabinSummand F)) : 0 < summandListLcmD p L := by
  induction L with
  | nil => exact Nat.one_pos
  | cons s rest ih =>
    cases s with
    | typeI _ => exact ih
    | typeII _ => exact ih
    | typeIII b =>
      exact Nat.lcm_pos (Int.natAbs_pos.mpr (b.denomD_ne_zero hp2)) ih

private lemma summandListLIII_pos {F : Type*} [Zero F] {p : ℕ} (hp2 : 2 < p)
    (L : List (SkryabinSummand F)) : 0 < summandListLIII p L := by
  induction L with
  | nil => exact Nat.one_pos
  | cons s rest ih =>
    cases s with
    | typeI _ => exact ih
    | typeII _ => exact ih
    | typeIII b =>
      exact Nat.lcm_pos (b.cMin_spec hp2).1 ih

private lemma summandListLIII_dvd_LcmD {F : Type*} [Zero F] {p : ℕ} (hp2 : 2 < p)
    (L : List (SkryabinSummand F)) : summandListLIII p L ∣ summandListLcmD p L := by
  induction L with
  | nil => exact dvd_refl 1
  | cons s rest ih =>
    cases s with
    | typeI _ => exact ih
    | typeII _ => exact ih
    | typeIII b =>
      have hc : b.cMin p ∣ (b.denomD p).natAbs := ⟨_, (b.cMin_spec hp2).2.1.symm⟩
      exact Nat.lcm_dvd (dvd_trans hc (Nat.dvd_lcm_left _ _)) (dvd_trans ih (Nat.dvd_lcm_right _ _))

private def isTypeIorII {F : Type*} [Zero F] : SkryabinSummand F → Prop
  | .typeI _ => True
  | .typeII _ => True
  | .typeIII _ => False

private def isTypeIII {F : Type*} [Zero F] : SkryabinSummand F → Prop
  | .typeIII _ => True
  | _ => False

private lemma buildWeights3A_cons_typeI {F : Type*} [Zero F] (p : ℕ) (b : TypeIBlock)
    (rest : List (SkryabinSummand F)) :
    buildWeights3A p (.typeI b :: rest) = Fin.append (b.weights3A p) (fun _ => 0) := rfl

private lemma buildWeights3A_cons_typeII {F : Type*} [Zero F] (p : ℕ) (b : TypeIIBlock F)
    (rest : List (SkryabinSummand F)) :
    buildWeights3A p (.typeII b :: rest) = Fin.append (b.weights3A p) (fun _ => 0) := rfl

private lemma buildWeights3A_cons_typeIII {F : Type*} [Zero F] (p : ℕ) (b : TypeIIIBlock)
    (rest : List (SkryabinSummand F)) :
    buildWeights3A p (.typeIII b :: rest) = Fin.append (fun _ => 0) (buildWeights3A p rest) := rfl

private lemma buildWeights3B_cons_typeIII {F : Type*} [Zero F] (p : ℕ) (c : ℤ) (b : TypeIIIBlock)
    (rest : List (SkryabinSummand F)) :
    buildWeights3B p c (.typeIII b :: rest) = Fin.append (b.weights3B p c) (buildWeights3B p c rest) := rfl

private lemma buildWeights3A_spec {F : Type*} [CommRing F] {p : ℕ} (hp : 0 < p)
    (L : List (SkryabinSummand F)) (h12 : ∃ s ∈ L, isTypeIorII s) :
    (∃ i : Fin (summandListVars L), buildWeights3A p L i ≠ 0) ∧
    HasFormWeight (buildWeights3A p L) 0 (summandListOmega2 p L) := by
  induction L with
  | nil => rcases h12 with ⟨_, h, _⟩; exact absurd h List.not_mem_nil
  | cons s rest ih =>
    cases s with
    | typeI b =>
      dsimp only [summandListVars, SkryabinSummand.varCount]
      rw [buildWeights3A_cons_typeI]
      constructor
      · refine ⟨Fin.castAdd (summandListVars rest) (Fin.castAdd b.n ⟨0, b.hn⟩), ?_⟩
        rw [Fin.append_left]
        simp only [TypeIBlock.weights3A, Fin.append_left]
        exact ne_of_gt (weights3A_u_pos hp b.k b.l ⟨0, b.hn⟩)
      · exact HasFormWeight.directSum (b.hasFormWeight_3A hp) (HasFormWeight.zero_weights _)
    | typeII b =>
      dsimp only [summandListVars, SkryabinSummand.varCount]
      rw [buildWeights3A_cons_typeII]
      constructor
      · refine ⟨Fin.castAdd (summandListVars rest) (Fin.castAdd (b.t * b.s) (flatTS ⟨0, b.ht⟩ ⟨0, b.hs⟩)), ?_⟩
        rw [Fin.append_left]
        simp only [TypeIIBlock.weights3A, Fin.append_left]
        exact ne_of_gt (weights3A_u_pos hp b.k b.l _)
      · exact HasFormWeight.directSum (b.hasFormWeight_3A hp) (HasFormWeight.zero_weights _)
    | typeIII b =>
      have hrest : ∃ s ∈ rest, isTypeIorII s := by
        rcases h12 with ⟨s, hs, hmatch⟩
        rcases List.mem_cons.mp hs with rfl | hmem
        · exact absurd hmatch id
        · exact ⟨s, hmem, hmatch⟩
      rcases ih hrest with ⟨⟨i, hi⟩, hw⟩
      rw [buildWeights3A_cons_typeIII]
      exact ⟨⟨Fin.natAdd (b.t + b.t) i, by
        change Fin.append (fun _ : Fin (b.t + b.t) => (0 : ℤ)) (buildWeights3A p rest)
          (Fin.natAdd (b.t + b.t) i) ≠ 0
        rw [Fin.append_right]; exact hi⟩,
        HasFormWeight.directSum (HasFormWeight.zero_weights _) hw⟩

private lemma buildWeights3B_spec {F : Type*} [CommRing F] {p : ℕ} (hp2 : 2 < p)
    (L : List (SkryabinSummand F)) (hne : L ≠ [])
    (hall3 : ∀ s ∈ L, isTypeIII s)
    (c : ℕ) (hc_pos : 0 < c) (hdvd : summandListLcmD p L ∣ c) :
    (∃ i : Fin (summandListVars L), buildWeights3B p (c : ℤ) L i ≠ 0) ∧
    HasFormWeight (buildWeights3B p (c : ℤ) L) (c : ℤ) (summandListOmega2 p L) ∧
    weightGcd (buildWeights3B p (c : ℤ) L) = c / summandListLIII p L := by
  induction L with
  | nil => exact absurd rfl hne
  | cons s rest ih =>
    have hs3 := hall3 s List.mem_cons_self
    cases s with
    | typeI _ => exact absurd hs3 id
    | typeII _ => exact absurd hs3 id
    | typeIII b =>
      have hD_dvd_c : b.denomD p ∣ (c : ℤ) := by
        have h1 : (b.denomD p).natAbs ∣ c := dvd_trans (Nat.dvd_lcm_left _ _) hdvd
        exact dvd_trans (Int.dvd_natAbs.mpr (dvd_refl _)) (Int.ofNat_dvd.mpr h1)
      have hb_hw : HasFormWeight (b.weights3B p (c : ℤ)) (c : ℤ) (b.omega2 F p) :=
        b.hasFormWeight_3B (by omega) hD_dvd_c
      have hb_ne : ∃ i, b.weights3B p (c : ℤ) i ≠ 0 := by
        by_contra hall; push Not at hall
        have h1 := hall (Fin.castAdd b.t ⟨0, b.ht⟩)
        have h2 := hall (Fin.natAdd b.t ⟨0, b.ht⟩)
        have hsum : b.weights3B p (c : ℤ) (Fin.castAdd b.t ⟨0, b.ht⟩) +
            b.weights3B p (c : ℤ) (Fin.natAdd b.t ⟨0, b.ht⟩) = (c : ℤ) := by
          simp only [TypeIIIBlock.weights3B, Fin.append_left, Fin.append_right, TypeIIIBlock.weights3B_v]
          ring
        omega
      have hb_gcd : weightGcd (b.weights3B p (c : ℤ)) = c / b.cMin p := by
        have hDne : b.denomD p ≠ 0 := b.denomD_ne_zero hp2
        have hD_dvd_abs : b.denomD p ∣ ((b.denomD p).natAbs : ℤ) := Int.dvd_natAbs.mpr (dvd_refl _)
        have hscale_c := b.weights3B_scale (p := p) hD_dvd_c
        have hscale_abs := b.weights3B_scale (p := p) hD_dvd_abs
        have hg1 : weightGcd (b.weights3B p (c : ℤ)) =
            (c / (b.denomD p).natAbs) * weightGcd (b.weights3B p ((b.denomD p).natAbs : ℤ)) := by
          have habs_dvd : (b.denomD p).natAbs ∣ c := dvd_trans (Nat.dvd_lcm_left _ _) hdvd
          have h1 : weightGcd (b.weights3B p (c : ℤ)) =
              ((c : ℤ) / b.denomD p).natAbs * weightGcd (b.weights3B p (b.denomD p)) := by
            rw [← weightGcd_smul]
            congr 1; ext i; exact hscale_c i
          have h2 : weightGcd (b.weights3B p ((b.denomD p).natAbs : ℤ)) =
              (((b.denomD p).natAbs : ℤ) / b.denomD p).natAbs * weightGcd (b.weights3B p (b.denomD p)) := by
            rw [← weightGcd_smul]
            congr 1; ext i; exact hscale_abs i
          have hq1 : ((c : ℤ) / b.denomD p).natAbs = c / (b.denomD p).natAbs := by
            have := congrArg Int.natAbs (Int.ediv_mul_cancel hD_dvd_c)
            rw [Int.natAbs_mul, Int.natAbs_natCast] at this
            exact Nat.eq_of_mul_eq_mul_right (Int.natAbs_pos.mpr hDne)
              (this.trans (Nat.div_mul_cancel habs_dvd).symm)
          have hq2 : (((b.denomD p).natAbs : ℤ) / b.denomD p).natAbs = 1 := by
            have := congrArg Int.natAbs (Int.ediv_mul_cancel hD_dvd_abs)
            rw [Int.natAbs_mul, Int.natAbs_natCast] at this
            exact Nat.eq_of_mul_eq_mul_right (Int.natAbs_pos.mpr hDne)
              (this.trans (one_mul _).symm)
          rw [h1, h2, hq1, hq2, one_mul]
        rw [hg1]
        have hspec := b.cMin_spec hp2
        have habs_dvd : (b.denomD p).natAbs ∣ c := dvd_trans (Nat.dvd_lcm_left _ _) hdvd
        have hcmin_dvd : b.cMin p ∣ c := dvd_trans ⟨_, hspec.2.1.symm⟩ habs_dvd
        apply Nat.eq_of_mul_eq_mul_left hspec.1
        rw [Nat.mul_div_cancel' hcmin_dvd, ← mul_assoc, mul_comm (b.cMin p), mul_assoc,
          hspec.2.1, mul_comm, Nat.mul_div_cancel' habs_dvd]
      cases rest with
      | nil =>
        rw [buildWeights3B_cons_typeIII]
        refine ⟨?_, ?_, ?_⟩
        · rcases hb_ne with ⟨i, hi⟩
          exact ⟨Fin.castAdd (summandListVars ([] : List (SkryabinSummand F))) i, by
            change Fin.append (b.weights3B p (c : ℤ)) (buildWeights3B p (c : ℤ) [])
              (Fin.castAdd (summandListVars ([] : List (SkryabinSummand F))) i) ≠ 0
            rw [Fin.append_left]; exact hi⟩
        · exact HasFormWeight.directSum hb_hw (HasFormWeight.zero _ _)
        · simp only [summandListLIII, Nat.lcm_one_right]
          change weightGcd (Fin.append (b.weights3B p (c : ℤ)) (buildWeights3B p (c : ℤ) [])) = c / b.cMin p
          have hnil : weightGcd (buildWeights3B (F := F) p (c : ℤ) []) = 0 := by
            change weightGcd (Fin.elim0 : Fin 0 → ℤ) = 0
            have : (Fin.elim0 : Fin 0 → ℤ) = fun _ => 0 := funext fun x => x.elim0
            rw [this]; exact weightGcd_zero 0
          rw [weightGcd_append, hnil, Nat.gcd_zero_right]
          exact hb_gcd
      | cons s' rest' =>
        have hrest_all : ∀ x ∈ s' :: rest', isTypeIII x :=
          fun x hx => hall3 x (List.mem_cons_of_mem _ hx)
        have hrest_dvd : summandListLcmD p (s' :: rest') ∣ c :=
          dvd_trans (Nat.dvd_lcm_right _ _) hdvd
        rcases ih (List.cons_ne_nil _ _) hrest_all hrest_dvd with ⟨_, hrest_hw, hrest_gcd⟩
        rw [buildWeights3B_cons_typeIII]
        refine ⟨?_, ?_, ?_⟩
        · rcases hb_ne with ⟨i, hi⟩
          exact ⟨Fin.castAdd (summandListVars (s' :: rest')) i, by
            change Fin.append (b.weights3B p (c : ℤ)) (buildWeights3B p (c : ℤ) (s' :: rest'))
              (Fin.castAdd (summandListVars (s' :: rest')) i) ≠ 0
            rw [Fin.append_left]; exact hi⟩
        · exact HasFormWeight.directSum hb_hw hrest_hw
        · simp only [summandListLIII]
          change weightGcd (Fin.append (b.weights3B p (c : ℤ)) (buildWeights3B p (c : ℤ) (s' :: rest'))) = _
          rw [weightGcd_append, hb_gcd, hrest_gcd]
          have hspec := b.cMin_spec hp2
          have habs_dvd : (b.denomD p).natAbs ∣ c := dvd_trans (Nat.dvd_lcm_left _ _) hdvd
          have hc1 : b.cMin p ∣ c := dvd_trans ⟨_, hspec.2.1.symm⟩ habs_dvd
          have hc2 : summandListLIII p (s' :: rest') ∣ c :=
            dvd_trans (summandListLIII_dvd_LcmD hp2 _) hrest_dvd
          exact gcd_div_eq_div_lcm hspec.1 (summandListLIII_pos hp2 _) hc_pos hc1 hc2

/-! ### Full Proof of Theorem 3.1 -/

private lemma q1_add_q2_pos_iff {F : Type*} [Zero F] (nf : SkryabinNormalForm F) :
    0 < nf.q1 + nf.q2 ↔ ∃ s ∈ nf.summands, isTypeIorII s := by
  constructor
  · intro h
    by_cases h1 : 0 < nf.q1
    · unfold SkryabinNormalForm.q1 at h1
      rcases List.countP_pos_iff.mp h1 with ⟨s, hs, hm⟩
      cases s with
      | typeI _ => exact ⟨_, hs, trivial⟩
      | typeII _ => simp at hm
      | typeIII _ => simp at hm
    · have h2 : 0 < nf.q2 := by omega
      unfold SkryabinNormalForm.q2 at h2
      rcases List.countP_pos_iff.mp h2 with ⟨s, hs, hm⟩
      cases s with
      | typeI _ => simp at hm
      | typeII _ => exact ⟨_, hs, trivial⟩
      | typeIII _ => simp at hm
  · rintro ⟨s, hs, hm⟩
    cases s with
    | typeI _ =>
      have h1 : 0 < nf.q1 := List.countP_pos_iff.mpr ⟨_, hs, rfl⟩
      omega
    | typeII _ =>
      have h2 : 0 < nf.q2 := List.countP_pos_iff.mpr ⟨_, hs, rfl⟩
      omega
    | typeIII _ => exact absurd hm id

/-- Proof of Theorem 3.1 (`thm_3_1_h1_weights`). -/
theorem thm_3_1_h1_weights_proof
    {F : Type*} [Field F] {p : ℕ} [CharP F p] (_hp : Nat.Prime p) (hp2 : 2 < p)
    (nf : SkryabinNormalForm F) :
    let raw := thm31RawWeights p nf
    let prim := thm31PrimitiveWeights p nf
    (∃ i : Fin nf.totalVars, raw.1 i ≠ 0) ∧
    (∀ t : Fˣ, diagApply2 raw.1 t (nf.omega2 p) =
      fun a b α => ((t ^ raw.2 : Fˣ) : F) * nf.omega2 p a b α) ∧
    ((weightGcd raw.1 : ℤ) ∣ raw.2) ∧
    IsPrimitiveWeights prim.1 ∧
    (∀ t : Fˣ, diagApply2 prim.1 t (nf.omega2 p) =
      fun a b α => ((t ^ prim.2 : Fˣ) : F) * nf.omega2 p a b α) ∧
    (0 < nf.q1 + nf.q2 → prim.2 = 0) ∧
    (nf.q1 + nf.q2 = 0 → prim.2 = (nf.L_III p : ℤ)) ∧
    (∀ (b : TypeIIIBlock),
      0 < b.cMin p ∧
      ∀ c : ℤ,
        ((∃ u v : Fin b.t → ℤ,
          (∀ α : Fin b.t, u α + v α = c) ∧
          (∀ α : Fin b.t,
            (p : ℤ) ^ b.k α * u α +
            (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1)) * v (cycIdx b.ht (α.val + 1)) = c)) ↔
         ((b.cMin p : ℤ) ∣ c))) := by
  dsimp only
  have htypeIII : ∀ b : TypeIIIBlock,
      0 < b.cMin p ∧
      ∀ c : ℤ,
        ((∃ u v : Fin b.t → ℤ,
          (∀ α : Fin b.t, u α + v α = c) ∧
          (∀ α : Fin b.t,
            (p : ℤ) ^ b.k α * u α +
            (p : ℤ) ^ b.l (cycIdx b.ht (α.val + 1)) * v (cycIdx b.ht (α.val + 1)) = c)) ↔
         ((b.cMin p : ℤ) ∣ c)) :=
    fun b => ⟨(b.cMin_spec hp2).1, (b.cMin_spec hp2).2.2⟩
  by_cases h12 : 0 < nf.q1 + nf.q2
  · have hex := (q1_add_q2_pos_iff nf).mp h12
    rcases buildWeights3A_spec (p := p) (by omega) nf.summands hex with ⟨hne, hfw⟩
    have hraw : thm31RawWeights p nf = (buildWeights3A p nf.summands, 0) := by
      unfold thm31RawWeights; simp only [h12, ↓reduceIte]; rfl
    have hprim_eq : thm31PrimitiveWeights p nf = (primitiveVec (buildWeights3A p nf.summands), 0) := by
      unfold thm31PrimitiveWeights primitiveVec
      rw [hraw]
      exact Prod.ext rfl (Int.zero_ediv _)
    have hgpos : 0 < weightGcd (buildWeights3A p nf.summands) := weightGcd_pos_of_ne_zero hne
    have hfw_prim : HasFormWeight (primitiveVec (buildWeights3A p nf.summands)) 0 (nf.omega2 p) := by
      have hdiv := hfw.div (g := (weightGcd (buildWeights3A p nf.summands) : ℤ))
        (by omega) (weightGcd_dvd _) (dvd_zero _)
      change HasFormWeight (fun i => buildWeights3A p nf.summands i / (weightGcd (buildWeights3A p nf.summands) : ℤ))
        0 (summandListOmega2 p nf.summands)
      simpa only [Int.zero_ediv] using hdiv
    rw [hraw, hprim_eq]
    refine ⟨hne, fun t => hfw.diagApply2 t, dvd_zero _, weightGcd_primitiveVec hne,
      fun t => hfw_prim.diagApply2 t, fun _ => rfl, fun h0 => by omega, htypeIII⟩
  · have hall3 : ∀ s ∈ nf.summands, isTypeIII s := by
      intro s hs
      cases s with
      | typeI _ => exfalso; exact h12 ((q1_add_q2_pos_iff nf).mpr ⟨_, hs, trivial⟩)
      | typeII _ => exfalso; exact h12 ((q1_add_q2_pos_iff nf).mpr ⟨_, hs, trivial⟩)
      | typeIII _ => trivial
    set c := summandListLcmD p nf.summands
    have hc_pos : 0 < c := summandListLcmD_pos hp2 nf.summands
    rcases buildWeights3B_spec hp2 nf.summands nf.nonempty hall3 c hc_pos (dvd_refl c) with
      ⟨hne, hfw, hgcd⟩
    have hraw : thm31RawWeights p nf = (buildWeights3B p (c : ℤ) nf.summands, (c : ℤ)) := by
      unfold thm31RawWeights; simp only [h12, ↓reduceIte, c]; rfl
    have hL_pos : 0 < nf.L_III p := summandListLIII_pos hp2 nf.summands
    have hL_dvd : nf.L_III p ∣ c := summandListLIII_dvd_LcmD hp2 nf.summands
    have hg_pos : 0 < weightGcd (buildWeights3B p (c : ℤ) nf.summands) :=
      weightGcd_pos_of_ne_zero hne
    have hg_dvd_c : (weightGcd (buildWeights3B p (c : ℤ) nf.summands) : ℤ) ∣ (c : ℤ) := by
      rw [hgcd]
      exact Int.ofNat_dvd.mpr ⟨nf.L_III p, (Nat.div_mul_cancel hL_dvd).symm⟩
    have hprim2 : (c : ℤ) / (weightGcd (buildWeights3B p (c : ℤ) nf.summands) : ℤ) = (nf.L_III p : ℤ) := by
      rw [hgcd]
      have hnat : c / (c / nf.L_III p) = nf.L_III p := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.div_pos (Nat.le_of_dvd hc_pos hL_dvd) hL_pos)
        rw [Nat.div_mul_cancel ⟨nf.L_III p, (Nat.div_mul_cancel hL_dvd).symm⟩, mul_comm,
          Nat.div_mul_cancel hL_dvd]
      exact_mod_cast hnat
    have hprim_eq : thm31PrimitiveWeights p nf =
        (primitiveVec (buildWeights3B p (c : ℤ) nf.summands), (nf.L_III p : ℤ)) := by
      unfold thm31PrimitiveWeights primitiveVec
      rw [hraw]
      exact Prod.ext rfl hprim2
    have hfw_prim : HasFormWeight (primitiveVec (buildWeights3B p (c : ℤ) nf.summands))
        (nf.L_III p : ℤ) (nf.omega2 p) := by
      have hdiv := hfw.div (g := (weightGcd (buildWeights3B p (c : ℤ) nf.summands) : ℤ))
        (by omega) (weightGcd_dvd _) hg_dvd_c
      rwa [hprim2] at hdiv
    rw [hraw, hprim_eq]
    refine ⟨hne, fun t => hfw.diagApply2 t, hg_dvd_c, weightGcd_primitiveVec hne,
      fun t => hfw_prim.diagApply2 t, fun hpos => absurd hpos h12, fun _ => rfl, htypeIII⟩

end PremetStrade

end
