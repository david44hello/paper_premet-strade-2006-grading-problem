/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import PremetStrade.Defs.DividedPower
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PremetStrade.Lane2

/-! ### Basic Ring Properties of Divided-Power Multiplication `dpSeriesMul` -/

lemma mem_dpBoxLe {m : ℕ} {α γ : Fin m → ℕ} :
    α ∈ dpBoxLe γ ↔ ∀ i : Fin m, α i ≤ γ i := by
  unfold dpBoxLe
  simp only [Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]

lemma dpSeriesMul_zero_l {F : Type*} [CommRing F] {m : ℕ} (g : DPSeries F m) :
    dpSeriesMul (0 : DPSeries F m) g = 0 := by
  ext γ; simp [dpSeriesMul]

lemma dpSeriesMul_zero_r {F : Type*} [CommRing F] {m : ℕ} (f : DPSeries F m) :
    dpSeriesMul f (0 : DPSeries F m) = 0 := by
  ext γ; simp [dpSeriesMul]

lemma dpSeriesMul_add_left {F : Type*} [CommRing F] {m : ℕ} (f₁ f₂ g : DPSeries F m) :
    dpSeriesMul (f₁ + f₂) g = dpSeriesMul f₁ g + dpSeriesMul f₂ g := by
  ext γ
  simp only [dpSeriesMul, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => by ring

lemma dpSeriesMul_add_right {F : Type*} [CommRing F] {m : ℕ} (f g₁ g₂ : DPSeries F m) :
    dpSeriesMul f (g₁ + g₂) = dpSeriesMul f g₁ + dpSeriesMul f g₂ := by
  ext γ
  simp only [dpSeriesMul, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => by ring

lemma dpSeriesMul_neg_left {F : Type*} [CommRing F] {m : ℕ} (f g : DPSeries F m) :
    dpSeriesMul (-f) g = -dpSeriesMul f g := by
  ext γ
  simp only [dpSeriesMul, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ => by ring

lemma dpSeriesMul_neg_right {F : Type*} [CommRing F] {m : ℕ} (f g : DPSeries F m) :
    dpSeriesMul f (-g) = -dpSeriesMul f g := by
  ext γ
  simp only [dpSeriesMul, Pi.neg_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun α _ => by ring

lemma dpSeriesMul_sub_left {F : Type*} [CommRing F] {m : ℕ} (f₁ f₂ g : DPSeries F m) :
    dpSeriesMul (f₁ - f₂) g = dpSeriesMul f₁ g - dpSeriesMul f₂ g := by
  rw [sub_eq_add_neg, dpSeriesMul_add_left, dpSeriesMul_neg_left, ← sub_eq_add_neg]

lemma dpSeriesMul_sub_right {F : Type*} [CommRing F] {m : ℕ} (f g₁ g₂ : DPSeries F m) :
    dpSeriesMul f (g₁ - g₂) = dpSeriesMul f g₁ - dpSeriesMul f g₂ := by
  rw [sub_eq_add_neg, dpSeriesMul_add_right, dpSeriesMul_neg_right, ← sub_eq_add_neg]

lemma dpSeriesMul_smul_left {F : Type*} [CommRing F] {m : ℕ} (c : F) (f g : DPSeries F m) :
    dpSeriesMul (fun α => c * f α) g = fun α => c * dpSeriesMul f g α := by
  ext γ
  simp only [dpSeriesMul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by ring

lemma dpSeriesMul_smul_right {F : Type*} [CommRing F] {m : ℕ} (c : F) (f g : DPSeries F m) :
    dpSeriesMul f (fun α => c * g α) = fun α => c * dpSeriesMul f g α := by
  ext γ
  simp only [dpSeriesMul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by ring

lemma dpSeriesMul_sum_left {F : Type*} [CommRing F] {m : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → DPSeries F m) (g : DPSeries F m) :
    dpSeriesMul (∑ i ∈ s, f i) g = ∑ i ∈ s, dpSeriesMul (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dpSeriesMul_zero_l]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dpSeriesMul_add_left, ih]

lemma dpSeriesMul_sum_right {F : Type*} [CommRing F] {m : ℕ} {ι : Type*}
    (s : Finset ι) (f : DPSeries F m) (g : ι → DPSeries F m) :
    dpSeriesMul f (∑ i ∈ s, g i) = ∑ i ∈ s, dpSeriesMul f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dpSeriesMul_zero_r]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, dpSeriesMul_add_right, ih]

lemma dpSeriesMul_one_left {F : Type*} [CommRing F] {m : ℕ} (g : DPSeries F m) :
    dpSeriesMul dpSeriesOne g = g := by
  ext γ
  unfold dpSeriesMul
  rw [Finset.sum_eq_single (0 : Fin m → ℕ)]
  · simp [dpSeriesOne]
  · intro α _ hα0; simp [dpSeriesOne, hα0]
  · intro h0; exact absurd (mem_dpBoxLe.mpr fun _ => Nat.zero_le _) h0

lemma dpSeriesMul_comm {F : Type*} [CommRing F] {m : ℕ} (f g : DPSeries F m) :
    dpSeriesMul f g = dpSeriesMul g f := by
  ext γ
  unfold dpSeriesMul
  refine Finset.sum_bij (fun α _ => fun i => γ i - α i) ?_ ?_ ?_ ?_
  · intro α _; exact mem_dpBoxLe.mpr fun i => Nat.sub_le _ _
  · intro α₁ h₁ α₂ h₂ heq
    rw [mem_dpBoxLe] at h₁ h₂
    ext i
    have hi : γ i - α₁ i = γ i - α₂ i := congrFun heq i
    have := h₁ i; have := h₂ i; omega
  · intro β hβ
    rw [mem_dpBoxLe] at hβ
    refine ⟨fun i => γ i - β i, mem_dpBoxLe.mpr fun i => Nat.sub_le _ _, ?_⟩
    ext i; dsimp only; have := hβ i; omega
  · intro α hα
    rw [mem_dpBoxLe] at hα
    have hsub : (fun i => γ i - (γ i - α i)) = α := by ext i; have := hα i; omega
    rw [hsub, mul_comm (f α) (g _)]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.choose_symm (hα i)]

lemma dpSeriesMul_one_right {F : Type*} [CommRing F] {m : ℕ} (f : DPSeries F m) :
    dpSeriesMul f dpSeriesOne = f := by
  rw [dpSeriesMul_comm, dpSeriesMul_one_left]

lemma dpSeriesMul_assoc {F : Type*} [CommRing F] {m : ℕ} (f g h : DPSeries F m) :
    dpSeriesMul (dpSeriesMul f g) h = dpSeriesMul f (dpSeriesMul g h) := by
  ext γ
  unfold dpSeriesMul
  simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun (p : Σ α : Fin m → ℕ, Fin m → ℕ) _ =>
      (⟨p.2, fun i => p.1 i - p.2 i⟩ : Σ β : Fin m → ℕ, Fin m → ℕ)) ?_ ?_ ?_ ?_
  · intro ⟨α, β⟩ hp
    simp only [Finset.mem_sigma, mem_dpBoxLe] at hp ⊢
    exact ⟨fun i => le_trans (hp.2 i) (hp.1 i), fun i => Nat.sub_le_sub_right (hp.1 i) (β i)⟩
  · intro ⟨α₁, β₁⟩ hp₁ ⟨α₂, β₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, mem_dpBoxLe] at hp₁ hp₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, hsub⟩
    congr 1; ext i
    have hi := congrFun hsub i
    have := hp₁.2 i; have := hp₂.2 i; omega
  · intro ⟨β, δ⟩ hp
    simp only [Finset.mem_sigma, mem_dpBoxLe] at hp
    refine ⟨⟨fun i => β i + δ i, β⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, mem_dpBoxLe]
      exact ⟨fun i => by have := hp.1 i; have := hp.2 i; omega, fun i => Nat.le_add_right _ _⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
      ext i; exact Nat.add_sub_cancel_left (β i) (δ i)
  · intro ⟨α, β⟩ hp
    simp only [Finset.mem_sigma, mem_dpBoxLe] at hp
    have h1 : (fun i => (γ i - β i) - (α i - β i)) = fun i => γ i - α i := by
      ext i; have := hp.1 i; have := hp.2 i; omega
    rw [h1]
    have hprod :
        (∏ i : Fin m, ((α i).choose (β i) : F)) * (∏ i : Fin m, ((γ i).choose (α i) : F)) =
        (∏ i : Fin m, (((γ i - β i).choose (α i - β i) : F))) * (∏ i : Fin m, ((γ i).choose (β i) : F)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have htr' : (γ i).choose (α i) * (α i).choose (β i) =
          (γ i).choose (β i) * (γ i - β i).choose (α i - β i) :=
        Nat.choose_mul (n := γ i) (hp.2 i)
      have hcast : (((α i).choose (β i) * (γ i).choose (α i) : ℕ) : F) =
          (((γ i - β i).choose (α i - β i) * (γ i).choose (β i) : ℕ) : F) := by
        congr 1; rw [Nat.mul_comm, htr', Nat.mul_comm]
      simpa [Nat.cast_mul] using hcast
    calc f β * g (fun i => α i - β i) * (∏ i, ((α i).choose (β i) : F)) *
            h (fun i => γ i - α i) * (∏ i, ((γ i).choose (α i) : F))
        = f β * g (fun i => α i - β i) * h (fun i => γ i - α i) *
            ((∏ i, ((α i).choose (β i) : F)) * (∏ i, ((γ i).choose (α i) : F))) := by ring
      _ = f β * g (fun i => α i - β i) * h (fun i => γ i - α i) *
            ((∏ i, (((γ i - β i).choose (α i - β i) : F))) * (∏ i, ((γ i).choose (β i) : F))) := by
            rw [hprod]
      _ = f β * (g (fun i => α i - β i) * h (fun i => γ i - α i) *
            (∏ i, (((γ i - β i).choose (α i - β i) : F)))) * (∏ i, ((γ i).choose (β i) : F)) := by ring

/-! ### Lucas Truncation Closure & Nilpotent Unit Inversion in `O(m; n)` -/

lemma prime_dvd_choose_add_of_carry {p : ℕ} (hp : Nat.Prime p) :
    ∀ (k a b : ℕ), a < p ^ k → b < p ^ k → p ^ k ≤ a + b → p ∣ (a + b).choose a := by
  intro k
  induction k with
  | zero => intro a b ha hb hsum; simp at ha hb hsum; omega
  | succ k ih =>
    intro a b ha hb hsum
    have : Fact p.Prime := ⟨hp⟩
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := a + b) (k := a) (p := p)
    have hdiv_iff : p ∣ (a + b).choose a ↔ (a + b).choose a % p = 0 :=
      Nat.dvd_iff_mod_eq_zero
    rw [hdiv_iff]
    have hmod_eq : (a + b).choose a % p =
        (((a + b) / p).choose (a / p) * ((a + b) % p).choose (a % p)) % p := by
      rw [Nat.mul_comm]
      exact hluc
    rw [hmod_eq, ← Nat.dvd_iff_mod_eq_zero]
    have hppos : 0 < p := hp.pos
    have ha_div : a / p < p ^ k := (Nat.div_lt_iff_lt_mul hppos).mpr (by simpa [pow_succ] using ha)
    have hb_div : b / p < p ^ k := (Nat.div_lt_iff_lt_mul hppos).mpr (by simpa [pow_succ] using hb)
    by_cases hcarry : p ≤ a % p + b % p
    · apply dvd_mul_of_dvd_right
      have hlt : (a + b) % p < a % p := by
        have hm1 : a % p < p := Nat.mod_lt a hppos
        have hm2 : b % p < p := Nat.mod_lt b hppos
        have heq : (a + b) % p = a % p + b % p - p := by
          rw [Nat.add_mod]
          have hsub : a % p + b % p = (a % p + b % p - p) + p := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      exact dvd_zero p
    · apply dvd_mul_of_dvd_left
      have hdiv_sum : (a + b) / p = a / p + b / p := by
        have hda := Nat.div_add_mod a p
        have hdb := Nat.div_add_mod b p
        have hdab := Nat.div_add_mod (a + b) p
        have hmod : (a + b) % p = a % p + b % p := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega)]
        have hmul : p * ((a + b) / p) = p * (a / p + b / p) := by
          rw [mul_add]; omega
        exact Nat.eq_of_mul_eq_mul_left hppos hmul
      have hge : p ^ k ≤ a / p + b / p := by
        have hdab := Nat.div_add_mod (a + b) p
        have hm : (a + b) % p < p := Nat.mod_lt _ hppos
        rw [pow_succ'] at hsum
        rw [← hdiv_sum]
        by_contra hlt
        have hle : (a + b) / p + 1 ≤ p ^ k := by omega
        have hmul : p * ((a + b) / p + 1) ≤ p * p ^ k := Nat.mul_le_mul_left p hle
        rw [mul_add, mul_one] at hmul
        omega
      rw [hdiv_sum]
      exact ih (a / p) (b / p) ha_div hb_div hge

lemma dpSeriesMul_isTruncated {F : Type*} [CommRing F] {p m : ℕ} [CharP F p] (hp : Nat.Prime p)
    {n : Fin m → ℕ} {f g : DPSeries F m} (hf : IsTruncated p n f) (hg : IsTruncated p n g) :
    IsTruncated p n (dpSeriesMul f g) := by
  intro γ hne i
  by_contra hge
  push Not at hge
  apply hne
  unfold dpSeriesMul
  apply Finset.sum_eq_zero
  intro α hα
  by_cases hfα : f α = 0
  · simp [hfα]
  · by_cases hgα : g (fun j => γ j - α j) = 0
    · simp [hgα]
    · have ha : α i < p ^ n i := hf α hfα i
      have hb : γ i - α i < p ^ n i := hg (fun j => γ j - α j) hgα i
      have hle : α i ≤ γ i := mem_dpBoxLe.mp hα i
      have hsum : α i + (γ i - α i) = γ i := Nat.add_sub_of_le hle
      have hdvd : p ∣ (γ i).choose (α i) := by
        rw [← hsum]
        exact prime_dvd_choose_add_of_carry hp (n i) (α i) (γ i - α i) ha hb (hsum.symm ▸ hge)
      have hzero : (((γ i).choose (α i) : ℕ) : F) = 0 := (CharP.cast_eq_zero_iff F p _).mpr hdvd
      have hprod0 : (∏ j : Fin m, ((γ j).choose (α j) : F)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hzero
      rw [hprod0, mul_zero]

lemma dpSeriesMul_inFiltration {F : Type*} [CommRing F] {m : ℕ} {k l : ℕ}
    {f g : DPSeries F m} (hf : InFiltration k f) (hg : InFiltration l g) :
    InFiltration (k + l) (dpSeriesMul f g) := by
  intro γ hlt
  unfold dpSeriesMul
  apply Finset.sum_eq_zero
  intro α hα
  have hle := mem_dpBoxLe.mp hα
  have hdeg : dpTotalDeg α + dpTotalDeg (fun i => γ i - α i) = dpTotalDeg γ := by
    unfold dpTotalDeg
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Nat.add_sub_of_le (hle i)
  by_cases h1 : dpTotalDeg α < k
  · simp [hf α h1]
  · have h2 : dpTotalDeg (fun i => γ i - α i) < l := by omega
    simp [hg _ h2]

lemma isTruncated_inFiltration_gt_maxDeg {F : Type*} [Zero F] {p m : ℕ} {n : Fin m → ℕ}
    {f : DPSeries F m} (htr : IsTruncated p n f) (hfil : InFiltration (dpMaxDeg p n + 1) f) :
    f = 0 := by
  ext α
  by_cases h0 : f α = 0
  · exact h0
  · exfalso
    have hbox := htr α h0
    have hle : dpTotalDeg α ≤ dpMaxDeg p n := by
      unfold dpTotalDeg dpMaxDeg dpTopIndex
      exact Finset.sum_le_sum fun i _ => by have := hbox i; omega
    exact h0 (hfil α (by omega))

/-- Power `f^k` under `dpSeriesMul`. -/
def dpSeriesPow {F : Type*} [CommRing F] {m : ℕ} (f : DPSeries F m) : ℕ → DPSeries F m
  | 0 => dpSeriesOne
  | k + 1 => dpSeriesMul (dpSeriesPow f k) f

lemma dpSeriesPow_isTruncated {F : Type*} [CommRing F] {p m : ℕ} [CharP F p] (hp : Nat.Prime p)
    {n : Fin m → ℕ} (_hn : ∀ i, 0 < n i) {f : DPSeries F m} (hf : IsTruncated p n f) (k : ℕ) :
    IsTruncated p n (dpSeriesPow f k) := by
  induction k with
  | zero =>
    intro α hne i
    have hα : α = 0 := by by_contra h; exact hne (by simp [dpSeriesPow, dpSeriesOne, h])
    rw [hα]; exact pow_pos hp.pos (n i)
  | succ k ih => exact dpSeriesMul_isTruncated hp ih hf

lemma dpSeriesPow_inFiltration {F : Type*} [CommRing F] {m : ℕ} {f : DPSeries F m}
    (hf : InMaxIdeal f) (k : ℕ) : InFiltration k (dpSeriesPow f k) := by
  induction k with
  | zero => intro α h; omega
  | succ k ih => exact dpSeriesMul_inFiltration ih hf

/-- Every `f ∈ O(m; n)` with invertible constant term `f 0` has an inverse in `O(m; n)`. -/
lemma dpSeries_unit_inv {F : Type*} [Field F] {p m : ℕ} [CharP F p] (hp : Nat.Prime p)
    {n : Fin m → ℕ} (hn : ∀ i, 0 < n i) {f : DPSeries F m}
    (hf : IsTruncated p n f) (hu : IsUnit (f 0)) :
    ∃ g : DPSeries F m, IsTruncated p n g ∧ dpSeriesMul f g = dpSeriesOne := by
  have hc0 : f 0 ≠ 0 := hu.ne_zero
  let c := f 0
  let u : DPSeries F m := fun α => -(c⁻¹) * (f α - c * dpSeriesOne α)
  have hu_max : InMaxIdeal u := by
    intro α hlt
    have hα0 : α = 0 := by
      ext i; unfold dpTotalDeg at hlt
      have hle : α i ≤ ∑ j : Fin m, α j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have h0 : α i = 0 := by omega
      exact h0
    subst hα0; simp [u, c, dpSeriesOne]
  have hu_tr : IsTruncated p n u := by
    intro α hne i
    by_cases hα0 : α = 0
    · rw [hα0]; exact pow_pos hp.pos (n i)
    · apply hf α
      intro h0; exact hne (by simp [u, dpSeriesOne, hα0, h0])
  have hf_eq : f = fun α => c * (dpSeriesOne α - u α) := by
    ext α
    dsimp only [u]
    calc f α = c * dpSeriesOne α + (c * c⁻¹) * (f α - c * dpSeriesOne α) := by
            rw [mul_inv_cancel₀ hc0]; ring
      _ = c * (dpSeriesOne α - -c⁻¹ * (f α - c * dpSeriesOne α)) := by ring
  set N := dpMaxDeg p n
  let g : DPSeries F m := fun α => c⁻¹ * (∑ k ∈ Finset.range (N + 1), dpSeriesPow u k) α
  have hg_tr : IsTruncated p n g := by
    intro α hne i
    have hsum_ne : (∑ k ∈ Finset.range (N + 1), dpSeriesPow u k) α ≠ 0 :=
      fun h0 => hne (by simp only [g, h0, mul_zero])
    have hex : ∃ k ∈ Finset.range (N + 1), dpSeriesPow u k α ≠ 0 := by
      by_contra hall; push Not at hall
      exact hsum_ne (by simp [Finset.sum_apply, Finset.sum_eq_zero hall])
    rcases hex with ⟨k, _, hk⟩
    exact dpSeriesPow_isTruncated hp hn hu_tr k α hk i
  refine ⟨g, hg_tr, ?_⟩
  have hnil : dpSeriesPow u (N + 1) = 0 :=
    isTruncated_inFiltration_gt_maxDeg (dpSeriesPow_isTruncated hp hn hu_tr (N + 1))
      (dpSeriesPow_inFiltration hu_max (N + 1))
  have htel : dpSeriesMul (dpSeriesOne - u) (∑ k ∈ Finset.range (N + 1), dpSeriesPow u k) = dpSeriesOne := by
    rw [dpSeriesMul_sub_left, dpSeriesMul_one_left, dpSeriesMul_sum_right]
    have hshift : (∑ k ∈ Finset.range (N + 1), dpSeriesMul u (dpSeriesPow u k)) =
        ∑ k ∈ Finset.range (N + 1), dpSeriesPow u (k + 1) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [dpSeriesMul_comm]; rfl
    rw [hshift]
    have hsum1 : ∑ k ∈ Finset.range (N + 1), dpSeriesPow u k =
        dpSeriesOne + ∑ k ∈ Finset.range N, dpSeriesPow u (k + 1) := by
      rw [Finset.sum_range_succ', add_comm]; rfl
    have hsum2 : ∑ k ∈ Finset.range (N + 1), dpSeriesPow u (k + 1) =
        (∑ k ∈ Finset.range N, dpSeriesPow u (k + 1)) + dpSeriesPow u (N + 1) :=
      Finset.sum_range_succ _ N
    rw [hsum1, hsum2, hnil, add_zero, add_sub_cancel_right]
  have hmul : dpSeriesMul f g =
      fun α => (c * c⁻¹) * dpSeriesMul (dpSeriesOne - u) (∑ k ∈ Finset.range (N + 1), dpSeriesPow u k) α := by
    have hsub : (fun α => dpSeriesOne α - u α) = dpSeriesOne - u := rfl
    rw [hf_eq, dpSeriesMul_smul_left, dpSeriesMul_smul_right, hsub]
    ext α; ring
  rw [hmul, htel, mul_inv_cancel₀ hc0]
  ext α; simp

/-! ### Special Partial Derivations `dpPartial` and Leibniz Rules -/

lemma dpPartial_zero {F : Type*} [Zero F] {m : ℕ} (j : Fin m) :
    dpPartial j (0 : DPSeries F m) = 0 := rfl

lemma dpPartial_add {F : Type*} [Add F] {m : ℕ} (j : Fin m) (f g : DPSeries F m) :
    dpPartial j (f + g) = dpPartial j f + dpPartial j g := rfl

lemma dpPartial_sub {F : Type*} [Sub F] {m : ℕ} (j : Fin m) (f g : DPSeries F m) :
    dpPartial j (f - g) = dpPartial j f - dpPartial j g := rfl

lemma dpPartial_smul {F : Type*} [Mul F] {m : ℕ} (j : Fin m) (c : F) (f : DPSeries F m) :
    dpPartial j (fun α => c * f α) = fun α => c * dpPartial j f α := rfl

lemma dpPartial_sum {F : Type*} [AddCommMonoid F] {m : ℕ} {ι : Type*}
    (j : Fin m) (s : Finset ι) (f : ι → DPSeries F m) :
    dpPartial j (∑ i ∈ s, f i) = ∑ i ∈ s, dpPartial j (f i) := by
  ext α; simp [dpPartial]

lemma dpPartial_comm {F : Type*} {m : ℕ} (i j : Fin m) (f : DPSeries F m) :
    dpPartial i (dpPartial j f) = dpPartial j (dpPartial i f) := by
  ext α
  unfold dpPartial
  by_cases hij : i = j
  · subst hij; rfl
  · congr 1; ext k
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [Ne.symm hij]
      · simp [hki, hkj]

lemma dpPartial_isTruncated {F : Type*} [Zero F] {p m : ℕ} {n : Fin m → ℕ}
    (j : Fin m) {f : DPSeries F m} (hf : IsTruncated p n f) :
    IsTruncated p n (dpPartial j f) := by
  intro α hne i
  have h1 := hf (Function.update α j (α j + 1)) hne i
  by_cases hij : i = j
  · subst hij; simp at h1; omega
  · simpa [hij] using h1

lemma dpPartial_mul {F : Type*} [CommRing F] {m : ℕ} (j : Fin m) (f g : DPSeries F m) :
    dpPartial j (dpSeriesMul f g) = dpSeriesMul (dpPartial j f) g + dpSeriesMul f (dpPartial j g) := by
  ext γ
  set γ' := Function.update γ j (γ j + 1)
  have hsplit : ∀ α ∈ dpBoxLe γ',
      f α * g (fun i => γ' i - α i) * (∏ i : Fin m, ((γ' i).choose (α i) : F)) =
      (if 1 ≤ α j then
        f α * g (fun i => γ' i - α i) *
          ((∏ i ∈ Finset.univ.erase j, ((γ i).choose (α i) : F)) * ((γ j).choose (α j - 1) : F))
       else 0) +
      (if α j ≤ γ j then
        f α * g (fun i => γ' i - α i) *
          ((∏ i ∈ Finset.univ.erase j, ((γ i).choose (α i) : F)) * ((γ j).choose (α j) : F))
       else 0) := by
    intro α hα
    have hprod : (∏ i : Fin m, ((γ' i).choose (α i) : F)) =
        (∏ i ∈ Finset.univ.erase j, ((γ i).choose (α i) : F)) * ((γ j + 1).choose (α j) : F) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        simp [γ', hij]
      · simp [γ']
    rw [hprod]
    have hle : α j ≤ γ j + 1 := by have := mem_dpBoxLe.mp hα j; simpa [γ'] using this
    cases hαj : α j with
    | zero =>
      have h0 : ¬(1 ≤ 0) := by omega
      simp only [h0, ↓reduceIte, Nat.zero_le, Nat.choose_zero_right, Nat.cast_one, zero_add]
    | succ a =>
      have h1 : 1 ≤ a + 1 := by omega
      simp only [h1, ↓reduceIte, Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_cancel]
      by_cases hale : a + 1 ≤ γ j
      · simp only [hale, ↓reduceIte]; ring
      · simp only [hale, ↓reduceIte, add_zero,
          show Nat.choose (γ j) (a + 1) = 0 from Nat.choose_eq_zero_of_lt (by omega),
          Nat.cast_zero, add_zero]
  show dpSeriesMul f g γ' = dpSeriesMul (dpPartial j f) g γ + dpSeriesMul f (dpPartial j g) γ
  unfold dpSeriesMul
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  · -- First sum: α with 1 ≤ α j bijects with β = update α j (α j - 1) ∈ dpBoxLe γ
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun α _ => Function.update α j (α j - 1)) ?_ ?_ ?_ ?_
    · intro α hα
      rw [Finset.mem_filter, mem_dpBoxLe] at hα
      apply mem_dpBoxLe.mpr; intro i
      by_cases hij : i = j
      · subst hij; have := hα.1 i; simp [γ'] at this ⊢; omega
      · have := hα.1 i; simpa [γ', hij] using this
    · intro α₁ h₁ α₂ h₂ heq
      rw [Finset.mem_filter] at h₁ h₂
      ext i
      have hi := congrFun heq i
      by_cases hij : i = j
      · subst hij; simp at hi; have := h₁.2; have := h₂.2; omega
      · simpa [hij] using hi
    · intro β hβ
      rw [mem_dpBoxLe] at hβ
      refine ⟨Function.update β j (β j + 1), ?_, ?_⟩
      · rw [Finset.mem_filter, mem_dpBoxLe]
        refine ⟨fun i => ?_, by simp⟩
        by_cases hij : i = j
        · subst hij; simp only [γ', Function.update_self]; exact Nat.add_le_add_right (hβ i) 1
        · simpa [γ', hij] using hβ i
      · ext i; by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
    · intro α hα
      rw [Finset.mem_filter, mem_dpBoxLe] at hα
      have hupd : Function.update (Function.update α j (α j - 1)) j (Function.update α j (α j - 1) j + 1) = α := by
        ext i; by_cases hij : i = j
        · subst hij; simp; have := hα.2; omega
        · simp [hij]
      have hsub : (fun i => γ' i - α i) = fun i => γ i - Function.update α j (α j - 1) i := by
        ext i; by_cases hij : i = j
        · subst hij; simp [γ']; have := hα.2; omega
        · simp [γ', hij]
      have hprod : (∏ i ∈ Finset.univ.erase j, ((γ i).choose (α i) : F)) * ((γ j).choose (α j - 1) : F) =
          ∏ i : Fin m, ((γ i).choose (Function.update α j (α j - 1) i) : F) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
        congr 1
        · simp only [Function.update_self]
        · refine Finset.prod_congr rfl fun i hi => ?_
          have hij : i ≠ j := (Finset.mem_erase.mp hi).1
          simp [hij]
      simp only [dpPartial, hupd, hsub, hprod]
  · -- Second sum: α with α j ≤ γ j is literally dpBoxLe γ
    rw [← Finset.sum_filter]
    have hfilt : (dpBoxLe γ').filter (fun α => α j ≤ γ j) = dpBoxLe γ := by
      ext α; simp only [Finset.mem_filter, mem_dpBoxLe]; constructor
      · intro ⟨h1, h2⟩ i
        by_cases hij : i = j
        · subst hij; exact h2
        · simpa [γ', hij] using h1 i
      · intro h
        refine ⟨fun i => ?_, h j⟩
        by_cases hij : i = j
        · subst hij; simp [γ']; exact Nat.le_succ_of_le (h i)
        · simpa [γ', hij] using h i
    rw [hfilt]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [mem_dpBoxLe] at hα
    have hsub : (fun i => γ' i - α i) = Function.update (fun i => γ i - α i) j ((γ j - α j) + 1) := by
      ext i; by_cases hij : i = j
      · subst hij; simp [γ']; have := hα i; omega
      · simp [γ', hij]
    have hprod : (∏ i ∈ Finset.univ.erase j, ((γ i).choose (α i) : F)) * ((γ j).choose (α j) : F) =
        ∏ i : Fin m, ((γ i).choose (α i) : F) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
    change f α * g (fun i => γ' i - α i) * _ = f α * dpPartial j g (fun i => γ i - α i) * _
    rw [hprod]
    unfold dpPartial
    rw [← hsub]

lemma dpDerivApply_mul {F : Type*} [CommRing F] {m : ℕ} (D : DPDeriv F m) (f g : DPSeries F m) :
    dpDerivApply D (dpSeriesMul f g) =
      dpSeriesMul (dpDerivApply D f) g + dpSeriesMul f (dpDerivApply D g) := by
  unfold dpDerivApply
  simp_rw [dpPartial_mul, dpSeriesMul_add_right, Finset.sum_add_distrib, dpSeriesMul_sum_left,
    dpSeriesMul_sum_right]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => (dpSeriesMul_assoc (D j) (dpPartial j f) g).symm
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [← dpSeriesMul_assoc, dpSeriesMul_comm (D j) f, dpSeriesMul_assoc]

lemma dpDerivApply_bracket {F : Type*} [CommRing F] {m : ℕ} (D₁ D₂ : DPDeriv F m) (f : DPSeries F m) :
    dpDerivApply (dpDerivBracket D₁ D₂) f =
      dpDerivApply D₁ (dpDerivApply D₂ f) - dpDerivApply D₂ (dpDerivApply D₁ f) := by
  unfold dpDerivBracket dpDerivApply
  simp_rw [dpPartial_sum, dpSeriesMul_sum_right, dpPartial_mul, dpSeriesMul_add_right,
    dpSeriesMul_sub_left, Finset.sum_add_distrib, Finset.sum_sub_distrib, dpSeriesMul_sum_left]
  have h1 : (∑ i : Fin m, ∑ j : Fin m, dpSeriesMul (D₁ i) (dpSeriesMul (dpPartial i (D₂ j)) (dpPartial j f))) =
      ∑ j : Fin m, ∑ i : Fin m, dpSeriesMul (dpSeriesMul (D₁ i) (dpPartial i (D₂ j))) (dpPartial j f) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      (dpSeriesMul_assoc _ _ _).symm
  have h2 : (∑ i : Fin m, ∑ j : Fin m, dpSeriesMul (D₂ i) (dpSeriesMul (dpPartial i (D₁ j)) (dpPartial j f))) =
      ∑ j : Fin m, ∑ i : Fin m, dpSeriesMul (dpSeriesMul (D₂ i) (dpPartial i (D₁ j))) (dpPartial j f) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      (dpSeriesMul_assoc _ _ _).symm
  have hsym : (∑ i : Fin m, ∑ j : Fin m, dpSeriesMul (D₁ i) (dpSeriesMul (D₂ j) (dpPartial i (dpPartial j f)))) =
      ∑ i : Fin m, ∑ j : Fin m, dpSeriesMul (D₂ i) (dpSeriesMul (D₁ j) (dpPartial i (dpPartial j f))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← dpSeriesMul_assoc, ← dpSeriesMul_assoc, dpSeriesMul_comm (D₁ j) (D₂ i), dpPartial_comm j i]
  rw [h1, h2, hsym, add_sub_add_right_eq_sub]

/-- Contact Lie-derivative scaling formula: `L_D(f η) = D(f) η + f L_D(η)`. -/
lemma dpLieDeriv1_smul {F : Type*} [CommRing F] {m : ℕ}
    (D : DPDeriv F m) (f : DPSeries F m) (η : Omega1 F m) :
    dpLieDeriv1 D (fun j => dpSeriesMul f (η j)) =
      fun j => dpSeriesMul (dpDerivApply D f) (η j) + dpSeriesMul f (dpLieDeriv1 D η j) := by
  ext j α
  unfold dpLieDeriv1 extD0 dpInterior1 dpInterior2 extD1 dpDerivApply
  have hi1 : (∑ k : Fin m, dpSeriesMul (D k) (dpSeriesMul f (η k))) =
      dpSeriesMul f (∑ k : Fin m, dpSeriesMul (D k) (η k)) := by
    rw [dpSeriesMul_sum_right]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← dpSeriesMul_assoc, dpSeriesMul_comm (D k) f, dpSeriesMul_assoc]
  rw [hi1, dpPartial_mul]
  have hterm2 : (∑ i : Fin m, dpSeriesMul (D i)
      (dpPartial i (dpSeriesMul f (η j)) - dpPartial j (dpSeriesMul f (η i)))) =
      dpSeriesMul (∑ i : Fin m, dpSeriesMul (D i) (dpPartial i f)) (η j) -
      dpSeriesMul (dpPartial j f) (∑ i : Fin m, dpSeriesMul (D i) (η i)) +
      dpSeriesMul f (∑ i : Fin m, dpSeriesMul (D i) (dpPartial i (η j) - dpPartial j (η i))) := by
    simp_rw [dpPartial_mul, dpSeriesMul_sub_right, dpSeriesMul_add_right, dpSeriesMul_sum_left,
      dpSeriesMul_sum_right, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have ha : (∑ i : Fin m, dpSeriesMul (D i) (dpSeriesMul (dpPartial i f) (η j))) =
        ∑ i : Fin m, dpSeriesMul (dpSeriesMul (D i) (dpPartial i f)) (η j) :=
      Finset.sum_congr rfl fun i _ => (dpSeriesMul_assoc _ _ _).symm
    have hb : (∑ i : Fin m, dpSeriesMul (D i) (dpSeriesMul (dpPartial j f) (η i))) =
        ∑ i : Fin m, dpSeriesMul (dpPartial j f) (dpSeriesMul (D i) (η i)) :=
      Finset.sum_congr rfl fun i _ => by rw [← dpSeriesMul_assoc, dpSeriesMul_comm (D i), dpSeriesMul_assoc]
    have hc : (∑ i : Fin m, dpSeriesMul (D i) (dpSeriesMul f (dpPartial i (η j)))) =
        ∑ i : Fin m, dpSeriesMul f (dpSeriesMul (D i) (dpPartial i (η j))) :=
      Finset.sum_congr rfl fun i _ => by rw [← dpSeriesMul_assoc, dpSeriesMul_comm (D i), dpSeriesMul_assoc]
    have hd : (∑ i : Fin m, dpSeriesMul (D i) (dpSeriesMul f (dpPartial j (η i)))) =
        ∑ i : Fin m, dpSeriesMul f (dpSeriesMul (D i) (dpPartial j (η i))) :=
      Finset.sum_congr rfl fun i _ => by rw [← dpSeriesMul_assoc, dpSeriesMul_comm (D i), dpSeriesMul_assoc]
    have hcd : (∑ i : Fin m, dpSeriesMul f (dpSeriesMul (D i) (dpPartial i (η j)) - dpSeriesMul (D i) (dpPartial j (η i)))) =
        (∑ i : Fin m, dpSeriesMul f (dpSeriesMul (D i) (dpPartial i (η j)))) -
        (∑ i : Fin m, dpSeriesMul f (dpSeriesMul (D i) (dpPartial j (η i)))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => dpSeriesMul_sub_right _ _ _
    rw [ha, hb, hc, hd, hcd]
    ext β; simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [hterm2, dpSeriesMul_add_right]
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- Cartan's magic formula `L_D ω = d(ι_D ω)` for closed alternating `2`-forms `ω`. -/
lemma dpLieDeriv2_eq_extD1_interior2 {F : Type*} [CommRing F] {m : ℕ}
    (D : DPDeriv F m) {ω : Omega2 F m} (halt : IsAltOmega2 ω) (hcl : IsClosed2 ω) :
    dpLieDeriv2 D ω = extD1 (dpInterior2 D ω) := by
  ext i j α
  unfold dpLieDeriv2 extD1 dpInterior2 dpDerivApply
  simp_rw [dpPartial_sum, dpPartial_mul, Finset.sum_add_distrib]
  have h1 : (∑ k : Fin m, dpSeriesMul (dpPartial i (D k)) (ω k j)) =
      ∑ k : Fin m, dpSeriesMul (ω k j) (dpPartial i (D k)) :=
    Finset.sum_congr rfl fun k _ => dpSeriesMul_comm _ _
  have h2 : -(∑ k : Fin m, dpSeriesMul (dpPartial j (D k)) (ω k i)) =
      ∑ k : Fin m, dpSeriesMul (ω i k) (dpPartial j (D k)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [halt.2 i k, dpSeriesMul_neg_right, neg_neg, dpSeriesMul_comm]
  have h3 : (∑ k : Fin m, dpSeriesMul (D k) (dpPartial i (ω k j))) -
      (∑ k : Fin m, dpSeriesMul (D k) (dpPartial j (ω k i))) =
      ∑ k : Fin m, dpSeriesMul (D k) (dpPartial k (ω i j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← dpSeriesMul_sub_right]
    congr 1
    have hcl_k := hcl i j k
    have hki : ω k i = -ω i k := halt.2 i k
    have hkj : ω k j = -ω j k := halt.2 j k
    rw [hki, hkj]
    ext β
    have hβ := congrFun hcl_k β
    simp only [dpPartial, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hβ ⊢
    calc -ω j k (Function.update β i (β i + 1)) - -ω i k (Function.update β j (β j + 1))
        = -(ω j k (Function.update β i (β i + 1)) - ω i k (Function.update β j (β j + 1))) := by ring
      _ = ω i j (Function.update β k (β k + 1)) := by
          have := eq_neg_of_add_eq_zero_left hβ; rw [this, neg_neg]
  have hgoal :
      ((∑ k, dpSeriesMul (D k) (dpPartial k (ω i j))) +
        (∑ k, dpSeriesMul (ω k j) (dpPartial i (D k))) +
        (∑ k, dpSeriesMul (ω i k) (dpPartial j (D k)))) =
      ((∑ k, dpSeriesMul (dpPartial i (D k)) (ω k j)) + (∑ k, dpSeriesMul (D k) (dpPartial i (ω k j)))) -
      ((∑ k, dpSeriesMul (dpPartial j (D k)) (ω k i)) + (∑ k, dpSeriesMul (D k) (dpPartial j (ω k i)))) := by
    rw [h1, ← h3, ← h2]
    ext β; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]; ring
  exact congrFun hgoal α

lemma extD1_extD0 {F : Type*} [CommRing F] {m : ℕ} (f : DPSeries F m) :
    extD1 (extD0 f) = 0 := by
  ext i j α
  simp only [extD1, extD0, dpPartial_comm i j f, sub_self, Pi.zero_apply]

end PremetStrade.Lane2

end
