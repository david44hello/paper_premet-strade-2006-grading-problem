/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import PremetStrade.Defs.DividedPower
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PremetStrade

/-! ### Box Enumeration and Multi-Index Helpers -/

lemma mem_dpBoxLe {m : ℕ} {α γ : Fin m → ℕ} :
    α ∈ dpBoxLe γ ↔ ∀ i : Fin m, α i ≤ γ i := by
  simp [dpBoxLe, Fintype.mem_piFinset, Finset.mem_range]

lemma mem_dpBoxDeg {m d : ℕ} {α : Fin m → ℕ} :
    α ∈ dpBoxDeg m d ↔ dpTotalDeg α ≤ d := by
  simp only [dpBoxDeg, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff,
    and_iff_right_iff_imp]
  intro h i
  exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) h

lemma mem_boxList : ∀ {m : ℕ} {α γ : Fin m → ℕ}, α ∈ boxList γ ↔ ∀ i : Fin m, α i ≤ γ i
  | 0, α, γ => by
    simp only [boxList, List.mem_singleton]
    exact ⟨fun h i => Fin.elim0 i, fun _ => funext fun i => Fin.elim0 i⟩
  | m + 1, α, γ => by
    simp only [boxList, List.mem_flatMap, List.mem_range, List.mem_map, Nat.lt_succ_iff]
    constructor
    · rintro ⟨a, ha, rest, hrest, rfl⟩ i
      refine Fin.cases ?_ ?_ i
      · simpa using ha
      · intro j
        simpa using (mem_boxList.mp hrest) j
    · intro h
      refine ⟨α 0, h 0, fun i => α i.succ, mem_boxList.mpr (fun i => h i.succ), ?_⟩
      funext i
      refine Fin.cases rfl (fun _ => rfl) i

lemma nodup_boxList : ∀ {m : ℕ} (γ : Fin m → ℕ), (boxList γ).Nodup
  | 0, _ => List.nodup_singleton _
  | m + 1, γ => by
    unfold boxList
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro a _
      exact (nodup_boxList _).map (fun r₁ r₂ h => by
        funext j
        have := congrFun h j.succ
        simpa using this)
    · refine (List.nodup_range).pairwise_of_forall_ne ?_
      intro a _ b _ hab α hαa hαb
      rw [List.mem_map] at hαa hαb
      rcases hαa with ⟨r₁, _, rfl⟩
      rcases hαb with ⟨r₂, _, h₂⟩
      have h0 := congrFun h₂ 0
      simp only [Fin.cons_zero] at h0
      exact hab h0.symm

lemma dpTotalDeg_zero {m : ℕ} : dpTotalDeg (0 : Fin m → ℕ) = 0 := by
  simp [dpTotalDeg]

lemma dpTotalDeg_eq_zero_iff {m : ℕ} {α : Fin m → ℕ} : dpTotalDeg α = 0 ↔ α = 0 := by
  simp [dpTotalDeg, Finset.sum_eq_zero_iff, funext_iff]

lemma dpTotalDeg_add {m : ℕ} (α β : Fin m → ℕ) :
    dpTotalDeg (fun i => α i + β i) = dpTotalDeg α + dpTotalDeg β := by
  simp [dpTotalDeg, Finset.sum_add_distrib]

lemma dpTotalDeg_unitVec {m : ℕ} (j : Fin m) : dpTotalDeg (dpUnitVec j) = 1 := by
  unfold dpTotalDeg dpUnitVec
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Function.update_of_ne hi]
  · intro h; exact (h (Finset.mem_univ j)).elim

lemma dpTotalDeg_pureVec {m : ℕ} (j : Fin m) (r : ℕ) : dpTotalDeg (dpPureVec j r) = r := by
  unfold dpTotalDeg dpPureVec
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Function.update_of_ne hi]
  · intro h; exact (h (Finset.mem_univ j)).elim

lemma inMaxIdeal_iff {F : Type*} [Zero F] {m : ℕ} {f : DPSeries F m} :
    InMaxIdeal f ↔ f 0 = 0 := by
  constructor
  · intro h; exact h 0 (by simp [dpTotalDeg])
  · intro h α hα
    have h0 : dpTotalDeg α = 0 := Nat.lt_one_iff.mp hα
    rw [dpTotalDeg_eq_zero_iff.mp h0]
    exact h

/-! ### Divided-Power Multiplication Laws (`dpSeriesMul`) -/

lemma dpSeriesMul_zero_left {F : Type*} [CommRing F] {m : ℕ} (g : DPSeries F m) :
    dpSeriesMul 0 g = 0 := by
  funext γ; simp [dpSeriesMul]

lemma dpSeriesMul_zero_right {F : Type*} [CommRing F] {m : ℕ} (f : DPSeries F m) :
    dpSeriesMul f 0 = 0 := by
  funext γ; simp [dpSeriesMul]

lemma dpSeriesMul_add_left {F : Type*} [CommRing F] {m : ℕ} (f₁ f₂ g : DPSeries F m) :
    dpSeriesMul (f₁ + f₂) g = dpSeriesMul f₁ g + dpSeriesMul f₂ g := by
  funext γ
  simp only [dpSeriesMul, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dpSeriesMul_add_right {F : Type*} [CommRing F] {m : ℕ} (f g₁ g₂ : DPSeries F m) :
    dpSeriesMul f (g₁ + g₂) = dpSeriesMul f g₁ + dpSeriesMul f g₂ := by
  funext γ
  simp only [dpSeriesMul, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma dpSeriesMul_neg_left {F : Type*} [CommRing F] {m : ℕ} (f g : DPSeries F m) :
    dpSeriesMul (-f) g = -dpSeriesMul f g := by
  funext γ
  simp [dpSeriesMul, Finset.sum_neg_distrib]

lemma dpSeriesMul_neg_right {F : Type*} [CommRing F] {m : ℕ} (f g : DPSeries F m) :
    dpSeriesMul f (-g) = -dpSeriesMul f g := by
  funext γ
  simp [dpSeriesMul, Finset.sum_neg_distrib]

lemma dpSeriesMul_sub_left {F : Type*} [CommRing F] {m : ℕ} (f₁ f₂ g : DPSeries F m) :
    dpSeriesMul (f₁ - f₂) g = dpSeriesMul f₁ g - dpSeriesMul f₂ g := by
  rw [sub_eq_add_neg, dpSeriesMul_add_left, dpSeriesMul_neg_left, sub_eq_add_neg]

lemma dpSeriesMul_sub_right {F : Type*} [CommRing F] {m : ℕ} (f g₁ g₂ : DPSeries F m) :
    dpSeriesMul f (g₁ - g₂) = dpSeriesMul f g₁ - dpSeriesMul f g₂ := by
  rw [sub_eq_add_neg, dpSeriesMul_add_right, dpSeriesMul_neg_right, sub_eq_add_neg]

lemma dpSeriesMul_smul_left {F : Type*} [CommRing F] {m : ℕ} (c : F) (f g : DPSeries F m) :
    dpSeriesMul (fun α => c * f α) g = fun γ => c * dpSeriesMul f g γ := by
  funext γ
  simp only [dpSeriesMul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

lemma dpSeriesMul_smul_right {F : Type*} [CommRing F] {m : ℕ} (c : F) (f g : DPSeries F m) :
    dpSeriesMul f (fun α => c * g α) = fun γ => c * dpSeriesMul f g γ := by
  funext γ
  simp only [dpSeriesMul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

lemma dpSeriesMul_sum_left {F : Type*} [CommRing F] {m : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → DPSeries F m) (g : DPSeries F m) :
    dpSeriesMul (∑ i ∈ s, f i) g = ∑ i ∈ s, dpSeriesMul (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dpSeriesMul_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, dpSeriesMul_add_left, ih, Finset.sum_insert ha]

lemma dpSeriesMul_sum_right {F : Type*} [CommRing F] {m : ℕ} {ι : Type*}
    (s : Finset ι) (f : DPSeries F m) (g : ι → DPSeries F m) :
    dpSeriesMul f (∑ i ∈ s, g i) = ∑ i ∈ s, dpSeriesMul f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dpSeriesMul_zero_right]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, dpSeriesMul_add_right, ih, Finset.sum_insert ha]

lemma dpSeriesMul_one_left {F : Type*} [CommRing F] {m : ℕ} (g : DPSeries F m) :
    dpSeriesMul dpSeriesOne g = g := by
  funext γ
  unfold dpSeriesMul dpSeriesOne
  rw [Finset.sum_eq_single (0 : Fin m → ℕ)]
  · simp
  · intro α _ hα; simp [hα]
  · intro h0; exact (h0 (mem_dpBoxLe.mpr fun _ => Nat.zero_le _)).elim

lemma dpSeriesMul_comm {F : Type*} [CommRing F] {m : ℕ} (f g : DPSeries F m) :
    dpSeriesMul f g = dpSeriesMul g f := by
  funext γ
  unfold dpSeriesMul
  refine Finset.sum_bij (fun α _ => fun i => γ i - α i) ?_ ?_ ?_ ?_
  · intro α _; exact mem_dpBoxLe.mpr fun i => Nat.sub_le _ _
  · intro α₁ h₁ α₂ h₂ heq
    funext i
    have h1 := mem_dpBoxLe.mp h₁ i
    have h2 := mem_dpBoxLe.mp h₂ i
    have hi := congrFun heq i
    omega
  · intro β hβ
    have hb := mem_dpBoxLe.mp hβ
    refine ⟨fun i => γ i - β i, mem_dpBoxLe.mpr fun i => Nat.sub_le _ _, ?_⟩
    funext i; exact Nat.sub_sub_self (hb i)
  · intro α hα
    have ha := mem_dpBoxLe.mp hα
    have hsub : (fun i => γ i - (γ i - α i)) = α := funext fun i => Nat.sub_sub_self (ha i)
    rw [hsub]
    have hprod : (∏ i : Fin m, ((γ i).choose (α i) : F)) =
        (∏ i : Fin m, ((γ i).choose (γ i - α i) : F)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Nat.choose_symm (ha i)]
    rw [hprod]; ring

lemma dpSeriesMul_one_right {F : Type*} [CommRing F] {m : ℕ} (f : DPSeries F m) :
    dpSeriesMul f dpSeriesOne = f := by
  rw [dpSeriesMul_comm, dpSeriesMul_one_left]

lemma dpSeriesMul_assoc {F : Type*} [CommRing F] {m : ℕ} (f g h : DPSeries F m) :
    dpSeriesMul (dpSeriesMul f g) h = dpSeriesMul f (dpSeriesMul g h) := by
  funext γ
  simp only [dpSeriesMul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij
    (fun p _ => ⟨p.2, fun i => p.1 i - p.2 i⟩) ?_ ?_ ?_ ?_
  · intro ⟨β, α⟩ hp
    simp only [Finset.mem_sigma, mem_dpBoxLe] at hp ⊢
    exact ⟨fun i => le_trans (hp.2 i) (hp.1 i), fun i => Nat.sub_le_sub_right (hp.1 i) (α i)⟩
  · intro ⟨β₁, α₁⟩ h₁ ⟨β₂, α₂⟩ h₂ heq
    simp only [Finset.mem_sigma, mem_dpBoxLe] at h₁ h₂
    have hα : α₁ = α₂ := congrArg Sigma.fst heq
    subst hα
    have hsub : (fun i => β₁ i - α₁ i) = (fun i => β₂ i - α₁ i) := by
      simpa using (eq_of_heq (Sigma.mk.inj heq).2)
    have hβ : β₁ = β₂ := funext fun i => by
      have hi := congrFun hsub i
      have h1 := h₁.2 i; have h2 := h₂.2 i
      omega
    subst hβ; rfl
  · intro ⟨α, δ⟩ hp
    simp only [Finset.mem_sigma, mem_dpBoxLe] at hp
    refine ⟨⟨fun i => α i + δ i, α⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, mem_dpBoxLe]
      refine ⟨fun i => ?_, fun i => Nat.le_add_right _ _⟩
      have h1 := hp.1 i; have h2 := hp.2 i; omega
    · ext i <;> simp
  · intro ⟨β, α⟩ hp
    simp only [Finset.mem_sigma, mem_dpBoxLe] at hp
    have h1 : (fun i => γ i - α i - (β i - α i)) = fun i => γ i - β i := funext fun i => by
      have := hp.1 i; have := hp.2 i; omega
    rw [h1]
    have hprod :
        (∏ i : Fin m, ((β i).choose (α i) : F)) * (∏ i : Fin m, ((γ i).choose (β i) : F)) =
        (∏ i : Fin m, ((γ i - α i).choose (β i - α i) : F)) * (∏ i : Fin m, ((γ i).choose (α i) : F)) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Nat.cast_mul, ← Nat.cast_mul]
      congr 1
      have hmul := @Nat.choose_mul (γ i) (β i) (α i) (hp.2 i)
      linarith
    calc f α * g (fun i => β i - α i) * (∏ i : Fin m, ((β i).choose (α i) : F)) *
            h (fun i => γ i - β i) * (∏ i : Fin m, ((γ i).choose (β i) : F))
        = f α * g (fun i => β i - α i) * h (fun i => γ i - β i) *
            ((∏ i : Fin m, ((β i).choose (α i) : F)) * (∏ i : Fin m, ((γ i).choose (β i) : F))) := by ring
      _ = f α * g (fun i => β i - α i) * h (fun i => γ i - β i) *
            ((∏ i : Fin m, ((γ i - α i).choose (β i - α i) : F)) * (∏ i : Fin m, ((γ i).choose (α i) : F))) := by
              rw [hprod]
      _ = f α * (g (fun i => β i - α i) * h (fun i => γ i - β i) *
            (∏ i : Fin m, ((γ i - α i).choose (β i - α i) : F))) *
            (∏ i : Fin m, ((γ i).choose (α i) : F)) := by ring

lemma dpSeriesMul_monomial {F : Type*} [CommRing F] {m : ℕ} (α β : Fin m → ℕ) :
    dpSeriesMul (dpSeriesMonomial (F := F) α) (dpSeriesMonomial (F := F) β) =
      fun γ => if γ = fun i => α i + β i then ∏ i : Fin m, ((α i + β i).choose (α i) : F) else 0 := by
  funext γ
  unfold dpSeriesMul dpSeriesMonomial
  by_cases hγ : γ = fun i => α i + β i
  · subst hγ
    rw [ite_eq_left rfl]
    rw [Finset.sum_eq_single α]
    · simp
    · intro δ _ hδ; simp [hδ]
    · intro hα; exact (hα (mem_dpBoxLe.mpr fun i => Nat.le_add_right _ _)).elim
  · rw [ite_eq_right hγ]
    refine Finset.sum_eq_zero fun δ hδ => ?_
    by_cases hδα : δ = α
    · subst hδα
      have hne : (fun i => γ i - δ i) ≠ β := by
        intro heq
        apply hγ
        funext i
        have hi := congrFun heq i
        have hle := mem_dpBoxLe.mp hδ i
        omega
      simp [hne]
    · simp [hδα]

lemma dpSeriesMul_inFiltration {F : Type*} [CommRing F] {m a b : ℕ}
    {f g : DPSeries F m} (hf : InFiltration a f) (hg : InFiltration b g) :
    InFiltration (a + b) (dpSeriesMul f g) := by
  intro γ hγ
  unfold dpSeriesMul
  refine Finset.sum_eq_zero fun α hα => ?_
  have hle := mem_dpBoxLe.mp hα
  have hdeg : dpTotalDeg α + dpTotalDeg (fun i => γ i - α i) = dpTotalDeg γ := by
    rw [← dpTotalDeg_add]
    congr 1; funext i; exact Nat.add_sub_of_le (hle i)
  by_cases ha : dpTotalDeg α < a
  · simp [hf α ha]
  · have hb : dpTotalDeg (fun i => γ i - α i) < b := by omega
    simp [hg _ hb]

lemma dpSeriesMul_isHomogeneous {F : Type*} [CommRing F] {m a b : ℕ}
    {f g : DPSeries F m} (hf : IsHomogeneous a f) (hg : IsHomogeneous b g) :
    IsHomogeneous (a + b) (dpSeriesMul f g) := by
  intro γ hγ
  by_contra hne
  apply hγ
  unfold dpSeriesMul
  refine Finset.sum_eq_zero fun α hα => ?_
  have hle := mem_dpBoxLe.mp hα
  have hdeg : dpTotalDeg α + dpTotalDeg (fun i => γ i - α i) = dpTotalDeg γ := by
    rw [← dpTotalDeg_add]
    congr 1; funext i; exact Nat.add_sub_of_le (hle i)
  by_cases hfα : f α = 0
  · simp [hfα]
  · by_cases hgβ : g (fun i => γ i - α i) = 0
    · simp [hgβ]
    · exfalso; exact hne (by rw [← hdeg, hf _ hfα, hg _ hgβ])

/-- In characteristic `p` (prime), `choose (a + b) a ≡ 0 (mod p)` whenever `a < p^k, b < p^k, p^k ≤ a + b`. -/
lemma prime_dvd_choose_of_lt_pow_add_ge {p k a b : ℕ} (hp : Nat.Prime p)
    (ha : a < p ^ k) (hb : b < p ^ k) (hab : p ^ k ≤ a + b) :
    p ∣ (a + b).choose a := by
  have : Fact p.Prime := ⟨hp⟩
  induction k generalizing a b with
  | zero => simp at ha hb hab; omega
  | succ k ih =>
    have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := a + b) (k := a) (p := p)
    have hlt_a : a / p < p ^ k := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at ha)
    have hlt_b : b / p < p ^ k := Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hb)
    have hdiv_ge : p ^ k ≤ (a + b) / p := by
      have hp0 : 0 < p := hp.pos
      have h1 : p ^ k * p ≤ a + b := by rwa [pow_succ] at hab
      exact (Nat.le_div_iff_mul_le hp0).mpr h1
    have hda := Nat.div_add_mod a p
    have hdb := Nat.div_add_mod b p
    have hdab := Nat.div_add_mod (a + b) p
    have hma : a % p < p := Nat.mod_lt a hp.pos
    have hmb : b % p < p := Nat.mod_lt b hp.pos
    have hmab : (a + b) % p < p := Nat.mod_lt (a + b) hp.pos
    by_cases hcarry : a % p + b % p < p
    · have hdiv_add : (a + b) / p = a / p + b / p := by
        rw [Nat.add_div hp.pos]
        simp [hcarry]
      rw [hdiv_add] at hdiv_ge
      have hdvd : p ∣ (a / p + b / p).choose (a / p) := ih hlt_a hlt_b hdiv_ge
      rw [← hdiv_add] at hdvd
      have h0 : ((a + b).choose a) % p = 0 := by
        rw [Nat.ModEq] at hlucas
        rw [hlucas, Nat.mul_mod, Nat.dvd_iff_mod_eq_zero.mp hdvd, mul_zero, Nat.zero_mod]
      exact Nat.dvd_of_mod_eq_zero h0
    · have hmod_lt : (a + b) % p < a % p := by
        have hge : p ≤ a % p + b % p := le_of_not_gt hcarry
        have h1 : (a + b) % p = a % p + b % p - p := by
          rw [Nat.add_mod, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
        omega
      have hchoose0 : ((a + b) % p).choose (a % p) = 0 := Nat.choose_eq_zero_of_lt hmod_lt
      rw [Nat.ModEq, hchoose0, zero_mul, Nat.zero_mod] at hlucas
      exact Nat.dvd_of_mod_eq_zero hlucas

/-- `O(m; n)` is closed under divided-power multiplication in characteristic `p` (prime). -/
lemma dpSeriesMul_isTruncated {R : Type*} [CommRing R] {p m : ℕ} [CharP R p] (hp : Nat.Prime p)
    {n : Fin m → ℕ} {f g : DPSeries R m}
    (hf : IsTruncated p n f) (hg : IsTruncated p n g) :
    IsTruncated p n (dpSeriesMul f g) := by
  intro γ hγ i
  by_contra hge
  push Not at hge
  apply hγ
  unfold dpSeriesMul
  refine Finset.sum_eq_zero fun α hα => ?_
  by_cases hfα : f α = 0
  · simp [hfα]
  · by_cases hgβ : g (fun j => γ j - α j) = 0
    · simp [hgβ]
    · have ha : α i < p ^ (n i) := hf α hfα i
      have hb : γ i - α i < p ^ (n i) := hg _ hgβ i
      have hle : α i ≤ γ i := mem_dpBoxLe.mp hα i
      have hab : p ^ (n i) ≤ α i + (γ i - α i) := by omega
      have hdvd : p ∣ (γ i).choose (α i) := by
        have h := prime_dvd_choose_of_lt_pow_add_ge hp ha hb hab
        rwa [Nat.add_sub_of_le hle] at h
      have hzero : ((γ i).choose (α i) : R) = 0 := by
        rcases hdvd with ⟨c, hc⟩
        rw [hc, Nat.cast_mul, CharP.cast_eq_zero, zero_mul]
      have hprod0 : (∏ j : Fin m, ((γ j).choose (α j) : R)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hzero
      simp [hprod0]

lemma dpSeriesMul_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (f g : DPSeries R m) :
    dpSeriesMap φ (dpSeriesMul f g) = dpSeriesMul (dpSeriesMap φ f) (dpSeriesMap φ g) := by
  funext γ
  simp [dpSeriesMap, dpSeriesMul, map_sum, map_mul, map_prod]

/-! ### Special Partial Derivations (`dpPartial`) -/

lemma dpPartial_zero {F : Type*} [Zero F] {m : ℕ} (j : Fin m) :
    dpPartial j (0 : DPSeries F m) = 0 := rfl

lemma dpPartial_add {F : Type*} [Add F] {m : ℕ} (j : Fin m) (f g : DPSeries F m) :
    dpPartial j (f + g) = dpPartial j f + dpPartial j g := rfl

lemma dpPartial_neg {F : Type*} [Neg F] {m : ℕ} (j : Fin m) (f : DPSeries F m) :
    dpPartial j (-f) = -dpPartial j f := rfl

lemma dpPartial_sub {F : Type*} [Sub F] {m : ℕ} (j : Fin m) (f g : DPSeries F m) :
    dpPartial j (f - g) = dpPartial j f - dpPartial j g := rfl

lemma dpPartial_smul {F : Type*} [Mul F] {m : ℕ} (j : Fin m) (c : F) (f : DPSeries F m) :
    dpPartial j (fun α => c * f α) = fun α => c * dpPartial j f α := rfl

lemma dpPartial_sum {F : Type*} [AddCommMonoid F] {m : ℕ} {ι : Type*}
    (j : Fin m) (s : Finset ι) (f : ι → DPSeries F m) :
    dpPartial j (∑ i ∈ s, f i) = ∑ i ∈ s, dpPartial j (f i) := by
  funext α; simp [dpPartial]

lemma dpPartial_one {F : Type*} [Zero F] [One F] {m : ℕ} (j : Fin m) :
    dpPartial j (dpSeriesOne (F := F)) = 0 := by
  funext α
  simp only [dpPartial, dpSeriesOne, Pi.zero_apply]
  rw [ite_eq_right]
  intro h
  have hj := congrFun h j
  simp at hj

lemma dpPartial_comm {F : Type*} {m : ℕ} (i j : Fin m) (f : DPSeries F m) :
    dpPartial i (dpPartial j f) = dpPartial j (dpPartial i f) := by
  funext α
  unfold dpPartial
  congr 1
  funext k
  by_cases hij : i = j
  · subst hij; rfl
  · by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [Ne.symm hij]
      · simp [hki, hkj]

lemma dpPartial_isTruncated {F : Type*} [Zero F] {p m : ℕ} {n : Fin m → ℕ}
    (j : Fin m) {f : DPSeries F m} (hf : IsTruncated p n f) :
    IsTruncated p n (dpPartial j f) := by
  intro α hα i
  have h := hf (Function.update α j (α j + 1)) hα i
  by_cases hij : i = j
  · subst hij; simp only [Function.update_self] at h; omega
  · simpa [Function.update_of_ne hij] using h

lemma dpPartial_inFiltration {F : Type*} [Zero F] {m k : ℕ} (j : Fin m)
    {f : DPSeries F m} (hf : InFiltration (k + 1) f) :
    InFiltration k (dpPartial j f) := by
  intro α hα
  apply hf
  have hdeg : dpTotalDeg (Function.update α j (α j + 1)) = dpTotalDeg α + 1 := by
    unfold dpTotalDeg
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ α (Finset.mem_univ j)]
    simp only [Function.update_self]
    have hrest : ∑ i ∈ Finset.univ.erase j, Function.update α j (α j + 1) i =
        ∑ i ∈ Finset.univ.erase j, α i :=
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    rw [hrest]; omega
  omega

lemma dpPartial_isHomogeneous {F : Type*} [Zero F] {m d : ℕ} (j : Fin m)
    {f : DPSeries F m} (hf : IsHomogeneous (d + 1) f) :
    IsHomogeneous d (dpPartial j f) := by
  intro α hα
  have h := hf (Function.update α j (α j + 1)) hα
  have hdeg : dpTotalDeg (Function.update α j (α j + 1)) = dpTotalDeg α + 1 := by
    unfold dpTotalDeg
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ α (Finset.mem_univ j)]
    simp only [Function.update_self]
    have hrest : ∑ i ∈ Finset.univ.erase j, Function.update α j (α j + 1) i =
        ∑ i ∈ Finset.univ.erase j, α i :=
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    rw [hrest]; omega
  omega

lemma dpPartial_map {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (φ : R →+* S) {m : ℕ} (j : Fin m) (f : DPSeries R m) :
    dpSeriesMap φ (dpPartial j f) = dpPartial j (dpSeriesMap φ f) := rfl

/-- Product (Leibniz) rule `∂_j(f * g) = ∂_j(f) * g + f * ∂_j(g)` in `O((m))`. -/
lemma dpPartial_mul {F : Type*} [CommRing F] {m : ℕ} (j : Fin m) (f g : DPSeries F m) :
    dpPartial j (dpSeriesMul f g) =
      dpSeriesMul (dpPartial j f) g + dpSeriesMul f (dpPartial j g) := by
  funext γ
  simp only [dpPartial, dpSeriesMul, Pi.add_apply]
  set γ' := Function.update γ j (γ j + 1)
  have hsplit :
      ∑ α ∈ dpBoxLe γ',
        f α * g (fun i => γ' i - α i) * ∏ i : Fin m, ((γ' i).choose (α i) : F) =
      (∑ α ∈ (dpBoxLe γ').filter (fun α => 0 < α j),
        f α * g (fun i => γ' i - α i) *
          ((∏ i ∈ Finset.univ.erase j, ((γ i).choose (α i) : F)) * ((γ j).choose (α j - 1) : F))) +
      (∑ α ∈ (dpBoxLe γ').filter (fun α => α j ≤ γ j),
        f α * g (fun i => γ' i - α i) *
          ((∏ i ∈ Finset.univ.erase j, ((γ i).choose (α i) : F)) * ((γ j).choose (α j) : F))) := by
    have hpascal : ∀ α ∈ dpBoxLe γ',
        (∏ i : Fin m, ((γ' i).choose (α i) : F)) =
        (if 0 < α j then
          (∏ i ∈ Finset.univ.erase j, ((γ i).choose (α i) : F)) * ((γ j).choose (α j - 1) : F)
         else 0) +
        (if α j ≤ γ j then
          (∏ i ∈ Finset.univ.erase j, ((γ i).choose (α i) : F)) * ((γ j).choose (α j) : F)
         else 0) := by
      intro α hα
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      have hrest : ∏ i ∈ Finset.univ.erase j, ((γ' i).choose (α i) : F) =
          ∏ i ∈ Finset.univ.erase j, ((γ i).choose (α i) : F) :=
        Finset.prod_congr rfl fun i hi => by
          simp [γ', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hrest]
      simp only [γ', Function.update_self]
      have hle : α j ≤ γ j + 1 := by
        have := mem_dpBoxLe.mp hα j
        simpa [γ'] using this
      cases hαj : α j with
      | zero =>
        simp [mul_comm]
      | succ a =>
        simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
        by_cases ha : a + 1 ≤ γ j
        · rw [ite_eq_left ha, Nat.choose_succ_succ, Nat.cast_add]; ring
        · rw [ite_eq_right ha]
          have ha_eq : a = γ j := by omega
          subst ha_eq
          simp [Nat.choose_self, mul_comm]
    calc ∑ α ∈ dpBoxLe γ',
            f α * g (fun i => γ' i - α i) * ∏ i : Fin m, ((γ' i).choose (α i) : F)
        = ∑ α ∈ dpBoxLe γ',
            ((if 0 < α j then
              f α * g (fun i => γ' i - α i) *
                ((∏ i ∈ Finset.univ.erase j, ((γ i).choose (α i) : F)) * ((γ j).choose (α j - 1) : F))
             else 0) +
            (if α j ≤ γ j then
              f α * g (fun i => γ' i - α i) *
                ((∏ i ∈ Finset.univ.erase j, ((γ i).choose (α i) : F)) * ((γ j).choose (α j) : F))
             else 0)) := by
          refine Finset.sum_congr rfl fun α hα => ?_
          rw [hpascal α hα, mul_add]
          split_ifs <;> ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
  rw [hsplit]
  congr 1
  · refine Finset.sum_bij (fun α _ => Function.update α j (α j - 1)) ?_ ?_ ?_ ?_
    · intro α hα
      simp only [Finset.mem_filter, mem_dpBoxLe] at hα ⊢
      intro i
      by_cases hij : i = j
      · subst hij; have := hα.1 i; simp only [γ', Function.update_self] at this ⊢; omega
      · have := hα.1 i; simpa [γ', Function.update_of_ne hij] using this
    · intro α₁ h₁ α₂ h₂ heq
      simp only [Finset.mem_filter] at h₁ h₂
      funext i
      have hi := congrFun heq i
      by_cases hij : i = j
      · subst hij; simp only [Function.update_self] at hi; omega
      · simpa [Function.update_of_ne hij] using hi
    · intro β hβ
      refine ⟨Function.update β j (β j + 1), ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_dpBoxLe] at hβ ⊢
        refine ⟨fun i => ?_, by simp⟩
        by_cases hij : i = j
        · subst hij; simp [γ', hβ i]
        · simpa [γ', Function.update_of_ne hij] using hβ i
      · funext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [Function.update_of_ne hij]
    · intro α hα
      simp only [Finset.mem_filter, mem_dpBoxLe] at hα
      have hf_eq : Function.update (Function.update α j (α j - 1)) j (Function.update α j (α j - 1) j + 1) = α := by
        funext i
        by_cases hij : i = j
        · subst hij; simp only [Function.update_self]; omega
        · simp [Function.update_of_ne hij]
      have hg_eq : (fun i => γ' i - α i) = fun i => γ i - Function.update α j (α j - 1) i := by
        funext i
        by_cases hij : i = j
        · subst hij; simp only [γ', Function.update_self]; omega
        · simp [γ', Function.update_of_ne hij]
      have hprod_eq :
          (∏ i ∈ Finset.univ.erase j, ((γ i).choose (α i) : F)) * ((γ j).choose (α j - 1) : F) =
          ∏ i : Fin m, ((γ i).choose (Function.update α j (α j - 1) i) : F) := by
        rw [mul_comm, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        congr 1
        · rw [Function.update_self]
        · refine Finset.prod_congr rfl fun i hi => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hf_eq, hg_eq, hprod_eq]
  · refine Finset.sum_bij (fun α _ => α) ?_ ?_ ?_ ?_
    · intro α hα
      simp only [Finset.mem_filter, mem_dpBoxLe] at hα ⊢
      intro i
      by_cases hij : i = j
      · subst hij; exact hα.2
      · have := hα.1 i; simpa [γ', Function.update_of_ne hij] using this
    · intro _ _ _ _ h; exact h
    · intro β hβ
      refine ⟨β, ?_, rfl⟩
      simp only [Finset.mem_filter, mem_dpBoxLe] at hβ ⊢
      refine ⟨fun i => ?_, hβ j⟩
      by_cases hij : i = j
      · subst hij; simp only [γ', Function.update_self]; exact Nat.le_succ_of_le (hβ i)
      · simpa [γ', Function.update_of_ne hij] using hβ i
    · intro α hα
      simp only [Finset.mem_filter, mem_dpBoxLe] at hα
      have hg_eq : (fun i => γ' i - α i) = Function.update (fun i => γ i - α i) j ((γ j - α j) + 1) := by
        funext i
        by_cases hij : i = j
        · subst hij; simp only [γ', Function.update_self]; omega
        · simp [γ', Function.update_of_ne hij]
      have hprod_eq :
          (∏ i ∈ Finset.univ.erase j, ((γ i).choose (α i) : F)) * ((γ j).choose (α j) : F) =
          ∏ i : Fin m, ((γ i).choose (α i) : F) := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_comm]
      rw [hg_eq, hprod_eq]

/-! ### Exact Factorial Identities and Cauchy Convolution (`dpSeriesDivPow`) -/

lemma dpMonPowCoeff_zero {m : ℕ} (α : Fin m → ℕ) : dpMonPowCoeff α 0 = 1 := by
  simp [dpMonPowCoeff]

lemma nat_finset_prod_pos {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, 0 < f i) : 0 < ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact Nat.mul_pos (h a (Finset.mem_insert_self ..)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma dpMonPowCoeff_one {m : ℕ} (α : Fin m → ℕ) : dpMonPowCoeff α 1 = 1 := by
  unfold dpMonPowCoeff
  simp only [one_mul, Nat.factorial_one, pow_one]
  exact Nat.div_self (nat_finset_prod_pos _ _ fun i _ => Nat.factorial_pos _)

/-- Exact divisibility `r! * ∏ (α_i!)^r ∣ ∏ (r * α_i)!` whenever `α ≠ 0`. -/
lemma dpMonPowCoeff_dvd {m : ℕ} {α : Fin m → ℕ} (hα : α ≠ 0) :
    ∀ r : ℕ, r.factorial * (∏ i : Fin m, (α i).factorial ^ r) ∣ ∏ i : Fin m, (r * α i).factorial := by
  have hex : ∃ j : Fin m, 0 < α j := by
    by_contra h
    push Not at h
    exact hα (funext fun i => Nat.eq_zero_of_le_zero (h i))
  rcases hex with ⟨j₀, hj₀⟩
  intro r
  induction r with
  | zero => simp
  | succ r ih =>
    have hsplit : ∀ i : Fin m,
        ((r + 1) * α i).factorial =
          (r * α i).factorial * (α i).factorial * ((r + 1) * α i).choose (α i) := by
      intro i
      have hle : α i ≤ (r + 1) * α i := Nat.le_mul_of_pos_left _ (Nat.succ_pos r)
      have h := Nat.choose_mul_factorial_mul_factorial hle
      have hsub : (r + 1) * α i - α i = r * α i := by rw [Nat.succ_mul]; omega
      rw [hsub] at h
      linarith
    have hprod_eq : (∏ i : Fin m, ((r + 1) * α i).factorial) =
        (∏ i : Fin m, (r * α i).factorial) * (∏ i : Fin m, (α i).factorial) *
        (∏ i : Fin m, ((r + 1) * α i).choose (α i)) := by
      simp_rw [hsplit, Finset.prod_mul_distrib]
    rw [hprod_eq, Nat.factorial_succ]
    have hpow : (∏ i : Fin m, (α i).factorial ^ (r + 1)) =
        (∏ i : Fin m, (α i).factorial ^ r) * (∏ i : Fin m, (α i).factorial) := by
      simp_rw [pow_succ, Finset.prod_mul_distrib]
    rw [hpow]
    -- Show (r + 1) ∣ ((r + 1) * α j₀).choose (α j₀)
    have hr1_dvd : (r + 1) ∣ ((r + 1) * α j₀).choose (α j₀) := by
      have h1 : α j₀ * ((r + 1) * α j₀).choose (α j₀) =
          ((r + 1) * α j₀) * (((r + 1) * α j₀ - 1).choose (α j₀ - 1)) := by
        have h := Nat.add_one_mul_choose_eq ((r + 1) * α j₀ - 1) (α j₀ - 1)
        have hpos : 0 < (r + 1) * α j₀ := Nat.mul_pos (Nat.succ_pos r) hj₀
        rw [Nat.sub_add_cancel hpos, Nat.sub_add_cancel hj₀] at h
        linarith
      have h2 : α j₀ * ((r + 1) * α j₀).choose (α j₀) =
          α j₀ * ((r + 1) * (((r + 1) * α j₀ - 1).choose (α j₀ - 1))) := by
        linarith
      have h3 := Nat.eq_of_mul_eq_mul_left hj₀ h2
      exact ⟨((r + 1) * α j₀ - 1).choose (α j₀ - 1), h3⟩
    have hr1_dvd_prod : (r + 1) ∣ ∏ i : Fin m, ((r + 1) * α i).choose (α i) :=
      dvd_trans hr1_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ j₀))
    rcases ih with ⟨q₁, hq₁⟩
    rcases hr1_dvd_prod with ⟨q₂, hq₂⟩
    refine ⟨q₁ * q₂, ?_⟩
    rw [hq₁, hq₂]
    ring

lemma dpMonPowCoeff_mul_eq {m : ℕ} {α : Fin m → ℕ} (hα : α ≠ 0) (r : ℕ) :
    dpMonPowCoeff α r * (r.factorial * ∏ i : Fin m, (α i).factorial ^ r) =
      ∏ i : Fin m, (r * α i).factorial :=
  Nat.div_mul_cancel (dpMonPowCoeff_dvd hα r)

/-- Key binomial convolution identity for `dpMonPowCoeff`:
`dpMonPowCoeff α a * dpMonPowCoeff α b * ∏ choose ((a+b) α_i) (a α_i) = (a+b).choose a * dpMonPowCoeff α (a+b)`. -/
lemma dpMonPowCoeff_mul_choose {m : ℕ} {α : Fin m → ℕ} (hα : α ≠ 0) (a b : ℕ) :
    dpMonPowCoeff α a * dpMonPowCoeff α b *
      (∏ i : Fin m, ((a + b) * α i).choose (a * α i)) =
    (a + b).choose a * dpMonPowCoeff α (a + b) := by
  have hpos : 0 < (a + b).factorial * ∏ i : Fin m, (α i).factorial ^ (a + b) :=
    Nat.mul_pos (Nat.factorial_pos _) (nat_finset_prod_pos _ _ fun i _ => pow_pos (Nat.factorial_pos _) _)
  have hpos_ab : 0 < (a.factorial * ∏ i : Fin m, (α i).factorial ^ a) *
      (b.factorial * ∏ i : Fin m, (α i).factorial ^ b) :=
    Nat.mul_pos
      (Nat.mul_pos (Nat.factorial_pos _) (nat_finset_prod_pos _ _ fun i _ => pow_pos (Nat.factorial_pos _) _))
      (Nat.mul_pos (Nat.factorial_pos _) (nat_finset_prod_pos _ _ fun i _ => pow_pos (Nat.factorial_pos _) _))
  apply Nat.eq_of_mul_eq_mul_right hpos_ab
  have hprod_ch :
      (∏ i : Fin m, ((a + b) * α i).choose (a * α i)) *
        ((∏ i : Fin m, (a * α i).factorial) * (∏ i : Fin m, (b * α i).factorial)) =
      ∏ i : Fin m, ((a + b) * α i).factorial := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hle : a * α i ≤ (a + b) * α i := Nat.mul_le_mul_right _ (Nat.le_add_right a b)
    have h := Nat.choose_mul_factorial_mul_factorial hle
    have hsub : (a + b) * α i - a * α i = b * α i := by rw [Nat.add_mul]; omega
    rw [hsub] at h
    linarith
  have hab_ch : (a + b).choose a * (a.factorial * b.factorial) = (a + b).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    rw [Nat.add_sub_cancel_left] at h
    linarith
  have hpow_add : (∏ i : Fin m, (α i).factorial ^ a) * (∏ i : Fin m, (α i).factorial ^ b) =
      ∏ i : Fin m, (α i).factorial ^ (a + b) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => (pow_add _ a b).symm
  calc dpMonPowCoeff α a * dpMonPowCoeff α b *
          (∏ i : Fin m, ((a + b) * α i).choose (a * α i)) *
          ((a.factorial * ∏ i : Fin m, (α i).factorial ^ a) *
           (b.factorial * ∏ i : Fin m, (α i).factorial ^ b))
      = (∏ i : Fin m, ((a + b) * α i).choose (a * α i)) *
          ((dpMonPowCoeff α a * (a.factorial * ∏ i : Fin m, (α i).factorial ^ a)) *
           (dpMonPowCoeff α b * (b.factorial * ∏ i : Fin m, (α i).factorial ^ b))) := by ring
    _ = (∏ i : Fin m, ((a + b) * α i).choose (a * α i)) *
          ((∏ i : Fin m, (a * α i).factorial) * (∏ i : Fin m, (b * α i).factorial)) := by
            rw [dpMonPowCoeff_mul_eq hα a, dpMonPowCoeff_mul_eq hα b]
    _ = ∏ i : Fin m, ((a + b) * α i).factorial := hprod_ch
    _ = dpMonPowCoeff α (a + b) * ((a + b).factorial * ∏ i : Fin m, (α i).factorial ^ (a + b)) :=
          (dpMonPowCoeff_mul_eq hα (a + b)).symm
    _ = dpMonPowCoeff α (a + b) *
          (((a + b).choose a * (a.factorial * b.factorial)) *
           ((∏ i : Fin m, (α i).factorial ^ a) * (∏ i : Fin m, (α i).factorial ^ b))) := by
            rw [hab_ch, hpow_add]
    _ = (a + b).choose a * dpMonPowCoeff α (a + b) *
          ((a.factorial * ∏ i : Fin m, (α i).factorial ^ a) *
           (b.factorial * ∏ i : Fin m, (α i).factorial ^ b)) := by ring

/-! ### Cauchy Convolution Laws -/

lemma dpCauchyMul_one_left {F : Type*} [CommRing F] {m : ℕ} (A : ℕ → DPSeries F m) :
    dpCauchyMul dpCauchyOne A = A := by
  funext r
  unfold dpCauchyMul dpCauchyOne
  rw [Finset.sum_eq_single 0]
  · simp [dpSeriesMul_one_left]
  · intro k _ hk; simp [hk, dpSeriesMul_zero_left]
  · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos r))).elim

lemma dpCauchyMul_comm {F : Type*} [CommRing F] {m : ℕ} (A B : ℕ → DPSeries F m) :
    dpCauchyMul A B = dpCauchyMul B A := by
  funext r
  unfold dpCauchyMul
  refine Finset.sum_bij (fun k _ => r - k) ?_ ?_ ?_ ?_
  · intro k _; exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le r k))
  · intro k₁ h₁ k₂ h₂ heq
    rw [Finset.mem_range] at h₁ h₂; omega
  · intro k hk
    rw [Finset.mem_range] at hk
    refine ⟨r - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Nat.sub_sub_self (Nat.le_of_lt_succ hk), dpSeriesMul_comm]

lemma dpCauchyMul_one_right {F : Type*} [CommRing F] {m : ℕ} (A : ℕ → DPSeries F m) :
    dpCauchyMul A dpCauchyOne = A := by
  rw [dpCauchyMul_comm, dpCauchyMul_one_left]

lemma dpCauchyMul_assoc {F : Type*} [CommRing F] {m : ℕ} (A B C : ℕ → DPSeries F m) :
    dpCauchyMul (dpCauchyMul A B) C = dpCauchyMul A (dpCauchyMul B C) := by
  funext r
  simp only [dpCauchyMul, dpSeriesMul_sum_left, dpSeriesMul_sum_right]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · intro ⟨j, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · intro ⟨j₁, i₁⟩ h₁ ⟨j₂, i₂⟩ h₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
    have hi : i₁ = i₂ := congrArg Sigma.fst heq
    subst hi
    have hsub : j₁ - i₁ = j₂ - i₁ := eq_of_heq (Sigma.mk.inj heq).2
    have hj : j₁ = j₂ := by omega
    subst hj; rfl
  · intro ⟨i, k⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    refine ⟨⟨i + k, i⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simp
  · intro ⟨j, i⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hsub : r - i - (j - i) = r - j := by omega
    rw [hsub, dpSeriesMul_assoc]

lemma dpMonoDivPowSeq_zero_c {F : Type*} [CommRing F] {m : ℕ} (α : Fin m → ℕ) :
    dpMonoDivPowSeq (0 : F) α = dpCauchyOne := by
  funext r γ
  unfold dpMonoDivPowSeq dpCauchyOne
  cases r with
  | zero =>
    simp only [dpMonPowCoeff_zero, pow_zero, Nat.cast_one, mul_one, zero_mul, ↓reduceIte, dpSeriesOne]
    rfl
  | succ r =>
    simp [zero_pow (Nat.succ_ne_zero r)]

lemma dpMonoDivPowSeq_add {F : Type*} [CommRing F] {m : ℕ}
    (c d : F) {α : Fin m → ℕ} (hα : α ≠ 0) :
    dpMonoDivPowSeq (c + d) α =
      dpCauchyMul (dpMonoDivPowSeq c α) (dpMonoDivPowSeq d α) := by
  funext r γ
  simp only [dpCauchyMul, Finset.sum_apply, dpSeriesMul, dpMonoDivPowSeq]
  have hterm : ∀ k ∈ Finset.range (r + 1),
      (∑ β ∈ dpBoxLe γ,
        (if β = fun i => k * α i then c ^ k * (dpMonPowCoeff α k : F) else 0) *
        (if (fun i => γ i - β i) = fun i => (r - k) * α i then
          d ^ (r - k) * (dpMonPowCoeff α (r - k) : F) else 0) *
        ∏ i : Fin m, ((γ i).choose (β i) : F)) =
      if γ = fun i => r * α i then
        c ^ k * d ^ (r - k) * ((r.choose k : F) * (dpMonPowCoeff α r : F))
      else 0 := by
    intro k hk
    have hkr : k ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    by_cases hγ : γ = fun i => r * α i
    · subst hγ
      rw [ite_eq_left rfl]
      rw [Finset.sum_eq_single (fun i => k * α i)]
      · have hsub : (fun i => r * α i - k * α i) = fun i => (r - k) * α i := funext fun i => by
          rw [Nat.sub_mul]
        rw [ite_eq_left rfl, ite_eq_left hsub]
        have hch := dpMonPowCoeff_mul_choose hα k (r - k)
        rw [Nat.add_sub_of_le hkr] at hch
        have hchF : (dpMonPowCoeff α k : F) * (dpMonPowCoeff α (r - k) : F) *
            (∏ i : Fin m, ((r * α i).choose (k * α i) : F)) =
            (r.choose k : F) * (dpMonPowCoeff α r : F) := by
          have := congrArg (Nat.cast (R := F)) hch
          simpa [Nat.cast_mul, Nat.cast_prod] using this
        calc c ^ k * (dpMonPowCoeff α k : F) * (d ^ (r - k) * (dpMonPowCoeff α (r - k) : F)) *
                (∏ i : Fin m, ((r * α i).choose (k * α i) : F))
            = c ^ k * d ^ (r - k) *
                ((dpMonPowCoeff α k : F) * (dpMonPowCoeff α (r - k) : F) *
                 (∏ i : Fin m, ((r * α i).choose (k * α i) : F))) := by ring
          _ = c ^ k * d ^ (r - k) * ((r.choose k : F) * (dpMonPowCoeff α r : F)) := by rw [hchF]
      · intro β _ hβ; simp [hβ]
      · intro hnot
        exact (hnot (mem_dpBoxLe.mpr fun i => Nat.mul_le_mul_right _ hkr)).elim
    · rw [ite_eq_right hγ]
      refine Finset.sum_eq_zero fun β hβ => ?_
      by_cases h1 : β = fun i => k * α i
      · subst h1
        have h2 : (fun i => γ i - k * α i) ≠ fun i => (r - k) * α i := by
          intro heq; apply hγ; funext i
          have hi := congrFun heq i
          have hle := mem_dpBoxLe.mp hβ i
          have hsub : (r - k) * α i = r * α i - k * α i := Nat.sub_mul r k (α i)
          have hkr' : k * α i ≤ r * α i := Nat.mul_le_mul_right _ hkr
          omega
        simp [h2]
      · simp [h1]
  rw [Finset.sum_congr rfl hterm]
  by_cases hγ : γ = fun i => r * α i
  · subst hγ
    simp only [↓reduceIte]
    rw [add_pow c d r, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  · simp [hγ]

/-- Helper fold `dpFoldDivPow f L := L.foldl (fun acc α => dpCauchyMul acc (dpMonoDivPowSeq (f α) α)) dpCauchyOne`. -/
def dpFoldDivPow {F : Type*} [CommRing F] {m : ℕ}
    (f : DPSeries F m) (L : List (Fin m → ℕ)) : ℕ → DPSeries F m :=
  L.foldl (fun acc α => dpCauchyMul acc (dpMonoDivPowSeq (f α) α)) dpCauchyOne

lemma dpFoldDivPow_nil {F : Type*} [CommRing F] {m : ℕ} (f : DPSeries F m) :
    dpFoldDivPow f [] = dpCauchyOne := rfl

lemma dpFoldDivPow_foldl_shift {F : Type*} [CommRing F] {m : ℕ}
    (f : DPSeries F m) (L : List (Fin m → ℕ)) (init : ℕ → DPSeries F m) :
    L.foldl (fun acc α => dpCauchyMul acc (dpMonoDivPowSeq (f α) α)) init =
      dpCauchyMul init (dpFoldDivPow f L) := by
  induction L generalizing init with
  | nil => simp [dpFoldDivPow, dpCauchyMul_one_right]
  | cons a t ih =>
    simp only [List.foldl_cons, dpFoldDivPow]
    rw [ih, ih (dpCauchyMul dpCauchyOne (dpMonoDivPowSeq (f a) a)),
        dpCauchyMul_one_left, dpCauchyMul_assoc]

lemma dpFoldDivPow_cons {F : Type*} [CommRing F] {m : ℕ}
    (f : DPSeries F m) (a : Fin m → ℕ) (L : List (Fin m → ℕ)) :
    dpFoldDivPow f (a :: L) = dpCauchyMul (dpMonoDivPowSeq (f a) a) (dpFoldDivPow f L) := by
  unfold dpFoldDivPow
  simp only [List.foldl_cons, dpCauchyMul_one_left]
  exact dpFoldDivPow_foldl_shift f L _

lemma dpFoldDivPow_append {F : Type*} [CommRing F] {m : ℕ}
    (f : DPSeries F m) (L₁ L₂ : List (Fin m → ℕ)) :
    dpFoldDivPow f (L₁ ++ L₂) = dpCauchyMul (dpFoldDivPow f L₁) (dpFoldDivPow f L₂) := by
  induction L₁ with
  | nil => simp [dpFoldDivPow_nil, dpCauchyMul_one_left]
  | cons a t ih =>
    rw [List.cons_append, dpFoldDivPow_cons, ih, dpFoldDivPow_cons, dpCauchyMul_assoc]

lemma dpFoldDivPow_perm {F : Type*} [CommRing F] {m : ℕ}
    (f : DPSeries F m) {L₁ L₂ : List (Fin m → ℕ)} (h : L₁.Perm L₂) :
    dpFoldDivPow f L₁ = dpFoldDivPow f L₂ := by
  induction h with
  | nil => rfl
  | cons a _ ih => rw [dpFoldDivPow_cons, dpFoldDivPow_cons, ih]
  | swap a b L =>
    rw [dpFoldDivPow_cons, dpFoldDivPow_cons, dpFoldDivPow_cons, dpFoldDivPow_cons,
        ← dpCauchyMul_assoc, dpCauchyMul_comm (dpMonoDivPowSeq (f b) b), dpCauchyMul_assoc]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Adding any multi-index `α ∉ dpBoxLe γ` does not change `dpFoldDivPow f L r γ` (nor any `β ≤ γ`). -/
lemma dpCauchyMul_mono_of_not_le {F : Type*} [CommRing F] {m : ℕ}
    (A : ℕ → DPSeries F m) (c : F) {α γ : Fin m → ℕ}
    (hnot : ¬∀ i : Fin m, α i ≤ γ i) :
    ∀ (r : ℕ) (β : Fin m → ℕ), (∀ i, β i ≤ γ i) →
      dpCauchyMul A (dpMonoDivPowSeq c α) r β = A r β := by
  intro r β hβ
  simp only [dpCauchyMul, Finset.sum_apply, dpSeriesMul, dpMonoDivPowSeq]
  rw [Finset.sum_eq_single r]
  · simp only [Nat.sub_self, dpMonPowCoeff_zero, pow_zero, Nat.cast_one, mul_one, zero_mul]
    rw [Finset.sum_eq_single β]
    · have hz : (fun i => β i - β i) = fun _ => 0 := funext fun i => Nat.sub_self _
      simp
    · intro δ hδ hne
      have hne0 : (fun i => β i - δ i) ≠ fun _ => 0 := by
        intro h0; apply hne; funext i
        have hi : β i - δ i = 0 := congrFun h0 i
        have hle := mem_dpBoxLe.mp hδ i
        omega
      simp [hne0]
    · intro hnotβ; exact (hnotβ (mem_dpBoxLe.mpr fun _ => le_refl _)).elim
  · intro k hk hne
    have hpos : 0 < r - k := by have := Finset.mem_range.mp hk; omega
    refine Finset.sum_eq_zero fun δ hδ => ?_
    have hneq : (fun i => β i - δ i) ≠ fun i => (r - k) * α i := by
      intro heq; apply hnot; intro i
      have hi := congrFun heq i
      have hle : α i ≤ (r - k) * α i := Nat.le_mul_of_pos_left _ hpos
      exact le_trans hle (by rw [← hi]; exact le_trans (Nat.sub_le _ _) (hβ i))
    simp [hneq]
  · intro hnotr; exact (hnotr (Finset.mem_range.mpr (Nat.lt_succ_self r))).elim

lemma list_perm_filter_append {α : Type*} (p : α → Bool) (L : List α) :
    L.Perm (L.filter p ++ L.filter (fun x => !p x)) := by
  induction L with
  | nil => simp
  | cons a t ih =>
    cases hpa : p a
    · simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact (ih.cons a).trans (List.perm_middle.symm)
    · simp only [List.filter_cons, hpa, ↓reduceIte, Bool.not_true, Bool.false_eq_true, List.cons_append]
      exact ih.cons a

lemma dpFoldDivPow_zero_r {F : Type*} [CommRing F] {m : ℕ}
    (f : DPSeries F m) (L : List (Fin m → ℕ)) :
    dpFoldDivPow f L 0 = dpSeriesOne := by
  induction L with
  | nil => rfl
  | cons a t ih =>
    rw [dpFoldDivPow_cons]
    have h0a : dpMonoDivPowSeq (f a) a 0 = dpSeriesOne := by
      funext β
      simp only [dpMonoDivPowSeq, dpMonPowCoeff_zero, pow_zero, Nat.cast_one, mul_one, zero_mul, dpSeriesOne]
      rfl
    simp [dpCauchyMul, ih, h0a, dpSeriesMul_one_right]

/-- Stability of `dpFoldDivPow`: any nodup list `L` containing all nonzero `α ≤ γ` gives `dpSeriesDivPow f r γ`. -/
lemma dpSeriesDivPow_eq_fold {F : Type*} [CommRing F] {m : ℕ}
    (f : DPSeries F m) (r : ℕ) (γ : Fin m → ℕ)
    (L : List (Fin m → ℕ)) (hNodup : L.Nodup)
    (hSub : ∀ α : Fin m → ℕ, (∀ i, α i ≤ γ i) → α ≠ 0 → α ∈ L)
    (hNz : ∀ α ∈ L, α ≠ 0) :
    dpSeriesDivPow f r γ = dpFoldDivPow f L r γ := by
  have hL0_nodup : ((boxList γ).filter fun α => decide (α ≠ 0)).Nodup :=
    (nodup_boxList γ).filter _
  set L0 := (boxList γ).filter fun α => decide (α ≠ 0)
  have hL0_sub : ∀ α ∈ L0, α ∈ L := by
    intro α hα
    rw [List.mem_filter] at hα
    exact hSub α (mem_boxList.mp hα.1) (of_decide_eq_true hα.2)
  set Lin := L.filter (fun α => decide (α ∈ L0))
  set Lout := L.filter (fun α => !decide (α ∈ L0))
  have hperm1 : L.Perm (Lin ++ Lout) :=
    list_perm_filter_append (fun α => decide (α ∈ L0)) L
  have hperm2 : Lin.Perm L0 := by
    refine (List.perm_ext_iff_of_nodup (hNodup.filter _) hL0_nodup).mpr fun α => ?_
    simp only [List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    exact hL0_sub α
  have hfold_eq : dpFoldDivPow f L = dpCauchyMul (dpFoldDivPow f L0) (dpFoldDivPow f Lout) := by
    rw [dpFoldDivPow_perm f hperm1, dpFoldDivPow_append, dpFoldDivPow_perm f hperm2]
  show dpFoldDivPow f L0 r γ = dpFoldDivPow f L r γ
  rw [hfold_eq]
  -- Every α ∈ Lout satisfies ¬(∀ i, α i ≤ γ i)
  have hout : ∀ α ∈ Lout, ¬∀ i : Fin m, α i ≤ γ i := by
    intro α hα hle
    simp only [Lout, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hα
    apply hα.2
    rw [List.mem_filter]
    exact ⟨mem_boxList.mpr hle, decide_eq_true (hNz α hα.1)⟩
  suffices hgen : ∀ (M : List (Fin m → ℕ)), (∀ α ∈ M, ¬∀ i : Fin m, α i ≤ γ i) →
      ∀ (A : ℕ → DPSeries F m) (k : ℕ) (β : Fin m → ℕ), (∀ i, β i ≤ γ i) →
        dpCauchyMul A (dpFoldDivPow f M) k β = A k β by
    exact (hgen Lout hout (dpFoldDivPow f L0) r γ (fun _ => le_refl _)).symm
  intro M hM
  induction M with
  | nil =>
    intro A k β _; rw [dpFoldDivPow_nil, dpCauchyMul_one_right]
  | cons a t ih =>
    intro A k β hβ
    rw [dpFoldDivPow_cons, ← dpCauchyMul_assoc]
    rw [ih (fun α hα => hM α (List.mem_cons_of_mem a hα)) _ k β hβ]
    exact dpCauchyMul_mono_of_not_le A (f a) (hM a (List.mem_cons_self ..)) k β hβ

/-- **Divided-Power Addition Formula:** `(u + v)^{(r)} = ∑_{k=0}^r u^{(k)} * v^{(r - k)}`. -/
lemma dpSeriesDivPow_add {F : Type*} [CommRing F] {m : ℕ}
    (u v : DPSeries F m) (r : ℕ) :
    dpSeriesDivPow (u + v) r =
      ∑ k ∈ Finset.range (r + 1), dpSeriesMul (dpSeriesDivPow u k) (dpSeriesDivPow v (r - k)) := by
  funext γ
  set L0 := (boxList γ).filter fun α => decide (α ≠ 0)
  have hL0_nz : ∀ α ∈ L0, α ≠ 0 := fun α hα => of_decide_eq_true (List.mem_filter.mp hα).2
  have hfold_add : ∀ (L : List (Fin m → ℕ)), (∀ α ∈ L, α ≠ 0) →
      dpFoldDivPow (u + v) L = dpCauchyMul (dpFoldDivPow u L) (dpFoldDivPow v L) := by
    intro L hnz
    induction L with
    | nil => simp [dpFoldDivPow_nil, dpCauchyMul_one_left]
    | cons a t ih =>
      rw [dpFoldDivPow_cons, dpFoldDivPow_cons, dpFoldDivPow_cons,
          ih (fun α hα => hnz α (List.mem_cons_of_mem a hα))]
      have ha : a ≠ 0 := hnz a (List.mem_cons_self ..)
      rw [Pi.add_apply, dpMonoDivPowSeq_add (u a) (v a) ha]
      -- Rearrange (A * B) * (C * D) = (A * C) * (B * D)
      rw [dpCauchyMul_assoc, dpCauchyMul_assoc]
      congr 1
      rw [← dpCauchyMul_assoc, dpCauchyMul_comm (dpMonoDivPowSeq (v a) a), dpCauchyMul_assoc]
  have hL0_eq := hfold_add L0 hL0_nz
  change dpFoldDivPow (u + v) L0 r γ = _
  rw [hL0_eq]
  simp only [dpCauchyMul, Finset.sum_apply, dpSeriesMul]
  refine Finset.sum_congr rfl fun k hk => ?_
  refine Finset.sum_congr rfl fun α hα => ?_
  have hαle := mem_dpBoxLe.mp hα
  have hu_eq : dpFoldDivPow u L0 k α = dpSeriesDivPow u k α :=
    (dpSeriesDivPow_eq_fold u k α L0 ((nodup_boxList γ).filter _)
      (fun δ hδ hnz => List.mem_filter.mpr
        ⟨mem_boxList.mpr (fun i => le_trans (hδ i) (hαle i)), decide_eq_true hnz⟩)
      hL0_nz).symm
  have hv_eq : dpFoldDivPow v L0 (r - k) (fun i => γ i - α i) =
      dpSeriesDivPow v (r - k) (fun i => γ i - α i) :=
    (dpSeriesDivPow_eq_fold v (r - k) (fun i => γ i - α i) L0 ((nodup_boxList γ).filter _)
      (fun δ hδ hnz => List.mem_filter.mpr
        ⟨mem_boxList.mpr (fun i => le_trans (hδ i) (Nat.sub_le _ _)), decide_eq_true hnz⟩)
      hL0_nz).symm
  rw [hu_eq, hv_eq]

lemma dpSeriesDivPow_zero_r {F : Type*} [CommRing F] {m : ℕ} (f : DPSeries F m) :
    dpSeriesDivPow f 0 = dpSeriesOne := by
  funext γ
  exact congrFun (dpFoldDivPow_zero_r f _) γ

lemma dpSeriesDivPow_zero_f {F : Type*} [CommRing F] {m : ℕ} (r : ℕ) :
    dpSeriesDivPow (0 : DPSeries F m) r = if r = 0 then dpSeriesOne else 0 := by
  funext γ
  set L0 := (boxList γ).filter fun α => decide (α ≠ 0)
  change dpFoldDivPow (0 : DPSeries F m) L0 r γ = _
  have h : ∀ (L : List (Fin m → ℕ)), dpFoldDivPow (0 : DPSeries F m) L = dpCauchyOne := by
    intro L
    induction L with
    | nil => rfl
    | cons a t ih =>
      rw [dpFoldDivPow_cons, ih, Pi.zero_apply, dpMonoDivPowSeq_zero_c, dpCauchyMul_one_left]
  rw [h L0]
  unfold dpCauchyOne
  split_ifs <;> rfl

lemma dpSeriesDivPow_monomial {F : Type*} [CommRing F] {m : ℕ}
    (c : F) {α : Fin m → ℕ} (hα : α ≠ 0) (r : ℕ) :
    dpSeriesDivPow (fun β => if β = α then c else 0) r =
      fun γ => if γ = fun i => r * α i then c ^ r * (dpMonPowCoeff α r : F) else 0 := by
  funext γ
  by_cases hαle : ∀ i, α i ≤ γ i
  · have hmem : α ∈ (boxList γ).filter (fun β => decide (β ≠ 0)) :=
      List.mem_filter.mpr ⟨mem_boxList.mpr hαle, decide_eq_true hα⟩
    have hnodup : ((boxList γ).filter (fun β => decide (β ≠ 0))).Nodup :=
      (nodup_boxList γ).filter _
    set L0 := (boxList γ).filter (fun β => decide (β ≠ 0))
    set Lrest := L0.erase α
    have hperm : L0.Perm (α :: Lrest) := List.perm_cons_erase hmem
    change dpFoldDivPow (fun β => if β = α then c else 0) L0 r γ = _
    rw [dpFoldDivPow_perm _ hperm, dpFoldDivPow_cons]
    have hrest : dpFoldDivPow (fun β => if β = α then c else 0) Lrest = dpCauchyOne := by
      have hne : ∀ β ∈ Lrest, β ≠ α := fun β hβ h =>
        (List.nodup_cons.mp (hperm.nodup_iff.mp hnodup)).1 (h ▸ hβ)
      clear hperm hmem hnodup
      revert hne
      induction Lrest with
      | nil => intro _; rfl
      | cons b t ih =>
        intro hne
        rw [dpFoldDivPow_cons, ih (fun β hβ => hne β (List.mem_cons_of_mem b hβ))]
        rw [ite_eq_right (hne b (List.mem_cons_self ..)), dpMonoDivPowSeq_zero_c, dpCauchyMul_one_left]
    rw [hrest, dpCauchyMul_one_right, ite_eq_left rfl]
    rfl
  · cases r with
    | zero =>
      rw [dpSeriesDivPow_zero_r]
      simp only [dpSeriesOne, dpMonPowCoeff_zero, pow_zero, Nat.cast_one, mul_one, zero_mul]
      rfl
    | succ r =>
      have hneq : γ ≠ fun i => (r + 1) * α i := by
        intro heq; apply hαle; intro i
        rw [heq]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos r)
      rw [ite_eq_right hneq]
      set L0 := (boxList γ).filter (fun β => decide (β ≠ 0))
      change dpFoldDivPow (fun β => if β = α then c else 0) L0 (r + 1) γ = 0
      have hnotmem : α ∉ L0 := fun hm => hαle (mem_boxList.mp (List.mem_filter.mp hm).1)
      have hfold : dpFoldDivPow (fun β => if β = α then c else 0) L0 = dpCauchyOne := by
        have hne : ∀ β ∈ L0, β ≠ α := fun β hβ h => hnotmem (h ▸ hβ)
        clear hnotmem
        revert hne
        induction L0 with
        | nil => intro _; rfl
        | cons b t ih =>
          intro hne
          rw [dpFoldDivPow_cons, ih (fun β hβ => hne β (List.mem_cons_of_mem b hβ))]
          rw [ite_eq_right (hne b (List.mem_cons_self ..)), dpMonoDivPowSeq_zero_c, dpCauchyMul_one_left]
      rw [hfold]; simp [dpCauchyOne]

lemma dpSeriesDivPow_one_r {F : Type*} [CommRing F] {m : ℕ}
    {f : DPSeries F m} (hf : InMaxIdeal f) :
    dpSeriesDivPow f 1 = f := by
  funext γ
  by_cases hγ : γ = 0
  · subst hγ
    have hL0 : ((boxList (0 : Fin m → ℕ)).filter fun α => decide (α ≠ 0)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro α hα
      have hle := mem_boxList.mp hα
      have h0 : α = 0 := funext fun i => Nat.eq_zero_of_le_zero (hle i)
      simp [h0]
    change dpFoldDivPow f _ 1 0 = f 0
    rw [hL0, dpFoldDivPow_nil, inMaxIdeal_iff.mp hf]
    rfl
  · set L0 := (boxList γ).filter fun α => decide (α ≠ 0)
    have hfold1 : ∀ (L : List (Fin m → ℕ)), L.Nodup →
        dpFoldDivPow f L 1 = fun β => if β ∈ L then f β else 0 := by
      intro L hnd
      induction L with
      | nil => funext β; simp [dpFoldDivPow_nil, dpCauchyOne]
      | cons a t ih =>
        rw [dpFoldDivPow_cons]
        have hnd' := List.nodup_cons.mp hnd
        have ht0 : dpFoldDivPow f t 0 = dpSeriesOne := dpFoldDivPow_zero_r f t
        funext β
        simp only [dpCauchyMul, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
          Nat.sub_zero, Nat.sub_self, Pi.add_apply]
        have h0a : dpMonoDivPowSeq (f a) a 0 = dpSeriesOne := by
          funext δ
          simp only [dpMonoDivPowSeq, dpMonPowCoeff_zero, pow_zero, Nat.cast_one, mul_one, zero_mul, dpSeriesOne]
          rfl
        have h1a : dpMonoDivPowSeq (f a) a 1 = fun δ => if δ = a then f a else 0 := by
          funext δ
          have h1 : (fun i : Fin m => 1 * a i) = a := funext fun _ => one_mul _
          simp [dpMonoDivPowSeq, dpMonPowCoeff_one]
        rw [h0a, h1a, ht0, dpSeriesMul_one_left, dpSeriesMul_one_right, ih hnd'.2]
        by_cases hβa : β = a
        · subst hβa; simp [hnd'.1]
        · simp [hβa]
    change dpFoldDivPow f L0 1 γ = f γ
    rw [hfold1 L0 ((nodup_boxList γ).filter _)]
    have hmem : γ ∈ L0 := List.mem_filter.mpr ⟨mem_boxList.mpr (fun _ => le_refl _), decide_eq_true hγ⟩
    simp [hmem]

lemma dpSeriesDivPow_smul {F : Type*} [CommRing F] {m : ℕ}
    (c : F) (f : DPSeries F m) (r : ℕ) :
    dpSeriesDivPow (fun α => c * f α) r = fun γ => c ^ r * dpSeriesDivPow f r γ := by
  funext γ
  set L0 := (boxList γ).filter fun α => decide (α ≠ 0)
  suffices h : ∀ (L : List (Fin m → ℕ)) (k : ℕ),
      dpFoldDivPow (fun α => c * f α) L k = fun β => c ^ k * dpFoldDivPow f L k β by
    exact congrFun (h L0 r) γ
  intro L
  induction L with
  | nil =>
    intro k; funext β
    simp only [dpFoldDivPow_nil, dpCauchyOne]
    split_ifs with hk <;> simp [hk]
  | cons a t ih =>
    intro k
    rw [dpFoldDivPow_cons, dpFoldDivPow_cons]
    funext β
    simp only [dpCauchyMul, Finset.sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjle : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hmono : dpMonoDivPowSeq (c * f a) a j = fun δ => c ^ j * dpMonoDivPowSeq (f a) a j δ := by
      funext δ; unfold dpMonoDivPowSeq; split_ifs <;> ring
    rw [hmono, ih (k - j), dpSeriesMul_smul_left, dpSeriesMul_smul_right]
    dsimp only
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hjle]

lemma dpSeriesDivPow_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    (f : DPSeries R m) (r : ℕ) :
    dpSeriesMap φ (dpSeriesDivPow f r) = dpSeriesDivPow (dpSeriesMap φ f) r := by
  funext γ
  set L0 := (boxList γ).filter fun α => decide (α ≠ 0)
  suffices h : ∀ (L : List (Fin m → ℕ)) (k : ℕ),
      dpSeriesMap φ (dpFoldDivPow f L k) = dpFoldDivPow (dpSeriesMap φ f) L k by
    exact congrFun (h L0 r) γ
  intro L
  induction L with
  | nil =>
    intro k; funext β
    simp only [dpFoldDivPow_nil, dpSeriesMap, dpCauchyOne]
    split_ifs <;> simp [dpSeriesOne]
  | cons a t ih =>
    intro k
    rw [dpFoldDivPow_cons, dpFoldDivPow_cons]
    funext β
    simp only [dpSeriesMap, dpCauchyMul, Finset.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : dpSeriesMap φ (dpMonoDivPowSeq (f a) a j) =
        dpMonoDivPowSeq (dpSeriesMap φ f a) a j := by
      funext δ; unfold dpSeriesMap dpMonoDivPowSeq; split_ifs <;> simp
    have h2 := congrFun (dpSeriesMul_map φ (dpMonoDivPowSeq (f a) a j) (dpFoldDivPow f t (k - j))) β
    rw [h1, ih (k - j)] at h2
    exact h2

/-- Filtration behavior of divided powers: `f ∈ m^{(k)}` (`k ≥ 1`) implies `f^{(r)} ∈ m^{(r k)}`. -/
lemma dpSeriesDivPow_inFiltration {F : Type*} [CommRing F] {m k : ℕ}
    {f : DPSeries F m} (hf : InFiltration k f) (r : ℕ) :
    InFiltration (r * k) (dpSeriesDivPow f r) := by
  intro γ hγ
  set L0 := (boxList γ).filter fun α => decide (α ≠ 0)
  change dpFoldDivPow f L0 r γ = 0
  suffices h : ∀ (L : List (Fin m → ℕ)) (s : ℕ), InFiltration (s * k) (dpFoldDivPow f L s) by
    exact h L0 r γ hγ
  intro L
  induction L with
  | nil =>
    intro s β hβ
    cases s with
    | zero => simp at hβ
    | succ s => simp [dpFoldDivPow_nil, dpCauchyOne]
  | cons a t ih =>
    intro s β hβ
    rw [dpFoldDivPow_cons]
    simp only [dpCauchyMul, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjle : j ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hmono : InFiltration (j * k) (dpMonoDivPowSeq (f a) a j) := by
      intro δ hδ
      unfold dpMonoDivPowSeq
      split_ifs with hδa
      · subst hδa
        by_cases hj0 : j = 0
        · subst hj0; simp at hδ
        · have hdeg : dpTotalDeg (fun i => j * a i) = j * dpTotalDeg a := by
            simp [dpTotalDeg, Finset.mul_sum]
          rw [hdeg] at hδ
          have ha_lt : dpTotalDeg a < k := by nlinarith
          rw [hf a ha_lt, zero_pow hj0, zero_mul]
      · rfl
    have hmul := dpSeriesMul_inFiltration hmono (ih (s - j))
    have hmul_eq : j * k + (s - j) * k = s * k := by
      rw [← Nat.add_mul, Nat.add_sub_of_le hjle]
    rw [hmul_eq] at hmul
    exact hmul β hβ

/-- Product rule `f^{(a)} * f^{(b)} = choose(a + b, a) • f^{(a + b)}` in `O((m))`. -/
lemma dpSeriesDivPow_mul {F : Type*} [CommRing F] {m : ℕ}
    (f : DPSeries F m) (a b : ℕ) :
    dpSeriesMul (dpSeriesDivPow f a) (dpSeriesDivPow f b) =
      fun γ => ((a + b).choose a : F) * dpSeriesDivPow f (a + b) γ := by
  funext γ
  set L0 := (boxList γ).filter fun α => decide (α ≠ 0)
  have hL0_nz : ∀ α ∈ L0, α ≠ 0 := fun α hα => of_decide_eq_true (List.mem_filter.mp hα).2
  suffices h : ∀ (L : List (Fin m → ℕ)), (∀ α ∈ L, α ≠ 0) →
      ∀ (a b : ℕ), dpSeriesMul (dpFoldDivPow f L a) (dpFoldDivPow f L b) =
        fun β => ((a + b).choose a : F) * dpFoldDivPow f L (a + b) β by
    have hL := congrFun (h L0 hL0_nz a b) γ
    have hlhs : dpSeriesMul (dpSeriesDivPow f a) (dpSeriesDivPow f b) γ =
        dpSeriesMul (dpFoldDivPow f L0 a) (dpFoldDivPow f L0 b) γ := by
      unfold dpSeriesMul
      refine Finset.sum_congr rfl fun α hα => ?_
      have hαle := mem_dpBoxLe.mp hα
      have ha_eq := dpSeriesDivPow_eq_fold f a α L0 ((nodup_boxList γ).filter _)
        (fun δ hδ hnz => List.mem_filter.mpr
          ⟨mem_boxList.mpr (fun i => le_trans (hδ i) (hαle i)), decide_eq_true hnz⟩) hL0_nz
      have hb_eq := dpSeriesDivPow_eq_fold f b (fun i => γ i - α i) L0 ((nodup_boxList γ).filter _)
        (fun δ hδ hnz => List.mem_filter.mpr
          ⟨mem_boxList.mpr (fun i => le_trans (hδ i) (Nat.sub_le _ _)), decide_eq_true hnz⟩) hL0_nz
      rw [ha_eq, hb_eq]
    rw [hlhs, hL]; rfl
  intro L hnz
  induction L with
  | nil =>
    intro a b
    cases a with
    | zero =>
      cases b with
      | zero => funext β; simp [dpFoldDivPow_nil, dpCauchyOne, dpSeriesMul_one_left]
      | succ b => funext β; simp [dpFoldDivPow_nil, dpCauchyOne, dpSeriesMul_zero_right]
    | succ a =>
      funext β; simp [dpFoldDivPow_nil, dpCauchyOne, dpSeriesMul_zero_left]
  | cons u t ih =>
    intro a b
    have hu : u ≠ 0 := hnz u (List.mem_cons_self ..)
    have ht := ih (fun α hα => hnz α (List.mem_cons_of_mem u hα))
    simp only [dpFoldDivPow_cons, dpCauchyMul]
    rw [dpSeriesMul_sum_left]
    simp_rw [dpSeriesMul_sum_right]
    have hmono_mul : ∀ x y : ℕ,
        dpSeriesMul (dpMonoDivPowSeq (f u) u x) (dpMonoDivPowSeq (f u) u y) =
          fun β => ((x + y).choose x : F) * dpMonoDivPowSeq (f u) u (x + y) β := by
      intro x y; funext β
      unfold dpSeriesMul dpMonoDivPowSeq
      by_cases hβ : β = fun i => (x + y) * u i
      · subst hβ
        rw [ite_eq_left rfl]
        rw [Finset.sum_eq_single (fun i => x * u i)]
        · have hsub : (fun i => (x + y) * u i - x * u i) = fun i => y * u i := funext fun i => by
            rw [Nat.add_mul]; omega
          rw [ite_eq_left rfl, ite_eq_left hsub]
          have hch := congrArg (Nat.cast (R := F)) (dpMonPowCoeff_mul_choose hu x y)
          simp only [Nat.cast_mul, Nat.cast_prod] at hch
          calc f u ^ x * (dpMonPowCoeff u x : F) * (f u ^ y * (dpMonPowCoeff u y : F)) *
                  (∏ i : Fin m, (((x + y) * u i).choose (x * u i) : F))
              = f u ^ (x + y) *
                  ((dpMonPowCoeff u x : F) * (dpMonPowCoeff u y : F) *
                   (∏ i : Fin m, (((x + y) * u i).choose (x * u i) : F))) := by rw [pow_add]; ring
            _ = f u ^ (x + y) * (((x + y).choose x : F) * (dpMonPowCoeff u (x + y) : F)) := by rw [hch]
            _ = _ := by ring
        · intro δ _ hδ; simp [hδ]
        · intro hnot; exact (hnot (mem_dpBoxLe.mpr fun i => Nat.mul_le_mul_right _ (Nat.le_add_right x y))).elim
      · rw [ite_eq_right hβ, mul_zero]
        refine Finset.sum_eq_zero fun δ hδ => ?_
        by_cases h1 : δ = fun i => x * u i
        · subst h1
          have h2 : (fun i => β i - x * u i) ≠ fun i => y * u i := by
            intro heq; apply hβ; funext i
            have hi := congrFun heq i; have hle := mem_dpBoxLe.mp hδ i
            rw [Nat.add_mul]; omega
          simp [h2]
        · simp [h1]
    -- Expand and regroup by s = i + j using Vandermonde
    funext β
    simp only [Finset.sum_apply]
    have hrearr : ∀ i ∈ Finset.range (a + 1), ∀ j ∈ Finset.range (b + 1),
        dpSeriesMul (dpSeriesMul (dpMonoDivPowSeq (f u) u i) (dpFoldDivPow f t (a - i)))
                    (dpSeriesMul (dpMonoDivPowSeq (f u) u j) (dpFoldDivPow f t (b - j))) β =
        (((i + j).choose i : F) * ((a + b - (i + j)).choose (a - i) : F)) *
          dpSeriesMul (dpMonoDivPowSeq (f u) u (i + j)) (dpFoldDivPow f t (a + b - (i + j))) β := by
      intro i hi j hj
      have hia : i ≤ a := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hjb : j ≤ b := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have h4 :
          dpSeriesMul (dpSeriesMul (dpMonoDivPowSeq (f u) u i) (dpFoldDivPow f t (a - i)))
                      (dpSeriesMul (dpMonoDivPowSeq (f u) u j) (dpFoldDivPow f t (b - j))) =
          dpSeriesMul (dpSeriesMul (dpMonoDivPowSeq (f u) u i) (dpMonoDivPowSeq (f u) u j))
                      (dpSeriesMul (dpFoldDivPow f t (a - i)) (dpFoldDivPow f t (b - j))) := by
        rw [dpSeriesMul_assoc, dpSeriesMul_assoc]
        congr 1
        rw [← dpSeriesMul_assoc, dpSeriesMul_comm (dpFoldDivPow f t (a - i)), dpSeriesMul_assoc]
      rw [h4, hmono_mul i j, ht (a - i) (b - j), dpSeriesMul_smul_left, dpSeriesMul_smul_right]
      have hsub_eq : a - i + (b - j) = a + b - (i + j) := by omega
      rw [hsub_eq]; ring
    trans (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
        (((i + j).choose i : F) * ((a + b - (i + j)).choose (a - i) : F)) *
          dpSeriesMul (dpMonoDivPowSeq (f u) u (i + j)) (dpFoldDivPow f t (a + b - (i + j))) β)
    · exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hrearr i hi j hj
    · -- Group by s = i + j ∈ range (a + b + 1)
      rw [Finset.mul_sum]
      have hvand : ∀ s ∈ Finset.range (a + b + 1),
          ((a + b).choose a : F) *
            dpSeriesMul (dpMonoDivPowSeq (f u) u s) (dpFoldDivPow f t (a + b - s)) β =
          (∑ i ∈ Finset.range (s + 1),
            if i ≤ a ∧ s - i ≤ b then
              (((s.choose i : F) * ((a + b - s).choose (a - i) : F)) *
                dpSeriesMul (dpMonoDivPowSeq (f u) u s) (dpFoldDivPow f t (a + b - s)) β)
            else 0) := by
        intro s hs
        have hsl : s ≤ a + b := Nat.le_of_lt_succ (Finset.mem_range.mp hs)
        have hite : ∀ i,
            (if i ≤ a ∧ s - i ≤ b then
              (((s.choose i : F) * ((a + b - s).choose (a - i) : F)) *
                dpSeriesMul (dpMonoDivPowSeq (f u) u s) (dpFoldDivPow f t (a + b - s)) β)
             else 0) =
            (if i ≤ a ∧ s - i ≤ b then ((s.choose i : F) * ((a + b - s).choose (a - i) : F)) else 0) *
              dpSeriesMul (dpMonoDivPowSeq (f u) u s) (dpFoldDivPow f t (a + b - s)) β := by
          intro i; split_ifs <;> ring
        simp_rw [hite, ← Finset.sum_mul]
        congr 1
        have hnat : (a + b).choose a =
            ∑ i ∈ Finset.range (s + 1),
              if i ≤ a ∧ s - i ≤ b then s.choose i * (a + b - s).choose (a - i) else 0 := by
          have hv : ∀ n m k : ℕ, (n + m).choose k =
              ∑ x ∈ Finset.range (k + 1), n.choose x * m.choose (k - x) := by
            intro n
            induction n with
            | zero =>
              intro m k
              rw [zero_add, Finset.sum_eq_single 0]
              · simp
              · intro x _ hx; rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hx), zero_mul]
              · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.succ_pos k))).elim
            | succ n ih =>
              intro m k
              cases k with
              | zero => simp
              | succ k =>
                rw [Nat.succ_add, Nat.choose_succ_succ, ih m k, ih m (k + 1)]
                rw [Finset.sum_range_succ' (fun x => (n + 1).choose x * m.choose (k + 1 - x)) (k + 1)]
                simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub,
                  Nat.choose_succ_succ, add_mul, Finset.sum_add_distrib]
                rw [Finset.sum_range_succ' (fun x => n.choose x * m.choose (k + 1 - x)) (k + 1)]
                simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
                ring
          have hvs := hv s (a + b - s) a
          rw [Nat.add_sub_of_le hsl] at hvs
          rw [hvs]
          -- Compare sums over range (a + 1) and range (s + 1)
          have h1 : ∑ x ∈ Finset.range (a + 1), s.choose x * (a + b - s).choose (a - x) =
              ∑ x ∈ Finset.range (a + 1),
                if x ≤ s then s.choose x * (a + b - s).choose (a - x) else 0 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs with hxs
            · rfl
            · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hxs), zero_mul]
          have h2 : ∑ x ∈ Finset.range (s + 1),
                (if x ≤ a ∧ s - x ≤ b then s.choose x * (a + b - s).choose (a - x) else 0) =
              ∑ x ∈ Finset.range (s + 1),
                if x ≤ a then s.choose x * (a + b - s).choose (a - x) else 0 := by
            refine Finset.sum_congr rfl fun x hx => ?_
            have hxs : x ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp hx)
            by_cases hxa : x ≤ a
            · by_cases hsb : s - x ≤ b
              · simp [hxa, hsb]
              · simp only [hxa, hsb, and_false, ↓reduceIte, ↓reduceIte]
                have hgt : a + b - s < a - x := by omega
                rw [Nat.choose_eq_zero_of_lt hgt, mul_zero]
            · simp [hxa]
          rw [h1, h2]
          by_cases has : a ≤ s
          · rw [← Finset.sum_filter, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
          · rw [← Finset.sum_filter, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
        have hcast := congrArg (Nat.cast (R := F)) hnat
        rw [hcast, Nat.cast_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      rw [Finset.sum_congr rfl hvand]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      symm
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨s, i⟩ hp
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
      · intro ⟨s₁, i₁⟩ h₁ ⟨s₂, i₂⟩ h₂ heq
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at h₁ h₂
        have hi : i₁ = i₂ := congrArg Sigma.fst heq
        subst hi
        have hsub : s₁ - i₁ = s₂ - i₁ := eq_of_heq (Sigma.mk.inj heq).2
        have hs : s₁ = s₂ := by omega
        subst hs; rfl
      · intro ⟨i, j⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        refine ⟨⟨i + j, i⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range]; omega
        · simp
      · intro ⟨s, i⟩ hp
        simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hp
        have hadd : i + (s - i) = s := by omega
        rw [hadd]

/-- Divided-power chain rule `∂_j(f^{(r+1)}) = ∂_j(f) * f^{(r)}` for `f ∈ m((m))`. -/
lemma dpPartial_divPow {F : Type*} [CommRing F] {m : ℕ}
    (j : Fin m) {f : DPSeries F m} (_hf : InMaxIdeal f) (r : ℕ) :
    dpPartial j (dpSeriesDivPow f (r + 1)) = dpSeriesMul (dpPartial j f) (dpSeriesDivPow f r) := by
  funext γ
  set γ' := Function.update γ j (γ j + 1)
  set L0 := (boxList γ').filter fun α => decide (α ≠ 0)
  have hL0_nz : ∀ α ∈ L0, α ≠ 0 := fun α hα => of_decide_eq_true (List.mem_filter.mp hα).2
  have hL0_nd : L0.Nodup := (nodup_boxList γ').filter _
  -- First prove the identity for dpFoldDivPow on any nodup list L of nonzero multi-indices
  have hmono_deriv : ∀ (c : F) {α : Fin m → ℕ}, α ≠ 0 → ∀ k : ℕ,
      dpPartial j (dpMonoDivPowSeq c α (k + 1)) =
        dpSeriesMul (dpPartial j (fun β => if β = α then c else 0)) (dpMonoDivPowSeq c α k) := by
    intro c α hα k
    funext δ
    simp only [dpPartial, dpMonoDivPowSeq, dpSeriesMul]
    by_cases hαj : α j = 0
    · have hlhs : Function.update δ j (δ j + 1) ≠ fun i => (k + 1) * α i := by
        intro h; have hj := congrFun h j; simp [hαj] at hj
      rw [ite_eq_right hlhs]
      symm
      refine Finset.sum_eq_zero fun β _ => ?_
      have hne : Function.update β j (β j + 1) ≠ α := by
        intro h; have hj := congrFun h j; simp [hαj] at hj
      simp [hne]
    · set α' := Function.update α j (α j - 1)
      have hα'_upd : Function.update α' j (α' j + 1) = α := by
        funext i
        by_cases hij : i = j
        · subst hij; simp only [α', Function.update_self]; omega
        · simp [α', Function.update_of_ne hij]
      by_cases hδ : δ = fun i => α' i + k * α i
      · subst hδ
        have hupd : Function.update (fun i => α' i + k * α i) j ((α' j + k * α j) + 1) =
            fun i => (k + 1) * α i := by
          funext i
          by_cases hij : i = j
          · subst hij; simp only [α', Function.update_self, Nat.succ_mul]; omega
          · simp only [α', Function.update_of_ne hij, Nat.succ_mul]; omega
        rw [ite_eq_left hupd]
        symm
        rw [Finset.sum_eq_single α']
        · have hsub : (fun i => α' i + k * α i - α' i) = fun i => k * α i := funext fun i => by omega
          rw [hα'_upd, ite_eq_left rfl, ite_eq_left hsub]
          -- Factorial identity: dpMonPowCoeff α k * ∏ (α' i + k * α i).choose (α' i) = dpMonPowCoeff α (k + 1)
          have hnat : dpMonPowCoeff α k * (∏ i : Fin m, (α' i + k * α i).choose (α' i)) =
              dpMonPowCoeff α (k + 1) := by
            have hpos : 0 < (k + 1).factorial * ∏ i : Fin m, (α i).factorial ^ (k + 1) :=
              Nat.mul_pos (Nat.factorial_pos _)
                (nat_finset_prod_pos _ _ fun i _ => pow_pos (Nat.factorial_pos _) _)
            apply Nat.eq_of_mul_eq_mul_right hpos
            rw [dpMonPowCoeff_mul_eq hα (k + 1)]
            have hchoose_prod :
                (∏ i : Fin m, (α' i + k * α i).choose (α' i)) *
                  ((∏ i : Fin m, (α' i).factorial) * (∏ i : Fin m, (k * α i).factorial)) =
                ∏ i : Fin m, (α' i + k * α i).factorial := by
              rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i _ => ?_
              have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right (α' i) (k * α i))
              rw [Nat.add_sub_cancel_left] at h; linarith
            -- Multiply both sides by (α j)! / (α' j)! = α j and by (k + 1)! / k! = k + 1
            have hαj_pos : 0 < α j := Nat.pos_of_ne_zero hαj
            have hfac_α' : (α j) * (∏ i : Fin m, (α' i).factorial) = ∏ i : Fin m, (α i).factorial := by
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
                  ← Finset.mul_prod_erase _ (fun i => (α i).factorial) (Finset.mem_univ j)]
              have hrest : ∏ i ∈ Finset.univ.erase j, (α' i).factorial =
                  ∏ i ∈ Finset.univ.erase j, (α i).factorial :=
                Finset.prod_congr rfl fun i hi => by
                  simp [α', Function.update_of_ne (Finset.ne_of_mem_erase hi)]
              rw [hrest, ← mul_assoc]
              congr 1
              simp only [α', Function.update_self]
              exact Nat.mul_factorial_pred (Nat.ne_of_gt hαj_pos)
            have hfac_top : ((k + 1) * α j) * (∏ i : Fin m, (α' i + k * α i).factorial) =
                ∏ i : Fin m, ((k + 1) * α i).factorial := by
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
                  ← Finset.mul_prod_erase _ (fun i => ((k + 1) * α i).factorial) (Finset.mem_univ j)]
              have hrest : ∏ i ∈ Finset.univ.erase j, (α' i + k * α i).factorial =
                  ∏ i ∈ Finset.univ.erase j, ((k + 1) * α i).factorial :=
                Finset.prod_congr rfl fun i hi => by
                  simp only [α', Function.update_of_ne (Finset.ne_of_mem_erase hi), Nat.succ_mul]
                  rw [add_comm]
              rw [hrest, ← mul_assoc]
              congr 1
              simp only [α', Function.update_self]
              have heq_sub : α j - 1 + k * α j = (k + 1) * α j - 1 := by rw [Nat.succ_mul]; omega
              rw [heq_sub]
              exact Nat.mul_factorial_pred (Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos k) hαj_pos))
            have hpow_succ : (∏ i : Fin m, (α i).factorial ^ (k + 1)) =
                (∏ i : Fin m, (α i).factorial ^ k) * (∏ i : Fin m, (α i).factorial) := by
              simp_rw [pow_succ, Finset.prod_mul_distrib]
            rw [Nat.factorial_succ, hpow_succ, ← hfac_α', ← hfac_top]
            have hmk := dpMonPowCoeff_mul_eq hα k
            calc dpMonPowCoeff α k * (∏ i : Fin m, (α' i + k * α i).choose (α' i)) *
                    ((k + 1) * k.factorial * ((∏ i : Fin m, (α i).factorial ^ k) *
                      (α j * ∏ i : Fin m, (α' i).factorial)))
                = ((k + 1) * α j) *
                    ((∏ i : Fin m, (α' i + k * α i).choose (α' i)) *
                     ((∏ i : Fin m, (α' i).factorial) *
                      (dpMonPowCoeff α k * (k.factorial * ∏ i : Fin m, (α i).factorial ^ k)))) := by ring
              _ = ((k + 1) * α j) *
                    ((∏ i : Fin m, (α' i + k * α i).choose (α' i)) *
                     ((∏ i : Fin m, (α' i).factorial) * (∏ i : Fin m, (k * α i).factorial))) := by rw [hmk]
              _ = ((k + 1) * α j) * ∏ i : Fin m, (α' i + k * α i).factorial := by rw [hchoose_prod]
          have hcast := congrArg (Nat.cast (R := F)) hnat
          simp only [Nat.cast_mul, Nat.cast_prod] at hcast
          rw [← hcast, pow_succ]; ring
        · intro β _ hβ
          have hne : Function.update β j (β j + 1) ≠ α := by
            intro h; apply hβ; funext i
            have hi := congrFun h i
            by_cases hij : i = j
            · subst hij; simp only [Function.update_self] at hi; simp only [α', Function.update_self]; omega
            · simpa [α', Function.update_of_ne hij] using hi
          simp [hne]
        · intro hnot; exact (hnot (mem_dpBoxLe.mpr fun i => Nat.le_add_right _ _)).elim
      · have hne_lhs : Function.update δ j (δ j + 1) ≠ fun i => (k + 1) * α i := by
          intro h; apply hδ; funext i
          have hi := congrFun h i
          by_cases hij : i = j
          · subst hij; simp only [Function.update_self, Nat.succ_mul] at hi
            simp only [α', Function.update_self]; omega
          · simp only [Function.update_of_ne hij, Nat.succ_mul] at hi
            simp only [α', Function.update_of_ne hij]; omega
        rw [ite_eq_right hne_lhs]
        symm
        refine Finset.sum_eq_zero fun β hβ => ?_
        by_cases h1 : Function.update β j (β j + 1) = α
        · have hβα' : β = α' := by
            funext i
            have hi := congrFun h1 i
            by_cases hij : i = j
            · subst hij; simp only [Function.update_self] at hi; simp only [α', Function.update_self]; omega
            · simpa [α', Function.update_of_ne hij] using hi
          subst hβα'
          have h2 : (fun i => δ i - α' i) ≠ fun i => k * α i := by
            intro heq; apply hδ; funext i
            have hi := congrFun heq i; have hle := mem_dpBoxLe.mp hβ i; omega
          simp [h2]
        · simp [h1]
  -- Now prove the fold derivative identity by induction on L
  have hfold_deriv : ∀ (L : List (Fin m → ℕ)), L.Nodup → (∀ α ∈ L, α ≠ 0) → ∀ k : ℕ,
      dpPartial j (dpFoldDivPow f L (k + 1)) =
        dpSeriesMul (dpPartial j (fun β => if β ∈ L then f β else 0)) (dpFoldDivPow f L k) := by
    intro L hnd hnz
    induction L with
    | nil =>
      intro k; funext β; simp [dpFoldDivPow_nil, dpCauchyOne, dpPartial, dpSeriesMul]
    | cons a t ih =>
      intro k
      have hnd' := List.nodup_cons.mp hnd
      have ha : a ≠ 0 := hnz a (List.mem_cons_self ..)
      have ht := ih hnd'.2 (fun α hα => hnz α (List.mem_cons_of_mem a hα))
      rw [dpFoldDivPow_cons]
      simp only [dpCauchyMul, dpPartial_sum]
      have hterm : ∀ i ∈ Finset.range (k + 2),
          dpPartial j (dpSeriesMul (dpMonoDivPowSeq (f a) a i) (dpFoldDivPow f t (k + 1 - i))) =
          (if 0 < i then
            dpSeriesMul (dpPartial j (fun β => if β = a then f a else 0))
              (dpSeriesMul (dpMonoDivPowSeq (f a) a (i - 1)) (dpFoldDivPow f t (k + 1 - i)))
           else 0) +
          (if i ≤ k then
            dpSeriesMul (dpPartial j (fun β => if β ∈ t then f β else 0))
              (dpSeriesMul (dpMonoDivPowSeq (f a) a i) (dpFoldDivPow f t (k - i)))
           else 0) := by
        intro i hi
        rw [dpPartial_mul]
        congr 1
        · cases i with
          | zero =>
            simp only [lt_self_iff_false, ↓reduceIte]
            have h0 : dpMonoDivPowSeq (f a) a 0 = dpSeriesOne := by
              funext β
              simp only [dpMonoDivPowSeq, dpMonPowCoeff_zero, pow_zero, Nat.cast_one, mul_one, zero_mul, dpSeriesOne]
              rfl
            rw [h0, dpPartial_one, dpSeriesMul_zero_left]
          | succ i =>
            simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]
            rw [hmono_deriv (f a) ha i, dpSeriesMul_assoc]
        · by_cases hik : i ≤ k
          · rw [ite_eq_left hik]
            have hsub : k + 1 - i = (k - i) + 1 := by omega
            rw [hsub, ht (k - i), ← dpSeriesMul_assoc,
                dpSeriesMul_comm (dpMonoDivPowSeq (f a) a i), dpSeriesMul_assoc]
          · rw [ite_eq_right hik]
            have hi_eq : i = k + 1 := by have := Finset.mem_range.mp hi; omega
            subst hi_eq
            have ht0 : dpFoldDivPow f t 0 = dpSeriesOne := dpFoldDivPow_zero_r f t
            rw [Nat.sub_self, ht0, dpPartial_one, dpSeriesMul_zero_right]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hs1 : (∑ i ∈ Finset.range (k + 2),
          if 0 < i then
            dpSeriesMul (dpPartial j (fun β => if β = a then f a else 0))
              (dpSeriesMul (dpMonoDivPowSeq (f a) a (i - 1)) (dpFoldDivPow f t (k + 1 - i)))
          else 0) =
          dpSeriesMul (dpPartial j (fun β => if β = a then f a else 0))
            (dpFoldDivPow f (a :: t) k) := by
        rw [Finset.sum_range_succ', ite_eq_right (lt_irrefl 0), add_zero]
        simp only [Nat.succ_pos, ↓reduceIte, Nat.succ_sub_succ_eq_sub]
        rw [dpFoldDivPow_cons, dpCauchyMul, dpSeriesMul_sum_right]
        refine Finset.sum_congr rfl fun i _ => by simp
      have hs2 : (∑ i ∈ Finset.range (k + 2),
          if i ≤ k then
            dpSeriesMul (dpPartial j (fun β => if β ∈ t then f β else 0))
              (dpSeriesMul (dpMonoDivPowSeq (f a) a i) (dpFoldDivPow f t (k - i)))
          else 0) =
          dpSeriesMul (dpPartial j (fun β => if β ∈ t then f β else 0))
            (dpFoldDivPow f (a :: t) k) := by
        rw [Finset.sum_range_succ, ite_eq_right (Nat.not_succ_le_self k), add_zero]
        rw [dpFoldDivPow_cons, dpCauchyMul, dpSeriesMul_sum_right]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [ite_eq_left (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
      rw [hs1, hs2, ← dpSeriesMul_add_left, ← dpPartial_add]
      rw [dpFoldDivPow_cons]
      change dpSeriesMul _ (∑ k_1 ∈ Finset.range (k + 1), _) = _
      congr 2
      funext β
      simp only [Pi.add_apply, List.mem_cons]
      by_cases hβa : β = a
      · subst hβa; simp [hnd'.1]
      · simp [hβa]
  have hmain := congrFun (hfold_deriv L0 hL0_nd hL0_nz r) γ
  change dpFoldDivPow f L0 (r + 1) γ' = _
  change dpFoldDivPow f L0 (r + 1) γ' = _ at hmain
  rw [hmain]
  unfold dpSeriesMul
  refine Finset.sum_congr rfl fun α hα => ?_
  have hαle := mem_dpBoxLe.mp hα
  have h1 : dpPartial j (fun β => if β ∈ L0 then f β else 0) α = dpPartial j f α := by
    unfold dpPartial
    have hmem : Function.update α j (α j + 1) ∈ L0 := by
      refine List.mem_filter.mpr ⟨mem_boxList.mpr fun i => ?_, decide_eq_true ?_⟩
      · by_cases hij : i = j
        · subst hij; simp only [γ', Function.update_self]; exact Nat.succ_le_succ (hαle i)
        · simp only [γ', Function.update_of_ne hij]; exact hαle i
      · intro h0; have hj := congrFun h0 j; simp at hj
    simp [hmem]
  have h2 : dpFoldDivPow f L0 r (fun i => γ i - α i) = dpSeriesDivPow f r (fun i => γ i - α i) :=
    (dpSeriesDivPow_eq_fold f r (fun i => γ i - α i) L0 hL0_nd
      (fun δ hδ hnz => List.mem_filter.mpr ⟨mem_boxList.mpr fun i => by
        by_cases hij : i = j
        · subst hij; simp only [γ', Function.update_self]
          exact Nat.le_succ_of_le (le_trans (hδ i) (Nat.sub_le _ _))
        · simp only [γ', Function.update_of_ne hij]
          exact le_trans (hδ i) (Nat.sub_le _ _), decide_eq_true hnz⟩)
      hL0_nz).symm
  rw [h1, h2]

end PremetStrade

end
