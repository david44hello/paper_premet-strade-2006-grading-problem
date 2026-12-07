/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import PremetStrade.Proofs.AppendixB2
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

namespace PremetStrade

/-!
# Proposition 4.1 (`Π̃` Action, Homomorphism, Exact Image, Left Congruence) + Ring-Level Machinery

Proves:
1. Ring-level divided-power truncation and `G(m; n)(R)` outside-box expansion over ANY
   commutative `F`-algebra `R` (`[Field F] [CharP F p]`, `p > 2`) — including non-reduced `R`!
2. `Π̃` homomorphism (`piTildeM_comp`, `piTildeU_comp_alg`) and left congruence action
   (`constMatrix2_dpPullback2`, `cohomMatrix2_dpPullback2_alg`) over ANY `F`-algebra `R`.
3. Exact image `P_n^up ×_{Fr_n} P_n^up` over `[IsAlgClosed F]`, yielding `prop_4_1_pi_tilde_proof`.
-/

/-! ### Part 1: Ring-Level `CharP` Helpers and `dpSeriesDivPow` Truncation over `F`-Algebras `R` -/

lemma charP_of_algebra_field {F R : Type*} [Field F] [CommRing R] [Algebra F R] [Nontrivial R]
    {p : ℕ} [CharP F p] : CharP R p :=
  charP_of_injective_ringHom (RingHom.injective (algebraMap F R)) p

lemma isUnit_factorial_of_lt_ring {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    {p : ℕ} [CharP F p] (hp : Nat.Prime p) {a : ℕ} (ha : a < p) :
    IsUnit (a.factorial : R) := by
  have hne : (a.factorial : F) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff F p]
    exact not_prime_dvd_factorial_of_lt hp ha
  have hu : IsUnit (a.factorial : F) := isUnit_iff_ne_zero.mpr hne
  simpa using hu.map (algebraMap F R)

lemma dpSeriesMul_isTruncated_alg {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    {p m : ℕ} [CharP F p] (hp : Nat.Prime p) {n : Fin m → ℕ}
    {f g : DPSeries R m} (hf : IsTruncated p n f) (hg : IsTruncated p n g) :
    IsTruncated p n (dpSeriesMul f g) := by
  by_cases hnt : Nontrivial R
  · have : CharP R p := charP_of_algebra_field (F := F)
    exact dpSeriesMul_isTruncated hp hf hg
  · rw [not_nontrivial_iff_subsingleton] at hnt
    intro α hα
    exact absurd (Subsingleton.elim _ _) hα

lemma dpSeriesDivPow_isTruncated_lt_pow_alg {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    {p m : ℕ} [CharP F p] (hp : Nat.Prime p) {n : Fin m → ℕ} {f : DPSeries R m}
    (hf_max : InMaxIdeal f) (hf_tr : IsTruncated p n f) :
    ∀ (k : ℕ), (∀ s < k, IsTruncated p n (dpSeriesDivPow f (p ^ s))) →
      ∀ r < p ^ k, IsTruncated p n (dpSeriesDivPow f r) := by
  by_cases hnt : Nontrivial R
  · have : CharP R p := charP_of_algebra_field (F := F)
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
        obtain ⟨u, hu⟩ := isUnit_factorial_of_lt_ring (F := F) (R := R) hp hrem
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
        rw [← congrFun hfac α, ← hu]
        intro hmul
        apply hα
        have := congrArg (fun x : R => (u⁻¹ : Rˣ) * x) hmul
        simpa [← mul_assoc] using this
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
  · rw [not_nontrivial_iff_subsingleton] at hnt
    intro _ _ _ _ α hα
    exact absurd (Subsingleton.elim _ _) hα

lemma dpSeriesDivPow_monomial_p_pow_alg {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    {p m : ℕ} [CharP F p] (hp : Nat.Prime p) (hp2 : 2 < p)
    (α : Fin m → ℕ) (hα : α ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    (∀ (j : Fin m) (t : ℕ), α = dpPureVec j (p ^ t) →
      dpSeriesDivPow (dpSeriesMonomial (F := R) α) (p ^ k) =
        dpSeriesMonomial (F := R) (dpPureVec j (p ^ (k + t)))) ∧
    ((2 ≤ ∑ j : Fin m, basePDigitSum p (α j)) →
      dpSeriesDivPow (dpSeriesMonomial (F := R) α) (p ^ k) = 0) := by
  have hF := (lem_B_1_p_power_proof (F := F) (m := m) hp hp2).2.2 α hα k hk
  have hmap_mon : ∀ β : Fin m → ℕ,
      dpSeriesMap (algebraMap F R) (dpSeriesMonomial (F := F) β) = dpSeriesMonomial (F := R) β := by
    intro β; funext γ; simp [dpSeriesMap, dpSeriesMonomial]
  constructor
  · intro j t hαeq
    have h1 := hF.1 j t hαeq
    rw [← hmap_mon α, ← dpSeriesDivPow_map (algebraMap F R), h1, hmap_mon]
  · intro hdig
    have h2 := hF.2 hdig
    rw [← hmap_mon α, ← dpSeriesDivPow_map (algebraMap F R), h2]
    funext γ; simp [dpSeriesMap]

lemma mono_divPow_isTruncated_alg {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    {p m : ℕ} [CharP F p] (hp : Nat.Prime p) (hp2 : 2 < p) {n : Fin m → ℕ}
    (c : R) {α : Fin m → ℕ} (hα : α ≠ 0) (hα_tr : dpInTrunc p n α) :
    ((2 ≤ ∑ j : Fin m, basePDigitSum p (α j)) →
      ∀ r : ℕ, IsTruncated p n (dpSeriesDivPow (fun β => if β = α then c else 0) r)) ∧
    (∀ (j : Fin m) (t k : ℕ), α = dpPureVec j (p ^ t) → t + k ≤ n j →
      ∀ r < p ^ k, IsTruncated p n (dpSeriesDivPow (fun β => if β = α then c else 0) r)) ∧
    (∀ (j : Fin m) (t u : ℕ), α = dpPureVec j (p ^ t) → t + u ≤ n j → c ^ (p ^ u) = 0 →
      ∀ r : ℕ, IsTruncated p n (dpSeriesDivPow (fun β => if β = α then c else 0) r)) := by
  have hmono_max : InMaxIdeal (fun β => if β = α then c else 0) :=
    inMaxIdeal_iff.mpr (by simp [Ne.symm hα])
  have hmono_tr : IsTruncated p n (fun β => if β = α then c else 0) := by
    intro β hβ
    by_cases hβα : β = α
    · subst hβα; exact hα_tr
    · exact absurd (by simp [hβα]) hβ
  have hsmul_eq : (fun β => if β = α then c else 0) = fun β => c * dpSeriesMonomial (F := R) α β := by
    funext β; unfold dpSeriesMonomial; split_ifs <;> simp
  refine ⟨?_, ?_, ?_⟩
  · intro hdig r
    have hK : ∃ K : ℕ, r < p ^ K := ⟨r + 1, lt_of_lt_of_le (Nat.lt_succ_self r)
      (le_of_lt (Nat.lt_pow_self hp.one_lt))⟩
    rcases hK with ⟨K, hK⟩
    refine dpSeriesDivPow_isTruncated_lt_pow_alg (F := F) hp hmono_max hmono_tr K (fun s _ => ?_) r hK
    cases s with
    | zero => simpa [dpSeriesDivPow_one_r hmono_max] using hmono_tr
    | succ s =>
      rw [hsmul_eq, dpSeriesDivPow_smul]
      have h0 := (dpSeriesDivPow_monomial_p_pow_alg (F := F) (R := R) hp hp2 α hα (s + 1) (Nat.succ_pos s)).2 hdig
      rw [h0]; intro β hβ; simp at hβ
  · intro j t k hαeq htk r hr
    refine dpSeriesDivPow_isTruncated_lt_pow_alg (F := F) hp hmono_max hmono_tr k (fun s hs => ?_) r hr
    cases s with
    | zero => simpa [dpSeriesDivPow_one_r hmono_max] using hmono_tr
    | succ s =>
      rw [hsmul_eq, dpSeriesDivPow_smul]
      have h1 := (dpSeriesDivPow_monomial_p_pow_alg (F := F) (R := R) hp hp2 α hα (s + 1) (Nat.succ_pos s)).1 j t hαeq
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
  · intro j t u hαeq htu hnilp r
    have hK : ∃ K : ℕ, r < p ^ K := ⟨r + 1, lt_of_lt_of_le (Nat.lt_succ_self r)
      (le_of_lt (Nat.lt_pow_self hp.one_lt))⟩
    rcases hK with ⟨K, hK⟩
    refine dpSeriesDivPow_isTruncated_lt_pow_alg (F := F) hp hmono_max hmono_tr K (fun s _ => ?_) r hK
    by_cases hsu : s < u
    · cases s with
      | zero => simpa [dpSeriesDivPow_one_r hmono_max] using hmono_tr
      | succ s =>
        rw [hsmul_eq, dpSeriesDivPow_smul]
        have h1 := (dpSeriesDivPow_monomial_p_pow_alg (F := F) (R := R) hp hp2 α hα (s + 1) (Nat.succ_pos s)).1 j t hαeq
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
    · have hus : u ≤ s := Nat.le_of_not_lt hsu
      have hc0 : c ^ (p ^ s) = 0 := by
        have hpow : p ^ s = p ^ u * p ^ (s - u) := by rw [← pow_add, Nat.add_sub_cancel' hus]
        rw [hpow, pow_mul, hnilp, zero_pow (pow_ne_zero _ hp.ne_zero)]
      rw [hsmul_eq, dpSeriesDivPow_smul, hc0]
      intro β hβ; simp at hβ

/-- **Ring-level Lemma B.5 (Part 1)**: If `f ∈ O(m; n)(R)` is homogeneous of degree `d₁ ≥ 2`
with no power monomials, then `f^{(r)} ∈ O(m; n)(R)` for ALL `r : ℕ`, over ANY `F`-algebra `R`. -/
lemma lem_B_5_trunc_alg {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    {p m : ℕ} [CharP F p] (hp : Nat.Prime p) (hp2 : 2 < p)
    {n : Fin m → ℕ} {d₁ : ℕ} (hd₁ : 2 ≤ d₁) {f : DPSeries R m}
    (hTrunc : IsTruncated p n f) (hHom : IsHomogeneous d₁ f)
    (hNoPow : HasNoPowerMonomials p f) :
    ∀ r : ℕ, IsTruncated p n (dpSeriesDivPow f r) := by
  have hf_max : InMaxIdeal f := by
    rw [inMaxIdeal_iff]
    by_contra h0
    have := hHom 0 h0
    rw [dpTotalDeg_zero] at this; omega
  let box : Finset (Fin m → ℕ) :=
    (Fintype.piFinset fun i : Fin m => Finset.range (p ^ (n i))).erase 0
  have hf_box : f = ∑ α ∈ box, fun β => if β = α then f α else 0 := eq_sum_truncBox hf_max hTrunc
  suffices hT : ∀ (T : Finset (Fin m → ℕ)),
      (∀ α ∈ T, α ≠ 0 ∧ dpInTrunc p n α ∧ (f α ≠ 0 → 2 ≤ ∑ j : Fin m, basePDigitSum p (α j))) →
      ∀ r : ℕ, IsTruncated p n (dpSeriesDivPow (∑ α ∈ T, fun β => if β = α then f α else 0) r) by
    rw [hf_box]
    refine hT box fun α hα => ⟨(Finset.mem_erase.mp hα).1, fun i =>
      Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_erase.mp hα).2 i), fun hne => ?_⟩
    rcases multiIndex_pow_or_digitSum_ge_two hp (Finset.mem_erase.mp hα).1 with ⟨j, t, hαeq⟩ | hdig
    · exfalso
      by_cases ht0 : t = 0
      · subst ht0
        have hdeg := hHom α hne
        have h1 : dpTotalDeg (dpPureVec j (p ^ 0)) = 1 := by
          simp only [pow_zero, dpTotalDeg]
          rw [Finset.sum_eq_single j]
          · simp [dpPureVec]
          · intro i _ hij; simp [dpPureVec, Function.update_of_ne hij]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        rw [hαeq, h1] at hdeg; omega
      · exact hne (hNoPow α ⟨j, t, Nat.pos_of_ne_zero ht0, hαeq⟩)
    · exact hdig
  intro T
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro _ r
    simp only [Finset.sum_empty]
    rw [dpSeriesDivPow_zero_f]
    split_ifs
    · intro β hβ i
      have h0 : β = 0 := by by_contra hne; exact hβ (by simp [dpSeriesOne, hne])
      subst h0; exact pow_pos hp.pos _
    · intro β hβ; simp at hβ
  | insert a s ha ih =>
    intro hcond r
    have ha_info := hcond a (Finset.mem_insert_self a s)
    have hs_info : ∀ α ∈ s, α ≠ 0 ∧ dpInTrunc p n α ∧
        (f α ≠ 0 → 2 ≤ ∑ j : Fin m, basePDigitSum p (α j)) :=
      fun α hα => hcond α (Finset.mem_insert_of_mem hα)
    rw [Finset.sum_insert ha, dpSeriesDivPow_add]
    intro γ hγ
    by_contra hnot
    apply hγ
    simp only [Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have ha_tr : IsTruncated p n (dpSeriesDivPow (fun β => if β = a then f a else 0) k) := by
      by_cases hfa : f a = 0
      · have h0 : (fun β => if β = a then f a else 0) = 0 := funext fun β => by simp [hfa]
        rw [h0, dpSeriesDivPow_zero_f]
        split_ifs
        · intro β hβ i
          have hβ0 : β = 0 := by by_contra hne; exact hβ (by simp [dpSeriesOne, hne])
          subst hβ0; exact pow_pos hp.pos _
        · intro β hβ; simp at hβ
      · exact (mono_divPow_isTruncated_alg (F := F) hp hp2 (f a) ha_info.1 ha_info.2.1).1
          (ha_info.2.2 hfa) k
    have hs_tr := ih hs_info (r - k)
    by_contra hne
    exact hnot (dpSeriesMul_isTruncated_alg (F := F) hp ha_tr hs_tr γ hne)

/-- Nilpotent-safe ring-level outside-box expansion for `f^{(p^{k+1})}` over ANY `F`-algebra `R`.
Whenever `f^{(p^s)} ∈ O(m; n)(R)` for all `s ≤ k`:
(1) for every `j, t < n j` with `n j ≤ t + k`, `(f (dpPureVec j (p^t)))^(p^(n j - t)) = 0`;
(2) for every `γ` outside the truncation box `O(m; n)`,
`f^{(p^{k+1})} γ = ∑ j, ∑ t < n j, if γ = dpPureVec j (p^(k+1+t)) then (f (dpPureVec j (p^t)))^(p^(k+1)) else 0`. -/
lemma trunc_divPow_nilp_and_next_alg {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    {p m : ℕ} [CharP F p] (hp : Nat.Prime p) (hp2 : 2 < p) {n : Fin m → ℕ}
    {f : DPSeries R m} (hf_max : InMaxIdeal f) (hf_tr : IsTruncated p n f) :
    ∀ k : ℕ,
      (∀ s ≤ k, IsTruncated p n (dpSeriesDivPow f (p ^ s))) →
      (∀ (j : Fin m) (t : ℕ), t < n j → n j ≤ t + k →
        (f (dpPureVec j (p ^ t))) ^ (p ^ (n j - t)) = 0) ∧
      (∀ (γ : Fin m → ℕ), ¬dpInTrunc p n γ →
        dpSeriesDivPow f (p ^ (k + 1)) γ =
          ∑ j : Fin m, ∑ t ∈ Finset.range (n j),
            if γ = dpPureVec j (p ^ (k + 1 + t)) then (f (dpPureVec j (p ^ t))) ^ (p ^ (k + 1)) else 0) := by
  by_cases hnt : Nontrivial R
  · have : CharP R p := charP_of_algebra_field (F := F)
    let box : Finset (Fin m → ℕ) :=
      (Fintype.piFinset fun i : Fin m => Finset.range (p ^ (n i))).erase 0
    have hf_box : f = ∑ α ∈ box, fun β => if β = α then f α else 0 := eq_sum_truncBox hf_max hf_tr
    have hsum_mod : ∀ (T : Finset (Fin m → ℕ)) (g : (Fin m → ℕ) → DPSeries R m) (u : ℕ),
        (∀ α ∈ T, ∀ r < p ^ u, IsTruncated p n (dpSeriesDivPow (g α) r)) →
        ∀ (γ : Fin m → ℕ), ¬dpInTrunc p n γ →
          dpSeriesDivPow (∑ α ∈ T, g α) (p ^ u) γ =
            ∑ α ∈ T, dpSeriesDivPow (g α) (p ^ u) γ := by
      intro T g u
      classical
      induction T using Finset.induction_on with
      | empty =>
        intro _ γ _
        simp only [Finset.sum_empty]
        rw [dpSeriesDivPow_zero_f, ite_eq_right_iff.mpr fun h => absurd h (pow_ne_zero u hp.ne_zero)]
        rfl
      | insert a s ha ih =>
        intro htr γ hγ
        rw [Finset.sum_insert ha, Finset.sum_insert ha, dpSeriesDivPow_add]
        simp only [Finset.sum_apply]
        have htr_a : ∀ r < p ^ u, IsTruncated p n (dpSeriesDivPow (g a) r) :=
          htr a (Finset.mem_insert_self a s)
        have htr_s_each : ∀ α ∈ s, ∀ r < p ^ u, IsTruncated p n (dpSeriesDivPow (g α) r) :=
          fun α hα => htr α (Finset.mem_insert_of_mem hα)
        have htr_s : ∀ r < p ^ u, IsTruncated p n (dpSeriesDivPow (∑ α ∈ s, g α) r) := by
          clear ih
          suffices hs_gen : ∀ (T' : Finset (Fin m → ℕ)),
              (∀ α ∈ T', ∀ r < p ^ u, IsTruncated p n (dpSeriesDivPow (g α) r)) →
              ∀ r < p ^ u, IsTruncated p n (dpSeriesDivPow (∑ α ∈ T', g α) r) from
            hs_gen s htr_s_each
          intro T'
          induction T' using Finset.induction_on with
          | empty =>
            intro _ r _
            simp only [Finset.sum_empty]; rw [dpSeriesDivPow_zero_f]
            split_ifs
            · intro β hβ i
              have h0 : β = 0 := by by_contra hne; exact hβ (by simp [dpSeriesOne, hne])
              subst h0; exact pow_pos hp.pos _
            · intro β hβ; simp at hβ
          | insert b s' hb ihs' =>
            intro htr_bs r hr
            rw [Finset.sum_insert hb, dpSeriesDivPow_add]
            intro β hβ
            by_contra hnot; apply hβ; simp only [Finset.sum_apply]
            refine Finset.sum_eq_zero fun l hl => ?_
            have hlt : l ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hl)
            have h1 := htr_bs b (Finset.mem_insert_self b s') l (lt_of_le_of_lt hlt hr)
            have h2 := ihs' (fun α hα => htr_bs α (Finset.mem_insert_of_mem hα)) (r - l)
              (lt_of_le_of_lt (Nat.sub_le r l) hr)
            by_contra hne
            exact hnot (dpSeriesMul_isTruncated hp h1 h2 β hne)
        have hzero_mid : ∀ l ∈ Finset.range (p ^ u), l ≠ 0 →
            dpSeriesMul (dpSeriesDivPow (g a) l) (dpSeriesDivPow (∑ α ∈ s, g α) (p ^ u - l)) γ = 0 := by
          intro l hl hl0
          have hlt : l < p ^ u := Finset.mem_range.mp hl
          have hsub : p ^ u - l < p ^ u := by omega
          by_contra hne
          exact hγ (dpSeriesMul_isTruncated hp (htr_a l hlt) (htr_s (p ^ u - l) hsub) γ hne)
        rw [Finset.sum_range_succ, Finset.sum_eq_single 0]
        · simp only [Nat.sub_zero, Nat.sub_self, dpSeriesDivPow_zero_r,
            dpSeriesMul_one_left, dpSeriesMul_one_right]
          rw [ih htr_s_each γ hγ, add_comm]
        · intro l hl hl0; exact hzero_mid l hl hl0
        · intro h0; exact absurd (Finset.mem_range.mpr (pow_pos hp.pos u)) h0
    have hnext_from_nilp : ∀ k : ℕ,
        (∀ (j : Fin m) (t : ℕ), t < n j → n j ≤ t + k →
          (f (dpPureVec j (p ^ t))) ^ (p ^ (n j - t)) = 0) →
        ∀ (γ : Fin m → ℕ), ¬dpInTrunc p n γ →
          dpSeriesDivPow f (p ^ (k + 1)) γ =
            ∑ j : Fin m, ∑ t ∈ Finset.range (n j),
              if γ = dpPureVec j (p ^ (k + 1 + t)) then (f (dpPureVec j (p ^ t))) ^ (p ^ (k + 1)) else 0 := by
      intro k hnilp γ hγ
      have htr_each : ∀ α ∈ box, ∀ r < p ^ (k + 1),
          IsTruncated p n (dpSeriesDivPow (fun β => if β = α then f α else 0) r) := by
        intro α hα r hr
        have hα_nz : α ≠ 0 := (Finset.mem_erase.mp hα).1
        have hα_tr : dpInTrunc p n α := fun i =>
          Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_erase.mp hα).2 i)
        rcases multiIndex_pow_or_digitSum_ge_two hp hα_nz with ⟨j, t, hαeq⟩ | hdig
        · have ht_lt : t < n j := by
            have := hα_tr j; rw [hαeq] at this; simp only [dpPureVec, Function.update_self] at this
            exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp this
          by_cases hle : t + (k + 1) ≤ n j
          · exact (mono_divPow_isTruncated_alg (F := F) hp hp2 (f α) hα_nz hα_tr).2.1 j t (k + 1) hαeq hle r hr
          · have hge : n j ≤ t + k := by omega
            have h0 : (f α) ^ (p ^ (n j - t)) = 0 := hαeq ▸ hnilp j t ht_lt hge
            exact (mono_divPow_isTruncated_alg (F := F) hp hp2 (f α) hα_nz hα_tr).2.2
              j t (n j - t) hαeq (by omega) h0 r
        · exact (mono_divPow_isTruncated_alg (F := F) hp hp2 (f α) hα_nz hα_tr).1 hdig r
      conv_lhs => rw [hf_box]
      rw [hsum_mod box _ (k + 1) htr_each γ hγ]
      have hterm : ∀ α ∈ box, dpSeriesDivPow (fun β => if β = α then f α else 0) (p ^ (k + 1)) γ =
          ∑ j : Fin m, ∑ t ∈ Finset.range (n j),
            if α = dpPureVec j (p ^ t) ∧ γ = dpPureVec j (p ^ (k + 1 + t)) then
              (f (dpPureVec j (p ^ t))) ^ (p ^ (k + 1))
            else 0 := by
        intro α hα
        have hα_nz : α ≠ 0 := (Finset.mem_erase.mp hα).1
        have hα_tr : dpInTrunc p n α := fun i =>
          Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_erase.mp hα).2 i)
        have hsmul : (fun β => if β = α then f α else 0) = fun β => f α * dpSeriesMonomial (F := R) α β := by
          funext β; unfold dpSeriesMonomial; split_ifs <;> simp
        rw [hsmul, dpSeriesDivPow_smul]
        rcases multiIndex_pow_or_digitSum_ge_two hp hα_nz with ⟨j₀, t₀, hαeq⟩ | hdig
        · have ht₀ : t₀ < n j₀ := by
            have := hα_tr j₀; rw [hαeq] at this; simp only [dpPureVec, Function.update_self] at this
            exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp this
          have h1 := (dpSeriesDivPow_monomial_p_pow_alg (F := F) (R := R) hp hp2 α hα_nz (k + 1)
            (Nat.succ_pos k)).1 j₀ t₀ hαeq
          rw [h1, Finset.sum_eq_single j₀]
          · rw [Finset.sum_eq_single t₀]
            · simp only [hαeq, true_and, dpSeriesMonomial, mul_ite, mul_one, mul_zero]
            · intro t _ hne
              have hne' : α ≠ dpPureVec j₀ (p ^ t) := by
                rw [hαeq]; intro heq
                have := congrFun heq j₀; simp only [dpPureVec, Function.update_self] at this
                exact hne ((Nat.pow_right_inj hp.one_lt).mp this).symm
              simp [hne']
            · intro hmem; exact absurd (Finset.mem_range.mpr ht₀) hmem
          · intro j _ hne
            refine Finset.sum_eq_zero fun t _ => ?_
            have hne' : α ≠ dpPureVec j (p ^ t) := by
              rw [hαeq]; intro heq
              have := congrFun heq j₀
              simp only [dpPureVec, Function.update_self, Function.update_of_ne hne.symm, Pi.zero_apply] at this
              exact pow_ne_zero t₀ hp.ne_zero this
            simp [hne']
          · intro hmem; exact absurd (Finset.mem_univ j₀) hmem
        · have h2 := (dpSeriesDivPow_monomial_p_pow_alg (F := F) (R := R) hp hp2 α hα_nz (k + 1)
            (Nat.succ_pos k)).2 hdig
          rw [h2]; simp only [Pi.zero_apply, mul_zero]
          symm
          refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun t _ => ?_
          have hne : α ≠ dpPureVec j (p ^ t) := by
            intro heq; rw [heq] at hdig
            have h1 : ∑ i : Fin m, basePDigitSum p (dpPureVec j (p ^ t) i) = 1 := by
              rw [Finset.sum_eq_single j]
              · simp only [dpPureVec, Function.update_self]
                have hmul := basePDigitSum_mul_pow hp t 1
                simp only [mul_one, basePDigitSum, Nat.digits_of_lt p 1 (by omega) hp.one_lt,
                  List.sum_cons, List.sum_nil, add_zero] at hmul
                exact hmul
              · intro i _ hij; simp [dpPureVec, Function.update_of_ne hij, basePDigitSum]
              · intro h; exact absurd (Finset.mem_univ j) h
            omega
          simp [hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t ht => ?_
      have hmem : dpPureVec j (p ^ t) ∈ box := by
        refine Finset.mem_erase.mpr ⟨?_, Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_⟩
        · intro h0; have := congrFun h0 j; simp [dpPureVec] at this
          exact hp.ne_zero this.1
        · by_cases hij : i = j
          · subst hij; simp only [dpPureVec, Function.update_self]
            exact Nat.pow_lt_pow_right hp.one_lt (Finset.mem_range.mp ht)
          · simp only [dpPureVec, Function.update_of_ne hij, Pi.zero_apply]; exact pow_pos hp.pos _
      rw [Finset.sum_eq_single (dpPureVec j (p ^ t))]
      · simp
      · intro α _ hne; simp [hne]
      · intro hnot; exact absurd hmem hnot
    intro k
    induction k with
    | zero =>
      intro _
      have hnilp0 : ∀ (j : Fin m) (t : ℕ), t < n j → n j ≤ t + 0 →
          (f (dpPureVec j (p ^ t))) ^ (p ^ (n j - t)) = 0 := fun _ _ h1 h2 => by omega
      exact ⟨hnilp0, hnext_from_nilp 0 hnilp0⟩
    | succ k ih =>
      intro htr_all
      have ⟨hnilp_k, hnext_k⟩ := ih fun s hs => htr_all s (Nat.le_succ_of_le hs)
      have hnilp_succ : ∀ (j : Fin m) (t : ℕ), t < n j → n j ≤ t + (k + 1) →
          (f (dpPureVec j (p ^ t))) ^ (p ^ (n j - t)) = 0 := by
        intro j t ht hle
        by_cases hlek : n j ≤ t + k
        · exact hnilp_k j t ht hlek
        · have heq : n j = t + (k + 1) := by omega
          have hsub : n j - t = k + 1 := by omega
          rw [hsub]
          let γ := dpPureVec j (p ^ (n j))
          have hγ_out : ¬dpInTrunc p n γ := fun h =>
            lt_irrefl (p ^ (n j)) (by simpa [γ, dpPureVec] using h j)
          have hval := hnext_k γ hγ_out
          have htr_k1 : dpSeriesDivPow f (p ^ (k + 1)) γ = 0 := by
            by_contra hne0; exact hγ_out (htr_all (k + 1) le_rfl γ hne0)
          rw [htr_k1] at hval
          have hsum_single : (∑ j' : Fin m, ∑ t' ∈ Finset.range (n j'),
              if γ = dpPureVec j' (p ^ (k + 1 + t')) then
                (f (dpPureVec j' (p ^ t'))) ^ (p ^ (k + 1)) else 0) =
              (f (dpPureVec j (p ^ t))) ^ (p ^ (k + 1)) := by
            rw [Finset.sum_eq_single j]
            · rw [Finset.sum_eq_single t]
              · have heq' : k + 1 + t = n j := by omega
                simp [γ, heq']
              · intro t' _ hne_t
                have hne' : γ ≠ dpPureVec j (p ^ (k + 1 + t')) := by
                  intro h; have := congrFun h j; simp only [γ, dpPureVec, Function.update_self] at this
                  have := (Nat.pow_right_inj hp.one_lt).mp this; omega
                simp [hne']
              · intro hnot; exact absurd (Finset.mem_range.mpr ht) hnot
            · intro j' _ hne_j
              refine Finset.sum_eq_zero fun t' _ => ?_
              have hne' : γ ≠ dpPureVec j' (p ^ (k + 1 + t')) := by
                intro h; have := congrFun h j
                simp only [γ, dpPureVec, Function.update_self, Function.update_of_ne hne_j.symm, Pi.zero_apply] at this
                exact pow_ne_zero (n j) hp.ne_zero this
              simp [hne']
            · intro hnot; exact absurd (Finset.mem_univ j) hnot
          rw [hsum_single] at hval
          exact hval.symm
      exact ⟨hnilp_succ, hnext_from_nilp (k + 1) hnilp_succ⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    intro _ _
    exact ⟨fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

/-! ### Part 2: `Π̃` Formula, Homomorphism, and Group Closure over Any `F`-Algebra `R` -/

lemma inDPAutGroup_divPow_lt {R : Type*} [CommRing R] {p m : ℕ} {n : Fin m → ℕ}
    (hp : Nat.Prime p) {y : Fin m → DPSeries R m} (hy : InDPAutGroup p n y)
    (i : Fin m) {r : ℕ} (hr : r < p ^ (n i)) :
    IsTruncated p n (dpSeriesDivPow (y i) r) := by
  have htr : IsTruncated p n (dpSeriesMonomial (F := R) (dpPureVec i r)) := by
    intro α hα l
    simp only [dpSeriesMonomial, ne_eq, ite_eq_right_iff, not_forall] at hα
    obtain ⟨rfl, _⟩ := hα
    by_cases hli : l = i
    · subst hli; simpa [dpPureVec] using hr
    · simp only [dpPureVec, Function.update_of_ne hli, Pi.zero_apply]; exact pow_pos hp.pos _
  have h := hy.2.2 _ htr
  rw [dpApply_monomial (fun j => (hy.1 j).1), dpProdDivPow_pureVec y i r] at h
  exact h

/-- Outside-box formula for `(y i)^{(p^{n_i})}` for any `y ∈ G(m; n)(R)` over any `F`-algebra `R`. -/
lemma dpSeriesDivPow_top_out_alg {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    {p m : ℕ} [CharP F p] (hp : Nat.Prime p) (hp2 : 2 < p)
    {n : Fin m → ℕ} (hn : ∀ i : Fin m, 0 < n i)
    {y : Fin m → DPSeries R m} (hy : InDPAutGroup p n y) (i : Fin m) :
    (∀ j : Fin m,
      (n j < n i → cohomMatrix1 p n y i j = 0) ∧
      (n i ≤ n j → cohomMatrix1 p n y i j = (y i (dpPureVec j (p ^ (n j - n i)))) ^ (p ^ (n i)))) ∧
    (∀ γ : Fin m → ℕ, ¬dpInTrunc p n γ →
      dpSeriesDivPow (y i) (p ^ (n i)) γ =
        ∑ k : Fin m, cohomMatrix1 p n y i k * dpSeriesMonomial (dpPureVec k (p ^ (n k))) γ) := by
  have hpos : 0 < n i := hn i
  have hlt_all : ∀ s ≤ n i - 1, IsTruncated p n (dpSeriesDivPow (y i) (p ^ s)) := fun s hs =>
    inDPAutGroup_divPow_lt hp hy i (Nat.pow_lt_pow_right hp.one_lt (by omega))
  have ⟨hnilp, hnext⟩ := trunc_divPow_nilp_and_next_alg (F := F) hp hp2
    (hy.1 i).1 (hy.1 i).2 (n i - 1) hlt_all
  have hsub : n i - 1 + 1 = n i := Nat.sub_add_cancel hpos
  rw [hsub] at hnext
  have hpart1 : ∀ j : Fin m,
      (n j < n i → cohomMatrix1 p n y i j = 0) ∧
      (n i ≤ n j → cohomMatrix1 p n y i j = (y i (dpPureVec j (p ^ (n j - n i)))) ^ (p ^ (n i))) := by
    intro j
    have hγ_out : ¬dpInTrunc p n (dpPureVec j (p ^ (n j))) := fun h =>
      lt_irrefl (p ^ (n j)) (by simpa [dpPureVec] using h j)
    have hval := hnext (dpPureVec j (p ^ (n j))) hγ_out
    have hcollapse : (∑ j' : Fin m, ∑ t ∈ Finset.range (n j'),
        if dpPureVec j (p ^ (n j)) = dpPureVec j' (p ^ (n i + t)) then
          (y i (dpPureVec j' (p ^ t))) ^ (p ^ (n i)) else 0) =
        ∑ t ∈ Finset.range (n j),
          if n j = n i + t then (y i (dpPureVec j (p ^ t))) ^ (p ^ (n i)) else 0 := by
      rw [Finset.sum_eq_single j]
      · refine Finset.sum_congr rfl fun t _ => ?_
        have hiff : dpPureVec j (p ^ (n j)) = dpPureVec j (p ^ (n i + t)) ↔ n j = n i + t := by
          constructor
          · intro h; have := congrFun h j; simp only [dpPureVec, Function.update_self] at this
            exact (Nat.pow_right_inj hp.one_lt).mp this
          · intro h; rw [h]
        simp [hiff]
      · intro j' _ hne_j
        refine Finset.sum_eq_zero fun t _ => ?_
        have hne' : dpPureVec j (p ^ (n j)) ≠ dpPureVec j' (p ^ (n i + t)) := by
          intro h; have := congrFun h j
          simp only [dpPureVec, Function.update_self, Function.update_of_ne hne_j.symm, Pi.zero_apply] at this
          exact pow_ne_zero (n j) hp.ne_zero this
        simp [hne']
      · intro h; exact absurd (Finset.mem_univ j) h
    simp only [cohomMatrix1]
    rw [hval, hcollapse]
    constructor
    · intro hlt
      refine Finset.sum_eq_zero fun t _ => ?_
      have : n j ≠ n i + t := by omega
      simp [this]
    · intro hle
      rw [Finset.sum_eq_single (n j - n i)]
      · have heq : n i + (n j - n i) = n j := by omega
        simp [heq]
      · intro t _ hne; have : n j ≠ n i + t := by omega
        simp [this]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  refine ⟨hpart1, fun γ hγ => ?_⟩
  rw [hnext γ hγ]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hle : n i ≤ n k
  · rw [(hpart1 k).2 hle]
    rw [Finset.sum_eq_single (n k - n i)]
    · have heq : n i + (n k - n i) = n k := by omega
      simp [heq, dpSeriesMonomial]
    · intro t ht hne
      split_ifs with hγeq
      · have ht_lt : t < n k := Finset.mem_range.mp ht
        have hge : n k ≤ n i + t := by
          by_contra hlt
          apply hγ; rw [hγeq]; intro l
          by_cases hlk : l = k
          · subst hlk; simp only [dpPureVec, Function.update_self]
            exact Nat.pow_lt_pow_right hp.one_lt (by omega)
          · simp only [dpPureVec, Function.update_of_ne hlk, Pi.zero_apply]; exact pow_pos hp.pos _
        have hge' : n k ≤ t + (n i - 1) := by omega
        have h0 := hnilp k t ht_lt hge'
        have hpow : p ^ (n i) = p ^ (n k - t) * p ^ (n i - (n k - t)) := by
          rw [← pow_add, Nat.add_sub_cancel' (by omega)]
        rw [hpow, pow_mul, h0, zero_pow (pow_ne_zero _ hp.ne_zero)]
      · rfl
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [(hpart1 k).1 (by omega), zero_mul]
    refine Finset.sum_eq_zero fun t ht => ?_
    split_ifs with hγeq
    · have ht_lt : t < n k := Finset.mem_range.mp ht
      have hge' : n k ≤ t + (n i - 1) := by omega
      have h0 := hnilp k t ht_lt hge'
      have hpow : p ^ (n i) = p ^ (n k - t) * p ^ (n i - (n k - t)) := by
        rw [← pow_add, Nat.add_sub_cancel' (by omega)]
      rw [hpow, pow_mul, h0, zero_pow (pow_ne_zero _ hp.ne_zero)]
    · rfl

lemma linearMatrix_comp {R : Type*} [CommRing R] {m : ℕ}
    {y z : Fin m → DPSeries R m} (hy : ∀ i, InMaxIdeal (y i)) (hz : ∀ i, InMaxIdeal (z i)) :
    linearMatrix (dpComp y z) = linearMatrix z * linearMatrix y := by
  ext i j
  simp only [linearMatrix, dpComp, Matrix.mul_apply, dpApply]
  have hdeg1 : dpTotalDeg (dpUnitVec j) = 1 := by
    simp only [dpTotalDeg]
    rw [Finset.sum_eq_single j]
    · simp [dpUnitVec]
    · intro l _ hlj; simp [dpUnitVec, Function.update_of_ne hlj]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hdeg1]
  have hbox1 : dpBoxDeg m 1 = insert 0 (Finset.univ.image dpUnitVec) := by
    ext α
    simp only [mem_dpBoxDeg, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hle
      by_cases h0 : α = 0
      · exact Or.inl h0
      · right
        have hex : ∃ k : Fin m, α k ≠ 0 := by
          by_contra hall; push Not at hall; exact h0 (funext hall)
        obtain ⟨k, hk⟩ := hex
        refine ⟨k, ?_⟩
        have hsum_k : α k + ∑ l ∈ Finset.univ.erase k, α l ≤ 1 := by
          simpa [dpTotalDeg, Finset.add_sum_erase _ _ (Finset.mem_univ k)] using hle
        funext l
        by_cases hlk : l = k
        · subst hlk; simp [dpUnitVec]; omega
        · have hl0 : α l = 0 := by
            have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _)
              (Finset.mem_erase.mpr ⟨hlk, Finset.mem_univ l⟩)
            omega
          simp [dpUnitVec, Function.update_of_ne hlk, hl0]
    · rintro (rfl | ⟨k, rfl⟩)
      · simp [dpTotalDeg]
      · simp only [dpTotalDeg]
        rw [Finset.sum_eq_single k]
        · simp [dpUnitVec]
        · intro l _ hlk; simp [dpUnitVec, Function.update_of_ne hlk]
        · intro h; exact absurd (Finset.mem_univ k) h
  rw [hbox1, Finset.sum_insert]
  · rw [inMaxIdeal_iff.mp (hz i), zero_mul, zero_add]
    have hinj : Function.Injective (dpUnitVec (m := m)) := fun a b h => by
      by_contra hne
      have := congrFun h a; simp [dpUnitVec, Function.update_of_ne hne] at this
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dpProdDivPow_unitVec hy k]
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro k h; have := congrFun h k; simp [dpUnitVec] at this

lemma piTildeM_comp {R : Type*} [CommRing R] {m : ℕ}
    {y z : Fin m → DPSeries R m} (hy : ∀ i, InMaxIdeal (y i)) (hz : ∀ i, InMaxIdeal (z i)) :
    piTildeM (dpComp y z) = piTildeM y * piTildeM z := by
  simp only [piTildeM, linearMatrix_comp hy hz, Matrix.transpose_mul]

lemma inDPAutGroup_comp {R : Type*} [CommRing R] {p m : ℕ} {n : Fin m → ℕ}
    {y z : Fin m → DPSeries R m} (hy : InDPAutGroup p n y) (hz : InDPAutGroup p n z) :
    InDPAutGroup p n (dpComp y z) := by
  refine ⟨fun i => ⟨?_, hy.2.2 (z i) (hz.1 i).2⟩, ?_, ?_⟩
  · exact dpApply_inFiltration (fun j => (hy.1 j).1) (hz.1 i).1
  · rw [linearMatrix_comp (fun j => (hy.1 j).1) (fun j => (hz.1 j).1), Matrix.det_mul]
    exact hz.2.1.mul hy.2.1
  · intro f hf
    rw [← dpApply_comp (fun j => (hy.1 j).1) (fun j => (hz.1 j).1)]
    exact hy.2.2 _ (hz.2.2 f hf)

lemma cohomMatrix1_comp_alg {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    {p m : ℕ} [CharP F p] (hp : Nat.Prime p) (hp2 : 2 < p)
    {n : Fin m → ℕ} (hn : ∀ i : Fin m, 0 < n i)
    {y z : Fin m → DPSeries R m} (hy : InDPAutGroup p n y) (hz : InDPAutGroup p n z) :
    cohomMatrix1 p n (dpComp y z) = cohomMatrix1 p n z * cohomMatrix1 p n y := by
  ext i j
  simp only [cohomMatrix1, dpComp, Matrix.mul_apply]
  rw [← dpApply_divPow (fun l => (hy.1 l).1) (hz.1 i).1]
  classical
  let f : DPSeries R m := dpSeriesDivPow (z i) (p ^ (n i))
  let f_tr : DPSeries R m := fun α => if dpInTrunc p n α then f α else 0
  let f_out : DPSeries R m := fun α => if dpInTrunc p n α then 0 else f α
  have hf_split : f = f_tr + f_out := by
    funext α; simp only [f_tr, f_out, Pi.add_apply]; split_ifs <;> simp
  have hf_tr_is : IsTruncated p n f_tr := fun α hα => by
    by_contra hnot; exact hα (by simp [f_tr, hnot])
  have hf_out_eq : f_out = ∑ k : Fin m, fun α =>
      cohomMatrix1 p n z i k * dpSeriesMonomial (dpPureVec k (p ^ (n k))) α := by
    funext α
    simp only [f_out, Finset.sum_apply]
    by_cases htr : dpInTrunc p n α
    · simp only [htr, ↓reduceIte]
      symm; refine Finset.sum_eq_zero fun k _ => ?_
      have hne : α ≠ dpPureVec k (p ^ (n k)) := fun h => by
        have := htr k; rw [h] at this; simp [dpPureVec] at this
      simp [dpSeriesMonomial, hne]
    · simp only [htr, ↓reduceIte]
      exact (dpSeriesDivPow_top_out_alg (F := F) hp hp2 hn hz i).2 α htr
  have hγ_out : ¬dpInTrunc p n (dpPureVec j (p ^ (n j))) := fun h =>
    lt_irrefl (p ^ (n j)) (by simpa [dpPureVec] using h j)
  have htr_van : dpApply y f_tr (dpPureVec j (p ^ (n j))) = 0 := by
    by_contra hne; exact hγ_out (hy.2.2 f_tr hf_tr_is _ hne)
  change dpApply y f (dpPureVec j (p ^ (n j))) = _
  rw [hf_split, dpApply_add, Pi.add_apply, htr_van, zero_add, hf_out_eq, dpApply_sum]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [dpApply_smul, dpApply_monomial (fun l => (hy.1 l).1), dpProdDivPow_pureVec y k (p ^ (n k))]
  rfl

lemma piTildeU_comp_alg {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    {p m : ℕ} [CharP F p] (hp : Nat.Prime p) (hp2 : 2 < p)
    {n : Fin m → ℕ} (hn : ∀ i : Fin m, 0 < n i)
    {y z : Fin m → DPSeries R m} (hy : InDPAutGroup p n y) (hz : InDPAutGroup p n z) :
    piTildeU p n (dpComp y z) = piTildeU p n y * piTildeU p n z := by
  simp only [piTildeU, cohomMatrix1_comp_alg (F := F) hp hp2 hn hy hz, Matrix.transpose_mul]

lemma inKerPiTilde_comp_alg {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    {p m : ℕ} [CharP F p] (hp : Nat.Prime p) (hp2 : 2 < p)
    {n : Fin m → ℕ} (hn : ∀ i : Fin m, 0 < n i)
    {y z : Fin m → DPSeries R m} (hy : InKerPiTilde p n y) (hz : InKerPiTilde p n z) :
    InKerPiTilde p n (dpComp y z) := by
  refine ⟨inDPAutGroup_comp hy.1 hz.1, ?_, ?_⟩
  · rw [piTildeM_comp (fun i => (hy.1.1 i).1) (fun i => (hz.1.1 i).1), hy.2.1, hz.2.1, mul_one]
  · rw [piTildeU_comp_alg (F := F) hp hp2 hn hy.1 hz.1, hy.2.2, hz.2.2, mul_one]

lemma inKerPiTilde_id {R : Type*} [CommRing R] {p m : ℕ} (hp : Nat.Prime p)
    {n : Fin m → ℕ} (hn : ∀ i : Fin m, 0 < n i) :
    InKerPiTilde (F := R) p n (dpIdMap m) := by
  have hmax : ∀ i : Fin m, InMaxIdeal (dpIdMap (F := R) m i) := fun i => by
    rw [inMaxIdeal_iff]
    have hne : (0 : Fin m → ℕ) ≠ dpUnitVec i := fun h => by
      have := congrFun h i; simp [dpUnitVec] at this
    simp [dpIdMap, dpSeriesVar, dpSeriesMonomial, hne]
  have htr : ∀ i : Fin m, IsTruncated p n (dpIdMap (F := R) m i) := fun i α hα l => by
    simp only [dpIdMap, dpSeriesVar, dpSeriesMonomial, ne_eq, ite_eq_right_iff, not_forall] at hα
    obtain ⟨rfl, _⟩ := hα
    by_cases hli : l = i
    · subst hli; simp only [dpUnitVec, Function.update_self]
      calc 1 < p := hp.one_lt
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ (n l) := Nat.pow_le_pow_right hp.pos (hn l)
    · simp only [dpUnitVec, Function.update_of_ne hli, Pi.zero_apply]; exact pow_pos hp.pos _
  have hlin : linearMatrix (dpIdMap (F := R) m) = 1 := by
    ext i j
    simp only [linearMatrix, dpIdMap, dpSeriesVar, dpSeriesMonomial, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : dpUnitVec j ≠ dpUnitVec i := fun h => by
        have := congrFun h j; simp [dpUnitVec, Function.update_of_ne (Ne.symm hij)] at this
      simp [hij, hne]
  have hcoh : cohomMatrix1 (F := R) p n (dpIdMap m) = 1 := by
    ext i j
    simp only [cohomMatrix1, dpIdMap, Matrix.one_apply]
    have hne : dpUnitVec i ≠ 0 := fun h => by have := congrFun h i; simp [dpUnitVec] at this
    have hdiv : dpSeriesDivPow (dpSeriesVar (F := R) i) (p ^ (n i)) =
        dpSeriesMonomial (dpPureVec i (p ^ (n i))) := by
      have hmul : (fun l => p ^ (n i) * dpUnitVec i l) = dpPureVec i (p ^ (n i)) := by
        funext l
        by_cases hli : l = i
        · subst hli; simp [dpUnitVec, dpPureVec]
        · simp [dpUnitVec, dpPureVec, Function.update_of_ne hli]
      have hcoeff : dpMonPowCoeff (dpUnitVec i) (p ^ (n i)) = 1 := by
        unfold dpMonPowCoeff
        have hnum : (∏ l : Fin m, (p ^ (n i) * dpUnitVec i l).factorial) = (p ^ (n i)).factorial := by
          rw [Finset.prod_eq_single i]
          · simp [dpUnitVec]
          · intro l _ hli; simp [dpUnitVec, Function.update_of_ne hli]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have hden : (∏ l : Fin m, (dpUnitVec i l).factorial ^ (p ^ (n i))) = 1 := by
          refine Finset.prod_eq_one fun l _ => ?_
          by_cases hli : l = i
          · subst hli; simp [dpUnitVec]
          · simp [dpUnitVec, Function.update_of_ne hli]
        rw [hnum, hden, mul_one, Nat.div_self (Nat.factorial_pos _)]
      have hsmul : dpSeriesVar (F := R) i = fun β => (1 : R) * dpSeriesMonomial (dpUnitVec i) β := by
        funext β; simp [dpSeriesVar]
      rw [hsmul]
      funext α
      simpa [hmul, hcoeff, dpSeriesMonomial] using congrFun (dpSeriesDivPow_monomial (F := R) (1 : R) hne (p ^ (n i))) α
    rw [hdiv, dpSeriesMonomial]
    by_cases hij : i = j
    · subst hij; simp
    · have hne' : dpPureVec j (p ^ (n j)) ≠ dpPureVec i (p ^ (n i)) := fun h => by
        have := congrFun h j; simp [dpPureVec, Function.update_of_ne (Ne.symm hij)] at this
        exact hp.ne_zero this.1
      simp [hij, hne']
  refine ⟨⟨fun i => ⟨hmax i, htr i⟩, ?_, fun f hf => by simpa [dpApply_id] using hf⟩, ?_, ?_⟩
  · rw [hlin, Matrix.det_one]; exact isUnit_one
  · simp [piTildeM, hlin]
  · simp [piTildeU, hcoh]

/-! ### Part 3: Left Congruence Action on `constMatrix2` and `cohomMatrix2` over Any `F`-Algebra `R` -/

lemma constMatrix2_dpPullback2 {R : Type*} [CommRing R] {m : ℕ}
    {y : Fin m → DPSeries R m} (_hy : ∀ i, InMaxIdeal (y i))
    {ω : Omega2 R m} (halt : IsAltOmega2 ω) :
    constMatrix2 (dpPullback2 y ω) =
      piTildeM y * constMatrix2 ω * (piTildeM y).transpose := by
  ext a b
  have happly0 : ∀ f : DPSeries R m, dpApply y f 0 = f 0 := fun f => by
    simp only [dpApply, dpTotalDeg_zero]
    have hbox0 : dpBoxDeg m 0 = {0} := by
      ext α; simp only [mem_dpBoxDeg, Finset.mem_singleton, Nat.le_zero]
      constructor
      · intro h; funext l
        have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
        simp only [dpTotalDeg] at h; simp only [Pi.zero_apply]; omega
      · rintro rfl; simp [dpTotalDeg]
    rw [hbox0, Finset.sum_singleton, dpProdDivPow_zero, dpSeriesOne]
    simp
  have hmul0 : ∀ f g : DPSeries R m, dpSeriesMul f g 0 = f 0 * g 0 := fun f g => by
    unfold dpSeriesMul
    have hbox0 : dpBoxLe (0 : Fin m → ℕ) = {0} := by
      ext α; simp only [mem_dpBoxLe, Finset.mem_singleton]
      constructor
      · intro h; funext l; exact Nat.le_zero.mp (h l)
      · rintro rfl; intro l; exact le_refl 0
    have hsub0 : (fun i : Fin m => (0 : Fin m → ℕ) i - (0 : Fin m → ℕ) i) = 0 := funext fun _ => rfl
    rw [hbox0, Finset.sum_singleton, hsub0]; simp
  have hpart0 : ∀ (i c : Fin m), dpPartial c (y i) 0 = piTildeM y c i := fun i c => by
    simp [dpPartial, piTildeM, linearMatrix, dpUnitVec]
  simp only [constMatrix2, dpPullback2, Finset.sum_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have hlhs : (∑ i : Fin m, ∑ j : Fin m,
      (if i < j then dpSeriesMul (dpApply y (ω i j))
        (dpSeriesMul (dpPartial a (y i)) (dpPartial b (y j)) -
         dpSeriesMul (dpPartial b (y i)) (dpPartial a (y j))) else 0) 0) =
      ∑ i : Fin m, ∑ j : Fin m,
        if i < j then ω i j 0 * (piTildeM y a i * piTildeM y b j - piTildeM y b i * piTildeM y a j)
        else 0 := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · rw [hmul0, happly0]; simp only [Pi.sub_apply, hmul0, hpart0]
    · rfl
  rw [hlhs]
  have hrhs : (∑ x : Fin m, (∑ k : Fin m, piTildeM y a k * ω k x 0) * piTildeM y b x) =
      ∑ i : Fin m, ∑ j : Fin m, ω i j 0 * (piTildeM y a i * piTildeM y b j) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hrhs]
  -- Split ∑_{i, j} into i < j, i = j (0), and j < i (skew-symmetric)
  have hsplit : (∑ i : Fin m, ∑ j : Fin m, ω i j 0 * (piTildeM y a i * piTildeM y b j)) =
      (∑ i : Fin m, ∑ j : Fin m, if i < j then ω i j 0 * (piTildeM y a i * piTildeM y b j) else 0) +
      (∑ i : Fin m, ∑ j : Fin m, if j < i then ω i j 0 * (piTildeM y a i * piTildeM y b j) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hn : ¬j < i := lt_asymm hlt; simp [hlt, hn]
    · simp [halt.1 i]
    · have hn : ¬i < j := lt_asymm hgt; simp [hgt, hn]
  rw [hsplit]
  have hswap : (∑ i : Fin m, ∑ j : Fin m, if j < i then ω i j 0 * (piTildeM y a i * piTildeM y b j) else 0) =
      ∑ i : Fin m, ∑ j : Fin m, if i < j then -(ω i j 0 * (piTildeM y b i * piTildeM y a j)) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · have hsw := congrFun (halt.2 i j) 0; simp only [Pi.neg_apply] at hsw
      rw [hsw]; ring
    · rfl
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

lemma wedge1_extD0_left {R : Type*} [CommRing R] {m : ℕ}
    (f : DPSeries R m) {ξ : Omega1 R m} (hcl : IsClosed1 ξ) :
    wedge1 (extD0 f) ξ = extD1 (fun j => dpSeriesMul f (ξ j)) := by
  funext a b α
  have hcl_ab := congrFun (congrFun (congrFun hcl a) b) α
  simp only [extD1, Pi.sub_apply, Pi.zero_apply] at hcl_ab
  simp only [wedge1, extD0, extD1, Pi.sub_apply, Pi.add_apply, dpPartial_mul]
  have hsub : dpPartial a (ξ b) - dpPartial b (ξ a) = 0 := by
    funext γ
    have := congrFun (congrFun (congrFun hcl a) b) γ
    simpa [extD1] using this
  have hmul : dpSeriesMul f (dpPartial a (ξ b)) α - dpSeriesMul f (dpPartial b (ξ a)) α = 0 := by
    rw [← Pi.sub_apply, ← dpSeriesMul_sub_right, hsub, dpSeriesMul_zero_right]; rfl
  linear_combination -hmul

lemma dpPullback1_cohomGen1 {R : Type*} [CommRing R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (_hn : ∀ i : Fin m, 0 < n i) (hp : 1 ≤ p)
    {y : Fin m → DPSeries R m} (hy : ∀ i, InMaxIdeal (y i)) (i : Fin m) :
    dpPullback1 y (cohomGen1 p n i) = extD0 (dpSeriesDivPow (y i) (p ^ (n i))) := by
  have hpos : 1 ≤ p ^ (n i) := Nat.one_le_pow _ _ hp
  funext j
  simp only [dpPullback1, extD0]
  rw [Finset.sum_eq_single i]
  · simp only [cohomGen1, ↓reduceIte, dpApply_monomial hy, dpProdDivPow_pureVec y i]
    have hsucc : p ^ (n i) = (p ^ (n i) - 1) + 1 := (Nat.sub_add_cancel hpos).symm
    conv_rhs => rw [hsucc, dpPartial_divPow j (hy i)]
    rw [dpSeriesMul_comm]
  · intro l _ hli; simp [cohomGen1, hli, dpApply_zero, dpSeriesMul_zero_left]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma cohomMatrix2_dpPullback2_alg {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    {p m : ℕ} [CharP F p] (hp : Nat.Prime p) (_hp2 : 2 < p)
    {n : Fin m → ℕ} (hn : ∀ i : Fin m, 0 < n i)
    {y : Fin m → DPSeries R m} (hy : InDPAutGroup p n y)
    {ω : Omega2 R m} (halt : IsAltOmega2 ω) (htr : IsTruncated2 p n ω) (hcl : IsClosed2 ω) :
    cohomMatrix2 p n (dpPullback2 y ω) =
      piTildeU p n y * cohomMatrix2 p n ω * (piTildeU p n y).transpose := by
  have hy_max : ∀ i, InMaxIdeal (y i) := fun i => (hy.1 i).1
  have hy_tr : ∀ i, IsTruncated p n (y i) := fun i => (hy.1 i).2
  -- Step 1: Decompose each y*(e_i) = (∑_k U_{ik} e_k) + extD0 f_i with IsTruncated p n f_i
  have he_decomp : ∀ i : Fin m,
      ∃ f : DPSeries R m, IsTruncated p n f ∧
        dpPullback1 y (cohomGen1 p n i) =
          (fun j α => ∑ k : Fin m, cohomMatrix1 p n y i k * cohomGen1 p n k j α) + extD0 f := by
    intro i
    let ηi := dpPullback1 y (cohomGen1 p n i)
    have hηi_eq : ηi = extD0 (dpSeriesDivPow (y i) (p ^ (n i))) :=
      dpPullback1_cohomGen1 p n hn hp.one_le hy_max i
    have hηi_cl : IsClosed1 ηi := by rw [hηi_eq]; exact extD1_extD0 _
    have hηi_tr : IsTruncated1 p n ηi := by
      intro j
      simp only [ηi, dpPullback1]
      rw [Finset.sum_eq_single i]
      · simp only [cohomGen1, ↓reduceIte, dpApply_monomial hy_max, dpProdDivPow_pureVec y i]
        have hlt : p ^ (n i) - 1 < p ^ (n i) := Nat.sub_lt (pow_pos hp.pos _) Nat.one_pos
        exact dpSeriesMul_isTruncated_alg (F := F) hp
          (inDPAutGroup_divPow_lt hp hy i hlt) (dpPartial_isTruncated j (hy_tr i))
      · intro l _ hli; simp [cohomGen1, hli, dpApply_zero, dpSeriesMul_zero_left]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hηi_coh : cohomVec1 p n ηi = fun k => cohomMatrix1 p n y i k := by
      funext k
      simp only [cohomVec1, hηi_eq, extD0, dpPartial, cohomMatrix1]
      have hupd : Function.update (dpPureVec k (p ^ (n k) - 1)) k
          (dpPureVec k (p ^ (n k) - 1) k + 1) = dpPureVec k (p ^ (n k)) := by
        funext l
        by_cases hlk : l = k
        · subst hlk
          simp [dpPureVec, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.one_le)]
        · simp [dpPureVec, Function.update_of_ne hlk]
      rw [hupd]
    obtain ⟨f, hf_tr, hf_eq⟩ := ((lem_B_3_kunneth_ring hp.one_le n).2.1 ηi hηi_tr hηi_cl).2
    rw [hηi_coh] at hf_eq
    exact ⟨f, hf_tr, hf_eq⟩
  -- Step 2: Decompose ω = ω_rep + extD1 η with IsTruncated1 p n η
  obtain ⟨η, hη_tr, hω_eq⟩ := ((lem_B_3_kunneth_ring hp.one_le n).2.2 ω halt htr hcl).2
  have hpull_η_tr : IsTruncated1 p n (dpPullback1 y η) := by
    intro j α hα
    by_contra hnot; apply hα
    simp only [dpPullback1, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_contra hne
    exact hnot (dpSeriesMul_isTruncated_alg (F := F) hp
      (hy.2.2 (η i) (hη_tr i)) (dpPartial_isTruncated j (hy_tr i)) α hne)
  -- Helper: cohomMatrix2 of sum of 2-forms
  have hcoh_add : ∀ τ₁ τ₂ : Omega2 R m,
      cohomMatrix2 p n (τ₁ + τ₂) = cohomMatrix2 p n τ₁ + cohomMatrix2 p n τ₂ := fun τ₁ τ₂ => by
    ext a b; simp only [cohomMatrix2, Matrix.add_apply, Pi.add_apply]; split_ifs <;> simp
  have hcoh_smul : ∀ (c : R) (τ : Omega2 R m),
      cohomMatrix2 p n (fun a b α => c * τ a b α) = c • cohomMatrix2 p n τ := fun c τ => by
    ext a b; simp only [cohomMatrix2, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp
  have hcoh_sum : ∀ (s : Finset (Fin m)) (g : Fin m → Omega2 R m),
      cohomMatrix2 p n (fun a b α => ∑ x ∈ s, g x a b α) = ∑ x ∈ s, cohomMatrix2 p n (g x) := by
    intro s g
    ext a b
    simp only [cohomMatrix2, Matrix.sum_apply]
    split_ifs <;> simp
  -- Step 3: cohomMatrix2 of wedge1 (y* e_i) (y* e_j)
  have hcoh_wedge_e : ∀ (k l : Fin m),
      cohomMatrix2 p n (wedge1 (cohomGen1 (F := R) p n k) (cohomGen1 p n l)) =
        fun a b => (if a = k ∧ b = l then 1 else 0) - (if a = l ∧ b = k then 1 else 0) := by
    intro k l
    ext a b
    rcases lt_trichotomy k l with hlt | rfl | hgt
    · simp only [cohomMatrix2]
      rw [wedge1_cohomGen1 p n hlt]
      by_cases hab : a = b
      · subst hab
        have hno : ¬(a = k ∧ a = l) := fun ⟨h1, h2⟩ => ne_of_lt hlt (h1.symm.trans h2)
        have hno' : ¬(a = l ∧ a = k) := fun ⟨h1, h2⟩ => ne_of_lt hlt (h2.symm.trans h1)
        simp [hno, hno']
      · simp only [hab, ↓reduceIte]
        by_cases h1 : a = k ∧ b = l
        · rcases h1 with ⟨rfl, rfl⟩
          simp [ne_of_lt hlt, dpSeriesMonomial]
        · by_cases h2 : a = l ∧ b = k
          · rcases h2 with ⟨ha, hb⟩
            have hupd : Function.update (dpPureVec l (p ^ (n l) - 1)) k (p ^ (n k) - 1) =
                Function.update (dpPureVec k (p ^ (n k) - 1)) l (p ^ (n l) - 1) := by
              funext r
              by_cases hrk : r = k
              · subst hrk; simp [dpPureVec, Function.update_of_ne (ne_of_lt hlt)]
              · by_cases hrl : r = l
                · subst hrl; simp [dpPureVec, Function.update_of_ne hrk]
                · simp [dpPureVec, Function.update_of_ne hrk, Function.update_of_ne hrl]
            simp [ha, hb, ne_of_lt hlt, (ne_of_lt hlt).symm, hupd, dpSeriesMonomial]
          · simp [h1, h2]
    · have h0 : wedge1 (cohomGen1 (F := R) p n k) (cohomGen1 p n k) = 0 := by
        funext u v α; simp only [wedge1, Pi.sub_apply, Pi.zero_apply]
        rw [dpSeriesMul_comm (cohomGen1 p n k v)]; exact sub_self _
      rw [h0]; simp [cohomMatrix2]
    · have hsw : wedge1 (cohomGen1 (F := R) p n k) (cohomGen1 p n l) =
          -wedge1 (cohomGen1 (F := R) p n l) (cohomGen1 p n k) := by
        funext u v α; simp only [wedge1, Pi.neg_apply, Pi.sub_apply]
        rw [dpSeriesMul_comm (cohomGen1 p n l u), dpSeriesMul_comm (cohomGen1 p n l v)]; ring
      rw [hsw]
      have hneg : cohomMatrix2 p n (-wedge1 (cohomGen1 (F := R) p n l) (cohomGen1 p n k)) a b =
          -cohomMatrix2 p n (wedge1 (cohomGen1 (F := R) p n l) (cohomGen1 p n k)) a b := by
        simp only [cohomMatrix2, Pi.neg_apply]; split_ifs <;> simp
      rw [hneg]
      simp only [cohomMatrix2]
      rw [wedge1_cohomGen1 p n hgt]
      by_cases hab : a = b
      · subst hab
        have hno : ¬(a = k ∧ a = l) := fun ⟨h1, h2⟩ => ne_of_gt hgt (h1.symm.trans h2)
        have hno' : ¬(a = l ∧ a = k) := fun ⟨h1, h2⟩ => ne_of_gt hgt (h2.symm.trans h1)
        simp [hno, hno']
      · simp only [hab, ↓reduceIte]
        by_cases h1 : a = l ∧ b = k
        · rcases h1 with ⟨rfl, rfl⟩
          simp [ne_of_gt hgt, dpSeriesMonomial]
        · by_cases h2 : a = k ∧ b = l
          · rcases h2 with ⟨ha, hb⟩
            have hupd : Function.update (dpPureVec k (p ^ (n k) - 1)) l (p ^ (n l) - 1) =
                Function.update (dpPureVec l (p ^ (n l) - 1)) k (p ^ (n k) - 1) := by
              funext r
              by_cases hrl : r = l
              · subst hrl; simp [dpPureVec, Function.update_of_ne (ne_of_gt hgt).symm]
              · by_cases hrk : r = k
                · subst hrk; simp [dpPureVec, Function.update_of_ne hrl]
                · simp [dpPureVec, Function.update_of_ne hrl, Function.update_of_ne hrk]
            simp [ha, hb, ne_of_gt hgt, (ne_of_gt hgt).symm, hupd, dpSeriesMonomial]
          · simp [h1, h2]
  have hcoh_pull_wedge : ∀ i j : Fin m,
      cohomMatrix2 p n (dpPullback2 y (wedge1 (cohomGen1 p n i) (cohomGen1 p n j))) =
        fun a b => cohomMatrix1 p n y i a * cohomMatrix1 p n y j b -
                   cohomMatrix1 p n y i b * cohomMatrix1 p n y j a := by
    intro i j
    rw [dpPullback2_wedge1 hy_max]
    obtain ⟨fi, hfi_tr, hfi_eq⟩ := he_decomp i
    obtain ⟨fj, hfj_tr, hfj_eq⟩ := he_decomp j
    let ξi : Omega1 R m := fun u α => ∑ k : Fin m, cohomMatrix1 p n y i k * cohomGen1 p n k u α
    let ξj : Omega1 R m := fun u α => ∑ l : Fin m, cohomMatrix1 p n y j l * cohomGen1 p n l u α
    have hξ_tr : ∀ (c : Fin m → R), IsTruncated1 p n (fun u α => ∑ k : Fin m, c k * cohomGen1 p n k u α) := by
      intro c u α hα; by_contra hnot; apply hα
      refine Finset.sum_eq_zero fun k _ => ?_
      have h0 : cohomGen1 (F := R) p n k u α = 0 := by
        by_contra hne; exact hnot (cohomGen1_isTruncated hp.one_le k u α hne)
      simp [h0]
    have hξ_cl : ∀ (c : Fin m → R), IsClosed1 (fun u α => ∑ k : Fin m, c k * cohomGen1 p n k u α) := by
      intro c; funext a b α
      simp only [extD1, Pi.sub_apply, Pi.zero_apply, dpPartial, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hc := congrFun (congrFun (congrFun (cohomGen1_isClosed1 (R := R) p n k) a) b) α
      simp only [extD1, Pi.sub_apply, Pi.zero_apply, dpPartial] at hc
      linear_combination c k * hc
    rw [hfi_eq, hfj_eq]
    have hwedge_expand : wedge1 (ξi + extD0 fi) (ξj + extD0 fj) =
        wedge1 ξi ξj + wedge1 (extD0 fi) ξj + wedge1 ξi (extD0 fj) + wedge1 (extD0 fi) (extD0 fj) := by
      funext a b α
      simp only [wedge1, Pi.add_apply, Pi.sub_apply, dpSeriesMul_add_left, dpSeriesMul_add_right]
      ring
    change cohomMatrix2 p n (wedge1 (ξi + extD0 fi) (ξj + extD0 fj)) = _
    rw [hwedge_expand, hcoh_add, hcoh_add, hcoh_add]
    have h1 : cohomMatrix2 p n (wedge1 (extD0 fi) ξj) = 0 := by
      rw [wedge1_extD0_left fi (hξ_cl _)]
      exact cohomMatrix2_extD1 hp.one_le fun u =>
        dpSeriesMul_isTruncated_alg (F := F) hp hfi_tr (hξ_tr _ u)
    have h2 : cohomMatrix2 p n (wedge1 ξi (extD0 fj)) = 0 := by
      have hsw : wedge1 ξi (extD0 fj) = extD1 (fun u => -dpSeriesMul fj (ξi u)) := by
        have := wedge1_extD0_left fj (hξ_cl (fun k => cohomMatrix1 p n y i k))
        funext a b α
        have h := congrFun (congrFun (congrFun this a) b) α
        simp only [wedge1, extD1, dpPartial, Pi.sub_apply, Pi.neg_apply] at h ⊢
        rw [dpSeriesMul_comm (ξi a), dpSeriesMul_comm (ξi b)]
        linear_combination -h
      rw [hsw]
      exact cohomMatrix2_extD1 hp.one_le fun u α hα =>
        dpSeriesMul_isTruncated_alg (F := F) hp hfj_tr (hξ_tr _ u) α (neg_ne_zero.mp hα)
    have h3 : cohomMatrix2 p n (wedge1 (extD0 fi) (extD0 fj)) = 0 := by
      rw [wedge1_extD0_left fi (extD1_extD0 fj)]
      exact cohomMatrix2_extD1 hp.one_le fun u =>
        dpSeriesMul_isTruncated_alg (F := F) hp hfi_tr (extD0_isTruncated hfj_tr u)
    rw [h1, h2, h3, add_zero, add_zero, add_zero]
    have hξ_bilin : wedge1 ξi ξj = fun a b α =>
        ∑ k : Fin m, ∑ l : Fin m,
          (cohomMatrix1 p n y i k * cohomMatrix1 p n y j l) *
            wedge1 (cohomGen1 p n k) (cohomGen1 p n l) a b α := by
      funext a b α
      simp only [wedge1, ξi, ξj, Pi.sub_apply]
      have hmul_sum : ∀ (u v : Fin m),
          dpSeriesMul (fun β => ∑ k : Fin m, cohomMatrix1 p n y i k * cohomGen1 p n k u β)
            (fun β => ∑ l : Fin m, cohomMatrix1 p n y j l * cohomGen1 p n l v β) α =
          ∑ k : Fin m, ∑ l : Fin m,
            (cohomMatrix1 p n y i k * cohomMatrix1 p n y j l) *
              dpSeriesMul (cohomGen1 p n k u) (cohomGen1 p n l v) α := by
        intro u v
        have hL : (fun β => ∑ k : Fin m, cohomMatrix1 p n y i k * cohomGen1 p n k u β) =
            ∑ k : Fin m, fun β => cohomMatrix1 p n y i k * cohomGen1 p n k u β := by
          funext β; simp
        have hR : (fun β => ∑ l : Fin m, cohomMatrix1 p n y j l * cohomGen1 p n l v β) =
            ∑ l : Fin m, fun β => cohomMatrix1 p n y j l * cohomGen1 p n l v β := by
          funext β; simp
        rw [hL, hR, dpSeriesMul_sum_left]
        simp only [Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [dpSeriesMul_sum_right]
        simp only [Finset.sum_apply]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [dpSeriesMul_smul_left, dpSeriesMul_smul_right]; ring
      rw [hmul_sum a b, hmul_sum b a, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => by ring
    rw [hξ_bilin]
    ext a b
    have hstep1 : cohomMatrix2 p n (fun a b α => ∑ k : Fin m, ∑ l : Fin m,
        (cohomMatrix1 p n y i k * cohomMatrix1 p n y j l) *
          wedge1 (cohomGen1 p n k) (cohomGen1 p n l) a b α) a b =
      ∑ k : Fin m, ∑ l : Fin m, (cohomMatrix1 p n y i k * cohomMatrix1 p n y j l) *
        cohomMatrix2 p n (wedge1 (cohomGen1 p n k) (cohomGen1 p n l)) a b := by
      simp only [cohomMatrix2]
      split_ifs <;> simp
    rw [hstep1]
    simp only [hcoh_wedge_e, mul_sub, Finset.sum_sub_distrib]
    have hs1 : (∑ k : Fin m, ∑ l : Fin m,
        cohomMatrix1 p n y i k * cohomMatrix1 p n y j l * (if a = k ∧ b = l then 1 else 0)) =
        cohomMatrix1 p n y i a * cohomMatrix1 p n y j b := by
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro l _ hlb; simp [Ne.symm hlb]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro k _ hka; refine Finset.sum_eq_zero fun l _ => by simp [Ne.symm hka]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hs2 : (∑ k : Fin m, ∑ l : Fin m,
        cohomMatrix1 p n y i k * cohomMatrix1 p n y j l * (if a = l ∧ b = k then 1 else 0)) =
        cohomMatrix1 p n y i b * cohomMatrix1 p n y j a := by
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro l _ hla; simp [Ne.symm hla]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      · intro k _ hkb; refine Finset.sum_eq_zero fun l _ => by simp [Ne.symm hkb]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    rw [hs1, hs2]
  -- Step 4: Combine everything on ω = ω_rep + extD1 η
  have hpull_sum : ∀ (s : Finset (Fin m)) (g : Fin m → Omega2 R m),
      dpPullback2 y (fun a b α => ∑ x ∈ s, g x a b α) =
        fun a b α => ∑ x ∈ s, dpPullback2 y (g x) a b α := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty =>
      funext a b α
      simp only [Finset.sum_empty]
      have h0 : (fun (_ _ : Fin m) (_ : Fin m → ℕ) => (0 : R)) = (0 : Omega2 R m) := rfl
      rw [h0]
      simp [dpPullback2, dpApply_zero y, dpSeriesMul_zero_left]
    | insert x s hx ih =>
      have hsplit : (fun a b α => ∑ z ∈ insert x s, g z a b α) =
          g x + fun a b α => ∑ z ∈ s, g z a b α := by
        funext a b α; simp [Finset.sum_insert hx]
      rw [hsplit, dpPullback2_add, ih]
      funext a b α; simp [Finset.sum_insert hx]
  conv_lhs => rw [hω_eq]
  rw [dpPullback2_add, dpPullback2_extD1 hy_max, hcoh_add,
      cohomMatrix2_extD1 hp.one_le hpull_η_tr, add_zero]
  let f_i : Fin m → Omega2 R m := fun i a b α => ∑ j : Fin m,
    if i < j then cohomMatrix2 p n ω i j * wedge1 (cohomGen1 p n i) (cohomGen1 p n j) a b α else 0
  change cohomMatrix2 p n (dpPullback2 y (fun a b α => ∑ i : Fin m, f_i i a b α)) = _
  rw [hpull_sum Finset.univ f_i, hcoh_sum Finset.univ (fun i => dpPullback2 y (f_i i))]
  ext a b
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, piTildeU]
  have hinner : ∀ i : Fin m,
      cohomMatrix2 p n (dpPullback2 y (f_i i)) a b =
      ∑ j : Fin m, if i < j then
        cohomMatrix2 p n ω i j *
          (cohomMatrix1 p n y i a * cohomMatrix1 p n y j b -
           cohomMatrix1 p n y i b * cohomMatrix1 p n y j a)
      else 0 := by
    intro i
    let g_ij : Fin m → Omega2 R m := fun j =>
      if i < j then fun u v α => cohomMatrix2 p n ω i j * wedge1 (cohomGen1 p n i) (cohomGen1 p n j) u v α
      else 0
    have hrewrite : f_i i = fun u v α => ∑ j : Fin m, g_ij j u v α := by
      funext u v α; refine Finset.sum_congr rfl fun j _ => by simp only [g_ij]; split_ifs <;> rfl
    rw [hrewrite, hpull_sum Finset.univ g_ij, hcoh_sum Finset.univ (fun j => dpPullback2 y (g_ij j))]
    simp only [Matrix.sum_apply, g_ij]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · rw [dpPullback2_smul]
      have hsm := congrFun (congrFun (hcoh_smul (cohomMatrix2 p n ω i j)
        (dpPullback2 y (wedge1 (cohomGen1 p n i) (cohomGen1 p n j)))) a) b
      rw [hcoh_pull_wedge i j] at hsm
      exact hsm
    · have h0 : dpPullback2 y (0 : Omega2 R m) = 0 := by
        funext u v α; simp [dpPullback2, dpApply_zero y, dpSeriesMul_zero_left]
      rw [h0]; simp [cohomMatrix2]
  simp only [hinner]
  -- Finish skew-symmetric sum identity
  have hB_skew : ∀ i j : Fin m, cohomMatrix2 p n ω j i = -cohomMatrix2 p n ω i j := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [cohomMatrix2]
    · have hupd : Function.update (dpPureVec j (p ^ (n j) - 1)) i (p ^ (n i) - 1) =
          Function.update (dpPureVec i (p ^ (n i) - 1)) j (p ^ (n j) - 1) := by
        funext l
        by_cases hli : l = i
        · subst hli; simp [dpPureVec, Function.update_of_ne hij]
        · by_cases hlj : l = j
          · subst hlj; simp [dpPureVec, Function.update_of_ne hli]
          · simp [dpPureVec, Function.update_of_ne hli, Function.update_of_ne hlj]
      simp only [cohomMatrix2, hij, Ne.symm hij, ↓reduceIte, hupd]
      exact congrFun (halt.2 i j) _
  have hB_diag : ∀ i : Fin m, cohomMatrix2 p n ω i i = 0 := fun i => by simp [cohomMatrix2]
  have hrhs : (∑ x : Fin m, (∑ k : Fin m, cohomMatrix1 p n y k a * cohomMatrix2 p n ω k x) *
        cohomMatrix1 p n y x b) =
      ∑ i : Fin m, ∑ j : Fin m,
        cohomMatrix2 p n ω i j * (cohomMatrix1 p n y i a * cohomMatrix1 p n y j b) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hrhs]
  have hsplit : (∑ i : Fin m, ∑ j : Fin m,
        cohomMatrix2 p n ω i j * (cohomMatrix1 p n y i a * cohomMatrix1 p n y j b)) =
      (∑ i : Fin m, ∑ j : Fin m,
        if i < j then cohomMatrix2 p n ω i j * (cohomMatrix1 p n y i a * cohomMatrix1 p n y j b) else 0) +
      (∑ i : Fin m, ∑ j : Fin m,
        if j < i then cohomMatrix2 p n ω i j * (cohomMatrix1 p n y i a * cohomMatrix1 p n y j b) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hn : ¬j < i := lt_asymm hlt; simp [hlt, hn]
    · simp [hB_diag i]
    · have hn : ¬i < j := lt_asymm hgt; simp [hgt, hn]
  rw [hsplit]
  have hswap : (∑ i : Fin m, ∑ j : Fin m,
        if j < i then cohomMatrix2 p n ω i j * (cohomMatrix1 p n y i a * cohomMatrix1 p n y j b) else 0) =
      ∑ i : Fin m, ∑ j : Fin m,
        if i < j then -(cohomMatrix2 p n ω i j * (cohomMatrix1 p n y i b * cohomMatrix1 p n y j a)) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hij
    · rw [hB_skew i j]; ring
    · rfl
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

/-! ### Part 4: Parabolic Determinant Factorization & Exact Image over `[IsAlgClosed F]` -/

/-- Direct `p^k`-th Frobenius ring endomorphism in characteristic `p` (zero `ExpChar` boilerplate). -/
def frobPowHom (F : Type*) [CommRing F] (p k : ℕ) [CharP F p] (hp : Nat.Prime p) : F →+* F where
  toFun x := x ^ (p ^ k)
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _
  map_zero' := zero_pow (pow_ne_zero k hp.ne_zero)
  map_add' x y := by
    have : Fact p.Prime := ⟨hp⟩
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_pow_char]

/-- Determinant of a height-parabolic matrix `A` (`n j < n i → A j i = 0`) depends ONLY on
equal-height blocks, hence equals `∏_{h ∈ image n} det(A|_{n = h})`. -/
lemma det_parabolic_frob_ne_zero {F : Type*} [Field F] {p m : ℕ} [CharP F p]
    (hp : Nat.Prime p) {n : Fin m → ℕ} {M U : Matrix (Fin m) (Fin m) F}
    (hM_par : ∀ i j : Fin m, n j < n i → M j i = 0)
    (hU_par : ∀ i j : Fin m, n j < n i → U j i = 0)
    (hFrob : FrobStrataMatch p n M U)
    (hM_det : IsUnit M.det) :
    IsUnit U.det := by
  -- Proof by strong induction on the number of height strata `|image n|`!
  suffices hgen : ∀ (S : Finset (Fin m)) (M' U' : Matrix S S F),
      (∀ i j : S, n j.val < n i.val → M' j i = 0) →
      (∀ i j : S, n j.val < n i.val → U' j i = 0) →
      (∀ i j : S, n j.val = n i.val → U' j i = (M' j i) ^ (p ^ (n i.val))) →
      M'.det ≠ 0 → U'.det ≠ 0 by
    exact isUnit_iff_ne_zero.mpr (by
      let e : {x : Fin m // x ∈ (Finset.univ : Finset (Fin m))} ≃ Fin m :=
        ⟨fun x => x.1, fun x => ⟨x, Finset.mem_univ x⟩, fun _ => rfl, fun _ => rfl⟩
      have hMeq : (M.submatrix e e).det = M.det := Matrix.det_reindex_self e.symm M
      have hUeq : (U.submatrix e e).det = U.det := Matrix.det_reindex_self e.symm U
      rw [← hUeq]
      exact hgen Finset.univ (M.submatrix e e) (U.submatrix e e)
        (fun i j h => hM_par i.1 j.1 h) (fun i j h => hU_par i.1 j.1 h)
        (fun i j h => hFrob i.1 j.1 h) (hMeq ▸ isUnit_iff_ne_zero.mp hM_det))
  intro S
  classical
  induction hcard : (S.image n).card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    intro M' U' hM' hU' hFr' hdetM
    by_cases hS : S = ∅
    · subst hS
      have : U'.det = 1 := by simp [Matrix.det_apply]
      rw [this]; exact one_ne_zero
    · have hne_img : (S.image n).Nonempty := (Finset.nonempty_iff_ne_empty.mpr hS).image n
      let h_min := (S.image n).min' hne_img
      have hh_min_le : ∀ x ∈ S, h_min ≤ n x := fun x hx =>
        Finset.min'_le _ _ (Finset.mem_image_of_mem n hx)
      let S₁ : Finset (Fin m) := S.filter fun x => n x = h_min
      let S₂ : Finset (Fin m) := S.filter fun x => n x ≠ h_min
      have hS₁_ne : S₁.Nonempty := by
        obtain ⟨x, hxS, hxn⟩ := Finset.mem_image.mp (Finset.min'_mem _ hne_img)
        exact ⟨x, Finset.mem_filter.mpr ⟨hxS, hxn⟩⟩
      let e : S ≃ S₁ ⊕ S₂ :=
        { toFun := fun x =>
            if hx : n x.1 = h_min then Sum.inl ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hx⟩⟩
            else Sum.inr ⟨x.1, Finset.mem_filter.mpr ⟨x.2, hx⟩⟩
          invFun := fun y => match y with
            | Sum.inl x => ⟨x.1, (Finset.mem_filter.mp x.2).1⟩
            | Sum.inr x => ⟨x.1, (Finset.mem_filter.mp x.2).1⟩
          left_inv := fun x => by dsimp; split_ifs <;> rfl
          right_inv := fun y => by
            cases y with
            | inl x =>
              have hx := (Finset.mem_filter.mp x.2).2
              simp [hx]
            | inr x =>
              have hx := (Finset.mem_filter.mp x.2).2
              simp [hx] }
      have hblock_det : ∀ (A : Matrix S S F),
          (∀ i j : S, n j.val < n i.val → A j i = 0) →
          A.det =
            (A.submatrix (fun x : S₁ => e.symm (Sum.inl x)) (fun x : S₁ => e.symm (Sum.inl x))).det *
            (A.submatrix (fun x : S₂ => e.symm (Sum.inr x)) (fun x : S₂ => e.symm (Sum.inr x))).det := by
        intro A hA
        rw [← Matrix.det_reindex_self e A]
        have hzero : ∀ (i : S₁) (j : S₂),
            (A.submatrix e.symm e.symm) (Sum.inl i) (Sum.inr j) = 0 := by
          intro i j
          apply hA
          have hi := (Finset.mem_filter.mp i.2).2
          have hj := (Finset.mem_filter.mp j.2).2
          have hle := hh_min_le j.1 (Finset.mem_filter.mp j.2).1
          dsimp [e]
          omega
        let M11 := A.submatrix (fun x : S₁ => e.symm (Sum.inl x)) (fun x : S₁ => e.symm (Sum.inl x))
        let M21 := A.submatrix (fun x : S₂ => e.symm (Sum.inr x)) (fun x : S₁ => e.symm (Sum.inl x))
        let M22 := A.submatrix (fun x : S₂ => e.symm (Sum.inr x)) (fun x : S₂ => e.symm (Sum.inr x))
        have hblk : A.submatrix e.symm e.symm = Matrix.fromBlocks M11 0 M21 M22 := by
          ext a b
          cases a <;> cases b <;> simp [M11, M21, M22, Matrix.fromBlocks]
          exact hzero _ _
        rw [Matrix.reindex_apply, hblk, Matrix.det_fromBlocks_zero₁₂]
      rw [hblock_det M' hM'] at hdetM
      rw [hblock_det U' hU']
      have hdetM1 : (M'.submatrix (fun x : S₁ => e.symm (Sum.inl x))
          (fun x : S₁ => e.symm (Sum.inl x))).det ≠ 0 := left_ne_zero_of_mul hdetM
      have hdetM2 : (M'.submatrix (fun x : S₂ => e.symm (Sum.inr x))
          (fun x : S₂ => e.symm (Sum.inr x))).det ≠ 0 := right_ne_zero_of_mul hdetM
      -- On S₁: every element has height h_min, so U'|_{S₁} = (M'|_{S₁})^{(p^{h_min})}!
      have hdetU1 : (U'.submatrix (fun x : S₁ => e.symm (Sum.inl x))
          (fun x : S₁ => e.symm (Sum.inl x))).det ≠ 0 := by
        let φ : F →+* F := frobPowHom F p h_min hp
        have hmap : U'.submatrix (fun x : S₁ => e.symm (Sum.inl x)) (fun x : S₁ => e.symm (Sum.inl x)) =
            φ.mapMatrix (M'.submatrix (fun x : S₁ => e.symm (Sum.inl x)) (fun x : S₁ => e.symm (Sum.inl x))) := by
          ext i j
          have hi := (Finset.mem_filter.mp i.2).2
          have hj := (Finset.mem_filter.mp j.2).2
          simp only [Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, φ, frobPowHom,
            RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
          rw [hFr' (e.symm (Sum.inl j)) (e.symm (Sum.inl i)) (by simp [e, hi, hj])]
          simp [e, hj]
        rw [hmap, ← RingHom.map_det]
        change (M'.submatrix (fun x : S₁ => e.symm (Sum.inl x))
          (fun x : S₁ => e.symm (Sum.inl x))).det ^ (p ^ h_min) ≠ 0
        exact pow_ne_zero _ hdetM1
      -- On S₂: strictly fewer height strata!
      have hlt_img : (S₂.image n).card < k := by
        rw [← hcard]
        refine Finset.card_lt_card ⟨fun v hv => ?_, ?_⟩
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
          exact Finset.mem_image_of_mem n (Finset.mem_filter.mp hx).1
        · intro hsub
          have hmem : h_min ∈ S₂.image n := hsub (Finset.min'_mem _ hne_img)
          obtain ⟨x, hx, hxn⟩ := Finset.mem_image.mp hmem
          exact (Finset.mem_filter.mp hx).2 hxn
      have hdetU2 : (U'.submatrix (fun x : S₂ => e.symm (Sum.inr x))
          (fun x : S₂ => e.symm (Sum.inr x))).det ≠ 0 :=
        ih (S₂.image n).card hlt_img S₂ rfl
          (M'.submatrix (fun x : S₂ => e.symm (Sum.inr x)) (fun x : S₂ => e.symm (Sum.inr x)))
          (U'.submatrix (fun x : S₂ => e.symm (Sum.inr x)) (fun x : S₂ => e.symm (Sum.inr x)))
          (fun i j h => hM' _ _ h) (fun i j h => hU' _ _ h) (fun i j h => hFr' _ _ h) hdetM2
      exact mul_ne_zero hdetU1 hdetU2

/-- Every element of an algebraically closed field has a `q`-th root for any `q ≥ 1`. -/
lemma exists_pow_eq_of_isAlgClosed {F : Type*} [Field F] [IsAlgClosed F]
    {q : ℕ} (hq : 0 < q) (a : F) : ∃ c : F, c ^ q = a := by
  let P : Polynomial F := Polynomial.X ^ q - Polynomial.C a
  have hdeg : P.degree ≠ 0 := by
    have h1 : (Polynomial.X ^ q : Polynomial F).degree = (q : WithBot ℕ) :=
      Polynomial.degree_X_pow q
    have h2 : (Polynomial.C a : Polynomial F).degree < (Polynomial.X ^ q : Polynomial F).degree := by
      rw [h1]
      exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hq)
    have hsub : P.degree = (Polynomial.X ^ q : Polynomial F).degree :=
      Polynomial.degree_sub_eq_left_of_degree_lt h2
    rw [hsub, h1]
    exact fun h => Nat.ne_of_gt hq (WithBot.coe_injective h)
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root P hdeg
  refine ⟨c, ?_⟩
  simp only [Polynomial.IsRoot.def, P, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hc
  exact hc

/-- **Proposition 4.1 (`prop_4_1_pi_tilde`)**: proof matching `Paper/Statements.lean`. -/
theorem prop_4_1_pi_tilde_proof
    {F : Type*} [Field F] [IsAlgClosed F] {p m : ℕ} [CharP F p]
    (hp : Nat.Prime p) (hp2 : 2 < p)
    (n : Fin m → ℕ) (hn : ∀ i : Fin m, 0 < n i) :
    (∀ y : Fin m → DPSeries F m, InDPAutGroup p n y →
      ∀ i j : Fin m,
        (n j < n i → cohomMatrix1 p n y i j = 0) ∧
        (n i ≤ n j → cohomMatrix1 p n y i j =
          (y i (dpPureVec j (p ^ (n j - n i)))) ^ (p ^ (n i)))) ∧
    (∀ y z : Fin m → DPSeries F m, InDPAutGroup p n y → InDPAutGroup p n z →
      piTildeM (dpComp y z) = piTildeM y * piTildeM z ∧
      piTildeU p n (dpComp y z) = piTildeU p n y * piTildeU p n z) ∧
    (∀ (Mtilde Utilde : Matrix (Fin m) (Fin m) F),
      (∃ y : Fin m → DPSeries F m, InDPAutGroup p n y ∧
        piTildeM y = Mtilde ∧ piTildeU p n y = Utilde) ↔
      InPiTildeImage p n Mtilde Utilde) ∧
    (∀ (y : Fin m → DPSeries F m) (ω : Omega2 F m),
      InDPAutGroup p n y → IsFirstKindForm p n ω →
      constMatrix2 (dpPullback2 y ω) = piTildeM y * constMatrix2 ω * (piTildeM y).transpose ∧
      cohomMatrix2 p n (dpPullback2 y ω) = piTildeU p n y * cohomMatrix2 p n ω * (piTildeU p n y).transpose) := by
  have hPart1 : ∀ y : Fin m → DPSeries F m, InDPAutGroup p n y →
      ∀ i j : Fin m,
        (n j < n i → cohomMatrix1 p n y i j = 0) ∧
        (n i ≤ n j → cohomMatrix1 p n y i j =
          (y i (dpPureVec j (p ^ (n j - n i)))) ^ (p ^ (n i))) :=
    fun y hy i => (dpSeriesDivPow_top_out_alg (F := F) hp hp2 hn hy i).1
  refine ⟨hPart1, ?_, ?_, ?_⟩
  · intro y z hy hz
    exact ⟨piTildeM_comp (fun i => (hy.1 i).1) (fun i => (hz.1 i).1),
           piTildeU_comp_alg (F := F) hp hp2 hn hy hz⟩
  · intro Mtilde Utilde
    constructor
    · rintro ⟨y, hy, rfl, rfl⟩
      have hG := (prop_B_2_G_membership_proof hp hp2 n hn y).mp hy
      have hM_par : InParabolicUp n (piTildeM y) := by
        refine ⟨by simpa [piTildeM, Matrix.det_transpose] using hy.2.1, fun i j hlt => ?_⟩
        by_contra hne
        have hle := hG.2.2 i j 0 (by simpa [piTildeM, linearMatrix, dpPureVec, dpUnitVec] using hne)
        omega
      have hU_zero : ∀ i j : Fin m, n j < n i → piTildeU p n y j i = 0 :=
        fun i j hlt => (hPart1 y hy i j).1 hlt
      have hFrob : FrobStrataMatch p n (piTildeM y) (piTildeU p n y) := by
        intro i j heq
        simp only [piTildeU, piTildeM, Matrix.transpose_apply, linearMatrix]
        rw [(hPart1 y hy i j).2 (le_of_eq heq.symm), Nat.sub_eq_zero_of_le (le_of_eq heq), pow_zero]
        rfl
      have hU_det : IsUnit (piTildeU p n y).det :=
        det_parabolic_frob_ne_zero hp hM_par.2 hU_zero hFrob hM_par.1
      exact ⟨hM_par, ⟨hU_det, hU_zero⟩, hFrob⟩
    · rintro ⟨hM_par, hU_par, hFrob⟩
      -- Choose p^{n_i}-th roots c_{ij} for each pair with n i < n j
      have hex : ∀ i j : Fin m, ∃ c : F, c ^ (p ^ (n i)) = Utilde j i :=
        fun i j => exists_pow_eq_of_isAlgClosed (pow_pos hp.pos _) (Utilde j i)
      choose c hc using hex
      let y : Fin m → DPSeries F m := fun i α =>
        (∑ j : Fin m, if α = dpUnitVec j then Mtilde j i else 0) +
        (∑ j : Fin m, if n i < n j ∧ α = dpPureVec j (p ^ (n j - n i)) then c i j else 0)
      have hpow_gt1 : ∀ {i j : Fin m}, n i < n j → 1 < p ^ (n j - n i) := by
        intro i j hlt
        calc 1 < p := hp.one_lt
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (n j - n i) := Nat.pow_le_pow_right hp.pos (by omega)
      have hpure_ne_unit : ∀ {i j k : Fin m}, n i < n j →
          dpPureVec j (p ^ (n j - n i)) ≠ dpUnitVec k := by
        intro i j k hlt heq
        have hgt := hpow_gt1 hlt
        have h := congrFun heq j
        by_cases hjk : j = k
        · subst hjk; simp [dpPureVec, dpUnitVec] at h; omega
        · simp [dpPureVec, dpUnitVec, Function.update_of_ne hjk] at h; omega
      have hy_unit : ∀ i k : Fin m, y i (dpUnitVec k) = Mtilde k i := by
        intro i k
        simp only [y]
        have h1 : (∑ j : Fin m, if dpUnitVec k = dpUnitVec j then Mtilde j i else 0) = Mtilde k i := by
          rw [Finset.sum_eq_single k]
          · simp
          · intro j _ hjk
            have hne : dpUnitVec k ≠ dpUnitVec j := fun h => by
              have := congrFun h k; simp [dpUnitVec, Function.update_of_ne (Ne.symm hjk)] at this
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ k) h
        have h2 : (∑ j : Fin m, if n i < n j ∧ dpUnitVec k = dpPureVec j (p ^ (n j - n i)) then c i j else 0) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          split_ifs with h
          · exact absurd h.2.symm (hpure_ne_unit h.1)
          · rfl
        rw [h1, h2, add_zero]
      have hy_pure : ∀ (i j : Fin m) (t : ℕ), 1 ≤ t →
          y i (dpPureVec j (p ^ t)) =
            if n i < n j ∧ t = n j - n i then c i j else 0 := by
        intro i j t ht
        have hpt_gt1 : 1 < p ^ t := calc
          1 < p := hp.one_lt
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ t := Nat.pow_le_pow_right hp.pos ht
        simp only [y]
        have h1 : (∑ k : Fin m, if dpPureVec j (p ^ t) = dpUnitVec k then Mtilde k i else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ => ?_
          have hne : dpPureVec j (p ^ t) ≠ dpUnitVec k := fun h => by
            have := congrFun h j
            by_cases hjk : j = k
            · subst hjk; simp [dpPureVec, dpUnitVec] at this; omega
            · simp [dpPureVec, dpUnitVec, Function.update_of_ne hjk] at this; omega
          simp [hne]
        have h2 : (∑ k : Fin m, if n i < n k ∧ dpPureVec j (p ^ t) = dpPureVec k (p ^ (n k - n i)) then c i k else 0) =
            if n i < n j ∧ t = n j - n i then c i j else 0 := by
          rw [Finset.sum_eq_single j]
          · have hiff : dpPureVec j (p ^ t) = dpPureVec j (p ^ (n j - n i)) ↔ t = n j - n i := by
              constructor
              · intro h; have := congrFun h j; simp only [dpPureVec, Function.update_self] at this
                exact (Nat.pow_right_inj hp.one_lt).mp this
              · intro h; rw [h]
            simp [hiff]
          · intro k _ hkj
            split_ifs with h
            · exfalso
              have := congrFun h.2 j
              simp [dpPureVec, Function.update_of_ne (Ne.symm hkj)] at this
              exact hp.ne_zero this.1
            · rfl
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [h1, zero_add, h2]
      have hSat : SatisfiesGCoords p n y := by
        refine ⟨fun i => ⟨?_, ?_⟩, ?_, ?_⟩
        · rw [inMaxIdeal_iff]
          simp only [y]
          have h1 : (∑ j : Fin m, if (0 : Fin m → ℕ) = dpUnitVec j then Mtilde j i else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by
              have hne : (0 : Fin m → ℕ) ≠ dpUnitVec j := fun h => by
                have := congrFun h j; simp [dpUnitVec] at this
              simp [hne]
          have h2 : (∑ j : Fin m, if n i < n j ∧ (0 : Fin m → ℕ) = dpPureVec j (p ^ (n j - n i)) then c i j else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by
              split_ifs with h
              · exfalso; have := congrFun h.2 j; simp [dpPureVec] at this
                exact pow_ne_zero _ hp.ne_zero this.symm
              · rfl
          rw [h1, h2, add_zero]
        · intro α hα
          by_contra hnot; apply hα
          simp only [y]
          have h1 : (∑ j : Fin m, if α = dpUnitVec j then Mtilde j i else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by
              split_ifs with heq
              · exfalso; apply hnot; rw [heq]; intro l
                by_cases hlj : l = j
                · subst hlj; simp only [dpUnitVec, Function.update_self]
                  calc 1 < p := hp.one_lt
                    _ = p ^ 1 := (pow_one p).symm
                    _ ≤ p ^ (n l) := Nat.pow_le_pow_right hp.pos (hn l)
                · simp only [dpUnitVec, Function.update_of_ne hlj, Pi.zero_apply]; exact pow_pos hp.pos _
              · rfl
          have h2 : (∑ j : Fin m, if n i < n j ∧ α = dpPureVec j (p ^ (n j - n i)) then c i j else 0) = 0 :=
            Finset.sum_eq_zero fun j _ => by
              split_ifs with h
              · exfalso; apply hnot; rw [h.2]; intro l
                by_cases hlj : l = j
                · subst hlj; simp only [dpPureVec, Function.update_self]
                  exact Nat.pow_lt_pow_right hp.one_lt (by have := hn i; omega)
                · simp only [dpPureVec, Function.update_of_ne hlj, Pi.zero_apply]; exact pow_pos hp.pos _
              · rfl
          rw [h1, h2, add_zero]
        · have hlin : linearMatrix y = Mtilde.transpose := by
            ext i j; exact hy_unit i j
          rw [hlin, Matrix.det_transpose]; exact hM_par.1
        · intro i j t hne
          cases t with
          | zero =>
            simp only [pow_zero] at hne
            have heq : dpPureVec j 1 = dpUnitVec j := rfl
            rw [heq, hy_unit] at hne
            by_contra hlt
            exact hne (hM_par.2 i j (by omega))
          | succ t =>
            rw [hy_pure i j (t + 1) (Nat.succ_pos t)] at hne
            by_contra hgt
            have hcond : ¬(n i < n j ∧ t + 1 = n j - n i) := by omega
            exact hne (by simp [hcond])
      have hyG : InDPAutGroup p n y := (prop_B_2_G_membership_proof hp hp2 n hn y).mpr hSat
      refine ⟨y, hyG, ?_, ?_⟩
      · ext j i; exact hy_unit i j
      · ext j i
        simp only [piTildeU, Matrix.transpose_apply]
        rcases lt_trichotomy (n j) (n i) with hlt | heq | hgt
        · rw [(hPart1 y hyG i j).1 hlt, hU_par.2 i j hlt]
        · rw [(hPart1 y hyG i j).2 (le_of_eq heq.symm), Nat.sub_eq_zero_of_le (le_of_eq heq), pow_zero]
          have : dpPureVec j 1 = dpUnitVec j := rfl
          rw [this, hy_unit, hFrob i j heq]
        · rw [(hPart1 y hyG i j).2 (le_of_lt hgt), hy_pure i j (n j - n i) (by omega)]
          simp [hgt, hc i j]
  · intro y ω hy hω
    exact ⟨constMatrix2_dpPullback2 (fun i => (hy.1 i).1) hω.1,
           cohomMatrix2_dpPullback2_alg (F := F) hp hp2 hn hy hω.1 hω.2.1 hω.2.2.1⟩

end PremetStrade

end
