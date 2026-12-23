/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import PremetStrade.Proofs.PiTilde
public import PremetStrade.Defs.ExternalInputs

@[expose] public section

universe u

namespace PremetStrade

/-!
# Section 4: Parametric Regular Moser Lift (`thm_4_2`), Conformal Sequence (`cor_4_3`),
Reductive Bridge (`thm_4_4`), and Introduction Summary (`thm_1_3`)

All Moser lift constructions are 100% explicit, use ZERO `p`-th roots, and commute with every
`F`-algebra homomorphism `ev : R →ₐ[F] S`.
-/

/-! ### Part 1: Filtration, Homogeneity, Wedge Closure, and `dpPullback2` Preservation -/

lemma inFiltration_mono {R : Type*} [Zero R] {m k₁ k₂ : ℕ} (h : k₁ ≤ k₂)
    {f : DPSeries R m} (hf : InFiltration k₂ f) : InFiltration k₁ f :=
  fun α hα => hf α (lt_of_lt_of_le hα h)

lemma inFiltration_add {R : Type*} [AddCommGroup R] {m k : ℕ} {f g : DPSeries R m}
    (hf : InFiltration k f) (hg : InFiltration k g) : InFiltration k (f + g) := by
  intro α hα; simp [hf α hα, hg α hα]

lemma inFiltration_sub {R : Type*} [AddCommGroup R] {m k : ℕ} {f g : DPSeries R m}
    (hf : InFiltration k f) (hg : InFiltration k g) : InFiltration k (f - g) := by
  intro α hα; simp [hf α hα, hg α hα]

lemma inFiltration_neg {R : Type*} [AddCommGroup R] {m k : ℕ} {f : DPSeries R m}
    (hf : InFiltration k f) : InFiltration k (-f) := by
  intro α hα; simp [hf α hα]

lemma inFiltration_smul {R : Type*} [CommRing R] {m k : ℕ} (c : R) {f : DPSeries R m}
    (hf : InFiltration k f) : InFiltration k (fun α => c * f α) := by
  intro α hα; simp [hf α hα]

lemma inFiltration_sum {R : Type*} [AddCommMonoid R] {m k : ℕ} {ι : Type*} (s : Finset ι)
    (g : ι → DPSeries R m) (hg : ∀ x ∈ s, InFiltration k (g x)) :
    InFiltration k (∑ x ∈ s, g x) := by
  intro α hα
  simp only [Finset.sum_apply]
  exact Finset.sum_eq_zero fun x hx => hg x hx α hα

lemma inFiltration_zero {R : Type*} [Zero R] {m k : ℕ} : InFiltration (F := R) (m := m) k 0 :=
  fun _ _ => rfl

lemma isHomogeneous_inFiltration {R : Type*} [Zero R] {m d : ℕ} {f : DPSeries R m}
    (hf : IsHomogeneous d f) : InFiltration d f := by
  intro α hα
  by_contra hne
  have := hf α hne
  omega

lemma dpPartial_inFiltration_succ {R : Type*} [Zero R] {m k : ℕ} (j : Fin m)
    {f : DPSeries R m} (hf : InFiltration (k + 1) f) :
    InFiltration k (dpPartial j f) := by
  intro α hα
  apply hf
  have hdeg : dpTotalDeg (Function.update α j (α j + 1)) = dpTotalDeg α + 1 := by
    simp only [dpTotalDeg]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ α (Finset.mem_univ j)]
    have hrest : ∑ i ∈ Finset.univ.erase j, Function.update α j (α j + 1) i =
        ∑ i ∈ Finset.univ.erase j, α i :=
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    rw [Function.update_self, hrest]; omega
  omega

lemma dpTotalDeg_le_dpMaxDeg {p m : ℕ} {n : Fin m → ℕ} {α : Fin m → ℕ}
    (h : dpInTrunc p n α) : dpTotalDeg α ≤ dpMaxDeg p n := by
  simp only [dpMaxDeg, dpTotalDeg, dpTopIndex]
  refine Finset.sum_le_sum fun i _ => ?_
  have := h i; omega

lemma isTruncated_eq_zero_of_inFiltration_gt {R : Type*} [Zero R] {p m : ℕ} {n : Fin m → ℕ}
    {f : DPSeries R m} (htr : IsTruncated p n f) (hfilt : InFiltration (dpMaxDeg p n + 1) f) :
    f = 0 := by
  funext α
  by_contra hne
  have hle := dpTotalDeg_le_dpMaxDeg (htr α hne)
  exact hne (hfilt α (by omega))

/-- For `y i = x_i + f_i` with `InFiltration (k + 1) (f_i)` (`k ≥ 1`),
`dpProdDivPow y α - dpSeriesMonomial α ∈ InFiltration (|α| + k)` whenever `α ≠ 0`. -/
lemma dpProdDivPow_sub_monomial_inFiltration {R : Type*} [CommRing R] {m k : ℕ}
    (hk : 1 ≤ k) {y : Fin m → DPSeries R m}
    (hy : ∀ i : Fin m, InFiltration (k + 1) (y i - dpSeriesVar i)) :
    ∀ (α : Fin m → ℕ),
      InFiltration (dpTotalDeg α) (dpProdDivPow y α) ∧
      (α ≠ 0 → InFiltration (dpTotalDeg α + k) (dpProdDivPow y α - dpSeriesMonomial α)) := by
  have hy_max : ∀ i : Fin m, InMaxIdeal (y i) := fun i => by
    rw [inMaxIdeal_iff]
    have h0 := hy i 0 (by rw [dpTotalDeg_zero]; omega)
    have hvar0 : dpSeriesVar (F := R) i 0 = 0 := by
      have hne : (0 : Fin m → ℕ) ≠ dpUnitVec i := fun h => by
        have := congrFun h i; simp [dpUnitVec] at this
      simp [dpSeriesVar, dpSeriesMonomial, hne]
    simp only [Pi.sub_apply, hvar0, sub_zero] at h0
    exact h0
  have hsingle : ∀ (i : Fin m) (r : ℕ),
      InFiltration r (dpSeriesDivPow (y i) r) ∧
      (1 ≤ r → InFiltration (r + k) (dpSeriesDivPow (y i) r - dpSeriesMonomial (dpPureVec i r))) := by
    intro i r
    refine ⟨by simpa [mul_one] using dpSeriesDivPow_inFiltration (hy_max i) r, fun hr => ?_⟩
    let f := y i - dpSeriesVar i
    have hyi : y i = dpSeriesVar i + f := by funext α; simp [f]
    have hdiv_var : ∀ a : ℕ, dpSeriesDivPow (dpSeriesVar (F := R) i) a = dpSeriesMonomial (dpPureVec i a) := by
      intro a
      have hne : dpUnitVec i ≠ 0 := fun h => by have := congrFun h i; simp [dpUnitVec] at this
      have hmul : (fun l => a * dpUnitVec i l) = dpPureVec i a := by
        funext l
        by_cases hli : l = i
        · subst hli; simp [dpUnitVec, dpPureVec]
        · simp [dpUnitVec, dpPureVec, Function.update_of_ne hli]
      have hcoeff : dpMonPowCoeff (dpUnitVec i) a = 1 := by
        unfold dpMonPowCoeff
        have hnum : (∏ l : Fin m, (a * dpUnitVec i l).factorial) = a.factorial := by
          rw [Finset.prod_eq_single i]
          · simp [dpUnitVec]
          · intro l _ hli; simp [dpUnitVec, Function.update_of_ne hli]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        have hden : (∏ l : Fin m, (dpUnitVec i l).factorial ^ a) = 1 := by
          refine Finset.prod_eq_one fun l _ => ?_
          by_cases hli : l = i
          · subst hli; simp [dpUnitVec]
          · simp [dpUnitVec, Function.update_of_ne hli]
        rw [hnum, hden, mul_one, Nat.div_self (Nat.factorial_pos a)]
      have hsmul : dpSeriesVar (F := R) i = fun β => (1 : R) * dpSeriesMonomial (dpUnitVec i) β := by
        funext β; simp [dpSeriesVar]
      rw [hsmul]
      funext α
      simpa [hmul, hcoeff, dpSeriesMonomial] using congrFun (dpSeriesDivPow_monomial (F := R) (1 : R) hne a) α
    rw [hyi, dpSeriesDivPow_add, Finset.sum_range_succ, Nat.sub_self, dpSeriesDivPow_zero_r,
        dpSeriesMul_one_right, hdiv_var r, add_sub_cancel_right]
    refine inFiltration_sum _ _ fun a ha => ?_
    have har : a < r := Finset.mem_range.mp ha
    have ha_filt : InFiltration a (dpSeriesDivPow (dpSeriesVar (F := R) i) a) := by
      rw [hdiv_var a]
      intro β hβ
      have hdeg : dpTotalDeg (dpPureVec i a) = a := by
        simp only [dpTotalDeg]
        rw [Finset.sum_eq_single i]
        · simp [dpPureVec]
        · intro l _ hli; simp [dpPureVec, Function.update_of_ne hli]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hne : β ≠ dpPureVec i a := fun h => by rw [h, hdeg] at hβ; omega
      simp [dpSeriesMonomial, hne]
    have hf_filt : InFiltration ((r - a) * (k + 1)) (dpSeriesDivPow f (r - a)) :=
      dpSeriesDivPow_inFiltration (hy i) (r - a)
    have hmul_filt := dpSeriesMul_inFiltration ha_filt hf_filt
    refine inFiltration_mono ?_ hmul_filt
    have h1 : 1 ≤ r - a := by omega
    have h2 : (r - a) * k ≥ k := Nat.le_mul_of_pos_left k h1
    have h3 : a + (r - a) * (k + 1) = a + (r - a) * k + (r - a) := by ring
    omega
  -- Prove foldl over any nodup list L : List (Fin m)
  have hfold : ∀ (L : List (Fin m)) (_ : L.Nodup) (α : Fin m → ℕ),
      let degL := (L.map α).sum
      let monL : DPSeries R m := dpSeriesMonomial (fun i => if i ∈ L then α i else 0)
      let prodL : DPSeries R m :=
        L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y i) (α i))) dpSeriesOne
      InFiltration degL prodL ∧
      ((∃ i ∈ L, 1 ≤ α i) → InFiltration (degL + k) (prodL - monL)) := by
    intro L
    induction L using List.reverseRecOn with
    | nil =>
      intro _ α
      refine ⟨fun β hβ => absurd hβ (Nat.not_lt_zero _), fun ⟨_, h, _⟩ => absurd h (by simp)⟩
    | append_singleton L j ih =>
      intro hnd α
      have hndL : L.Nodup := (List.nodup_append.mp hnd).1
      have hjL : j ∉ L := fun h => (List.nodup_append.mp hnd).2.2 j h j (by simp) rfl
      have ⟨hL_filt, hL_sub⟩ := ih hndL α
      let degL := (L.map α).sum
      let monL : DPSeries R m := dpSeriesMonomial (fun i => if i ∈ L then α i else 0)
      let prodL : DPSeries R m :=
        L.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y i) (α i))) dpSeriesOne
      have hdeg_eq : ((L ++ [j]).map α).sum = degL + α j := by simp [degL]
      have hprod_eq : (L ++ [j]).foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y i) (α i))) dpSeriesOne =
          dpSeriesMul prodL (dpSeriesDivPow (y j) (α j)) := by simp [prodL]
      have hmon_mul : dpSeriesMul monL (dpSeriesMonomial (dpPureVec j (α j))) =
          dpSeriesMonomial (fun i => if i ∈ L ++ [j] then α i else 0) := by
        rw [dpSeriesMul_monomial]
        have hadd : (fun i => (if i ∈ L then α i else 0) + dpPureVec j (α j) i) =
            fun i => if i ∈ L ++ [j] then α i else 0 := by
          funext i
          by_cases hij : i = j
          · subst hij; simp [dpPureVec, hjL]
          · simp [dpPureVec, hij]
        have hprod1 : (∏ i : Fin m,
            (((if i ∈ L then α i else 0) + dpPureVec j (α j) i).choose
              (if i ∈ L then α i else 0) : R)) = 1 := by
          refine Finset.prod_eq_one fun i _ => ?_
          by_cases hij : i = j
          · subst hij; simp [dpPureVec, hjL]
          · simp [dpPureVec, Function.update_of_ne hij, add_zero, Nat.choose_self]
        funext β; simp [hadd, hprod1, dpSeriesMonomial]
      have hmonL_filt : InFiltration degL monL := by
        intro β hβ
        have hdeg_mon : dpTotalDeg (fun i => if i ∈ L then α i else 0) = degL := by
          have hsub : ∀ (L' : List (Fin m)), L'.Nodup →
              (∑ i : Fin m, if i ∈ L' then α i else 0) = (L'.map α).sum := by
            intro L'; induction L' with
            | nil => intro _; simp
            | cons a t iht =>
              intro hnd'
              rw [List.nodup_cons] at hnd'
              simp only [List.mem_cons, List.map_cons, List.sum_cons]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
              simp only [true_or, ↓reduceIte]
              congr 1
              rw [← iht hnd'.2]
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
              simp only [hnd'.1, ↓reduceIte, zero_add]
              refine Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
          exact hsub L hndL
        have hne : β ≠ fun i => if i ∈ L then α i else 0 := fun h => by rw [h, hdeg_mon] at hβ; omega
        simp [monL, dpSeriesMonomial, hne]
      have hmonj_filt : InFiltration (α j) (dpSeriesMonomial (F := R) (dpPureVec j (α j))) := by
        intro β hβ
        have hdeg : dpTotalDeg (dpPureVec j (α j)) = α j := by
          simp only [dpTotalDeg]
          rw [Finset.sum_eq_single j]
          · simp [dpPureVec]
          · intro l _ hlj; simp [dpPureVec, Function.update_of_ne hlj]
          · intro hj; exact absurd (Finset.mem_univ j) hj
        have hne : β ≠ dpPureVec j (α j) := fun h => by rw [h, hdeg] at hβ; omega
        simp [dpSeriesMonomial, hne]
      dsimp only
      rw [hdeg_eq, hprod_eq]
      refine ⟨dpSeriesMul_inFiltration hL_filt (hsingle j (α j)).1, fun hex => ?_⟩
      -- Decompose prodL * y_j^{(α_j)} - monL * x_j^{(α_j)}
      -- = (prodL - monL) * y_j^{(α_j)} + monL * (y_j^{(α_j)} - x_j^{(α_j)})
      have hdecomp : dpSeriesMul prodL (dpSeriesDivPow (y j) (α j)) -
            dpSeriesMonomial (fun i => if i ∈ L ++ [j] then α i else 0) =
          dpSeriesMul (prodL - monL) (dpSeriesDivPow (y j) (α j)) +
          dpSeriesMul monL (dpSeriesDivPow (y j) (α j) - dpSeriesMonomial (dpPureVec j (α j))) := by
        rw [← hmon_mul, dpSeriesMul_sub_left, dpSeriesMul_sub_right]; abel
      rw [hdecomp]
      have hterm1 : InFiltration (degL + α j + k)
          (dpSeriesMul (prodL - monL) (dpSeriesDivPow (y j) (α j))) := by
        by_cases hexL : ∃ i ∈ L, 1 ≤ α i
        · have hm := dpSeriesMul_inFiltration (hL_sub hexL) (hsingle j (α j)).1
          exact inFiltration_mono (by omega) hm
        · push Not at hexL
          have h0L : ∀ i ∈ L, α i = 0 := fun i hi => Nat.lt_one_iff.mp (hexL i hi)
          have hprodL1 : prodL = dpSeriesOne := by
            have hgen : ∀ (L' : List (Fin m)), (∀ i ∈ L', α i = 0) →
                L'.foldl (fun acc i => dpSeriesMul acc (dpSeriesDivPow (y i) (α i))) dpSeriesOne = dpSeriesOne := by
              intro L'; induction L' using List.reverseRecOn with
              | nil => intro _; rfl
              | append_singleton t a iht =>
                intro h0
                simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
                rw [iht fun i hi => h0 i (List.mem_append_left _ hi),
                    h0 a (by simp), dpSeriesDivPow_zero_r, dpSeriesMul_one_right]
            exact hgen L h0L
          have hmonL1 : monL = dpSeriesOne := by
            funext β
            have h0 : (fun i => if i ∈ L then α i else 0) = 0 := by
              funext i; split_ifs with hi
              · exact h0L i hi
              · rfl
            simp [monL, h0, dpSeriesMonomial, dpSeriesOne]
          rw [hprodL1, hmonL1, sub_self, dpSeriesMul_zero_left]
          exact inFiltration_zero
      have hterm2 : InFiltration (degL + α j + k)
          (dpSeriesMul monL (dpSeriesDivPow (y j) (α j) - dpSeriesMonomial (dpPureVec j (α j)))) := by
        by_cases hj0 : α j = 0
        · rw [hj0, dpSeriesDivPow_zero_r]
          have h0 : dpSeriesMonomial (F := R) (dpPureVec j 0) = dpSeriesOne := by
            have hp0 : dpPureVec j 0 = 0 := by funext l; by_cases hlj : l = j <;> simp [dpPureVec, hlj]
            funext β; simp [hp0, dpSeriesMonomial, dpSeriesOne]
          rw [h0, sub_self, dpSeriesMul_zero_right]; exact inFiltration_zero
        · have hm := dpSeriesMul_inFiltration hmonL_filt ((hsingle j (α j)).2 (Nat.pos_of_ne_zero hj0))
          exact inFiltration_mono (by omega) hm
      exact inFiltration_add hterm1 hterm2
  intro α
  have hspec := hfold (List.finRange m) (List.nodup_finRange m) α
  have hdeg : ((List.finRange m).map α).sum = dpTotalDeg α := by
    simp only [dpTotalDeg, Finset.sum_eq_multiset_sum]
    have hval : (Finset.univ : Finset (Fin m)).val = ↑(List.finRange m) := rfl
    rw [hval, Multiset.map_coe, Multiset.sum_coe]
  have hmon : (fun i => if i ∈ List.finRange m then α i else 0) = α := by
    funext i; simp [List.mem_finRange]
  dsimp only at hspec
  rw [hdeg, hmon] at hspec
  refine ⟨hspec.1, fun hα => hspec.2 ?_⟩
  have hex : ∃ i : Fin m, α i ≠ 0 := by
    by_contra hall; push Not at hall; exact hα (funext hall)
  obtain ⟨i, hi⟩ := hex
  exact ⟨i, List.mem_finRange i, Nat.pos_of_ne_zero hi⟩

/-- For `y i = x_i + f_i` with `InFiltration (k + 1) (f_i)` (`k ≥ 1`) and `f ∈ m^{(d)}` (`d ≥ 1`),
`dpApply y f - f ∈ m^{(d + k)}`. Also works at `d = 0` for `f ∈ m^{(0)}` (`k = 1` gives `m^{(1)}`!). -/
lemma dpApply_sub_id_inFiltration {R : Type*} [CommRing R] {m k d : ℕ}
    (hk : 1 ≤ k) (hd : 1 ≤ d) {y : Fin m → DPSeries R m}
    (hy : ∀ i : Fin m, InFiltration (k + 1) (y i - dpSeriesVar i))
    {f : DPSeries R m} (hf : InFiltration d f) :
    InFiltration (d + k) (dpApply y f - f) := by
  intro γ hγ
  simp only [Pi.sub_apply, dpApply]
  have hγ_mem : γ ∈ dpBoxDeg m (dpTotalDeg γ) := mem_dpBoxDeg.mpr le_rfl
  have hrewrite : (∑ α ∈ dpBoxDeg m (dpTotalDeg γ), f α * dpProdDivPow y α γ) - f γ =
      ∑ α ∈ dpBoxDeg m (dpTotalDeg γ), f α * (dpProdDivPow y α γ - dpSeriesMonomial α γ) := by
    have hmon_sum : f γ = ∑ α ∈ dpBoxDeg m (dpTotalDeg γ), f α * dpSeriesMonomial α γ := by
      rw [Finset.sum_eq_single γ]
      · simp [dpSeriesMonomial]
      · intro α _ hαγ; simp [dpSeriesMonomial, Ne.symm hαγ]
      · intro hnot; exact absurd hγ_mem hnot
    conv_lhs => rw [hmon_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => by ring
  rw [hrewrite]
  refine Finset.sum_eq_zero fun α _ => ?_
  by_cases hfα : f α = 0
  · simp [hfα]
  · have hdα : d ≤ dpTotalDeg α := by by_contra hlt; exact hfα (hf α (by omega))
    have hα_ne : α ≠ 0 := fun h0 => by rw [h0, dpTotalDeg_zero] at hdα; omega
    have hsub0 : dpProdDivPow y α γ - dpSeriesMonomial α γ = 0 :=
      (dpProdDivPow_sub_monomial_inFiltration hk hy α).2 hα_ne γ (by omega)
    rw [hsub0, mul_zero]

/-- Wedge of two closed `1`-forms is a closed `2`-form. -/
lemma isClosed2_wedge1_of_isClosed1 {R : Type*} [CommRing R] {m : ℕ}
    {ξ ζ : Omega1 R m} (hξ : IsClosed1 ξ) (hζ : IsClosed1 ζ) :
    IsClosed2 (wedge1 ξ ζ) := by
  intro a b c; funext α
  have hξ_ab : dpPartial a (ξ b) - dpPartial b (ξ a) = 0 := congrFun (congrFun hξ a) b
  have hξ_ac : dpPartial a (ξ c) - dpPartial c (ξ a) = 0 := congrFun (congrFun hξ a) c
  have hξ_bc : dpPartial b (ξ c) - dpPartial c (ξ b) = 0 := congrFun (congrFun hξ b) c
  have hζ_ab : dpPartial a (ζ b) - dpPartial b (ζ a) = 0 := congrFun (congrFun hζ a) b
  have hζ_ac : dpPartial a (ζ c) - dpPartial c (ζ a) = 0 := congrFun (congrFun hζ a) c
  have hζ_bc : dpPartial b (ζ c) - dpPartial c (ζ b) = 0 := congrFun (congrFun hζ b) c
  have h1 : dpPartial a (ξ b) = dpPartial b (ξ a) := sub_eq_zero.mp hξ_ab
  have h2 : dpPartial a (ξ c) = dpPartial c (ξ a) := sub_eq_zero.mp hξ_ac
  have h3 : dpPartial b (ξ c) = dpPartial c (ξ b) := sub_eq_zero.mp hξ_bc
  have h4 : dpPartial a (ζ b) = dpPartial b (ζ a) := sub_eq_zero.mp hζ_ab
  have h5 : dpPartial a (ζ c) = dpPartial c (ζ a) := sub_eq_zero.mp hζ_ac
  have h6 : dpPartial b (ζ c) = dpPartial c (ζ b) := sub_eq_zero.mp hζ_bc
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, wedge1, dpPartial_sub, dpPartial_mul,
    h1, h2, h3, h4, h5, h6]
  ring

lemma dpPullback2_isTruncated2_alg {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    {p m : ℕ} [CharP F p] (hp : Nat.Prime p) {n : Fin m → ℕ}
    {y : Fin m → DPSeries R m} (hy : InDPAutGroup p n y)
    {ω : Omega2 R m} (htr : IsTruncated2 p n ω) :
    IsTruncated2 p n (dpPullback2 y ω) := by
  intro a b α hα
  by_contra hnot; apply hα
  simp only [dpPullback2, Finset.sum_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hij
  · by_contra hne
    have h1 := hy.2.2 (ω i j) (htr i j)
    have h2 := dpSeriesMul_isTruncated_alg (F := F) hp
      (dpPartial_isTruncated a (hy.1 i).2) (dpPartial_isTruncated b (hy.1 j).2)
    have h3 := dpSeriesMul_isTruncated_alg (F := F) hp
      (dpPartial_isTruncated b (hy.1 i).2) (dpPartial_isTruncated a (hy.1 j).2)
    have hsub : IsTruncated p n (dpSeriesMul (dpPartial a (y i)) (dpPartial b (y j)) -
        dpSeriesMul (dpPartial b (y i)) (dpPartial a (y j))) := by
      intro γ hγ; by_contra hnt
      have ha : dpSeriesMul (dpPartial a (y i)) (dpPartial b (y j)) γ = 0 := by
        by_contra hn; exact hnt (h2 γ hn)
      have hb : dpSeriesMul (dpPartial b (y i)) (dpPartial a (y j)) γ = 0 := by
        by_contra hn; exact hnt (h3 γ hn)
      exact hγ (by simp [ha, hb])
    exact hnot (dpSeriesMul_isTruncated_alg (F := F) hp h1 hsub α hne)
  · rfl

lemma dpPullback2_isClosed2 {R : Type*} [CommRing R] {p m : ℕ} (hp : 1 ≤ p)
    {n : Fin m → ℕ} (hn : ∀ i : Fin m, 0 < n i)
    {y : Fin m → DPSeries R m} (hy : ∀ i, InMaxIdeal (y i))
    {ω : Omega2 R m} (halt : IsAltOmega2 ω) (htr : IsTruncated2 p n ω) (hcl : IsClosed2 ω) :
    IsClosed2 (dpPullback2 y ω) := by
  obtain ⟨η, _, hω_eq⟩ := ((lem_B_3_kunneth_ring hp n).2.2 ω halt htr hcl).2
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
  have hcl_add : ∀ τ₁ τ₂ : Omega2 R m, IsClosed2 τ₁ → IsClosed2 τ₂ → IsClosed2 (τ₁ + τ₂) := by
    intro τ₁ τ₂ h1 h2 a b c; funext α
    have e1 := congrFun (h1 a b c) α
    have e2 := congrFun (h2 a b c) α
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, dpPartial] at e1 e2 ⊢
    linear_combination e1 + e2
  rw [hω_eq, dpPullback2_add, dpPullback2_extD1 hy]
  refine hcl_add _ _ ?_ (isClosed2_extD1 _)
  let f_i : Fin m → Omega2 R m := fun i a b α => ∑ j : Fin m,
    if i < j then cohomMatrix2 p n ω i j * wedge1 (cohomGen1 p n i) (cohomGen1 p n j) a b α else 0
  change IsClosed2 (dpPullback2 y (fun a b α => ∑ i : Fin m, f_i i a b α))
  rw [hpull_sum Finset.univ f_i]
  intro a b c; funext α
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, dpPartial, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => ?_
  let g_ij : Fin m → Omega2 R m := fun j =>
    if i < j then fun u v γ => cohomMatrix2 p n ω i j * wedge1 (cohomGen1 p n i) (cohomGen1 p n j) u v γ
    else 0
  have hrewrite : f_i i = fun u v γ => ∑ j : Fin m, g_ij j u v γ := by
    funext u v γ; refine Finset.sum_congr rfl fun j _ => by simp only [g_ij]; split_ifs <;> rfl
  rw [hrewrite, hpull_sum Finset.univ g_ij]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, g_ij]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs with hij
  · rw [dpPullback2_smul, dpPullback2_wedge1 hy]
    have hci : IsClosed1 (dpPullback1 y (cohomGen1 p n i)) := by
      rw [dpPullback1_cohomGen1 p n hn hp hy i]; exact extD1_extD0 _
    have hcj : IsClosed1 (dpPullback1 y (cohomGen1 p n j)) := by
      rw [dpPullback1_cohomGen1 p n hn hp hy j]; exact extD1_extD0 _
    have hcw := congrFun (isClosed2_wedge1_of_isClosed1 hci hcj a b c) α
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, dpPartial] at hcw ⊢
    linear_combination cohomMatrix2 p n ω i j * hcw
  · have h0 : dpPullback2 y (0 : Omega2 R m) = 0 := by
      funext u v γ; simp [dpPullback2, dpApply_zero y, dpSeriesMul_zero_left]
    simp [h0]

/-! ### Part 2: Homogeneous Part `omega2HomogPart` Properties -/

lemma omega2HomogPart_isAlt {R : Type*} [CommRing R] {m k : ℕ} {ω : Omega2 R m}
    (halt : IsAltOmega2 ω) : IsAltOmega2 (omega2HomogPart k ω) := by
  refine ⟨fun i => by funext α; simp [omega2HomogPart, dpHomogPart, halt.1 i], fun i j => ?_⟩
  funext α; simp only [omega2HomogPart, dpHomogPart, Pi.neg_apply]
  split_ifs
  · exact congrFun (halt.2 i j) α
  · exact neg_zero.symm

lemma omega2HomogPart_isTruncated2 {R : Type*} [Zero R] {p m k : ℕ} {n : Fin m → ℕ}
    {ω : Omega2 R m} (htr : IsTruncated2 p n ω) : IsTruncated2 p n (omega2HomogPart k ω) := by
  intro a b α hα
  simp only [omega2HomogPart, dpHomogPart, ne_eq, ite_eq_right_iff, not_forall] at hα
  exact htr a b α hα.2

lemma omega2HomogPart_isHomogeneous2 {R : Type*} [Zero R] {m k : ℕ} (ω : Omega2 R m) :
    IsHomogeneous2 k (omega2HomogPart k ω) := by
  intro a b α hα
  simp only [omega2HomogPart, dpHomogPart, ne_eq, ite_eq_right_iff, not_forall] at hα
  exact hα.1

lemma omega2HomogPart_isClosed2 {R : Type*} [CommRing R] {m k : ℕ} {ω : Omega2 R m}
    (hcl : IsClosed2 ω) : IsClosed2 (omega2HomogPart k ω) := by
  intro a b c; funext α
  have hdeg : ∀ u : Fin m, dpTotalDeg (Function.update α u (α u + 1)) = dpTotalDeg α + 1 := by
    intro u; simp only [dpTotalDeg]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase _ α (Finset.mem_univ u)]
    have hrest : ∑ i ∈ Finset.univ.erase u, Function.update α u (α u + 1) i =
        ∑ i ∈ Finset.univ.erase u, α i :=
      Finset.sum_congr rfl fun i hi => Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    rw [Function.update_self, hrest]; omega
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, dpPartial, omega2HomogPart, dpHomogPart, hdeg]
  split_ifs
  · exact congrFun (hcl a b c) α
  · simp

lemma omega2HomogPart_cohomMatrix2_zero {R : Type*} [Zero R] {p m k : ℕ} {n : Fin m → ℕ}
    {ω : Omega2 R m} (hcoh : cohomMatrix2 p n ω = 0) :
    cohomMatrix2 p n (omega2HomogPart k ω) = 0 := by
  ext i j
  have hij := congrFun (congrFun hcoh i) j
  simp only [cohomMatrix2, Matrix.zero_apply, omega2HomogPart, dpHomogPart] at hij ⊢
  split_ifs with h1 h2
  · rfl
  · simp only [h1, ↓reduceIte] at hij; exact hij
  · rfl

lemma omega2HomogPart_map {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (φ : R →+* S) {m k : ℕ} (ω : Omega2 R m) :
    omega2Map φ (omega2HomogPart k ω) = omega2HomogPart k (omega2Map φ ω) := by
  funext a b α; simp only [omega2Map, dpSeriesMap, omega2HomogPart, dpHomogPart]
  split_ifs <;> simp

lemma omega2HomogPart_zero {R : Type*} [Zero R] {m k : ℕ} :
    omega2HomogPart k (0 : Omega2 R m) = 0 := by
  funext a b α; simp [omega2HomogPart, dpHomogPart]

/-! ### Part 3: Single Moser Step `moserStep` and Its Exact Properties -/

/-- Explicit degree-`k` Moser step `ϕ_k(x_i) = x_i + ∑_c Ainv_{ic} η_c` where `η = P_{k+1}(dpPrim2 δ)`. -/
noncomputable def moserStep {R : Type*} [CommRing R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (k : ℕ) (Ainv : Matrix (Fin m) (Fin m) R) (ω_cur ω_tgt : Omega2 R m) :
    Fin m → DPSeries R m :=
  let δ := omega2HomogPart k (ω_cur - ω_tgt)
  let η₀ := dpPrim2 p n δ
  let η := η₀ - extD0 (powerKillH p k η₀)
  fun i => dpSeriesVar i + fun α => ∑ c : Fin m, Ainv i c * η c α

lemma moserStep_eq_id {R : Type*} [CommRing R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (k : ℕ) (Ainv : Matrix (Fin m) (Fin m) R) (ω : Omega2 R m) :
    moserStep p n k Ainv ω ω = dpIdMap m := by
  funext i α
  dsimp only [moserStep, dpIdMap]
  rw [sub_self, omega2HomogPart_zero, dpPrim2_zero, powerKillH_zero]
  have hd0 : extD0 (0 : DPSeries R m) = 0 := by funext j β; rfl
  rw [hd0, sub_self]
  simp

lemma moserStep_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : ℕ) {m : ℕ} (n : Fin m → ℕ) (k : ℕ)
    (Ainv : Matrix (Fin m) (Fin m) R) (ω_cur ω_tgt : Omega2 R m) :
    dpTupleMap φ (moserStep p n k Ainv ω_cur ω_tgt) =
      moserStep p n k (Ainv.map φ) (omega2Map φ ω_cur) (omega2Map φ ω_tgt) := by
  have hsub : omega2Map φ (ω_cur - ω_tgt) = omega2Map φ ω_cur - omega2Map φ ω_tgt := by
    funext a b α; simp [omega2Map, dpSeriesMap]
  have hextd : ∀ f : DPSeries R m, omega1Map φ (extD0 f) = extD0 (dpSeriesMap φ f) := fun f => by
    funext j α; rfl
  have hsub1 : ∀ η₁ η₂ : Omega1 R m, omega1Map φ (η₁ - η₂) = omega1Map φ η₁ - omega1Map φ η₂ := fun _ _ => by
    funext j α; simp [omega1Map, dpSeriesMap]
  have hvar : ∀ i : Fin m, dpSeriesMap φ (dpSeriesVar (F := R) i) = dpSeriesVar (F := S) i := fun i => by
    funext α; simp [dpSeriesMap, dpSeriesVar, dpSeriesMonomial]
  funext i α
  dsimp only [dpTupleMap, dpSeriesMap, moserStep]
  rw [Pi.add_apply, map_add, map_sum]
  congr 1
  · exact congrFun (hvar i) α
  · refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul]
    congr 1
    have hη_map : omega1Map φ (dpPrim2 p n (omega2HomogPart k (ω_cur - ω_tgt)) -
          extD0 (powerKillH p k (dpPrim2 p n (omega2HomogPart k (ω_cur - ω_tgt))))) =
        dpPrim2 p n (omega2HomogPart k (omega2Map φ ω_cur - omega2Map φ ω_tgt)) -
          extD0 (powerKillH p k (dpPrim2 p n (omega2HomogPart k (omega2Map φ ω_cur - omega2Map φ ω_tgt)))) := by
      rw [hsub1, dpPrim2_map, hextd, powerKillH_map, dpPrim2_map, omega2HomogPart_map, hsub]
    exact congrFun (congrFun hη_map c) α

/-- A perturbation `ϕ(x_i) = x_i + f_i` with `f_i` truncated, homogeneous of degree `k + 1 ≥ 2`,
and having no power monomials lies in `ker(Π̃)(R)` over ANY `F`-algebra `R`. -/
lemma perturb_inKerPiTilde_alg {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    {p m k : ℕ} [CharP F p] (hp : Nat.Prime p) (hp2 : 2 < p) (hk : 1 ≤ k)
    {n : Fin m → ℕ} (hn : ∀ i : Fin m, 0 < n i)
    {f : Fin m → DPSeries R m}
    (hf_tr : ∀ i, IsTruncated p n (f i))
    (hf_hom : ∀ i, IsHomogeneous (k + 1) (f i))
    (hf_nopow : ∀ i, HasNoPowerMonomials p (f i)) :
    InKerPiTilde p n (fun i => dpSeriesVar i + f i) := by
  let phi : Fin m → DPSeries R m := fun i => dpSeriesVar i + f i
  have hf_div_tr : ∀ (i : Fin m) (r : ℕ), IsTruncated p n (dpSeriesDivPow (f i) r) := fun i =>
    lem_B_5_trunc_alg (F := F) hp hp2 (by omega) (hf_tr i) (hf_hom i) (hf_nopow i)
  have hf_max : ∀ i : Fin m, InMaxIdeal (f i) := fun i =>
    inFiltration_mono (by omega) (isHomogeneous_inFiltration (hf_hom i))
  have hvar_tr : ∀ (i : Fin m) (a : ℕ), a < p ^ (n i) →
      IsTruncated p n (dpSeriesMonomial (F := R) (dpPureVec i a)) := by
    intro i a ha α hα l
    simp only [dpSeriesMonomial, ne_eq, ite_eq_right_iff, not_forall] at hα
    obtain ⟨rfl, _⟩ := hα
    by_cases hli : l = i
    · subst hli; simpa [dpPureVec] using ha
    · simp only [dpPureVec, Function.update_of_ne hli, Pi.zero_apply]; exact pow_pos hp.pos _
  have hdiv_var : ∀ (i : Fin m) (a : ℕ),
      dpSeriesDivPow (dpSeriesVar (F := R) i) a = dpSeriesMonomial (dpPureVec i a) := by
    intro i a
    have hne : dpUnitVec i ≠ 0 := fun h => by have := congrFun h i; simp [dpUnitVec] at this
    have hmul : (fun l => a * dpUnitVec i l) = dpPureVec i a := by
      funext l
      by_cases hli : l = i
      · subst hli; simp [dpUnitVec, dpPureVec]
      · simp [dpUnitVec, dpPureVec, Function.update_of_ne hli]
    have hcoeff : dpMonPowCoeff (dpUnitVec i) a = 1 := by
      unfold dpMonPowCoeff
      have hnum : (∏ l : Fin m, (a * dpUnitVec i l).factorial) = a.factorial := by
        rw [Finset.prod_eq_single i]
        · simp [dpUnitVec]
        · intro l _ hli; simp [dpUnitVec, Function.update_of_ne hli]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      have hden : (∏ l : Fin m, (dpUnitVec i l).factorial ^ a) = 1 := by
        refine Finset.prod_eq_one fun l _ => ?_
        by_cases hli : l = i
        · subst hli; simp [dpUnitVec]
        · simp [dpUnitVec, Function.update_of_ne hli]
      rw [hnum, hden, mul_one, Nat.div_self (Nat.factorial_pos a)]
    have hsmul : dpSeriesVar (F := R) i = fun β => (1 : R) * dpSeriesMonomial (dpUnitVec i) β := by
      funext β; simp [dpSeriesVar]
    rw [hsmul]
    funext α
    simpa [hmul, hcoeff, dpSeriesMonomial] using congrFun (dpSeriesDivPow_monomial (F := R) (1 : R) hne a) α
  have hphi_div_tr : ∀ (i : Fin m) (r : ℕ), r < p ^ (n i) →
      IsTruncated p n (dpSeriesDivPow (phi i) r) := by
    intro i r hr
    simp only [phi, dpSeriesDivPow_add]
    intro γ hγ
    by_contra hnot; apply hγ
    simp only [Finset.sum_apply]
    refine Finset.sum_eq_zero fun a ha => ?_
    have hal : a < p ^ (n i) := lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp ha)) hr
    rw [hdiv_var i a]
    by_contra hne
    exact hnot (dpSeriesMul_isTruncated_alg (F := F) hp (hvar_tr i a hal) (hf_div_tr i (r - a)) γ hne)
  have hphi_max : ∀ i : Fin m, InMaxIdeal (phi i) := fun i => by
    refine inFiltration_add ?_ (hf_max i)
    change InMaxIdeal (dpSeriesVar i)
    rw [inMaxIdeal_iff]
    have hne : (0 : Fin m → ℕ) ≠ dpUnitVec i := fun h => by have := congrFun h i; simp [dpUnitVec] at this
    simp [dpSeriesVar, dpSeriesMonomial, hne]
  have hphi_tr : ∀ i : Fin m, IsTruncated p n (phi i) := fun i => by
    have h1 : 1 < p ^ (n i) := calc
      1 < p := hp.one_lt
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (n i) := Nat.pow_le_pow_right hp.pos (hn i)
    simpa [dpSeriesDivPow_one_r (hphi_max i)] using hphi_div_tr i 1 h1
  have hlin : linearMatrix phi = 1 := by
    ext i j
    simp only [linearMatrix, phi, Pi.add_apply, dpSeriesVar, dpSeriesMonomial, Matrix.one_apply]
    have hf0 : f i (dpUnitVec j) = 0 := by
      have hdeg : dpTotalDeg (dpUnitVec j) = 1 := by
        simp only [dpTotalDeg]
        rw [Finset.sum_eq_single j]
        · simp [dpUnitVec]
        · intro l _ hlj; simp [dpUnitVec, Function.update_of_ne hlj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      exact isHomogeneous_inFiltration (hf_hom i) (dpUnitVec j) (by omega)
    rw [hf0, add_zero]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : dpUnitVec j ≠ dpUnitVec i := fun h => by
        have := congrFun h j; simp [dpUnitVec, Function.update_of_ne (Ne.symm hij)] at this
      simp [hij, hne]
  have hcoh : cohomMatrix1 p n phi = 1 := by
    ext i j
    simp only [cohomMatrix1, phi, dpSeriesDivPow_add, Finset.sum_apply, Matrix.one_apply]
    rw [Finset.sum_range_succ, Nat.sub_self, dpSeriesDivPow_zero_r, dpSeriesMul_one_right, hdiv_var]
    have hγ_out : ¬dpInTrunc p n (dpPureVec j (p ^ (n j))) := fun h =>
      lt_irrefl (p ^ (n j)) (by simpa [dpPureVec] using h j)
    have hsum0 : (∑ a ∈ Finset.range (p ^ (n i)),
        dpSeriesMul (dpSeriesDivPow (dpSeriesVar (F := R) i) a)
          (dpSeriesDivPow (f i) (p ^ (n i) - a)) (dpPureVec j (p ^ (n j)))) = 0 := by
      refine Finset.sum_eq_zero fun a ha => ?_
      rw [hdiv_var i a]
      by_contra hne
      exact hγ_out (dpSeriesMul_isTruncated_alg (F := F) hp
        (hvar_tr i a (Finset.mem_range.mp ha)) (hf_div_tr i (p ^ (n i) - a)) _ hne)
    rw [hsum0, zero_add, dpSeriesMonomial]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : dpPureVec j (p ^ (n j)) ≠ dpPureVec i (p ^ (n i)) := fun h => by
        have := congrFun h j; simp [dpPureVec, Function.update_of_ne (Ne.symm hij)] at this
        exact hp.ne_zero this.1
      simp [hij, hne]
  have hstab : ∀ g : DPSeries R m, IsTruncated p n g → IsTruncated p n (dpApply phi g) := by
    intro g hg γ hγ
    by_contra hnot; apply hγ
    simp only [dpApply]
    refine Finset.sum_eq_zero fun α _ => ?_
    by_cases hgα : g α = 0
    · simp [hgα]
    · have hα_tr := hg α hgα
      have hprod_tr : IsTruncated p n (dpProdDivPow phi α) := by
        unfold dpProdDivPow
        have hgen : ∀ (L : List (Fin m)) (acc : DPSeries R m),
            IsTruncated p n acc →
            IsTruncated p n (L.foldl (fun a i => dpSeriesMul a (dpSeriesDivPow (phi i) (α i))) acc) := by
          intro L; induction L with
          | nil => intro acc hacc; exact hacc
          | cons a t iht =>
            intro acc hacc
            exact iht _ (dpSeriesMul_isTruncated_alg (F := F) hp hacc (hphi_div_tr a (α a) (hα_tr a)))
        refine hgen (List.finRange m) dpSeriesOne ?_
        intro β hβ l
        have h0 : β = 0 := by by_contra hne; exact hβ (by simp [dpSeriesOne, hne])
        subst h0; exact pow_pos hp.pos _
      have h0 : dpProdDivPow phi α γ = 0 := by by_contra hne; exact hnot (hprod_tr γ hne)
      simp [h0]
  refine ⟨⟨fun i => ⟨hphi_max i, hphi_tr i⟩, ?_, hstab⟩, ?_, ?_⟩
  · rw [hlin, Matrix.det_one]; exact isUnit_one
  · rw [piTildeM, hlin, Matrix.transpose_one]
  · rw [piTildeU, hcoh, Matrix.transpose_one]

/-- Exact single Moser step theorem: `step := moserStep p n k Ainv ω_cur ω_tgt` lies in `ker(Π̃)(R)`
and advances the filtration from `k` to `k + 1`! -/
lemma moserStep_spec_alg {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    {p m k : ℕ} [CharP F p] (hp : Nat.Prime p) (hp2 : 2 < p) (hk : 1 ≤ k)
    {n : Fin m → ℕ} (hn : ∀ i : Fin m, 0 < n i)
    {Ainv : Matrix (Fin m) (Fin m) R}
    {ω_cur ω_tgt : Omega2 R m}
    (hcur_alt : IsAltOmega2 ω_cur) (hcur_tr : IsTruncated2 p n ω_cur) (hcur_cl : IsClosed2 ω_cur)
    (htgt_alt : IsAltOmega2 ω_tgt) (htgt_tr : IsTruncated2 p n ω_tgt) (htgt_cl : IsClosed2 ω_tgt)
    (hAinv : constMatrix2 ω_cur * Ainv = 1)
    (hcoh_eq : cohomMatrix2 p n ω_cur = cohomMatrix2 p n ω_tgt)
    (hfilt : InFiltration2 k (ω_cur - ω_tgt)) :
    let step := moserStep p n k Ainv ω_cur ω_tgt
    InKerPiTilde p n step ∧
    InFiltration2 (k + 1) (dpPullback2 step ω_cur - ω_tgt) := by
  let Δ := ω_cur - ω_tgt
  let δ := omega2HomogPart k Δ
  let η₀ := dpPrim2 p n δ
  let η := η₀ - extD0 (powerKillH p k η₀)
  let f : Fin m → DPSeries R m := fun i α => ∑ c : Fin m, Ainv i c * η c α
  let step : Fin m → DPSeries R m := fun i => dpSeriesVar i + f i
  have hΔ_alt : IsAltOmega2 Δ := isAltOmega2_sub hcur_alt htgt_alt
  have hΔ_tr : IsTruncated2 p n Δ := isTruncated2_sub hcur_tr htgt_tr
  have hΔ_cl : IsClosed2 Δ := isClosed2_sub hcur_cl htgt_cl
  have hΔ_coh : cohomMatrix2 p n Δ = 0 := by rw [cohomMatrix2_sub, hcoh_eq, sub_self]
  have hδ_alt : IsAltOmega2 δ := omega2HomogPart_isAlt hΔ_alt
  have hδ_tr : IsTruncated2 p n δ := omega2HomogPart_isTruncated2 hΔ_tr
  have hδ_cl : IsClosed2 δ := omega2HomogPart_isClosed2 hΔ_cl
  have hδ_coh : cohomMatrix2 p n δ = 0 := omega2HomogPart_cohomMatrix2_zero hΔ_coh
  have hδ_hom : IsHomogeneous2 k δ := omega2HomogPart_isHomogeneous2 Δ
  have ⟨hη₀_tr, hη₀_ext⟩ := dpPrim2_spec hp.one_le hδ_alt hδ_tr hδ_cl hδ_coh
  have hη₀_hom : IsHomogeneous1 (k + 1) η₀ := dpPrim2_isHomogeneous hδ_hom
  have ⟨_, _, hη_tr, hη_hom, hη_nopow, hη_ext⟩ := powerKillH_spec hp2 n hn k hη₀_tr hη₀_hom
  have hη_eq_δ : extD1 η = δ := hη_ext.trans hη₀_ext
  have hf_tr : ∀ i, IsTruncated p n (f i) := fun i α hα => by
    by_contra hnot; apply hα
    refine Finset.sum_eq_zero fun c _ => ?_
    have h0 : η c α = 0 := by by_contra hne; exact hnot (hη_tr c α hne)
    simp [h0]
  have hf_hom : ∀ i, IsHomogeneous (k + 1) (f i) := fun i α hα => by
    have hex : ∃ c : Fin m, Ainv i c * η c α ≠ 0 := by
      by_contra hall; push Not at hall; exact hα (Finset.sum_eq_zero fun c _ => hall c)
    obtain ⟨c, hc⟩ := hex
    exact hη_hom c α (right_ne_zero_of_mul hc)
  have hf_nopow : ∀ i, HasNoPowerMonomials p (f i) := fun i α hpow => by
    refine Finset.sum_eq_zero fun c _ => ?_
    have h0 : η c α = 0 := hη_nopow c α hpow
    rw [h0, mul_zero]
  have hker : InKerPiTilde p n step :=
    perturb_inKerPiTilde_alg (F := F) hp hp2 hk hn hf_tr hf_hom hf_nopow
  refine ⟨hker, ?_⟩
  -- Prove InFiltration2 (k + 1) (dpPullback2 step ω_cur - ω_tgt)
  have hf_filt : ∀ i, InFiltration (k + 1) (f i) := fun i => isHomogeneous_inFiltration (hf_hom i)
  have hstep_sub : ∀ i, InFiltration (k + 1) (step i - dpSeriesVar i) := fun i => by
    have heq : step i - dpSeriesVar i = f i := by funext α; simp [step]
    rw [heq]; exact hf_filt i
  have hpart_var : ∀ (i a : Fin m), dpPartial a (dpSeriesVar (F := R) i) =
      if a = i then dpSeriesOne else 0 := fun i a => by
    funext α
    by_cases hai : a = i
    · rw [hai]
      simp only [dpPartial, dpSeriesVar, dpSeriesMonomial, dpSeriesOne, dpUnitVec, ↓reduceIte]
      by_cases hα : α = 0
      · subst hα; simp
      · have hne : Function.update α i (α i + 1) ≠ Function.update (0 : Fin m → ℕ) i 1 := by
          intro h; apply hα; funext l
          by_cases hli : l = i
          · rw [hli]; have := congrFun h i; simp at this; omega
          · have := congrFun h l; simp [Function.update_of_ne hli] at this; exact this
        simp [hα, hne]
    · simp only [dpPartial, dpSeriesVar, dpSeriesMonomial, dpUnitVec, hai, ↓reduceIte, Pi.zero_apply]
      have hne : Function.update α a (α a + 1) ≠ Function.update (0 : Fin m → ℕ) i 1 := by
        intro h; have := congrFun h a; simp [Function.update_of_ne hai] at this
      simp [hne]
  have hpart_step : ∀ (i a : Fin m), dpPartial a (step i) =
      (if a = i then dpSeriesOne else 0) + dpPartial a (f i) := fun i a => by
    simp only [step, dpPartial_add, hpart_var]
  have hpart_f_filt : ∀ (i a : Fin m), InFiltration k (dpPartial a (f i)) := fun i a =>
    dpPartial_inFiltration_succ a (hf_filt i)
  -- Split ω_cur = ω_0 + ω_+
  let ω₀ : Omega2 R m := fun i j α => if α = 0 then ω_cur i j 0 else 0
  let ωp : Omega2 R m := ω_cur - ω₀
  have hω_split : ω_cur = ω₀ + ωp := by funext i j α; simp [ωp]
  have hωp_filt1 : InFiltration2 1 ωp := fun i j α hα => by
    have h0 : α = 0 := by
      funext l
      have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
      simp only [dpTotalDeg] at hα; simp only [Pi.zero_apply]; omega
    subst h0; simp [ωp, ω₀]
  -- Part A: dpPullback2 step ωp - ωp ∈ InFiltration2 (k + 1)
  have hpull_ωp : InFiltration2 (k + 1) (dpPullback2 step ωp - ωp) := by
    intro a b
    have hωp_alt : IsAltOmega2 ωp := by
      refine ⟨fun i => by funext α; simp [ωp, ω₀, hcur_alt.1 i], fun i j => ?_⟩
      funext α; simp only [ωp, ω₀, Pi.sub_apply, Pi.neg_apply]
      have h1 := congrFun (hcur_alt.2 i j) α
      have h2 := congrFun (hcur_alt.2 i j) 0
      simp only [Pi.neg_apply] at h1 h2
      split_ifs
      · linear_combination h1 - h2
      · linear_combination h1
    have hωp_id : ωp a b = dpPullback2 (dpIdMap m) ωp a b := by
      rw [dpPullback2_id hωp_alt]
    have hterm_diff : ∀ i j : Fin m,
        InFiltration (k + 1)
          (dpSeriesMul (dpApply step (ωp i j))
            (dpSeriesMul (dpPartial a (step i)) (dpPartial b (step j)) -
             dpSeriesMul (dpPartial b (step i)) (dpPartial a (step j))) -
           dpSeriesMul (ωp i j)
            (dpSeriesMul (if a = i then dpSeriesOne else 0) (if b = j then dpSeriesOne else 0) -
             dpSeriesMul (if b = i then dpSeriesOne else 0) (if a = j then dpSeriesOne else 0))) := by
      intro i j
      let da_i := if a = i then (dpSeriesOne : DPSeries R m) else 0
      let db_j := if b = j then (dpSeriesOne : DPSeries R m) else 0
      let db_i := if b = i then (dpSeriesOne : DPSeries R m) else 0
      let da_j := if a = j then (dpSeriesOne : DPSeries R m) else 0
      have hW_sub : InFiltration k
          ((dpSeriesMul (dpPartial a (step i)) (dpPartial b (step j)) -
            dpSeriesMul (dpPartial b (step i)) (dpPartial a (step j))) -
           (dpSeriesMul da_i db_j - dpSeriesMul db_i da_j)) := by
        rw [hpart_step i a, hpart_step j b, hpart_step i b, hpart_step j a]
        have hexp :
            (dpSeriesMul (da_i + dpPartial a (f i)) (db_j + dpPartial b (f j)) -
             dpSeriesMul (db_i + dpPartial b (f i)) (da_j + dpPartial a (f j))) -
            (dpSeriesMul da_i db_j - dpSeriesMul db_i da_j) =
            dpSeriesMul da_i (dpPartial b (f j)) + dpSeriesMul (dpPartial a (f i)) db_j +
            dpSeriesMul (dpPartial a (f i)) (dpPartial b (f j)) -
            (dpSeriesMul db_i (dpPartial a (f j)) + dpSeriesMul (dpPartial b (f i)) da_j +
             dpSeriesMul (dpPartial b (f i)) (dpPartial a (f j))) := by
          simp only [dpSeriesMul_add_left, dpSeriesMul_add_right]; abel
        rw [hexp]
        have h0f : ∀ g : DPSeries R m, InFiltration 0 g := fun _ _ h => absurd h (Nat.not_lt_zero _)
        refine inFiltration_sub ?_ ?_
        · refine inFiltration_add (inFiltration_add ?_ ?_) ?_
          · simpa using dpSeriesMul_inFiltration (h0f da_i) (hpart_f_filt j b)
          · simpa using dpSeriesMul_inFiltration (hpart_f_filt i a) (h0f db_j)
          · exact inFiltration_mono (by omega)
              (dpSeriesMul_inFiltration (hpart_f_filt i a) (hpart_f_filt j b))
        · refine inFiltration_add (inFiltration_add ?_ ?_) ?_
          · simpa using dpSeriesMul_inFiltration (h0f db_i) (hpart_f_filt j a)
          · simpa using dpSeriesMul_inFiltration (hpart_f_filt i b) (h0f da_j)
          · exact inFiltration_mono (by omega)
              (dpSeriesMul_inFiltration (hpart_f_filt i b) (hpart_f_filt j a))
      have hA_sub : InFiltration (k + 1) (dpApply step (ωp i j) - ωp i j) :=
        inFiltration_mono (by omega) (dpApply_sub_id_inFiltration hk le_rfl hstep_sub (hωp_filt1 i j))
      have hA_filt1 : InFiltration 1 (dpApply step (ωp i j)) :=
        dpApply_inFiltration (fun l => (hker.1.1 l).1) (hωp_filt1 i j)
      have hdecomp :
          dpSeriesMul (dpApply step (ωp i j))
            (dpSeriesMul (dpPartial a (step i)) (dpPartial b (step j)) -
             dpSeriesMul (dpPartial b (step i)) (dpPartial a (step j))) -
          dpSeriesMul (ωp i j) (dpSeriesMul da_i db_j - dpSeriesMul db_i da_j) =
          dpSeriesMul (dpApply step (ωp i j))
            ((dpSeriesMul (dpPartial a (step i)) (dpPartial b (step j)) -
              dpSeriesMul (dpPartial b (step i)) (dpPartial a (step j))) -
             (dpSeriesMul da_i db_j - dpSeriesMul db_i da_j)) +
          dpSeriesMul (dpApply step (ωp i j) - ωp i j) (dpSeriesMul da_i db_j - dpSeriesMul db_i da_j) := by
        funext α
        simp only [dpSeriesMul_sub_right, dpSeriesMul_sub_left, Pi.sub_apply, Pi.add_apply]
        ring
      rw [hdecomp]
      have h0f : ∀ g : DPSeries R m, InFiltration 0 g := fun _ _ h => absurd h (Nat.not_lt_zero _)
      exact inFiltration_add
        (inFiltration_mono (by omega) (dpSeriesMul_inFiltration hA_filt1 hW_sub))
        (inFiltration_mono (by omega) (dpSeriesMul_inFiltration hA_sub (h0f _)))
    have hdiff_eq : dpPullback2 step ωp a b - ωp a b =
        ∑ i : Fin m, ∑ j : Fin m,
          if i < j then
            dpSeriesMul (dpApply step (ωp i j))
              (dpSeriesMul (dpPartial a (step i)) (dpPartial b (step j)) -
               dpSeriesMul (dpPartial b (step i)) (dpPartial a (step j))) -
            dpSeriesMul (ωp i j)
              (dpSeriesMul (if a = i then dpSeriesOne else 0) (if b = j then dpSeriesOne else 0) -
               dpSeriesMul (if b = i then dpSeriesOne else 0) (if a = j then dpSeriesOne else 0))
          else 0 := by
      conv_lhs => rw [hωp_id]
      simp only [dpPullback2, dpApply_id, dpIdMap, hpart_var, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i < j
      · simp [hij]
      · simp [hij]
    change InFiltration (k + 1) (dpPullback2 step ωp a b - ωp a b)
    rw [hdiff_eq]
    refine inFiltration_sum _ _ fun i _ => inFiltration_sum _ _ fun j _ => ?_
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte]; exact hterm_diff i j
    · simp only [hij, ↓reduceIte]; exact inFiltration_zero
  -- Part B: dpPullback2 step ω₀ - ω₀ + δ ∈ InFiltration2 (k + 1)
  have hpull_ω₀ : InFiltration2 (k + 1) (dpPullback2 step ω₀ - ω₀ + δ) := by
    intro a b
    have hω₀_alt : IsAltOmega2 ω₀ := by
      refine ⟨fun i => by funext α; simp [ω₀, hcur_alt.1 i], fun i j => ?_⟩
      funext α; simp only [ω₀, Pi.neg_apply]
      have h2 := congrFun (hcur_alt.2 i j) 0; simp only [Pi.neg_apply] at h2
      split_ifs <;> simp [h2]
    have hω₀_id : ω₀ a b = dpPullback2 (dpIdMap m) ω₀ a b := by rw [dpPullback2_id hω₀_alt]
    have hconst_apply : ∀ (i j : Fin m), dpApply step (ω₀ i j) = fun α => ω_cur i j 0 * dpSeriesOne α := by
      intro i j
      have heq : ω₀ i j = fun α => ω_cur i j 0 * dpSeriesOne α := by
        funext α; simp [ω₀, dpSeriesOne]
      rw [heq, dpApply_smul, dpApply_one step]
    -- Split dpPullback2 step ω₀ - ω₀ into linear part L and quadratic part Q
    let L : DPSeries R m :=
      ∑ i : Fin m, ∑ j : Fin m,
        if i < j then
          fun α => ω_cur i j 0 *
            (dpSeriesMul (if a = i then dpSeriesOne else 0) (dpPartial b (f j)) +
             dpSeriesMul (dpPartial a (f i)) (if b = j then dpSeriesOne else 0) -
             dpSeriesMul (if b = i then dpSeriesOne else 0) (dpPartial a (f j)) -
             dpSeriesMul (dpPartial b (f i)) (if a = j then dpSeriesOne else 0)) α
        else 0
    let Q : DPSeries R m :=
      ∑ i : Fin m, ∑ j : Fin m,
        if i < j then
          fun α => ω_cur i j 0 *
            (dpSeriesMul (dpPartial a (f i)) (dpPartial b (f j)) -
             dpSeriesMul (dpPartial b (f i)) (dpPartial a (f j))) α
        else 0
    have hω₀_decomp : dpPullback2 step ω₀ a b - ω₀ a b = L + Q := by
      conv_lhs => rw [hω₀_id]
      simp only [dpPullback2, dpApply_id, dpIdMap, hpart_var, hpart_step, hconst_apply]
      have hω₀_smul : ∀ (i j : Fin m) (g : DPSeries R m),
          dpSeriesMul (fun α => ω_cur i j 0 * dpSeriesOne α) g = fun α => ω_cur i j 0 * g α := by
        intro i j g; rw [dpSeriesMul_smul_left, dpSeriesMul_one_left]
      have hω₀_eq : ∀ i j : Fin m, ω₀ i j = fun α => ω_cur i j 0 * dpSeriesOne α := fun i j => by
        funext α; simp [ω₀, dpSeriesOne]
      simp only [hω₀_eq, hω₀_smul, L, Q, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i < j
      · simp only [hij, ↓reduceIte]
        funext α
        simp only [dpSeriesMul_add_left, dpSeriesMul_add_right, Pi.sub_apply, Pi.add_apply]
        ring
      · simp only [hij, ↓reduceIte]; funext α; simp
    -- Compute L = - extD1 η a b = - δ a b!
    have hL_eq : L = -δ a b := by
      rw [← hη_eq_δ]
      funext α
      simp only [L, Finset.sum_apply]
      have hl : ∀ (u v : Fin m) (g : DPSeries R m),
          dpSeriesMul (if u = v then dpSeriesOne else 0) g α = if u = v then g α else 0 := by
        intro u v g; split_ifs
        · rw [dpSeriesMul_one_left]
        · rw [dpSeriesMul_zero_left]; rfl
      have hr : ∀ (u v : Fin m) (g : DPSeries R m),
          dpSeriesMul g (if u = v then dpSeriesOne else 0) α = if u = v then g α else 0 := by
        intro u v g; split_ifs
        · rw [dpSeriesMul_one_right]
        · rw [dpSeriesMul_zero_right]; rfl
      have hterm_eval : ∀ i j : Fin m,
          (if i < j then
            (fun α => ω_cur i j 0 *
              (dpSeriesMul (if a = i then dpSeriesOne else 0) (dpPartial b (f j)) +
               dpSeriesMul (dpPartial a (f i)) (if b = j then dpSeriesOne else 0) -
               dpSeriesMul (if b = i then dpSeriesOne else 0) (dpPartial a (f j)) -
               dpSeriesMul (dpPartial b (f i)) (if a = j then dpSeriesOne else 0)) α)
           else 0) α =
          if i < j then
            ω_cur i j 0 *
              ((if a = i then dpPartial b (f j) α else 0) +
               (if b = j then dpPartial a (f i) α else 0) -
               (if b = i then dpPartial a (f j) α else 0) -
               (if a = j then dpPartial b (f i) α else 0))
          else 0 := by
        intro i j
        by_cases hij : i < j
        · simp only [hij, ↓reduceIte, Pi.sub_apply, Pi.add_apply, hl, hr]
        · simp [hij]
      have hsum_eval :
          (∑ i : Fin m, ∑ j : Fin m,
            (if i < j then
              (fun α => ω_cur i j 0 *
                (dpSeriesMul (if a = i then dpSeriesOne else 0) (dpPartial b (f j)) +
                 dpSeriesMul (dpPartial a (f i)) (if b = j then dpSeriesOne else 0) -
                 dpSeriesMul (if b = i then dpSeriesOne else 0) (dpPartial a (f j)) -
                 dpSeriesMul (dpPartial b (f i)) (if a = j then dpSeriesOne else 0)) α)
             else 0) α) =
          ∑ i : Fin m, ∑ j : Fin m,
            if i < j then
              ω_cur i j 0 *
                ((if a = i then dpPartial b (f j) α else 0) +
                 (if b = j then dpPartial a (f i) α else 0) -
                 (if b = i then dpPartial a (f j) α else 0) -
                 (if a = j then dpPartial b (f i) α else 0))
            else 0 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm_eval i j
      rw [hsum_eval]
      simp only [Pi.neg_apply, extD1, Pi.sub_apply]
      -- Use skew-symmetry of A = constMatrix2 ω_cur:
      -- ∑_{i < j} A_{ij} (δ_{ai} ∂_b f_j - δ_{aj} ∂_b f_i) = ∑_j A_{aj} ∂_b f_j
      -- ∑_{i < j} A_{ij} (δ_{bj} ∂_a f_i - δ_{bi} ∂_a f_j) = - ∑_j A_{bj} ∂_a f_j
      have hskew_sum : ∀ (u v : Fin m),
          (∑ i : Fin m, ∑ j : Fin m,
            if i < j then ω_cur i j 0 * ((if u = i then dpPartial v (f j) α else 0) -
              (if u = j then dpPartial v (f i) α else 0)) else 0) =
          ∑ j : Fin m, ω_cur u j 0 * dpPartial v (f j) α := by
        intro u v
        have h1 : (∑ i : Fin m, ∑ j : Fin m,
            if i < j then ω_cur i j 0 * (if u = i then dpPartial v (f j) α else 0) else 0) =
            ∑ j : Fin m, if u < j then ω_cur u j 0 * dpPartial v (f j) α else 0 := by
          rw [Finset.sum_eq_single u]
          · refine Finset.sum_congr rfl fun j _ => by by_cases huj : u < j <;> simp [huj]
          · intro i _ hiu; refine Finset.sum_eq_zero fun j _ => by by_cases hij : i < j <;> simp [hij, Ne.symm hiu]
          · intro hu; exact absurd (Finset.mem_univ u) hu
        have h2 : (∑ i : Fin m, ∑ j : Fin m,
            if i < j then ω_cur i j 0 * (if u = j then dpPartial v (f i) α else 0) else 0) =
            ∑ j : Fin m, if j < u then -(ω_cur u j 0 * dpPartial v (f j) α) else 0 := by
          rw [Finset.sum_comm, Finset.sum_eq_single u]
          · refine Finset.sum_congr rfl fun i _ => ?_
            by_cases hiu : i < u
            · simp only [hiu, ↓reduceIte]
              have hsw := congrFun (hcur_alt.2 u i) 0; simp only [Pi.neg_apply] at hsw
              rw [hsw]; ring
            · simp [hiu]
          · intro j _ hju; refine Finset.sum_eq_zero fun i _ => by by_cases hij : i < j <;> simp [hij, Ne.symm hju]
          · intro hu; exact absurd (Finset.mem_univ u) hu
        have hsub : (∑ i : Fin m, ∑ j : Fin m,
            if i < j then ω_cur i j 0 * ((if u = i then dpPartial v (f j) α else 0) -
              (if u = j then dpPartial v (f i) α else 0)) else 0) =
            (∑ i : Fin m, ∑ j : Fin m,
              if i < j then ω_cur i j 0 * (if u = i then dpPartial v (f j) α else 0) else 0) -
            (∑ i : Fin m, ∑ j : Fin m,
              if i < j then ω_cur i j 0 * (if u = j then dpPartial v (f i) α else 0) else 0) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [hsub, h1, h2, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases lt_trichotomy u j with hlt | rfl | hgt
        · have hn : ¬j < u := lt_asymm hlt; simp [hlt, hn]
        · simp [hcur_alt.1 u]
        · have hn : ¬u < j := lt_asymm hgt; simp [hgt, hn]
      have hsplit4 : (∑ i : Fin m, ∑ j : Fin m,
          if i < j then
            ω_cur i j 0 *
              ((if a = i then dpPartial b (f j) α else 0) +
               (if b = j then dpPartial a (f i) α else 0) -
               (if b = i then dpPartial a (f j) α else 0) -
               (if a = j then dpPartial b (f i) α else 0))
          else 0) =
          (∑ i : Fin m, ∑ j : Fin m,
            if i < j then ω_cur i j 0 * ((if a = i then dpPartial b (f j) α else 0) -
              (if a = j then dpPartial b (f i) α else 0)) else 0) -
          (∑ i : Fin m, ∑ j : Fin m,
            if i < j then ω_cur i j 0 * ((if b = i then dpPartial a (f j) α else 0) -
              (if b = j then dpPartial a (f i) α else 0)) else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hsplit4, hskew_sum a b, hskew_sum b a]
      -- Simplify ∑_j ω_cur u j 0 * dpPartial v (f j) α = dpPartial v (η u) α using A * Ainv = 1!
      have hAf : ∀ (u v : Fin m), (∑ j : Fin m, ω_cur u j 0 * dpPartial v (f j) α) = dpPartial v (η u) α := by
        intro u v
        simp only [dpPartial, f, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hinner : ∀ c : Fin m,
            (∑ j : Fin m, ω_cur u j 0 * (Ainv j c * η c (Function.update α v (α v + 1)))) =
            (constMatrix2 ω_cur * Ainv) u c * η c (Function.update α v (α v + 1)) := fun c => by
          simp only [Matrix.mul_apply, constMatrix2, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        simp only [hinner, hAinv, Matrix.one_apply]
        rw [Finset.sum_eq_single u]
        · simp
        · intro c _ hcu; simp [Ne.symm hcu]
        · intro hu; exact absurd (Finset.mem_univ u) hu
      rw [hAf a b, hAf b a]; ring
    have hQ_filt : InFiltration (k + 1) Q := by
      refine inFiltration_sum _ _ fun i _ => inFiltration_sum _ _ fun j _ => ?_
      split_ifs
      · refine inFiltration_smul _ (inFiltration_sub ?_ ?_)
        · exact inFiltration_mono (by omega)
            (dpSeriesMul_inFiltration (hpart_f_filt i a) (hpart_f_filt j b))
        · exact inFiltration_mono (by omega)
            (dpSeriesMul_inFiltration (hpart_f_filt i b) (hpart_f_filt j a))
      · exact inFiltration_zero
    have hfinal : dpPullback2 step ω₀ a b - ω₀ a b + δ a b = Q := by
      rw [hω₀_decomp, hL_eq]; abel
    change InFiltration (k + 1) (dpPullback2 step ω₀ a b - ω₀ a b + δ a b)
    rw [hfinal]; exact hQ_filt
  -- Part C: Δ - δ ∈ InFiltration2 (k + 1)
  have hΔ_sub_δ : InFiltration2 (k + 1) (Δ - δ) := by
    intro a b α hα
    simp only [Pi.sub_apply, δ, omega2HomogPart, dpHomogPart]
    by_cases heq : dpTotalDeg α = k
    · simp [heq]
    · simp only [heq, ↓reduceIte, sub_zero]
      exact hfilt a b α (by omega)
  -- Combine Parts A + B + C!
  intro a b
  have hcombine : dpPullback2 step ω_cur a b - ω_tgt a b =
      (dpPullback2 step ωp a b - ωp a b) +
      (dpPullback2 step ω₀ a b - ω₀ a b + δ a b) +
      (Δ a b - δ a b) := by
    have hadd : dpPullback2 step ω_cur = dpPullback2 step ω₀ + dpPullback2 step ωp := by
      conv_lhs => rw [hω_split]; exact dpPullback2_add step ω₀ ωp
    funext α
    have hcur_eq := congrFun (congrFun (congrFun hω_split a) b) α
    have hpull_eq := congrFun (congrFun (congrFun hadd a) b) α
    simp only [Δ, Pi.sub_apply, Pi.add_apply] at hcur_eq hpull_eq ⊢
    linear_combination hpull_eq - hcur_eq
  change InFiltration (k + 1) (dpPullback2 step ω_cur a b - ω_tgt a b)
  rw [hcombine]
  exact inFiltration_add (inFiltration_add (hpull_ωp a b) (hpull_ω₀ a b)) (hΔ_sub_δ a b)

/-! ### Part 4: Iterated Moser Lift `moserIter` and Theorem 4.2 -/

/-- Recursive Moser iteration from degree `k` for `rem` steps. -/
noncomputable def moserIter {R : Type*} [CommRing R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (Ainv : Matrix (Fin m) (Fin m) R) (ω_tgt : Omega2 R m) :
    (k : ℕ) → (rem : ℕ) → (Fin m → DPSeries R m) → Omega2 R m → (Fin m → DPSeries R m)
  | _, 0, phi_acc, _ => phi_acc
  | k, rem + 1, phi_acc, ω_cur =>
      let step := moserStep p n k Ainv ω_cur ω_tgt
      moserIter p n Ainv ω_tgt (k + 1) rem (dpComp step phi_acc) (dpPullback2 step ω_cur)

lemma moserIter_id {R : Type*} [CommRing R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (Ainv : Matrix (Fin m) (Fin m) R) (ω_tgt : Omega2 R m) (halt : IsAltOmega2 ω_tgt) :
    ∀ (rem k : ℕ) (phi_acc : Fin m → DPSeries R m),
      (∀ i, InMaxIdeal (phi_acc i)) →
      moserIter p n Ainv ω_tgt k rem phi_acc ω_tgt = phi_acc
  | 0, _, _, _ => rfl
  | rem + 1, k, phi_acc, hacc => by
      simp only [moserIter, moserStep_eq_id, dpComp_id_left phi_acc, dpPullback2_id halt]
      exact moserIter_id p n Ainv ω_tgt halt rem (k + 1) phi_acc hacc

lemma moserIter_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : ℕ) {m : ℕ} (n : Fin m → ℕ) (Ainv : Matrix (Fin m) (Fin m) R) (ω_tgt : Omega2 R m) :
    ∀ (rem k : ℕ) (phi_acc : Fin m → DPSeries R m) (ω_cur : Omega2 R m),
      dpTupleMap φ (moserIter p n Ainv ω_tgt k rem phi_acc ω_cur) =
        moserIter p n (Ainv.map φ) (omega2Map φ ω_tgt) k rem
          (dpTupleMap φ phi_acc) (omega2Map φ ω_cur)
  | 0, _, _, _ => rfl
  | rem + 1, k, phi_acc, ω_cur => by
      simp only [moserIter]
      rw [moserIter_map φ p n Ainv ω_tgt rem (k + 1), dpComp_map, dpPullback2_map, moserStep_map]

lemma moserIter_spec_alg {F R : Type*} [Field F] [CommRing R] [Algebra F R]
    {p m : ℕ} [CharP F p] (hp : Nat.Prime p) (hp2 : 2 < p)
    {n : Fin m → ℕ} (hn : ∀ i : Fin m, 0 < n i)
    {Ainv : Matrix (Fin m) (Fin m) R} {ω_tgt : Omega2 R m}
    (htgt_alt : IsAltOmega2 ω_tgt) (htgt_tr : IsTruncated2 p n ω_tgt) (htgt_cl : IsClosed2 ω_tgt)
    (hAinv_tgt : constMatrix2 ω_tgt * Ainv = 1) :
    ∀ (rem k : ℕ) (_ : 1 ≤ k) (phi_acc : Fin m → DPSeries R m) (ω_init ω_cur : Omega2 R m),
      InKerPiTilde p n phi_acc →
      ω_cur = dpPullback2 phi_acc ω_init →
      IsAltOmega2 ω_cur → IsTruncated2 p n ω_cur → IsClosed2 ω_cur →
      constMatrix2 ω_cur = constMatrix2 ω_tgt →
      cohomMatrix2 p n ω_cur = cohomMatrix2 p n ω_tgt →
      InFiltration2 k (ω_cur - ω_tgt) →
      let phi := moserIter p n Ainv ω_tgt k rem phi_acc ω_cur
      InKerPiTilde p n phi ∧
      InFiltration2 (k + rem) (dpPullback2 phi ω_init - ω_tgt)
  | 0, k, _, phi_acc, _, ω_cur, hker, hcur_eq, _, _, _, _, _, hfilt => by
      simp only [moserIter, Nat.add_zero, ← hcur_eq]
      exact ⟨hker, hfilt⟩
  | rem + 1, k, hk, phi_acc, ω_init, ω_cur, hker, hcur_eq, hcur_alt, hcur_tr, hcur_cl,
      hconst_eq, hcoh_eq, hfilt => by
      let step := moserStep p n k Ainv ω_cur ω_tgt
      have ⟨hstep_ker, hstep_filt⟩ := moserStep_spec_alg (F := F) hp hp2 hk hn
        hcur_alt hcur_tr hcur_cl htgt_alt htgt_tr htgt_cl (hconst_eq ▸ hAinv_tgt) hcoh_eq hfilt
      have hcomp_ker : InKerPiTilde p n (dpComp step phi_acc) :=
        inKerPiTilde_comp_alg (F := F) hp hp2 hn hstep_ker hker
      have hcur'_eq : dpPullback2 step ω_cur = dpPullback2 (dpComp step phi_acc) ω_init := by
        rw [hcur_eq, dpPullback2_comp (fun i => (hstep_ker.1.1 i).1) (fun i => (hker.1.1 i).1)]
      have hcur'_alt : IsAltOmega2 (dpPullback2 step ω_cur) := isAltOmega2_dpPullback2 step ω_cur
      have hcur'_tr : IsTruncated2 p n (dpPullback2 step ω_cur) :=
        dpPullback2_isTruncated2_alg (F := F) hp hstep_ker.1 hcur_tr
      have hcur'_cl : IsClosed2 (dpPullback2 step ω_cur) :=
        dpPullback2_isClosed2 hp.one_le hn (fun i => (hstep_ker.1.1 i).1) hcur_alt hcur_tr hcur_cl
      have hcur'_const : constMatrix2 (dpPullback2 step ω_cur) = constMatrix2 ω_tgt := by
        rw [constMatrix2_dpPullback2 (fun i => (hstep_ker.1.1 i).1) hcur_alt,
            hstep_ker.2.1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hconst_eq]
      have hcur'_coh : cohomMatrix2 p n (dpPullback2 step ω_cur) = cohomMatrix2 p n ω_tgt := by
        rw [cohomMatrix2_dpPullback2_alg (F := F) hp hp2 hn hstep_ker.1 hcur_alt hcur_tr hcur_cl,
            hstep_ker.2.2, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, hcoh_eq]
      have hrec := moserIter_spec_alg (F := F) hp hp2 hn htgt_alt htgt_tr htgt_cl hAinv_tgt
        rem (k + 1) (by omega) (dpComp step phi_acc) ω_init (dpPullback2 step ω_cur)
        hcomp_ker hcur'_eq hcur'_alt hcur'_tr hcur'_cl hcur'_const hcur'_coh hstep_filt
      simpa only [moserIter, Nat.add_assoc, Nat.add_comm 1 rem] using hrec

lemma omega2Map_isAlt {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    {ω : Omega2 R m} (halt : IsAltOmega2 ω) : IsAltOmega2 (omega2Map φ ω) := by
  refine ⟨fun i => by funext α; simp [omega2Map, dpSeriesMap, halt.1 i], fun i j => ?_⟩
  funext α; simp only [omega2Map, dpSeriesMap, Pi.neg_apply]
  rw [← map_neg]; exact congrArg φ (congrFun (halt.2 i j) α)

lemma omega2Map_isTruncated2 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {p m : ℕ} {n : Fin m → ℕ} {ω : Omega2 R m} (htr : IsTruncated2 p n ω) :
    IsTruncated2 p n (omega2Map φ ω) := by
  intro a b α hα
  exact htr a b α fun h0 => hα (by simp [omega2Map, dpSeriesMap, h0])

lemma omega2Map_isClosed2 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {m : ℕ}
    {ω : Omega2 R m} (hcl : IsClosed2 ω) : IsClosed2 (omega2Map φ ω) := by
  intro a b c; funext α
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, dpPartial, omega2Map, dpSeriesMap]
  rw [← map_sub, ← map_add]
  have h0 := congrFun (hcl a b c) α
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, dpPartial] at h0
  rw [h0, map_zero]

lemma constMatrix2_omega2Map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m : ℕ} (ω : Omega2 R m) :
    constMatrix2 (omega2Map φ ω) = (constMatrix2 ω).map φ := rfl

lemma cohomMatrix2_omega2Map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : ℕ) {m : ℕ} (n : Fin m → ℕ) (ω : Omega2 R m) :
    cohomMatrix2 p n (omega2Map φ ω) = (cohomMatrix2 p n ω).map φ := by
  ext i j; simp only [cohomMatrix2, Matrix.map_apply, omega2Map, dpSeriesMap]
  split_ifs <;> simp

/-- **Theorem 4.2 (Pointwise (A) and Parametric Regular Moser Lift (B))**:
proof matching `Paper/Statements.lean`. Uses zero `p`-th roots! -/
theorem thm_4_2_moser_lift_proof
    {F : Type u} [Field F] {p m : ℕ} [CharP F p] (hp : Nat.Prime p) (hp2 : 2 < p)
    (n : Fin m → ℕ) (hn : ∀ i : Fin m, 0 < n i)
    (ω : Omega2 F m) (hω : IsFirstKindForm p n ω) :
    (∀ ω' : Omega2 F m, IsFirstKindForm p n ω' →
      constMatrix2 ω = constMatrix2 ω' → cohomMatrix2 p n ω = cohomMatrix2 p n ω' →
      ∃ phi : Fin m → DPSeries F m, InKerPiTilde p n phi ∧ dpPullback2 phi ω = ω') ∧
    (∃ (lift : ∀ (R : Type u) [CommRing R] [Algebra F R],
          (Fin m → DPSeries R m) → Rˣ → (Fin m → DPSeries R m)),
      (∀ (R : Type u) [CommRing R] [Algebra F R]
         (y0 : Fin m → DPSeries R m) (lam : Rˣ),
        InDPAutGroup p n y0 →
        piTildeM y0 * (constMatrix2 ω).map (algebraMap F R) * (piTildeM y0).transpose =
          (lam : R) • (constMatrix2 ω).map (algebraMap F R) →
        piTildeU p n y0 * (cohomMatrix2 p n ω).map (algebraMap F R) * (piTildeU p n y0).transpose =
          (lam : R) • (cohomMatrix2 p n ω).map (algebraMap F R) →
        let phi := lift R y0 lam
        let sig := dpComp phi y0
        InKerPiTilde p n phi ∧
        dpPullback2 sig (omega2Map (algebraMap F R) ω) =
          (fun i j α => (lam : R) * (omega2Map (algebraMap F R) ω) i j α) ∧
        piTildeM sig = piTildeM y0 ∧
        piTildeU p n sig = piTildeU p n y0) ∧
      (∀ (R : Type u) [CommRing R] [Algebra F R],
        lift R (dpIdMap m) 1 = dpIdMap m) ∧
      (∀ (R S : Type u) [CommRing R] [CommRing S] [Algebra F R] [Algebra F S]
         (ev : R →ₐ[F] S) (y0 : Fin m → DPSeries R m) (lam : Rˣ),
        InDPAutGroup p n y0 →
        piTildeM y0 * (constMatrix2 ω).map (algebraMap F R) * (piTildeM y0).transpose =
          (lam : R) • (constMatrix2 ω).map (algebraMap F R) →
        piTildeU p n y0 * (cohomMatrix2 p n ω).map (algebraMap F R) * (piTildeU p n y0).transpose =
          (lam : R) • (cohomMatrix2 p n ω).map (algebraMap F R) →
        dpTupleMap ev.toRingHom (lift R y0 lam) =
          lift S (dpTupleMap ev.toRingHom y0) (Units.map ev.toRingHom.toMonoidHom lam))) := by
  let A : Matrix (Fin m) (Fin m) F := constMatrix2 ω
  let AinvF : Matrix (Fin m) (Fin m) F := A⁻¹
  have hAAinvF : A * AinvF = 1 := Matrix.mul_nonsing_inv A hω.2.2.2
  constructor
  · -- Part (A): Pointwise conjugacy over F
    intro ω' hω' hconst hcoh
    have hfilt1 : InFiltration2 1 (ω - ω') := fun a b α hα => by
      have h0 : α = 0 := by
        funext l
        have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
        simp only [dpTotalDeg] at hα; simp only [Pi.zero_apply]; omega
      subst h0
      have := congrFun (congrFun hconst a) b
      simp [constMatrix2] at this
      simp [this]
    have hspec := moserIter_spec_alg (F := F) (R := F) hp hp2 hn
      hω'.1 hω'.2.1 hω'.2.2.1 (by rwa [← hconst])
      (dpMaxDeg p n) 1 le_rfl (dpIdMap m) ω ω
      (inKerPiTilde_id hp hn) (dpPullback2_id hω.1).symm
      hω.1 hω.2.1 hω.2.2.1 hconst hcoh hfilt1
    refine ⟨moserIter p n AinvF ω' 1 (dpMaxDeg p n) (dpIdMap m) ω, hspec.1, ?_⟩
    funext a b
    have htr_diff : IsTruncated p n ((dpPullback2 (moserIter p n AinvF ω' 1 (dpMaxDeg p n) (dpIdMap m) ω) ω - ω') a b) :=
      isTruncated2_sub (dpPullback2_isTruncated2_alg (F := F) hp hspec.1.1 hω.2.1) hω'.2.1 a b
    have h0 := isTruncated_eq_zero_of_inFiltration_gt htr_diff (by simpa [add_comm] using hspec.2 a b)
    exact sub_eq_zero.mp h0
  · -- Part (B): Parametric Regular Moser Lift over every commutative F-algebra R
    let lift : ∀ (R : Type u) [CommRing R] [Algebra F R],
        (Fin m → DPSeries R m) → Rˣ → (Fin m → DPSeries R m) :=
      fun R _ _ y0 lam =>
        let ωR := omega2Map (algebraMap F R) ω
        let ω_tgt : Omega2 R m := fun i j α => (lam : R) * ωR i j α
        let AinvR : Matrix (Fin m) (Fin m) R := ((lam⁻¹ : Rˣ) : R) • AinvF.map (algebraMap F R)
        moserIter p n AinvR ω_tgt 1 (dpMaxDeg p n) (dpIdMap m) (dpPullback2 y0 ωR)
    refine ⟨lift, ?_, ?_, ?_⟩
    · intro R _ _ y0 lam hy0 hM hU
      let ωR := omega2Map (algebraMap F R) ω
      let ω_tgt : Omega2 R m := fun i j α => (lam : R) * ωR i j α
      let AinvR : Matrix (Fin m) (Fin m) R := ((lam⁻¹ : Rˣ) : R) • AinvF.map (algebraMap F R)
      have hωR_alt : IsAltOmega2 ωR := omega2Map_isAlt (algebraMap F R) hω.1
      have hωR_tr : IsTruncated2 p n ωR := omega2Map_isTruncated2 (algebraMap F R) hω.2.1
      have hωR_cl : IsClosed2 ωR := omega2Map_isClosed2 (algebraMap F R) hω.2.2.1
      have htgt_alt : IsAltOmega2 ω_tgt :=
        ⟨fun i => by funext α; simp [ω_tgt, hωR_alt.1 i],
         fun i j => by funext α; simp only [ω_tgt, Pi.neg_apply]; rw [congrFun (hωR_alt.2 i j) α]; simp⟩
      have htgt_tr : IsTruncated2 p n ω_tgt := fun a b α hα =>
        hωR_tr a b α (right_ne_zero_of_mul hα)
      have htgt_cl : IsClosed2 ω_tgt := fun a b c => by
        funext α
        have h0 := congrFun (hωR_cl a b c) α
        simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, dpPartial, ω_tgt] at h0 ⊢
        linear_combination (lam : R) * h0
      have hconst_tgt : constMatrix2 ω_tgt = (lam : R) • (constMatrix2 ω).map (algebraMap F R) := rfl
      have hcoh_tgt : cohomMatrix2 p n ω_tgt = (lam : R) • (cohomMatrix2 p n ω).map (algebraMap F R) := by
        ext i j; simp only [cohomMatrix2, ω_tgt, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
          ωR, omega2Map, dpSeriesMap]
        split_ifs <;> simp
      have hAinv_tgt : constMatrix2 ω_tgt * AinvR = 1 := by
        rw [hconst_tgt]
        simp only [AinvR, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Units.inv_mul, one_smul]
        rw [← Matrix.map_mul]
        change (A * AinvF).map (algebraMap F R) = 1
        rw [hAAinvF, Matrix.map_one _ (map_zero _) (map_one _)]
      have hcur_alt : IsAltOmega2 (dpPullback2 y0 ωR) := isAltOmega2_dpPullback2 y0 ωR
      have hcur_tr : IsTruncated2 p n (dpPullback2 y0 ωR) :=
        dpPullback2_isTruncated2_alg (F := F) hp hy0 hωR_tr
      have hcur_cl : IsClosed2 (dpPullback2 y0 ωR) :=
        dpPullback2_isClosed2 hp.one_le hn (fun i => (hy0.1 i).1) hωR_alt hωR_tr hωR_cl
      have hconst_cur : constMatrix2 (dpPullback2 y0 ωR) = constMatrix2 ω_tgt := by
        rw [constMatrix2_dpPullback2 (fun i => (hy0.1 i).1) hωR_alt,
            constMatrix2_omega2Map, hM, hconst_tgt]
      have hcoh_cur : cohomMatrix2 p n (dpPullback2 y0 ωR) = cohomMatrix2 p n ω_tgt := by
        rw [cohomMatrix2_dpPullback2_alg (F := F) hp hp2 hn hy0 hωR_alt hωR_tr hωR_cl,
            cohomMatrix2_omega2Map, hU, hcoh_tgt]
      have hfilt1 : InFiltration2 1 (dpPullback2 y0 ωR - ω_tgt) := fun a b α hα => by
        have h0 : α = 0 := by
          funext l
          have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
          simp only [dpTotalDeg] at hα; simp only [Pi.zero_apply]; omega
        subst h0
        have := congrFun (congrFun hconst_cur a) b
        simp [constMatrix2] at this
        simp [this]
      have hspec := moserIter_spec_alg (F := F) (R := R) hp hp2 hn
        htgt_alt htgt_tr htgt_cl hAinv_tgt
        (dpMaxDeg p n) 1 le_rfl (dpIdMap m) (dpPullback2 y0 ωR) (dpPullback2 y0 ωR)
        (inKerPiTilde_id hp hn) (dpPullback2_id hcur_alt).symm
        hcur_alt hcur_tr hcur_cl hconst_cur hcoh_cur hfilt1
      dsimp only [lift]
      refine ⟨hspec.1, ?_, ?_, ?_⟩
      · rw [← dpPullback2_comp (fun i => (hspec.1.1.1 i).1) (fun i => (hy0.1 i).1)]
        funext a b
        have htr_diff : IsTruncated p n
            ((dpPullback2 (moserIter p n AinvR ω_tgt 1 (dpMaxDeg p n) (dpIdMap m) (dpPullback2 y0 ωR))
              (dpPullback2 y0 ωR) - ω_tgt) a b) :=
          isTruncated2_sub (dpPullback2_isTruncated2_alg (F := F) hp hspec.1.1 hcur_tr) htgt_tr a b
        have h0 := isTruncated_eq_zero_of_inFiltration_gt htr_diff (by simpa [add_comm] using hspec.2 a b)
        exact sub_eq_zero.mp h0
      · rw [piTildeM_comp (fun i => (hspec.1.1.1 i).1) (fun i => (hy0.1 i).1), hspec.1.2.1, Matrix.one_mul]
      · rw [piTildeU_comp_alg (F := F) hp hp2 hn hspec.1.1 hy0, hspec.1.2.2, Matrix.one_mul]
    · intro R _ _
      dsimp only [lift]
      have hωR_alt : IsAltOmega2 (omega2Map (algebraMap F R) ω) := omega2Map_isAlt (algebraMap F R) hω.1
      have h1 : (fun i j α => ((1 : Rˣ) : R) * (omega2Map (algebraMap F R) ω) i j α) =
          omega2Map (algebraMap F R) ω := by funext i j α; simp
      rw [h1, dpPullback2_id hωR_alt]
      exact moserIter_id p n _ _ hωR_alt (dpMaxDeg p n) 1 (dpIdMap m) (fun i => ((inKerPiTilde_id hp hn).1.1 i).1)
    · intro R S _ _ _ _ ev y0 lam _ _ _
      dsimp only [lift]
      rw [moserIter_map ev.toRingHom p n]
      have hω_ev : omega2Map ev.toRingHom (omega2Map (algebraMap F R) ω) =
          omega2Map (algebraMap F S) ω := by
        funext i j α
        simp only [omega2Map, dpSeriesMap]
        exact ev.commutes (ω i j α)
      have hA_ev : (((lam⁻¹ : Rˣ) : R) • AinvF.map (algebraMap F R)).map ev.toRingHom =
          ((((Units.map ev.toRingHom.toMonoidHom lam)⁻¹ : Sˣ) : S) • AinvF.map (algebraMap F S)) := by
        ext i j
        simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev.commutes]
        rfl
      have htgt_ev : omega2Map ev.toRingHom (fun i j α => (lam : R) * (omega2Map (algebraMap F R) ω) i j α) =
          fun i j α => ((Units.map ev.toRingHom.toMonoidHom lam : Sˣ) : S) *
            (omega2Map (algebraMap F S) ω) i j α := by
        funext i j α
        simp only [omega2Map, dpSeriesMap, map_mul]
        congr 1
        exact ev.commutes (ω i j α)
      have hid_ev : dpTupleMap ev.toRingHom (dpIdMap (F := R) m) = dpIdMap (F := S) m := by
        funext i α; simp [dpTupleMap, dpSeriesMap, dpIdMap, dpSeriesVar, dpSeriesMonomial]
      rw [hA_ev, htgt_ev, hid_ev, dpPullback2_map, hω_ev]

/-! ### Part 5: Corollary 4.3, Theorem 4.4, and Theorem 1.3 -/

/-- **Corollary 4.3 (Exact Conformal Sequence)**: proof matching `Paper/Statements.lean`. -/
theorem cor_4_3_conformal_seq_proof
    {F : Type*} [Field F] [IsAlgClosed F] {p r : ℕ} [CharP F p]
    (hp : Nat.Prime p) (hp3 : 3 < p) (hr : 0 < r)
    (n : Fin (2 * r) → ℕ) (hn : ∀ i : Fin (2 * r), 0 < n i)
    (ω : Omega2 F (2 * r)) (hω : IsFirstKindForm p n ω) :
    (∀ y : Fin (2 * r) → DPSeries F (2 * r), InConformalAutStab p n ω y →
      InConformalMatrixStab p n (constMatrix2 ω) (cohomMatrix2 p n ω) (piTildeM y) (piTildeU p n y)) ∧
    (∀ (Mtilde Utilde : Matrix (Fin (2 * r)) (Fin (2 * r)) F),
      InConformalMatrixStab p n (constMatrix2 ω) (cohomMatrix2 p n ω) Mtilde Utilde →
      ∃ y : Fin (2 * r) → DPSeries F (2 * r),
        InConformalAutStab p n ω y ∧ piTildeM y = Mtilde ∧ piTildeU p n y = Utilde) ∧
    (∀ y : Fin (2 * r) → DPSeries F (2 * r),
      (InConformalAutStab p n ω y ∧ piTildeM y = 1 ∧ piTildeU p n y = 1) ↔
      (InStrictAutStab p n ω y ∧ InKerPiTilde p n y)) ∧
    (∀ y : Fin (2 * r) → DPSeries F (2 * r), InKerPiTilde p n y →
      ∀ (k : ℕ) (f : DPSeries F (2 * r)), InFiltration k f →
        InFiltration (k + 1) (dpApply y f - f)) ∧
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
        ∃ y : Fin (2 * r) → DPSeries F (2 * r),
          InConformalAutStab p n ω y ∧
          InConformalMatrixStab p n (constMatrix2 ω) (cohomMatrix2 p n ω) (piTildeM y) (piTildeU p n y) ∧
          ∃ yInv : Fin (2 * r) → DPSeries F (2 * r),
            InDPAutGroup p n yInv ∧
            dpComp y yInv = dpIdMap (2 * r) ∧ dpComp yInv y = dpIdMap (2 * r) ∧
            ∀ D, InDerivedSubalg (InDerivedSubalg (InHamiltonianAlg p n ω)) D →
                 φ D = dpConjDeriv y yInv D) := by
  have hp2 : 2 < p := by omega
  have h41 := prop_4_1_pi_tilde_proof (F := F) hp hp2 n hn
  have h42 := thm_4_2_moser_lift_proof (F := F) hp hp2 n hn ω hω
  have hpart1 : ∀ y : Fin (2 * r) → DPSeries F (2 * r), InConformalAutStab p n ω y →
      InConformalMatrixStab p n (constMatrix2 ω) (cohomMatrix2 p n ω) (piTildeM y) (piTildeU p n y) := by
    rintro y ⟨hyG, lam, hpull⟩
    refine ⟨(h41.2.2.1 (piTildeM y) (piTildeU p n y)).mp ⟨y, hyG, rfl, rfl⟩, lam, ?_, ?_⟩
    · have hM := (h41.2.2.2 y ω hyG hω).1
      rw [← hM, hpull]; rfl
    · have hU := (h41.2.2.2 y ω hyG hω).2
      rw [← hU, hpull]
      ext i j; simp only [cohomMatrix2, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp
  refine ⟨hpart1, ?_, ?_, ?_, ?_⟩
  · -- Surjectivity onto H_{A,B}
    rintro Mtilde Utilde ⟨hImg, lam, hM, hU⟩
    obtain ⟨y0, hy0G, hM0, hU0⟩ := (h41.2.2.1 Mtilde Utilde).mpr hImg
    obtain ⟨lift, hlift_spec, _, _⟩ := h42.2
    have hmap_id : ∀ M : Matrix (Fin (2 * r)) (Fin (2 * r)) F, M.map (algebraMap F F) = M :=
      fun M => by ext i j; rfl
    have hω_id : omega2Map (algebraMap F F) ω = ω := by funext i j α; rfl
    have hspec := hlift_spec F y0 lam hy0G
      (by simpa [hmap_id, hM0] using hM) (by simpa [hmap_id, hU0] using hU)
    rw [hω_id] at hspec
    refine ⟨dpComp (lift F y0 lam) y0, ⟨inDPAutGroup_comp hspec.1.1 hy0G, lam, hspec.2.1⟩,
      hspec.2.2.1.trans hM0, hspec.2.2.2.trans hU0⟩
  · -- Kernel = Stab_G(ω) ∩ ker(Π̃)
    intro y
    constructor
    · rintro ⟨⟨hyG, lam, hpull⟩, hM1, hU1⟩
      have hconst : constMatrix2 (dpPullback2 y ω) = constMatrix2 ω := by
        rw [(h41.2.2.2 y ω hyG hω).1, hM1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
      have hlamA : (lam : F) • constMatrix2 ω = constMatrix2 ω := by
        have : constMatrix2 (fun i j α => (lam : F) * ω i j α) = (lam : F) • constMatrix2 ω := rfl
        rw [← this, ← hpull, hconst]
      have hlam1 : (lam : F) = 1 := by
        have hmul := congrArg (fun M => M * (constMatrix2 ω)⁻¹) hlamA
        simp only [Matrix.smul_mul, Matrix.mul_nonsing_inv _ hω.2.2.2] at hmul
        have h00 := congrFun (congrFun hmul ⟨0, by omega⟩) ⟨0, by omega⟩
        simpa using h00
      have hstrict : dpPullback2 y ω = ω := by
        rw [hpull]; funext i j α; simp [hlam1]
      exact ⟨⟨hyG, hstrict⟩, ⟨hyG, hM1, hU1⟩⟩
    · rintro ⟨⟨hyG, hstrict⟩, ⟨_, hM1, hU1⟩⟩
      exact ⟨⟨hyG, 1, by funext i j α; simp [hstrict]⟩, hM1, hU1⟩
  · -- Unipotence on gr_m(O(2r; n))
    intro y hy k f hf
    have hy_filt2 : ∀ i : Fin (2 * r), InFiltration 2 (y i - dpSeriesVar i) := by
      intro i α hα
      simp only [Pi.sub_apply]
      by_cases h0 : α = 0
      · subst h0
        have h1 := inMaxIdeal_iff.mp (hy.1.1 i).1
        have hne : (0 : Fin (2 * r) → ℕ) ≠ dpUnitVec i := fun h => by
          have := congrFun h i; simp [dpUnitVec] at this
        simp [h1, dpSeriesVar, dpSeriesMonomial, hne]
      · have hex : ∃ j : Fin (2 * r), α j ≠ 0 := by
          by_contra hall; push Not at hall; exact h0 (funext hall)
        obtain ⟨j, hj⟩ := hex
        have hαeq : α = dpUnitVec j := by
          have hsum_j : α j + ∑ l ∈ Finset.univ.erase j, α l < 2 := by
            simpa [dpTotalDeg, Finset.add_sum_erase _ _ (Finset.mem_univ j)] using hα
          funext l
          by_cases hlj : l = j
          · subst hlj; simp [dpUnitVec]; omega
          · have hl0 : α l = 0 := by
              have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _)
                (Finset.mem_erase.mpr ⟨hlj, Finset.mem_univ l⟩)
              omega
            simp [dpUnitVec, Function.update_of_ne hlj, hl0]
        subst hαeq
        have hlin : y i (dpUnitVec j) = if i = j then 1 else 0 := by
          have hji := congrFun (congrFun hy.2.1 j) i
          simpa [piTildeM, linearMatrix, Matrix.one_apply, eq_comm] using hji
        rw [hlin]
        by_cases hij : i = j
        · subst hij; simp [dpSeriesVar, dpSeriesMonomial]
        · have hne : dpUnitVec j ≠ dpUnitVec i := fun h => by
            have := congrFun h j; simp [dpUnitVec, Function.update_of_ne (Ne.symm hij)] at this
          simp [hij, dpSeriesVar, dpSeriesMonomial, hne]
    cases k with
    | zero =>
      intro α hα
      have h0 : α = 0 := by
        funext l
        have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
        simp only [dpTotalDeg] at hα; simp only [Pi.zero_apply]; omega
      subst h0
      have happly0 : dpApply y f 0 = f 0 := by
        simp only [dpApply, dpTotalDeg_zero]
        have hbox0 : dpBoxDeg (2 * r) 0 = {0} := by
          ext β; simp only [mem_dpBoxDeg, Finset.mem_singleton, Nat.le_zero]
          constructor
          · intro h; funext l
            have := Finset.single_le_sum (f := β) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
            simp only [dpTotalDeg] at h; simp only [Pi.zero_apply]; omega
          · rintro rfl; simp [dpTotalDeg]
        rw [hbox0, Finset.sum_singleton, dpProdDivPow_zero, dpSeriesOne]; simp
      simp [happly0]
    | succ k =>
      exact dpApply_sub_id_inFiltration le_rfl (Nat.succ_pos k) hy_filt2 hf
  · -- Kac-Skryabin bridge
    intro hKS φ hmem hadd hsmul hbrack hinv
    obtain ⟨y, yInv, hconf, hyInv, hc1, hc2, hconj⟩ :=
      hKS.surjective hp hp3 hr hn hω φ hmem hadd hsmul hbrack hinv
    exact ⟨y, hconf, hpart1 y hconf, yInv, hyInv, hc1, hc2, hconj⟩

/-- **Theorem 4.4 (Height-Block-Diagonal `F`-Point Section, `Π̃` Compatibility, and Separability Matrix Identities — Partial Formalization)**:
proof matching `Paper/Statements.lean` (abstract reductive-quotient isomorphism, `ker(Π̃) ≤ R_u` inclusion, and regular two-sided inverse are outside this formalized result). -/
theorem thm_4_4_reductive_bridge_proof
    {F : Type*} [Field F] {p m : ℕ} [CharP F p] (hp : Nat.Prime p) (hp3 : 3 < p)
    (n : Fin m → ℕ) (hn : ∀ i : Fin m, 0 < n i)
    (ω : Omega2 F m) (hω : IsFirstKindForm p n ω) :
    (∃ σ : Matrix (Fin m) (Fin m) F → Fˣ → (Fin m → DPSeries F m),
      (∀ (M : Matrix (Fin m) (Fin m) F) (lam : Fˣ),
        InHeightLevi n M →
        M * constMatrix2 ω * M.transpose = (lam : F) • constMatrix2 ω →
        leviFrob p n M * cohomMatrix2 p n ω * (leviFrob p n M).transpose = (lam : F) • cohomMatrix2 p n ω →
        InConformalAutStab p n ω (σ M lam) ∧
        dpPullback2 (σ M lam) ω = (fun i j α => (lam : F) * ω i j α) ∧
        piTildeM (σ M lam) = M ∧
        piTildeU p n (σ M lam) = leviFrob p n M) ∧
      σ 1 1 = dpIdMap m ∧
      (∀ (M₁ M₂ : Matrix (Fin m) (Fin m) F) (lam₁ lam₂ : Fˣ),
        InHeightLevi n M₁ → InHeightLevi n M₂ →
        M₁ * constMatrix2 ω * M₁.transpose = (lam₁ : F) • constMatrix2 ω →
        leviFrob p n M₁ * cohomMatrix2 p n ω * (leviFrob p n M₁).transpose = (lam₁ : F) • cohomMatrix2 p n ω →
        M₂ * constMatrix2 ω * M₂.transpose = (lam₂ : F) • constMatrix2 ω →
        leviFrob p n M₂ * cohomMatrix2 p n ω * (leviFrob p n M₂).transpose = (lam₂ : F) • cohomMatrix2 p n ω →
        piTildeM (dpComp (σ M₁ lam₁) (σ M₂ lam₂)) = piTildeM (σ (M₁ * M₂) (lam₁ * lam₂)) ∧
        piTildeU p n (dpComp (σ M₁ lam₁) (σ M₂ lam₂)) =
          piTildeU p n (σ (M₁ * M₂) (lam₁ * lam₂)))) ∧
    (∀ k : ℕ, 0 < k → ¬InSpLieAlg (1 : Matrix (Fin (k + k)) (Fin (k + k)) F)) ∧
    (let e : Matrix (Fin 2) (Fin 2) F := ![![0, 1], ![0, 0]]
     let f : Matrix (Fin 2) (Fin 2) F := ![![0, 0], ![1, 0]]
     e * f - f * e = ![![1, 0], ![0, -1]] ∧ e * f - f * e ≠ 0) := by
  have hp2 : 2 < p := by omega
  obtain ⟨lift, hlift_spec, hlift_id, _⟩ := (thm_4_2_moser_lift_proof hp hp2 n hn ω hω).2
  have hb6 := (lem_B_6_poly_coords_proof.{_, 0, 0, _} (F := F) hp hp2 n hn).2 F
  have hmap_id : ∀ M : Matrix (Fin m) (Fin m) F, M.map (algebraMap F F) = M := fun M => by ext i j; rfl
  have hω_id : omega2Map (algebraMap F F) ω = ω := by funext i j α; rfl
  let σ : Matrix (Fin m) (Fin m) F → Fˣ → (Fin m → DPSeries F m) :=
    fun M lam => dpComp (lift F (linearHeightLift n M) lam) (linearHeightLift n M)
  have hσ_spec : ∀ (M : Matrix (Fin m) (Fin m) F) (lam : Fˣ),
      InHeightLevi n M →
      M * constMatrix2 ω * M.transpose = (lam : F) • constMatrix2 ω →
      leviFrob p n M * cohomMatrix2 p n ω * (leviFrob p n M).transpose = (lam : F) • cohomMatrix2 p n ω →
      InConformalAutStab p n ω (σ M lam) ∧
      dpPullback2 (σ M lam) ω = (fun i j α => (lam : F) * ω i j α) ∧
      piTildeM (σ M lam) = M ∧
      piTildeU p n (σ M lam) = leviFrob p n M := by
    intro M lam hLevi hM hU
    obtain ⟨hy0G, hM0, hU0⟩ := hb6 M hLevi
    have hspec := hlift_spec F (linearHeightLift n M) lam hy0G
      (by simpa [hmap_id, hM0] using hM) (by simpa [hmap_id, hU0] using hU)
    rw [hω_id] at hspec
    exact ⟨⟨inDPAutGroup_comp hspec.1.1 hy0G, lam, hspec.2.1⟩,
      hspec.2.1, hspec.2.2.1.trans hM0, hspec.2.2.2.trans hU0⟩
  have hlevi_mul : ∀ M₁ M₂ : Matrix (Fin m) (Fin m) F,
      InHeightLevi n M₁ → InHeightLevi n M₂ →
      InHeightLevi n (M₁ * M₂) ∧ leviFrob p n M₁ * leviFrob p n M₂ = leviFrob p n (M₁ * M₂) := by
    intro M₁ M₂ h1 h2
    refine ⟨⟨by rw [Matrix.det_mul]; exact h1.1.mul h2.1, fun i j hne => ?_⟩, ?_⟩
    · simp only [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hkj : n j = n k
      · have hki : n k ≠ n i := by omega
        rw [h2.2 i k hki, mul_zero]
      · rw [h1.2 k j hkj, zero_mul]
    · ext j i
      simp only [Matrix.mul_apply, leviFrob]
      by_cases hji : n j = n i
      · simp only [hji, ↓reduceIte]
        have hFrob : ∀ (k : ℕ) (s : Finset (Fin m)) (g : Fin m → F),
            (∑ x ∈ s, g x) ^ (p ^ k) = ∑ x ∈ s, (g x) ^ (p ^ k) := fun k s g =>
          map_sum (frobPowHom F p k hp) g s
        rw [hFrob (n i) Finset.univ (fun k => M₁ j k * M₂ k i)]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hki : n k = n i
        · have hjk : n j = n k := hji.trans hki.symm
          simp only [hki, ↓reduceIte, mul_pow]
        · have hjk : n j ≠ n k := fun h => hki (h.symm.trans hji)
          simp only [hki, ↓reduceIte, mul_zero, h2.2 i k hki, zero_pow (pow_ne_zero _ hp.ne_zero)]
      · simp only [hji, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hki : n k = n i
        · have hjk : n j ≠ n k := fun h => hji (h.trans hki)
          simp [hjk]
        · simp [hki]
  refine ⟨⟨σ, hσ_spec, ?_, ?_⟩, ?_, ?_⟩
  · -- σ 1 1 = dpIdMap m
    have hlin1 : linearHeightLift n (1 : Matrix (Fin m) (Fin m) F) = dpIdMap m := by
      funext i α
      simp only [linearHeightLift, dpIdMap, dpSeriesVar, dpSeriesMonomial, Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; split_ifs <;> simp
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [σ, hlin1, hlift_id F, dpComp_id_left (dpIdMap m)]
  · -- Homomorphism modulo ker(Π̃)
    intro M₁ M₂ lam₁ lam₂ h1 h2 hM1 hU1 hM2 hU2
    have ⟨h12_levi, h12_frob⟩ := hlevi_mul M₁ M₂ h1 h2
    have hM12 : (M₁ * M₂) * constMatrix2 ω * (M₁ * M₂).transpose = ((lam₁ * lam₂ : Fˣ) : F) • constMatrix2 ω := by
      calc (M₁ * M₂) * constMatrix2 ω * (M₁ * M₂).transpose
          = M₁ * (M₂ * constMatrix2 ω * M₂.transpose) * M₁.transpose := by
            rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = M₁ * ((lam₂ : F) • constMatrix2 ω) * M₁.transpose := by rw [hM2]
        _ = (lam₂ : F) • (M₁ * constMatrix2 ω * M₁.transpose) := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = ((lam₁ * lam₂ : Fˣ) : F) • constMatrix2 ω := by
            rw [hM1, smul_smul, Units.val_mul, mul_comm (lam₂ : F)]
    have hU12 : leviFrob p n (M₁ * M₂) * cohomMatrix2 p n ω * (leviFrob p n (M₁ * M₂)).transpose =
        ((lam₁ * lam₂ : Fˣ) : F) • cohomMatrix2 p n ω := by
      calc leviFrob p n (M₁ * M₂) * cohomMatrix2 p n ω * (leviFrob p n (M₁ * M₂)).transpose
          = leviFrob p n M₁ * (leviFrob p n M₂ * cohomMatrix2 p n ω * (leviFrob p n M₂).transpose) *
              (leviFrob p n M₁).transpose := by
            rw [← h12_frob, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
        _ = leviFrob p n M₁ * ((lam₂ : F) • cohomMatrix2 p n ω) * (leviFrob p n M₁).transpose := by rw [hU2]
        _ = (lam₂ : F) • (leviFrob p n M₁ * cohomMatrix2 p n ω * (leviFrob p n M₁).transpose) := by
            rw [Matrix.mul_smul, Matrix.smul_mul]
        _ = ((lam₁ * lam₂ : Fˣ) : F) • cohomMatrix2 p n ω := by
            rw [hU1, smul_smul, Units.val_mul, mul_comm (lam₂ : F)]
    have hs1 := hσ_spec M₁ lam₁ h1 hM1 hU1
    have hs2 := hσ_spec M₂ lam₂ h2 hM2 hU2
    have hs12 := hσ_spec (M₁ * M₂) (lam₁ * lam₂) h12_levi hM12 hU12
    refine ⟨?_, ?_⟩
    · rw [piTildeM_comp (fun i => (hs1.1.1.1 i).1) (fun i => (hs2.1.1.1 i).1),
          hs1.2.2.1, hs2.2.2.1, hs12.2.2.1]
    · rw [piTildeU_comp_alg (F := F) hp hp2 hn hs1.1.1 hs2.1.1,
          hs1.2.2.2, hs2.2.2.2, hs12.2.2.2, h12_frob]
  · -- I_{2k} ∉ sp_{2k}(F) for p > 3
    intro k hk hsp
    unfold InSpLieAlg at hsp
    rw [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at hsp
    have h0k := congrFun (congrFun hsp ⟨0, by omega⟩) ⟨k, by omega⟩
    simp only [Matrix.add_apply, Matrix.zero_apply, stdSympJ, hk, ↓reduceIte, add_zero] at h0k
    have h20 : (2 : F) = 0 := by linear_combination h0k
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h20)
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  · -- [e, f] = diag(1, -1) ≠ 0
    intro e f
    have hcomm : e * f - f * e = ![![1, 0], ![0, -1]] := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> (dsimp [e, f]; simp)
    refine ⟨hcomm, ?_⟩
    rw [hcomm]
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp at h00

/-- **Theorem 1.3 (Introduction Summary: Moser-Lift Family and Compatible `F`-Point Section — Partial Formalization)**:
proof matching `Paper/Statements.lean` (see `thm_4_2_moser_lift` for base change and `thm_4_4_reductive_bridge` for `σ 1 1 = dpIdMap m` and the two separability matrix identities). -/
theorem thm_1_3_moser_intro_proof
    {F : Type u} [Field F] {p m : ℕ} [CharP F p] (hp : Nat.Prime p) (hp3 : 3 < p)
    (n : Fin m → ℕ) (hn : ∀ i : Fin m, 0 < n i)
    (ω : Omega2 F m) (hω : IsFirstKindForm p n ω) :
    (∃ (lift : ∀ (R : Type u) [CommRing R] [Algebra F R],
          (Fin m → DPSeries R m) → Rˣ → (Fin m → DPSeries R m)),
      (∀ (R : Type u) [CommRing R] [Algebra F R]
         (y0 : Fin m → DPSeries R m) (lam : Rˣ),
        InDPAutGroup p n y0 →
        piTildeM y0 * (constMatrix2 ω).map (algebraMap F R) * (piTildeM y0).transpose =
          (lam : R) • (constMatrix2 ω).map (algebraMap F R) →
        piTildeU p n y0 * (cohomMatrix2 p n ω).map (algebraMap F R) * (piTildeU p n y0).transpose =
          (lam : R) • (cohomMatrix2 p n ω).map (algebraMap F R) →
        let phi := lift R y0 lam
        let sig := dpComp phi y0
        InKerPiTilde p n phi ∧
        dpPullback2 sig (omega2Map (algebraMap F R) ω) =
          (fun i j α => (lam : R) * (omega2Map (algebraMap F R) ω) i j α) ∧
        piTildeM sig = piTildeM y0 ∧
        piTildeU p n sig = piTildeU p n y0) ∧
      (∀ (R : Type u) [CommRing R] [Algebra F R], lift R (dpIdMap m) 1 = dpIdMap m)) ∧
    (∃ σ : Matrix (Fin m) (Fin m) F → Fˣ → (Fin m → DPSeries F m),
      (∀ (M : Matrix (Fin m) (Fin m) F) (lam : Fˣ),
        InHeightLevi n M →
        M * constMatrix2 ω * M.transpose = (lam : F) • constMatrix2 ω →
        leviFrob p n M * cohomMatrix2 p n ω * (leviFrob p n M).transpose = (lam : F) • cohomMatrix2 p n ω →
        InConformalAutStab p n ω (σ M lam) ∧
        piTildeM (σ M lam) = M ∧
        piTildeU p n (σ M lam) = leviFrob p n M) ∧
      (∀ (M₁ M₂ : Matrix (Fin m) (Fin m) F) (lam₁ lam₂ : Fˣ),
        InHeightLevi n M₁ → InHeightLevi n M₂ →
        M₁ * constMatrix2 ω * M₁.transpose = (lam₁ : F) • constMatrix2 ω →
        leviFrob p n M₁ * cohomMatrix2 p n ω * (leviFrob p n M₁).transpose = (lam₁ : F) • cohomMatrix2 p n ω →
        M₂ * constMatrix2 ω * M₂.transpose = (lam₂ : F) • constMatrix2 ω →
        leviFrob p n M₂ * cohomMatrix2 p n ω * (leviFrob p n M₂).transpose = (lam₂ : F) • cohomMatrix2 p n ω →
        piTildeM (dpComp (σ M₁ lam₁) (σ M₂ lam₂)) = piTildeM (σ (M₁ * M₂) (lam₁ * lam₂)) ∧
        piTildeU p n (dpComp (σ M₁ lam₁) (σ M₂ lam₂)) =
          piTildeU p n (σ (M₁ * M₂) (lam₁ * lam₂)))) := by
  have hp2 : 2 < p := by omega
  obtain ⟨lift, hlift_spec, hlift_id, _⟩ := (thm_4_2_moser_lift_proof hp hp2 n hn ω hω).2
  obtain ⟨σ, hσ_spec, _, hσ_hom⟩ := (thm_4_4_reductive_bridge_proof hp hp3 n hn ω hω).1
  exact ⟨⟨lift, hlift_spec, hlift_id⟩,
    ⟨σ, fun M lam hL hM hU =>
      let h := hσ_spec M lam hL hM hU
      ⟨h.1, h.2.2.1, h.2.2.2⟩, hσ_hom⟩⟩

end PremetStrade

end
