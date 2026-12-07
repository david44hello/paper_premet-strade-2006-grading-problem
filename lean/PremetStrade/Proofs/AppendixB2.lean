/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import PremetStrade.Proofs.AppendixB1

@[expose] public section

namespace PremetStrade

/-!
# Appendix B (Part 2): Divided-Power de Rham Cohomology (`lem_B_3`) and Power-Killing (`lem_B_4`)

Both constructions are completely explicit and hold over any commutative ring `R`,
making them directly functorial under arbitrary ring homomorphisms `φ : R →+* S`
for the Parametric Regular Moser Lift (Theorem 4.2(B)).
-/

/-! ### Part 1: Truncated Variable-by-Variable Integration and Künneth Lemma B.3 -/

/-- Truncated partial integration along variable `k` in `O(m; n)`. -/
def dpIntVar {R : Type*} [Zero R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (k : Fin m) (f : DPSeries R m) : DPSeries R m :=
  fun α => if 0 < α k ∧ α k < p ^ (n k) then f (Function.update α k (α k - 1)) else 0

/-- Projection onto the top `k`-slice `α k = p^{n_k} - 1`. -/
def dpTopSlice {R : Type*} [Zero R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (k : Fin m) (f : DPSeries R m) : DPSeries R m :=
  fun α => if α k = p ^ (n k) - 1 then f α else 0

lemma dpIntVar_zero {R : Type*} [Zero R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ) (k : Fin m) :
    dpIntVar (R := R) p n k 0 = 0 := by
  funext α; simp [dpIntVar]

lemma dpIntVar_add {R : Type*} [AddCommGroup R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (k : Fin m) (f g : DPSeries R m) :
    dpIntVar p n k (f + g) = dpIntVar p n k f + dpIntVar p n k g := by
  funext α; simp [dpIntVar]; split_ifs <;> simp

lemma dpIntVar_smul {R : Type*} [CommRing R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (k : Fin m) (c : R) (f : DPSeries R m) :
    dpIntVar p n k (fun α => c * f α) = fun α => c * dpIntVar p n k f α := by
  funext α; simp [dpIntVar]

lemma dpIntVar_map {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (φ : R →+* S) (p : ℕ) {m : ℕ} (n : Fin m → ℕ) (k : Fin m) (f : DPSeries R m) :
    dpSeriesMap φ (dpIntVar p n k f) = dpIntVar p n k (dpSeriesMap φ f) := by
  funext α
  by_cases h : 0 < α k ∧ α k < p ^ (n k)
  · simp [dpSeriesMap, dpIntVar, h]
  · simp [dpSeriesMap, dpIntVar, h]

lemma dpIntVar_isTruncated {R : Type*} [Zero R] {p m : ℕ} {n : Fin m → ℕ}
    (k : Fin m) {f : DPSeries R m} (hf : IsTruncated p n f) :
    IsTruncated p n (dpIntVar p n k f) := by
  intro α hα i
  simp only [dpIntVar, ne_eq, ite_eq_right_iff, not_forall] at hα
  obtain ⟨⟨_, hlt⟩, hne⟩ := hα
  by_cases hik : i = k
  · subst hik; exact hlt
  · have htr := hf (Function.update α k (α k - 1)) hne i
    simpa [Function.update_of_ne hik] using htr

lemma dpPartial_dpIntVar_ne {R : Type*} [Zero R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    {j k : Fin m} (hjk : j ≠ k) (f : DPSeries R m) :
    dpPartial j (dpIntVar p n k f) = dpIntVar p n k (dpPartial j f) := by
  funext α
  simp only [dpPartial, dpIntVar, Function.update_of_ne hjk.symm]
  split_ifs with h
  · congr 1
    rw [Function.update_of_ne hjk]
    exact Function.update_comm hjk _ _ _
  · rfl

lemma dpPartial_dpIntVar_self {R : Type*} [AddCommGroup R] {p m : ℕ} {n : Fin m → ℕ}
    (hp : 1 ≤ p) (k : Fin m) {f : DPSeries R m} (hf : IsTruncated p n f) :
    f - dpPartial k (dpIntVar p n k f) = dpTopSlice p n k f := by
  funext α
  have hpos : 0 < p ^ (n k) := Nat.pow_pos hp
  have hupd : Function.update (Function.update α k (α k + 1)) k (α k + 1 - 1) = α := by
    rw [Nat.add_sub_cancel, Function.update_idem, Function.update_eq_self]
  simp only [Pi.sub_apply, dpPartial, dpIntVar, dpTopSlice, Function.update_self,
    Nat.zero_lt_succ, true_and, hupd]
  by_cases hlt : α k + 1 < p ^ (n k)
  · have hne : α k ≠ p ^ (n k) - 1 := by omega
    rw [ite_eq_left hlt, ite_eq_right hne, sub_self]
  · by_cases heq : α k = p ^ (n k) - 1
    · rw [ite_eq_right hlt, ite_eq_left heq, sub_zero]
    · have hge : p ^ (n k) ≤ α k := by omega
      have hzero : f α = 0 := by
        by_contra hne
        exact absurd (hf α hne k) (not_lt.mpr hge)
      rw [ite_eq_right hlt, ite_eq_right heq, hzero, sub_zero]

lemma dpIntVar_isHomogeneous {R : Type*} [Zero R] {p m d : ℕ} {n : Fin m → ℕ}
    (k : Fin m) {f : DPSeries R m} (hf : IsHomogeneous d f) :
    IsHomogeneous (d + 1) (dpIntVar p n k f) := by
  intro α hα
  simp only [dpIntVar, ne_eq, ite_eq_right_iff, not_forall] at hα
  obtain ⟨⟨hpos, _⟩, hne⟩ := hα
  have hdeg := hf (Function.update α k (α k - 1)) hne
  have hsum : dpTotalDeg (Function.update α k (α k - 1)) + 1 = dpTotalDeg α := by
    simp only [dpTotalDeg]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← Finset.add_sum_erase _ α (Finset.mem_univ k)]
    have hrest : ∑ i ∈ Finset.univ.erase k, Function.update α k (α k - 1) i =
        ∑ i ∈ Finset.univ.erase k, α i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
    rw [Function.update_self, hrest]
    omega
  omega

lemma extD0_isTruncated {R : Type*} [Zero R] {p m : ℕ} {n : Fin m → ℕ}
    {f : DPSeries R m} (hf : IsTruncated p n f) :
    IsTruncated1 p n (extD0 f) :=
  fun j => dpPartial_isTruncated j hf

lemma extD1_isTruncated {R : Type*} [CommRing R] {p m : ℕ} {n : Fin m → ℕ}
    {η : Omega1 R m} (hη : IsTruncated1 p n η) :
    IsTruncated2 p n (extD1 η) := by
  intro i j α hα
  by_contra hnot
  have h1 : dpPartial i (η j) α = 0 := by
    by_contra hne; exact hnot (dpPartial_isTruncated i (hη j) α hne)
  have h2 : dpPartial j (η i) α = 0 := by
    by_contra hne; exact hnot (dpPartial_isTruncated j (hη i) α hne)
  exact hα (by simp [extD1, h1, h2])

lemma extD0_isHomogeneous {R : Type*} [Zero R] {m d : ℕ}
    {f : DPSeries R m} (hf : IsHomogeneous (d + 1) f) :
    IsHomogeneous1 d (extD0 f) :=
  fun j => dpPartial_isHomogeneous j hf

lemma extD1_isHomogeneous {R : Type*} [CommRing R] {m d : ℕ}
    {η : Omega1 R m} (hη : IsHomogeneous1 (d + 1) η) :
    IsHomogeneous2 d (extD1 η) := by
  intro i j α hα
  by_cases h1 : dpPartial i (η j) α = 0
  · have h2 : dpPartial j (η i) α ≠ 0 := fun hz => hα (by simp [extD1, h1, hz])
    exact dpPartial_isHomogeneous j (hη i) α h2
  · exact dpPartial_isHomogeneous i (hη j) α h1

lemma cohomGen1_isTruncated {R : Type*} [CommRing R] {p m : ℕ} {n : Fin m → ℕ}
    (hp : 1 ≤ p) (i : Fin m) :
    IsTruncated1 p n (cohomGen1 (F := R) p n i) := by
  intro j α hα
  simp only [cohomGen1] at hα
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte, dpSeriesMonomial, ne_eq, ite_eq_right_iff, not_forall] at hα
    obtain ⟨rfl, _⟩ := hα
    intro l
    by_cases hlj : l = j
    · subst hlj
      simp only [dpPureVec, Function.update_self]
      exact Nat.sub_lt (Nat.pow_pos hp) Nat.one_pos
    · simp only [dpPureVec, Function.update_of_ne hlj, Pi.zero_apply]
      exact Nat.pow_pos hp
  · simp [hji] at hα

lemma cohomGen1_isClosed1 {R : Type*} [CommRing R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (i : Fin m) :
    IsClosed1 (cohomGen1 (F := R) p n i) := by
  funext a b α
  simp only [extD1, Pi.zero_apply, Pi.sub_apply, dpPartial, cohomGen1]
  by_cases hbi : b = i <;> by_cases hai : a = i
  · subst hbi; subst hai; simp
  · subst hbi
    simp only [↓reduceIte, hai, dpSeriesMonomial, Pi.zero_apply, sub_zero]
    have hne : Function.update α a (α a + 1) ≠ dpPureVec b (p ^ (n b) - 1) := by
      intro heq
      have := congrFun heq a
      simp [dpPureVec, Function.update_of_ne hai] at this
    simp [hne]
  · subst hai
    simp only [↓reduceIte, hbi, dpSeriesMonomial, Pi.zero_apply, zero_sub]
    have hne : Function.update α b (α b + 1) ≠ dpPureVec a (p ^ (n a) - 1) := by
      intro heq
      have := congrFun heq b
      simp [dpPureVec, Function.update_of_ne hbi] at this
    simp [hne]
  · simp [hbi, hai]

lemma cohomVec1_extD0 {R : Type*} [Zero R] {p m : ℕ} {n : Fin m → ℕ}
    (hp : 1 ≤ p) {f : DPSeries R m} (hf : IsTruncated p n f) :
    cohomVec1 p n (extD0 f) = 0 := by
  funext i
  simp only [cohomVec1, extD0, dpPartial, Pi.zero_apply]
  by_contra hne
  have htr := hf _ hne i
  have hpos : 1 ≤ p ^ (n i) := Nat.one_le_pow _ _ hp
  simp only [Function.update_self, dpPureVec] at htr
  omega

lemma cohomVec1_sub {R : Type*} [CommRing R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (η₁ η₂ : Omega1 R m) :
    cohomVec1 p n (η₁ - η₂) = cohomVec1 p n η₁ - cohomVec1 p n η₂ := by
  funext i; rfl

lemma cohomVec1_add {R : Type*} [CommRing R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (η₁ η₂ : Omega1 R m) :
    cohomVec1 p n (η₁ + η₂) = cohomVec1 p n η₁ + cohomVec1 p n η₂ := by
  funext i; rfl

lemma cohomMatrix2_extD1 {R : Type*} [CommRing R] {p m : ℕ} {n : Fin m → ℕ}
    (hp : 1 ≤ p) {η : Omega1 R m} (hη : IsTruncated1 p n η) :
    cohomMatrix2 p n (extD1 η) = 0 := by
  ext i j
  simp only [cohomMatrix2, Matrix.zero_apply]
  split_ifs with hij
  · rfl
  · let γ := Function.update (dpPureVec i (p ^ (n i) - 1)) j (p ^ (n j) - 1)
    change dpPartial i (η j) γ - dpPartial j (η i) γ = 0
    have hpos_i : 1 ≤ p ^ (n i) := Nat.one_le_pow _ _ hp
    have hpos_j : 1 ≤ p ^ (n j) := Nat.one_le_pow _ _ hp
    have h1 : dpPartial i (η j) γ = 0 := by
      by_contra hne
      have htr := hη j _ hne i
      simp only [Function.update_self, γ, Function.update_of_ne hij, dpPureVec] at htr
      omega
    have h2 : dpPartial j (η i) γ = 0 := by
      by_contra hne
      have htr := hη i _ hne j
      simp only [Function.update_self, γ] at htr
      omega
    rw [h1, h2, sub_self]

/-- `H^0` over any commutative ring `R` (no truncation even required). -/
lemma kunneth_H0 {R : Type*} [Zero R] {m : ℕ} (f : DPSeries R m) :
    extD0 f = 0 ↔ ∃ c : R, f = fun α => if α = 0 then c else 0 := by
  constructor
  · intro h
    refine ⟨f 0, ?_⟩
    funext α
    by_cases hα : α = 0
    · simp [hα]
    · simp only [hα, ↓reduceIte]
      have hex : ∃ j : Fin m, α j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hα (funext hall)
      obtain ⟨j, hj⟩ := hex
      have h0 : dpPartial j f (Function.update α j (α j - 1)) = 0 := by
        have := congrFun (congrFun h j) (Function.update α j (α j - 1))
        simpa [extD0] using this
      simp only [dpPartial, Function.update_self, Function.update_idem] at h0
      have heq : Function.update α j (α j - 1 + 1) = α := by
        funext l
        by_cases hlj : l = j
        · subst hlj; simp [Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)]
        · simp [Function.update_of_ne hlj]
      rwa [heq] at h0
  · rintro ⟨c, rfl⟩
    funext j α
    simp only [extD0, dpPartial, Pi.zero_apply]
    have hne : Function.update α j (α j + 1) ≠ 0 := by
      intro heq
      have := congrFun heq j
      simp at this
    simp [hne]

/-- Support predicate: `1`-form `η` has zero components `< k` and no dependence on variables `< k`. -/
def NoDepsBelow1 {R : Type*} [Zero R] {m : ℕ} (k : ℕ) (η : Omega1 R m) : Prop :=
  (∀ j : Fin m, j.val < k → η j = 0) ∧
  (∀ j : Fin m, ∀ α, η j α ≠ 0 → ∀ i : Fin m, i.val < k → α i = 0)

/-- Constructive exact primitive for a closed truncated `1`-form with `cohomVec1 = 0`,
eliminating variables `k, k+1, ..., m-1` recursively. -/
def prim1From {R : Type*} [CommRing R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ) :
    (rem : ℕ) → Omega1 R m → DPSeries R m
  | 0, _ => 0
  | rem + 1, η =>
      if h : m - (rem + 1) < m then
        let i₀ : Fin m := ⟨m - (rem + 1), h⟩
        let g := dpIntVar p n i₀ (η i₀)
        g + prim1From p n rem (η - extD0 g)
      else 0

lemma prim1From_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : ℕ) {m : ℕ} (n : Fin m → ℕ) :
    ∀ (rem : ℕ) (η : Omega1 R m),
      dpSeriesMap φ (prim1From p n rem η) = prim1From p n rem (omega1Map φ η)
  | 0, _ => by funext α; simp [prim1From, dpSeriesMap]
  | rem + 1, η => by
      simp only [prim1From]
      split_ifs with h
      · have hadd : ∀ f g : DPSeries R m,
            dpSeriesMap φ (f + g) = dpSeriesMap φ f + dpSeriesMap φ g := fun f g => by
          funext α; simp [dpSeriesMap]
        have hsub : ∀ η₁ η₂ : Omega1 R m,
            omega1Map φ (η₁ - η₂) = omega1Map φ η₁ - omega1Map φ η₂ := fun η₁ η₂ => by
          funext j α; simp [omega1Map, dpSeriesMap]
        have hextd : ∀ f : DPSeries R m,
            omega1Map φ (extD0 f) = extD0 (dpSeriesMap φ f) := fun f => by
          funext j α; rfl
        rw [hadd, dpIntVar_map, prim1From_map φ p n rem, hsub, hextd, dpIntVar_map]
        rfl
      · funext α; simp [dpSeriesMap]

lemma prim1From_zero {R : Type*} [CommRing R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ) :
    ∀ (rem : ℕ), prim1From (R := R) p n rem 0 = 0
  | 0 => rfl
  | rem + 1 => by
      simp only [prim1From]
      split_ifs with h
      · have h0 : dpIntVar (R := R) p n ⟨m - (rem + 1), h⟩ 0 = 0 := dpIntVar_zero p n _
        have h1 : extD0 (0 : DPSeries R m) = 0 := by funext j α; rfl
        simp [h0, h1, prim1From_zero p n rem]
      · rfl

lemma prim1From_add {R : Type*} [CommRing R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ) :
    ∀ (rem : ℕ) (η₁ η₂ : Omega1 R m),
      prim1From p n rem (η₁ + η₂) = prim1From p n rem η₁ + prim1From p n rem η₂
  | 0, _, _ => by simp [prim1From]
  | rem + 1, η₁, η₂ => by
      simp only [prim1From]
      split_ifs with h
      · have h1 : dpIntVar p n ⟨m - (rem + 1), h⟩ ((η₁ + η₂) ⟨m - (rem + 1), h⟩) =
            dpIntVar p n ⟨m - (rem + 1), h⟩ (η₁ ⟨m - (rem + 1), h⟩) +
            dpIntVar p n ⟨m - (rem + 1), h⟩ (η₂ ⟨m - (rem + 1), h⟩) :=
          dpIntVar_add p n _ _ _
        have h2 : extD0 (dpIntVar p n ⟨m - (rem + 1), h⟩ (η₁ ⟨m - (rem + 1), h⟩) +
            dpIntVar p n ⟨m - (rem + 1), h⟩ (η₂ ⟨m - (rem + 1), h⟩)) =
            extD0 (dpIntVar p n ⟨m - (rem + 1), h⟩ (η₁ ⟨m - (rem + 1), h⟩)) +
            extD0 (dpIntVar p n ⟨m - (rem + 1), h⟩ (η₂ ⟨m - (rem + 1), h⟩)) := by
          funext j α; rfl
        rw [h1, h2]
        have h3 : η₁ + η₂ - (extD0 (dpIntVar p n ⟨m - (rem + 1), h⟩ (η₁ ⟨m - (rem + 1), h⟩)) +
            extD0 (dpIntVar p n ⟨m - (rem + 1), h⟩ (η₂ ⟨m - (rem + 1), h⟩))) =
            (η₁ - extD0 (dpIntVar p n ⟨m - (rem + 1), h⟩ (η₁ ⟨m - (rem + 1), h⟩))) +
            (η₂ - extD0 (dpIntVar p n ⟨m - (rem + 1), h⟩ (η₂ ⟨m - (rem + 1), h⟩))) := by
          abel
        rw [h3, prim1From_add p n rem]
        abel
      · simp

lemma prim1From_isHomogeneous {R : Type*} [CommRing R] {p m : ℕ} {n : Fin m → ℕ} :
    ∀ (rem d : ℕ) (η : Omega1 R m),
      IsHomogeneous1 d η → IsHomogeneous (d + 1) (prim1From p n rem η)
  | 0, _, _, _ => fun _ h => absurd rfl h
  | rem + 1, d, η, hhom => by
      simp only [prim1From]
      split_ifs with h
      · let i₀ : Fin m := ⟨m - (rem + 1), h⟩
        let g := dpIntVar p n i₀ (η i₀)
        have hghom : IsHomogeneous (d + 1) g := dpIntVar_isHomogeneous i₀ (hhom i₀)
        have hsub : IsHomogeneous1 d (η - extD0 g) := by
          intro j α hα
          by_cases h1 : η j α = 0
          · have h2 : extD0 g j α ≠ 0 := fun hz => hα (by simp [h1, hz])
            exact extD0_isHomogeneous hghom j α h2
          · exact hhom j α h1
        have hrec := prim1From_isHomogeneous (p := p) (n := n) rem d (η - extD0 g) hsub
        intro α hα
        by_cases h1 : g α = 0
        · have h2 : prim1From p n rem (η - extD0 g) α ≠ 0 :=
            fun hz => hα (by simp [g, i₀, h1, hz])
          exact hrec α h2
        · exact hghom α h1
      · exact fun _ h => absurd rfl h

lemma prim1From_spec {R : Type*} [CommRing R] {p m : ℕ} {n : Fin m → ℕ}
    (hp : 1 ≤ p) :
    ∀ (rem : ℕ) (_hrem : rem ≤ m) (η : Omega1 R m),
      IsTruncated1 p n η → IsClosed1 η → cohomVec1 p n η = 0 →
      NoDepsBelow1 (m - rem) η →
      IsTruncated p n (prim1From p n rem η) ∧ extD0 (prim1From p n rem η) = η
  | 0, _, η, _, _, _, hnd => by
      simp only [Nat.sub_zero] at hnd
      have hη0 : η = 0 := by
        funext j; exact hnd.1 j j.isLt
      subst hη0
      refine ⟨fun α h => absurd rfl h, ?_⟩
      funext j α; rfl
  | rem + 1, hrem, η, htr, hcl, hcoh, hnd => by
      have hk : m - (rem + 1) < m := by omega
      let i₀ : Fin m := ⟨m - (rem + 1), hk⟩
      let g : DPSeries R m := dpIntVar p n i₀ (η i₀)
      let η' : Omega1 R m := η - extD0 g
      have hgtr : IsTruncated p n g := dpIntVar_isTruncated i₀ (htr i₀)
      have hη'tr : IsTruncated1 p n η' := by
        intro j α hα
        by_contra hnot
        have h1 : η j α = 0 := by by_contra hne; exact hnot (htr j α hne)
        have h2 : extD0 g j α = 0 := by by_contra hne; exact hnot (extD0_isTruncated hgtr j α hne)
        exact hα (by simp [η', h1, h2])
      have hη'cl : IsClosed1 η' := by
        funext a b α
        have hcl_ab : dpPartial a (η b) α - dpPartial b (η a) α = 0 :=
          congrFun (congrFun (congrFun hcl a) b) α
        have hd0 : dpPartial a (extD0 g b) α - dpPartial b (extD0 g a) α = 0 :=
          congrFun (congrFun (congrFun (extD1_extD0 g) a) b) α
        simp only [extD1, η', Pi.sub_apply, dpPartial, Pi.zero_apply] at hcl_ab hd0 ⊢
        linear_combination hcl_ab - hd0
      have hη'coh : cohomVec1 p n η' = 0 := by
        rw [cohomVec1_sub, hcoh, cohomVec1_extD0 hp hgtr, sub_self]
      have hg_nodeps : ∀ α, g α ≠ 0 → ∀ i : Fin m, i.val < m - (rem + 1) → α i = 0 := by
        intro α hα i hi
        simp only [g, dpIntVar, ne_eq, ite_eq_right_iff, not_forall] at hα
        obtain ⟨_, hne⟩ := hα
        have hii₀ : i ≠ i₀ := fun heq => by
          have : i.val = m - (rem + 1) := congrArg Fin.val heq
          omega
        have := hnd.2 i₀ _ hne i hi
        simpa [Function.update_of_ne hii₀] using this
      have hη'i₀ : η' i₀ = 0 := by
        have htop : η' i₀ = dpTopSlice p n i₀ (η i₀) :=
          dpPartial_dpIntVar_self hp i₀ (htr i₀)
        rw [htop]
        funext α
        simp only [dpTopSlice, Pi.zero_apply]
        split_ifs with hαi₀
        · by_cases hall : ∀ j : Fin m, j ≠ i₀ → α j = 0
          · have hαeq : α = dpPureVec i₀ (p ^ (n i₀) - 1) := by
              funext j
              by_cases hji : j = i₀
              · subst hji; simp [dpPureVec, hαi₀]
              · simp [dpPureVec, Function.update_of_ne hji, hall j hji]
            rw [hαeq]
            exact congrFun hcoh i₀
          · push Not at hall
            obtain ⟨j, hji, hjpos⟩ := hall
            let β := Function.update α j (α j - 1)
            have hαβ : Function.update β j (β j + 1) = α := by
              funext l
              by_cases hlj : l = j
              · subst hlj
                simp [β, Nat.sub_add_cancel (Nat.pos_of_ne_zero hjpos)]
              · simp [β, Function.update_of_ne hlj]
            have hcl_eq : dpPartial j (η i₀) β = dpPartial i₀ (η j) β := by
              have h0 := congrFun (congrFun (congrFun hcl j) i₀) β
              simp only [extD1, Pi.sub_apply, Pi.zero_apply] at h0
              exact sub_eq_zero.mp h0
            have h1 : η i₀ α = dpPartial j (η i₀) β := by
              simp [dpPartial, hαβ]
            rw [h1, hcl_eq]
            simp only [dpPartial]
            by_contra hne
            have htrj := htr j _ hne i₀
            have hpos : 1 ≤ p ^ (n i₀) := Nat.one_le_pow _ _ hp
            simp only [Function.update_self, β, Function.update_of_ne hji.symm, hαi₀] at htrj
            omega
        · rfl
      have hη'nd : NoDepsBelow1 (m - rem) η' := by
        have hmrem : m - rem = m - (rem + 1) + 1 := by omega
        rw [hmrem]
        constructor
        · intro j hj
          by_cases hjeq : j = i₀
          · subst hjeq; exact hη'i₀
          · have hjlt : j.val < m - (rem + 1) := by
              have : j.val ≠ m - (rem + 1) := fun h => hjeq (Fin.ext h)
              omega
            funext α
            simp only [η', Pi.sub_apply, extD0, dpPartial, Pi.zero_apply]
            have h1 : η j α = 0 := congrFun (hnd.1 j hjlt) α
            have h2 : g (Function.update α j (α j + 1)) = 0 := by
              by_contra hne
              have := hg_nodeps _ hne j hjlt
              simp at this
            simp [h1, h2]
        · intro j α hα i hi
          by_cases hieq : i = i₀
          · subst hieq
            by_contra hpos
            let β := Function.update α i₀ (α i₀ - 1)
            have hαβ : Function.update β i₀ (β i₀ + 1) = α := by
              funext l
              by_cases hl : l = i₀
              · subst hl; simp [β, Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos)]
              · simp [β, Function.update_of_ne hl]
            have hcl_eq : dpPartial i₀ (η' j) β = dpPartial j (η' i₀) β := by
              have h0 := congrFun (congrFun (congrFun hη'cl i₀) j) β
              simp only [extD1, Pi.sub_apply, Pi.zero_apply] at h0
              exact sub_eq_zero.mp h0
            have h1 : η' j α = dpPartial i₀ (η' j) β := by simp [dpPartial, hαβ]
            rw [h1, hcl_eq, hη'i₀] at hα
            exact hα rfl
          · have hilt : i.val < m - (rem + 1) := by
              have : i.val ≠ m - (rem + 1) := fun h => hieq (Fin.ext h)
              omega
            by_contra hne0
            have h1 : η j α = 0 := by
              by_contra hne; exact hne0 (hnd.2 j α hne i hilt)
            have h2 : extD0 g j α = 0 := by
              by_cases hji : j = i
              · subst hji
                by_contra hne
                have := hg_nodeps _ hne j hilt
                simp at this
              · by_contra hne
                have := hg_nodeps _ hne i hilt
                simp [Function.update_of_ne (Ne.symm hji)] at this
                exact hne0 this
            exact hα (by simp [η', h1, h2])
      have ⟨hrec_tr, hrec_eq⟩ := prim1From_spec hp rem (by omega) η' hη'tr hη'cl hη'coh hη'nd
      simp only [prim1From, hk, ↓reduceDIte]
      constructor
      · intro α hα
        by_contra hnot
        have h1 : g α = 0 := by by_contra hne; exact hnot (hgtr α hne)
        have h2 : prim1From p n rem η' α = 0 := by
          by_contra hne; exact hnot (hrec_tr α hne)
        exact hα (by simp [g, η', i₀, h1, h2])
      · funext j α
        have hadd : extD0 (g + prim1From p n rem η') j α =
            extD0 g j α + extD0 (prim1From p n rem η') j α := rfl
        change extD0 (g + prim1From p n rem η') j α = η j α
        rw [hadd, hrec_eq]
        simp [η']

/-- Constructive exact primitive for any closed truncated `1`-form with `cohomVec1 = 0`. -/
def dpPrim1 {R : Type*} [CommRing R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (η : Omega1 R m) : DPSeries R m :=
  prim1From p n m η

lemma dpPrim1_spec {R : Type*} [CommRing R] {p m : ℕ} {n : Fin m → ℕ}
    (hp : 1 ≤ p) {η : Omega1 R m}
    (htr : IsTruncated1 p n η) (hcl : IsClosed1 η) (hcoh : cohomVec1 p n η = 0) :
    IsTruncated p n (dpPrim1 p n η) ∧ extD0 (dpPrim1 p n η) = η := by
  refine prim1From_spec hp m le_rfl η htr hcl hcoh ?_
  rw [Nat.sub_self]
  exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun _ _ _ _ hi => absurd hi (Nat.not_lt_zero _)⟩

lemma dpPrim1_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : ℕ) {m : ℕ} (n : Fin m → ℕ) (η : Omega1 R m) :
    dpSeriesMap φ (dpPrim1 p n η) = dpPrim1 p n (omega1Map φ η) :=
  prim1From_map φ p n m η

lemma dpPrim1_zero {R : Type*} [CommRing R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ) :
    dpPrim1 (R := R) p n 0 = 0 :=
  prim1From_zero p n m

lemma dpPrim1_add {R : Type*} [CommRing R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (η₁ η₂ : Omega1 R m) :
    dpPrim1 p n (η₁ + η₂) = dpPrim1 p n η₁ + dpPrim1 p n η₂ :=
  prim1From_add p n m η₁ η₂

lemma dpPrim1_isHomogeneous {R : Type*} [CommRing R] {p m d : ℕ} {n : Fin m → ℕ}
    {η : Omega1 R m} (hhom : IsHomogeneous1 d η) :
    IsHomogeneous (d + 1) (dpPrim1 p n η) :=
  prim1From_isHomogeneous m d η hhom

/-- Support predicate for `2`-forms: zero components with `a < k` or `b < k`, no deps `< k`. -/
def NoDepsBelow2 {R : Type*} [Zero R] {m : ℕ} (k : ℕ) (ω : Omega2 R m) : Prop :=
  (∀ a b : Fin m, a.val < k ∨ b.val < k → ω a b = 0) ∧
  (∀ a b : Fin m, ∀ α, ω a b α ≠ 0 → ∀ i : Fin m, i.val < k → α i = 0)

/-- Single variable-elimination step for a closed alternating truncated `2`-form with `cohomMatrix2 = 0`. -/
def stepPrim2 {R : Type*} [CommRing R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (i₀ : Fin m) (ω : Omega2 R m) : Omega1 R m :=
  let η₁ : Omega1 R m := fun b => dpIntVar p n i₀ (ω i₀ b)
  let ω' : Omega2 R m := ω - extD1 η₁
  let ξ : Omega1 R m := fun b α =>
    if α i₀ = 0 then ω' i₀ b (Function.update α i₀ (p ^ (n i₀) - 1)) else 0
  let f : DPSeries R m := dpPrim1 p n ξ
  let η₂ : Omega1 R m := fun a α =>
    if a = i₀ ∧ α i₀ = p ^ (n i₀) - 1 then -f (Function.update α i₀ 0) else 0
  η₁ + η₂

/-- Constructive exact primitive for a closed alternating truncated `2`-form with `cohomMatrix2 = 0`. -/
def prim2From {R : Type*} [CommRing R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ) :
    (rem : ℕ) → Omega2 R m → Omega1 R m
  | 0, _ => 0
  | rem + 1, ω =>
      if h : m - (rem + 1) < m then
        let i₀ : Fin m := ⟨m - (rem + 1), h⟩
        let η := stepPrim2 p n i₀ ω
        η + prim2From p n rem (ω - extD1 η)
      else 0

lemma extD1_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {m : ℕ} (η : Omega1 R m) :
    omega2Map φ (extD1 η) = extD1 (omega1Map φ η) := by
  funext a b α
  simp [omega2Map, omega1Map, dpSeriesMap, extD1, dpPartial]

lemma stepPrim2_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : ℕ) {m : ℕ} (n : Fin m → ℕ) (i₀ : Fin m) (ω : Omega2 R m) :
    omega1Map φ (stepPrim2 p n i₀ ω) = stepPrim2 p n i₀ (omega2Map φ ω) := by
  funext a α
  have hη₁ : omega1Map φ (fun b => dpIntVar p n i₀ (ω i₀ b)) =
      fun b => dpIntVar p n i₀ ((omega2Map φ ω) i₀ b) := by
    funext b β; exact congrFun (dpIntVar_map φ p n i₀ (ω i₀ b)) β
  have hω' : omega2Map φ (ω - extD1 (fun b => dpIntVar p n i₀ (ω i₀ b))) =
      omega2Map φ ω - extD1 (fun b => dpIntVar p n i₀ ((omega2Map φ ω) i₀ b)) := by
    funext c d β
    have := congrFun (congrFun (congrFun (extD1_map φ (fun b => dpIntVar p n i₀ (ω i₀ b))) c) d) β
    rw [hη₁] at this
    simp only [omega2Map, dpSeriesMap, Pi.sub_apply] at this ⊢
    rw [map_sub, this]
  have hξ : omega1Map φ (fun b β =>
        if β i₀ = 0 then (ω - extD1 (fun b => dpIntVar p n i₀ (ω i₀ b))) i₀ b
          (Function.update β i₀ (p ^ (n i₀) - 1)) else 0) =
      (fun b β =>
        if β i₀ = 0 then (omega2Map φ ω - extD1 (fun b => dpIntVar p n i₀ ((omega2Map φ ω) i₀ b))) i₀ b
          (Function.update β i₀ (p ^ (n i₀) - 1)) else 0) := by
    funext b β
    simp only [omega1Map, dpSeriesMap]
    split_ifs with h0
    · exact congrFun (congrFun (congrFun hω' i₀) b) (Function.update β i₀ (p ^ (n i₀) - 1))
    · simp
  simp only [stepPrim2, omega1Map, dpSeriesMap, Pi.add_apply, map_add]
  have h1 := congrFun (congrFun hη₁ a) α
  simp only [omega1Map, dpSeriesMap] at h1
  rw [h1]
  congr 1
  split_ifs with hcond
  · rw [map_neg]
    have h2 := congrFun (dpPrim1_map φ p n (fun b β =>
      if β i₀ = 0 then (ω - extD1 (fun b => dpIntVar p n i₀ (ω i₀ b))) i₀ b
        (Function.update β i₀ (p ^ (n i₀) - 1)) else 0)) (Function.update α i₀ 0)
    simp only [dpSeriesMap] at h2
    rw [h2, hξ]
  · simp

lemma prim2From_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : ℕ) {m : ℕ} (n : Fin m → ℕ) :
    ∀ (rem : ℕ) (ω : Omega2 R m),
      omega1Map φ (prim2From p n rem ω) = prim2From p n rem (omega2Map φ ω)
  | 0, _ => by funext a α; simp [prim2From, omega1Map, dpSeriesMap]
  | rem + 1, ω => by
      simp only [prim2From]
      split_ifs with h
      · have hadd : ∀ η₁ η₂ : Omega1 R m,
            omega1Map φ (η₁ + η₂) = omega1Map φ η₁ + omega1Map φ η₂ := fun η₁ η₂ => by
          funext a α; simp [omega1Map, dpSeriesMap]
        have hsub : ∀ ω₁ ω₂ : Omega2 R m,
            omega2Map φ (ω₁ - ω₂) = omega2Map φ ω₁ - omega2Map φ ω₂ := fun ω₁ ω₂ => by
          funext a b α; simp [omega2Map, dpSeriesMap]
        rw [hadd, stepPrim2_map, prim2From_map φ p n rem, hsub, extD1_map, stepPrim2_map]
      · funext a α; simp [omega1Map, dpSeriesMap]

lemma stepPrim2_zero {R : Type*} [CommRing R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (i₀ : Fin m) :
    stepPrim2 (R := R) p n i₀ 0 = 0 := by
  have h1 : (fun b => dpIntVar (R := R) p n i₀ ((0 : Omega2 R m) i₀ b)) = 0 := by
    funext b; exact dpIntVar_zero p n i₀
  have h2 : extD1 (0 : Omega1 R m) = 0 := by funext a b α; simp [extD1, dpPartial]
  have h3 : (fun b α =>
      if α i₀ = 0 then (0 : Omega2 R m) i₀ b (Function.update α i₀ (p ^ (n i₀) - 1)) else 0) = 0 := by
    funext b α; simp
  have hstep : stepPrim2 (R := R) p n i₀ 0 =
      0 + fun a α => if a = i₀ ∧ α i₀ = p ^ (n i₀) - 1 then -(0 : DPSeries R m) (Function.update α i₀ 0) else 0 := by
    dsimp only [stepPrim2]
    rw [h1, h2, sub_self, h3, dpPrim1_zero]
  rw [hstep, zero_add]
  funext a α
  split_ifs <;> simp

lemma prim2From_zero {R : Type*} [CommRing R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ) :
    ∀ (rem : ℕ), prim2From (R := R) p n rem 0 = 0
  | 0 => rfl
  | rem + 1 => by
      simp only [prim2From]
      split_ifs with h
      · have h1 : extD1 (0 : Omega1 R m) = 0 := by funext a b α; simp [extD1, dpPartial]
        simp [stepPrim2_zero, h1, prim2From_zero p n rem]
      · rfl

lemma stepPrim2_isHomogeneous {R : Type*} [CommRing R] {p m d : ℕ} {n : Fin m → ℕ}
    (i₀ : Fin m) {ω : Omega2 R m} (hhom : IsHomogeneous2 d ω) :
    IsHomogeneous1 (d + 1) (stepPrim2 p n i₀ ω) := by
  let η₁ : Omega1 R m := fun b => dpIntVar p n i₀ (ω i₀ b)
  let ω' : Omega2 R m := ω - extD1 η₁
  let ξ : Omega1 R m := fun b α =>
    if α i₀ = 0 then ω' i₀ b (Function.update α i₀ (p ^ (n i₀) - 1)) else 0
  let f : DPSeries R m := dpPrim1 p n ξ
  let η₂ : Omega1 R m := fun a α =>
    if a = i₀ ∧ α i₀ = p ^ (n i₀) - 1 then -f (Function.update α i₀ 0) else 0
  have hη₁_hom : IsHomogeneous1 (d + 1) η₁ := fun b => dpIntVar_isHomogeneous i₀ (hhom i₀ b)
  have hω'_hom : IsHomogeneous2 d ω' := by
    intro a b α hα
    by_cases h1 : ω a b α = 0
    · have h2 : extD1 η₁ a b α ≠ 0 := fun hz => hα (by simp [ω', h1, hz])
      exact extD1_isHomogeneous hη₁_hom a b α h2
    · exact hhom a b α h1
  have hη₂_hom : IsHomogeneous1 (d + 1) η₂ := by
    by_cases hle : p ^ (n i₀) - 1 ≤ d
    · have hξ_hom : IsHomogeneous1 (d - (p ^ (n i₀) - 1)) ξ := by
        intro b α hα
        simp only [ξ, ne_eq, ite_eq_right_iff, not_forall] at hα
        obtain ⟨hα0, hne⟩ := hα
        have hdeg := hω'_hom i₀ b _ hne
        have hsum : dpTotalDeg (Function.update α i₀ (p ^ (n i₀) - 1)) =
            dpTotalDeg α + (p ^ (n i₀) - 1) := by
          simp only [dpTotalDeg]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
              ← Finset.add_sum_erase _ α (Finset.mem_univ i₀)]
          have hrest : ∑ l ∈ Finset.univ.erase i₀, Function.update α i₀ (p ^ (n i₀) - 1) l =
              ∑ l ∈ Finset.univ.erase i₀, α l :=
            Finset.sum_congr rfl fun l hl => Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _
          rw [Function.update_self, hrest, hα0]; omega
        omega
      have hf_hom : IsHomogeneous (d - (p ^ (n i₀) - 1) + 1) f :=
        dpPrim1_isHomogeneous hξ_hom
      intro a α hα
      simp only [η₂, ne_eq, ite_eq_right_iff, not_forall] at hα
      obtain ⟨⟨_, hαi⟩, hne⟩ := hα
      have hne' : f (Function.update α i₀ 0) ≠ 0 := fun h => hne (by simp [h])
      have hdeg := hf_hom _ hne'
      have hsum : dpTotalDeg α = dpTotalDeg (Function.update α i₀ 0) + (p ^ (n i₀) - 1) := by
        simp only [dpTotalDeg]
        rw [← Finset.add_sum_erase _ α (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ (Function.update α i₀ 0) (Finset.mem_univ i₀)]
        have hrest : ∑ l ∈ Finset.univ.erase i₀, Function.update α i₀ 0 l =
            ∑ l ∈ Finset.univ.erase i₀, α l :=
          Finset.sum_congr rfl fun l hl => Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _
        rw [Function.update_self, hrest, hαi]; omega
      omega
    · have hξ0 : ξ = 0 := by
        funext b α
        simp only [ξ, Pi.zero_apply]
        split_ifs with hα0
        · by_contra hne
          have hdeg := hω'_hom i₀ b _ hne
          have hge : p ^ (n i₀) - 1 ≤ dpTotalDeg (Function.update α i₀ (p ^ (n i₀) - 1)) := by
            have := Finset.single_le_sum (f := Function.update α i₀ (p ^ (n i₀) - 1))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
            simpa [dpTotalDeg] using this
          omega
        · rfl
      have hf0 : f = 0 := by simp [f, hξ0, dpPrim1_zero]
      intro a α hα
      simp [η₂, hf0] at hα
  intro a α hα
  change (η₁ + η₂) a α ≠ 0 at hα
  by_cases h1 : η₁ a α = 0
  · have h2 : η₂ a α ≠ 0 := fun hz => hα (by simp [h1, hz])
    exact hη₂_hom a α h2
  · exact hη₁_hom a α h1

lemma prim2From_isHomogeneous {R : Type*} [CommRing R] {p m : ℕ} {n : Fin m → ℕ} :
    ∀ (rem d : ℕ) (ω : Omega2 R m),
      IsHomogeneous2 d ω → IsHomogeneous1 (d + 1) (prim2From p n rem ω)
  | 0, _, _, _ => fun _ _ h => absurd rfl h
  | rem + 1, d, ω, hhom => by
      simp only [prim2From]
      split_ifs with h
      · let i₀ : Fin m := ⟨m - (rem + 1), h⟩
        let η := stepPrim2 p n i₀ ω
        have hη_hom : IsHomogeneous1 (d + 1) η := stepPrim2_isHomogeneous i₀ hhom
        have hsub : IsHomogeneous2 d (ω - extD1 η) := by
          intro a b α hα
          by_cases h1 : ω a b α = 0
          · have h2 : extD1 η a b α ≠ 0 := fun hz => hα (by simp [h1, hz])
            exact extD1_isHomogeneous hη_hom a b α h2
          · exact hhom a b α h1
        have hrec := prim2From_isHomogeneous (p := p) (n := n) rem d (ω - extD1 η) hsub
        intro a α hα
        by_cases h1 : η a α = 0
        · have h2 : prim2From p n rem (ω - extD1 η) a α ≠ 0 :=
            fun hz => hα (by simp [η, i₀, h1, hz])
          exact hrec a α h2
        · exact hη_hom a α h1
      · exact fun _ _ h => absurd rfl h

lemma isAltOmega2_sub {R : Type*} [CommRing R] {m : ℕ} {ω₁ ω₂ : Omega2 R m}
    (h1 : IsAltOmega2 ω₁) (h2 : IsAltOmega2 ω₂) :
    IsAltOmega2 (ω₁ - ω₂) := by
  refine ⟨fun i => by simp [h1.1 i, h2.1 i], fun i j => ?_⟩
  funext α
  simp only [Pi.sub_apply, Pi.neg_apply]
  have a1 := congrFun (h1.2 i j) α
  have a2 := congrFun (h2.2 i j) α
  simp only [Pi.neg_apply] at a1 a2
  rw [a1, a2]; ring

lemma isClosed2_sub {R : Type*} [CommRing R] {m : ℕ} {ω₁ ω₂ : Omega2 R m}
    (h1 : IsClosed2 ω₁) (h2 : IsClosed2 ω₂) :
    IsClosed2 (ω₁ - ω₂) := by
  intro i j k; funext α
  have a1 := congrFun (h1 i j k) α
  have a2 := congrFun (h2 i j k) α
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, dpPartial] at a1 a2 ⊢
  linear_combination a1 - a2

lemma isTruncated2_sub {R : Type*} [CommRing R] {p m : ℕ} {n : Fin m → ℕ}
    {ω₁ ω₂ : Omega2 R m} (h1 : IsTruncated2 p n ω₁) (h2 : IsTruncated2 p n ω₂) :
    IsTruncated2 p n (ω₁ - ω₂) := by
  intro a b α hα
  by_contra hnot
  have ha : ω₁ a b α = 0 := by by_contra hne; exact hnot (h1 a b α hne)
  have hb : ω₂ a b α = 0 := by by_contra hne; exact hnot (h2 a b α hne)
  exact hα (by simp [ha, hb])

lemma cohomMatrix2_sub {R : Type*} [CommRing R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (ω₁ ω₂ : Omega2 R m) :
    cohomMatrix2 p n (ω₁ - ω₂) = cohomMatrix2 p n ω₁ - cohomMatrix2 p n ω₂ := by
  ext i j
  simp only [cohomMatrix2, Matrix.sub_apply]
  split_ifs <;> simp

lemma prim2From_spec {R : Type*} [CommRing R] {p m : ℕ} {n : Fin m → ℕ}
    (hp : 1 ≤ p) :
    ∀ (rem : ℕ) (_hrem : rem ≤ m) (ω : Omega2 R m),
      IsAltOmega2 ω → IsTruncated2 p n ω → IsClosed2 ω → cohomMatrix2 p n ω = 0 →
      NoDepsBelow2 (m - rem) ω →
      IsTruncated1 p n (prim2From p n rem ω) ∧ extD1 (prim2From p n rem ω) = ω
  | 0, _, ω, _, _, _, _, hnd => by
      simp only [Nat.sub_zero] at hnd
      have hω0 : ω = 0 := by
        funext a b; exact hnd.1 a b (Or.inl a.isLt)
      subst hω0
      refine ⟨fun j α h => absurd rfl h, ?_⟩
      funext a b α; simp [prim2From, extD1, dpPartial]
  | rem + 1, hrem, ω, halt, htr, hcl, hcoh, hnd => by
      have hk : m - (rem + 1) < m := by omega
      let i₀ : Fin m := ⟨m - (rem + 1), hk⟩
      let η₁ : Omega1 R m := fun b => dpIntVar p n i₀ (ω i₀ b)
      let ω' : Omega2 R m := ω - extD1 η₁
      let ξ : Omega1 R m := fun b α =>
        if α i₀ = 0 then ω' i₀ b (Function.update α i₀ (p ^ (n i₀) - 1)) else 0
      let f : DPSeries R m := dpPrim1 p n ξ
      let η₂ : Omega1 R m := fun a α =>
        if a = i₀ ∧ α i₀ = p ^ (n i₀) - 1 then -f (Function.update α i₀ 0) else 0
      let η : Omega1 R m := η₁ + η₂
      let ω'' : Omega2 R m := ω - extD1 η
      have hη₁_i₀ : η₁ i₀ = 0 := by
        simp [η₁, halt.1 i₀, dpIntVar_zero]
      have hη₁_tr : IsTruncated1 p n η₁ := fun b => dpIntVar_isTruncated i₀ (htr i₀ b)
      have hω'_alt : IsAltOmega2 ω' := isAltOmega2_sub halt (isAltOmega2_extD1 η₁)
      have hω'_tr : IsTruncated2 p n ω' := isTruncated2_sub htr (extD1_isTruncated hη₁_tr)
      have hω'_cl : IsClosed2 ω' := isClosed2_sub hcl (isClosed2_extD1 η₁)
      have hω'_coh : cohomMatrix2 p n ω' = 0 := by
        rw [cohomMatrix2_sub, hcoh, cohomMatrix2_extD1 hp hη₁_tr, sub_self]
      have hω'_i₀ : ∀ b : Fin m, ω' i₀ b = dpTopSlice p n i₀ (ω i₀ b) := by
        intro b
        have heq : extD1 η₁ i₀ b = dpPartial i₀ (η₁ b) := by
          funext α; simp [extD1, hη₁_i₀, dpPartial]
        have hsub : ω' i₀ b = ω i₀ b - dpPartial i₀ (dpIntVar p n i₀ (ω i₀ b)) := by
          funext α; simp [ω', heq, η₁]
        rw [hsub]
        exact dpPartial_dpIntVar_self hp i₀ (htr i₀ b)
      have hξ_tr : IsTruncated1 p n ξ := by
        intro b α hα
        simp only [ξ, ne_eq, ite_eq_right_iff, not_forall] at hα
        obtain ⟨hα0, hne⟩ := hα
        intro l
        by_cases hli : l = i₀
        · subst hli; rw [hα0]; exact Nat.pow_pos hp
        · have := hω'_tr i₀ b _ hne l
          simpa [Function.update_of_ne hli] using this
      have hξ_i₀ : ξ i₀ = 0 := by
        funext α; simp [ξ, hω'_alt.1 i₀]
      have hξ_cl : IsClosed1 ξ := by
        funext a b α
        simp only [extD1, Pi.sub_apply, Pi.zero_apply, dpPartial, ξ]
        by_cases hai : a = i₀
        · subst hai
          have h1 : Function.update α i₀ (α i₀ + 1) i₀ ≠ 0 := by simp
          simp [hω'_alt.1 i₀]
        · by_cases hbi : b = i₀
          · subst hbi
            have h1 : Function.update α i₀ (α i₀ + 1) i₀ ≠ 0 := by simp
            simp [hω'_alt.1 i₀]
          · simp only [Function.update_of_ne (Ne.symm hai), Function.update_of_ne (Ne.symm hbi)]
            split_ifs with h0
            · let β := Function.update α i₀ (p ^ (n i₀) - 1)
              have hclβ := congrFun (hω'_cl i₀ a b) β
              simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, dpPartial] at hclβ
              have hvan : ω' a b (Function.update β i₀ (β i₀ + 1)) = 0 := by
                by_contra hne
                have htr_ab := hω'_tr a b _ hne i₀
                have hpos : 1 ≤ p ^ (n i₀) := Nat.one_le_pow _ _ hp
                simp only [Function.update_self, β] at htr_ab
                omega
              rw [hvan, zero_sub] at hclβ
              have hc1 : Function.update (Function.update α a (α a + 1)) i₀ (p ^ (n i₀) - 1) =
                  Function.update β a (β a + 1) := by
                simp only [β, Function.update_of_ne hai]
                exact Function.update_comm hai _ _ _
              have hc2 : Function.update (Function.update α b (α b + 1)) i₀ (p ^ (n i₀) - 1) =
                  Function.update β b (β b + 1) := by
                simp only [β, Function.update_of_ne hbi]
                exact Function.update_comm hbi _ _ _
              rw [hc1, hc2]
              linear_combination -hclβ
            · simp
      have hξ_coh : cohomVec1 p n ξ = 0 := by
        funext b
        simp only [cohomVec1, Pi.zero_apply, ξ]
        by_cases hbi : b = i₀
        · subst hbi; simp [hω'_alt.1 i₀]
        · have h0 : dpPureVec b (p ^ (n b) - 1) i₀ = 0 := by
            simp [dpPureVec, Function.update_of_ne (Ne.symm hbi)]
          simp only [h0, ↓reduceIte]
          have hupd : Function.update (dpPureVec b (p ^ (n b) - 1)) i₀ (p ^ (n i₀) - 1) =
              Function.update (dpPureVec i₀ (p ^ (n i₀) - 1)) b (p ^ (n b) - 1) := by
            funext l
            by_cases hli : l = i₀
            · subst hli; simp [dpPureVec, Function.update_of_ne (Ne.symm hbi)]
            · by_cases hlb : l = b
              · subst hlb; simp [dpPureVec, Function.update_of_ne hli]
              · simp [dpPureVec, Function.update_of_ne hli, Function.update_of_ne hlb]
          rw [hupd]
          have hcoh_ib := congrFun (congrFun hω'_coh i₀) b
          simp only [cohomMatrix2, Ne.symm hbi, ↓reduceIte, Matrix.zero_apply] at hcoh_ib
          exact hcoh_ib
      have ⟨hf_tr, hf_eq⟩ := dpPrim1_spec hp hξ_tr hξ_cl hξ_coh
      have hη₂_tr : IsTruncated1 p n η₂ := by
        intro a α hα
        simp only [η₂, ne_eq, ite_eq_right_iff, not_forall] at hα
        obtain ⟨⟨rfl, hαi⟩, hne⟩ := hα
        have hne' : f (Function.update α i₀ 0) ≠ 0 := fun h => hne (by simp [h])
        intro l
        by_cases hla : l = i₀
        · subst hla; rw [hαi]; exact Nat.sub_lt (Nat.pow_pos hp) Nat.one_pos
        · have := hf_tr _ hne' l
          simpa [Function.update_of_ne hla] using this
      have hη_tr : IsTruncated1 p n η := by
        intro a α hα
        by_contra hnot
        have h1 : η₁ a α = 0 := by by_contra hne; exact hnot (hη₁_tr a α hne)
        have h2 : η₂ a α = 0 := by by_contra hne; exact hnot (hη₂_tr a α hne)
        exact hα (by simp [η, h1, h2])
      have hω''_eq : ω'' = ω' - extD1 η₂ := by
        funext a b α; simp [ω'', ω', η, extD1, dpPartial]; ring
      have hω''_alt : IsAltOmega2 ω'' := isAltOmega2_sub halt (isAltOmega2_extD1 η)
      have hω''_tr : IsTruncated2 p n ω'' := isTruncated2_sub htr (extD1_isTruncated hη_tr)
      have hω''_cl : IsClosed2 ω'' := isClosed2_sub hcl (isClosed2_extD1 η)
      have hω''_coh : cohomMatrix2 p n ω'' = 0 := by
        rw [cohomMatrix2_sub, hcoh, cohomMatrix2_extD1 hp hη_tr, sub_self]
      have hω''_i₀ : ∀ b : Fin m, ω'' i₀ b = 0 := by
        intro b
        by_cases hbi : b = i₀
        · subst hbi; exact hω''_alt.1 i₀
        · rw [hω''_eq]
          funext α
          simp only [Pi.sub_apply, Pi.zero_apply, extD1, dpPartial, η₂, hbi, false_and, ↓reduceIte,
            true_and, Function.update_of_ne (Ne.symm hbi), zero_sub]
          split_ifs with hαi
          · rw [neg_neg]
            have hupd : Function.update (Function.update α b (α b + 1)) i₀ 0 =
                Function.update (Function.update α i₀ 0) b ((Function.update α i₀ 0) b + 1) := by
              rw [Function.update_comm hbi, Function.update_of_ne hbi]
            rw [hupd]
            have hfeq := congrFun (congrFun hf_eq b) (Function.update α i₀ 0)
            simp only [extD0, dpPartial, ξ, Function.update_self, ↓reduceIte,
              Function.update_idem] at hfeq
            have hαeq : Function.update α i₀ (p ^ (n i₀) - 1) = α := by
              funext l
              by_cases hl : l = i₀
              · subst hl; simp [hαi]
              · simp [Function.update_of_ne hl]
            change ω' i₀ b α - dpPrim1 p n ξ (Function.update (Function.update α i₀ 0) b
              (Function.update α i₀ 0 b + 1)) = 0
            rw [hfeq, hαeq, sub_self]
          · have htop := congrFun (hω'_i₀ b) α
            simp [dpTopSlice, hαi] at htop
            simp [htop]
      have hη₁_nodeps : ∀ b : Fin m, (b.val < m - (rem + 1) → η₁ b = 0) ∧
          (∀ α, η₁ b α ≠ 0 → ∀ i : Fin m, i.val < m - (rem + 1) → α i = 0) := by
        intro b
        constructor
        · intro hb
          have h0 : ω i₀ b = 0 := hnd.1 i₀ b (Or.inr hb)
          simp [η₁, h0, dpIntVar_zero]
        · intro α hα i hi
          simp only [η₁, dpIntVar, ne_eq, ite_eq_right_iff, not_forall] at hα
          obtain ⟨_, hne⟩ := hα
          have hii₀ : i ≠ i₀ := fun heq => by
            have : i.val = m - (rem + 1) := congrArg Fin.val heq
            omega
          have := hnd.2 i₀ b _ hne i hi
          simpa [Function.update_of_ne hii₀] using this
      have hω''_nd : NoDepsBelow2 (m - rem) ω'' := by
        have hmrem : m - rem = m - (rem + 1) + 1 := by omega
        rw [hmrem]
        constructor
        · intro a b hab
          by_cases hai : a = i₀
          · subst hai; exact hω''_i₀ b
          · by_cases hbi : b = i₀
            · subst hbi
              funext α
              have hsw := congrFun (hω''_alt.2 i₀ a) α
              have h0 := congrFun (hω''_i₀ a) α
              simp only [Pi.neg_apply, Pi.zero_apply] at hsw h0 ⊢
              rw [hsw, h0, neg_zero]
            · have hab' : a.val < m - (rem + 1) ∨ b.val < m - (rem + 1) := by
                rcases hab with ha | hb
                · left
                  have : a.val ≠ m - (rem + 1) := fun h => hai (Fin.ext h)
                  omega
                · right
                  have : b.val ≠ m - (rem + 1) := fun h => hbi (Fin.ext h)
                  omega
              rw [hω''_eq]
              have hη₂_ab : extD1 η₂ a b = 0 := by
                funext α; simp [extD1, dpPartial, η₂, hai, hbi]
              funext α
              have hη₂_val : extD1 η₂ a b α = 0 := congrFun hη₂_ab α
              change ω' a b α - extD1 η₂ a b α = 0
              rw [hη₂_val, sub_zero]
              simp only [ω', Pi.sub_apply, extD1, dpPartial]
              have h0 : ω a b α = 0 := congrFun (hnd.1 a b hab') α
              have h1 : η₁ b (Function.update α a (α a + 1)) = 0 := by
                rcases hab' with ha | hb
                · by_contra hne
                  have := (hη₁_nodeps b).2 _ hne a ha
                  simp at this
                · exact congrFun ((hη₁_nodeps b).1 hb) _
              have h2 : η₁ a (Function.update α b (α b + 1)) = 0 := by
                rcases hab' with ha | hb
                · exact congrFun ((hη₁_nodeps a).1 ha) _
                · by_contra hne
                  have := (hη₁_nodeps a).2 _ hne b hb
                  simp at this
              simp [h0, h1, h2]
        · intro a b α hα i hi
          by_cases hai : a = i₀
          · subst hai; exact absurd (congrFun (hω''_i₀ b) α) hα
          · by_cases hbi : b = i₀
            · subst hbi
              have h0 : ω'' a i₀ = 0 := by rw [hω''_alt.2 i₀ a, hω''_i₀ a, neg_zero]
              exact absurd (congrFun h0 α) hα
            · by_cases hii : i = i₀
              · subst hii
                by_contra hpos
                let β := Function.update α i₀ (α i₀ - 1)
                have hαβ : Function.update β i₀ (β i₀ + 1) = α := by
                  funext l
                  by_cases hl : l = i₀
                  · subst hl; simp [β, Nat.sub_add_cancel (Nat.pos_of_ne_zero hpos)]
                  · simp [β, Function.update_of_ne hl]
                have hclβ := congrFun (hω''_cl i₀ a b) β
                simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, dpPartial,
                  hω''_i₀ a, hω''_i₀ b, hαβ] at hclβ
                simp only [sub_zero, add_zero] at hclβ
                exact hα hclβ
              · have hilt : i.val < m - (rem + 1) := by
                  have : i.val ≠ m - (rem + 1) := fun h => hii (Fin.ext h)
                  omega
                by_contra hne0
                have hη₂_ab : extD1 η₂ a b = 0 := by
                  funext γ; simp [extD1, dpPartial, η₂, hai, hbi]
                have h0 : ω a b α = 0 := by
                  by_contra hne; exact hne0 (hnd.2 a b α hne i hilt)
                have h1 : η₁ b (Function.update α a (α a + 1)) = 0 := by
                  by_cases hia : i = a
                  · subst hia
                    by_contra hne
                    have := (hη₁_nodeps b).2 _ hne i hilt
                    simp at this
                  · by_contra hne
                    have := (hη₁_nodeps b).2 _ hne i hilt
                    simp [Function.update_of_ne hia] at this
                    exact hne0 this
                have h2 : η₁ a (Function.update α b (α b + 1)) = 0 := by
                  by_cases hib : i = b
                  · subst hib
                    by_contra hne
                    have := (hη₁_nodeps a).2 _ hne i hilt
                    simp at this
                  · by_contra hne
                    have := (hη₁_nodeps a).2 _ hne i hilt
                    simp [Function.update_of_ne hib] at this
                    exact hne0 this
                have hval : ω'' a b α = 0 := by
                  rw [hω''_eq]
                  have hη₂_val : extD1 η₂ a b α = 0 := congrFun hη₂_ab α
                  change ω' a b α - extD1 η₂ a b α = 0
                  rw [hη₂_val, sub_zero]
                  simp [ω', extD1, dpPartial, h0, h1, h2]
                exact hα hval
      have ⟨hrec_tr, hrec_eq⟩ := prim2From_spec hp rem (by omega) ω'' hω''_alt hω''_tr hω''_cl hω''_coh hω''_nd
      simp only [prim2From, hk, ↓reduceDIte]
      change IsTruncated1 p n (η + prim2From p n rem ω'') ∧ extD1 (η + prim2From p n rem ω'') = ω
      constructor
      · intro a α hα
        by_contra hnot
        have h1 : η a α = 0 := by by_contra hne; exact hnot (hη_tr a α hne)
        have h2 : prim2From p n rem ω'' a α = 0 := by
          by_contra hne; exact hnot (hrec_tr a α hne)
        exact hα (by simp [h1, h2])
      · funext a b α
        have hadd : extD1 (η + prim2From p n rem ω'') a b α =
            extD1 η a b α + extD1 (prim2From p n rem ω'') a b α := by
          simp [extD1, dpPartial]; ring
        rw [hadd, hrec_eq]
        simp [ω'']

/-- Constructive exact primitive for any closed alternating truncated `2`-form with `cohomMatrix2 = 0`. -/
def dpPrim2 {R : Type*} [CommRing R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    (ω : Omega2 R m) : Omega1 R m :=
  prim2From p n m ω

lemma dpPrim2_spec {R : Type*} [CommRing R] {p m : ℕ} {n : Fin m → ℕ}
    (hp : 1 ≤ p) {ω : Omega2 R m}
    (halt : IsAltOmega2 ω) (htr : IsTruncated2 p n ω)
    (hcl : IsClosed2 ω) (hcoh : cohomMatrix2 p n ω = 0) :
    IsTruncated1 p n (dpPrim2 p n ω) ∧ extD1 (dpPrim2 p n ω) = ω := by
  refine prim2From_spec hp m le_rfl ω halt htr hcl hcoh ?_
  rw [Nat.sub_self]
  exact ⟨fun a b h => by omega, fun _ _ _ _ _ hi => absurd hi (Nat.not_lt_zero _)⟩

lemma dpPrim2_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : ℕ) {m : ℕ} (n : Fin m → ℕ) (ω : Omega2 R m) :
    omega1Map φ (dpPrim2 p n ω) = dpPrim2 p n (omega2Map φ ω) :=
  prim2From_map φ p n m ω

lemma dpPrim2_zero {R : Type*} [CommRing R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ) :
    dpPrim2 (R := R) p n 0 = 0 :=
  prim2From_zero p n m

lemma dpPrim2_isHomogeneous {R : Type*} [CommRing R] {p m d : ℕ} {n : Fin m → ℕ}
    {ω : Omega2 R m} (hhom : IsHomogeneous2 d ω) :
    IsHomogeneous1 (d + 1) (dpPrim2 p n ω) :=
  prim2From_isHomogeneous m d ω hhom

/-- Helper: exact evaluation of `wedge1 (cohomGen1 p n i) (cohomGen1 p n j)` for `i < j`. -/
lemma wedge1_cohomGen1 {R : Type*} [CommRing R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    {i j : Fin m} (hij : i < j) (a b : Fin m) :
    wedge1 (cohomGen1 (F := R) p n i) (cohomGen1 p n j) a b =
      if a = i ∧ b = j then
        dpSeriesMonomial (Function.update (dpPureVec i (p ^ (n i) - 1)) j (p ^ (n j) - 1))
      else if a = j ∧ b = i then
        -dpSeriesMonomial (Function.update (dpPureVec i (p ^ (n i) - 1)) j (p ^ (n j) - 1))
      else 0 := by
  have hne : i ≠ j := ne_of_lt hij
  have hmul : dpSeriesMul (dpSeriesMonomial (F := R) (dpPureVec i (p ^ (n i) - 1)))
      (dpSeriesMonomial (dpPureVec j (p ^ (n j) - 1))) =
      dpSeriesMonomial (Function.update (dpPureVec i (p ^ (n i) - 1)) j (p ^ (n j) - 1)) := by
    rw [dpSeriesMul_monomial]
    have hadd : (fun l => dpPureVec i (p ^ (n i) - 1) l + dpPureVec j (p ^ (n j) - 1) l) =
        Function.update (dpPureVec i (p ^ (n i) - 1)) j (p ^ (n j) - 1) := by
      funext l
      by_cases hlj : l = j
      · subst hlj; simp [dpPureVec, Function.update_of_ne hne.symm]
      · by_cases hli : l = i
        · subst hli; simp [dpPureVec, Function.update_of_ne hne]
        · simp [dpPureVec, Function.update_of_ne hlj, Function.update_of_ne hli]
    have hprod : (∏ l : Fin m,
        ((dpPureVec i (p ^ (n i) - 1) l + dpPureVec j (p ^ (n j) - 1) l).choose
          (dpPureVec i (p ^ (n i) - 1) l) : R)) = 1 := by
      refine Finset.prod_eq_one fun l _ => ?_
      by_cases hlj : l = j
      · subst hlj
        simp [dpPureVec, Function.update_of_ne hne.symm]
      · simp [dpPureVec, Function.update_of_ne hlj]
    funext α
    simp [hadd, hprod, dpSeriesMonomial]
  simp only [wedge1, cohomGen1]
  by_cases hai : a = i
  · subst hai
    by_cases hbj : b = j
    · subst hbj
      simp [hne, hne.symm, hmul, dpSeriesMul_zero_right]
    · simp [hne, hbj, dpSeriesMul_zero_right]
  · by_cases haj : a = j
    · subst haj
      by_cases hbi : b = i
      · subst hbi
        simp [hne, hne.symm, hmul, dpSeriesMul_zero_right]
      · simp [hne.symm, hbi, dpSeriesMul_zero_left]
    · simp [hai, haj, dpSeriesMul_zero_left, dpSeriesMul_zero_right]

lemma wedge1_cohomGen1_isTruncated2 {R : Type*} [CommRing R] {p m : ℕ} {n : Fin m → ℕ}
    (hp : 1 ≤ p) {i j : Fin m} (hij : i < j) :
    IsTruncated2 p n (wedge1 (cohomGen1 (F := R) p n i) (cohomGen1 p n j)) := by
  intro a b α hα
  rw [wedge1_cohomGen1 p n hij] at hα
  have htr : dpInTrunc p n (Function.update (dpPureVec i (p ^ (n i) - 1)) j (p ^ (n j) - 1)) := by
    intro l
    by_cases hlj : l = j
    · subst hlj; simp [Nat.sub_lt (Nat.pow_pos hp) Nat.one_pos]
    · by_cases hli : l = i
      · subst hli
        simp [Function.update_of_ne hlj, dpPureVec, Nat.sub_lt (Nat.pow_pos hp) Nat.one_pos]
      · simp [Function.update_of_ne hlj, dpPureVec, Function.update_of_ne hli, Nat.pow_pos hp]
  split_ifs at hα with h1 h2
  · simp only [dpSeriesMonomial, ne_eq, ite_eq_right_iff, not_forall] at hα
    exact hα.1 ▸ htr
  · simp only [Pi.neg_apply, dpSeriesMonomial, neg_ne_zero, ne_eq, ite_eq_right_iff, not_forall] at hα
    exact hα.1 ▸ htr
  · exact absurd rfl hα

lemma isClosed2_at_eq {R : Type*} [CommRing R] {m : ℕ} {ω : Omega2 R m} (halt : IsAltOmega2 ω)
    {a b c : Fin m} (h : a = b ∨ a = c ∨ b = c) :
    dpPartial a (ω b c) - dpPartial b (ω a c) + dpPartial c (ω a b) = 0 := by
  funext α
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, dpPartial]
  rcases h with rfl | rfl | rfl
  · simp [halt.1]
  · have hsw := congrFun (halt.2 a b) (Function.update α a (α a + 1))
    simp only [Pi.neg_apply] at hsw
    simp [halt.1, hsw]
  · simp [halt.1]

lemma wedge1_cohomGen1_isClosed2 {R : Type*} [CommRing R] (p : ℕ) {m : ℕ} (n : Fin m → ℕ)
    {i j : Fin m} (hij : i < j) :
    IsClosed2 (wedge1 (cohomGen1 (F := R) p n i) (cohomGen1 p n j)) := by
  intro a b c
  have hzero : ∀ u v w : Fin m,
      u ≠ i → u ≠ j →
      dpPartial u (wedge1 (cohomGen1 (F := R) p n i) (cohomGen1 p n j) v w) = 0 := by
    intro u v w hui huj
    funext α
    simp only [dpPartial, Pi.zero_apply, wedge1_cohomGen1 p n hij]
    have hne : Function.update α u (α u + 1) ≠
        Function.update (dpPureVec i (p ^ (n i) - 1)) j (p ^ (n j) - 1) := by
      intro heq
      have := congrFun heq u
      simp [dpPureVec, Function.update_of_ne hui, Function.update_of_ne huj] at this
    split_ifs <;> simp [dpSeriesMonomial, hne]
  have hkill : ∀ u v : Fin m,
      (u ≠ i ∧ u ≠ j) ∨ (v ≠ i ∧ v ≠ j) →
      wedge1 (cohomGen1 (F := R) p n i) (cohomGen1 p n j) u v = 0 := by
    intro u v huv
    rw [wedge1_cohomGen1 p n hij]
    rcases huv with ⟨hui, huj⟩ | ⟨hvi, hvj⟩
    · simp [hui, huj]
    · simp [hvi, hvj]
  by_cases hai : a = i ∨ a = j
  · by_cases hbi : b = i ∨ b = j
    · by_cases hci : c = i ∨ c = j
      · refine isClosed2_at_eq (isAltOmega2_wedge1 _ _) ?_
        rcases hai with rfl | rfl <;> rcases hbi with h | h <;> rcases hci with h' | h' <;>
          simp [h, h']
      · push Not at hci
        rw [hkill b c (Or.inr hci), hkill a c (Or.inr hci), hzero c a b hci.1 hci.2]
        funext α; simp [dpPartial]
    · push Not at hbi
      rw [hkill b c (Or.inl hbi), hzero b a c hbi.1 hbi.2, hkill a b (Or.inr hbi)]
      funext α; simp [dpPartial]
  · push Not at hai
    rw [hzero a b c hai.1 hai.2, hkill a c (Or.inl hai), hkill a b (Or.inl hai)]
    funext α; simp [dpPartial]

/-- Full **Lemma B.3 (Künneth Isomorphism for `H^0, H^1, H^2`)** over any `CommRing R` (`1 ≤ p`). -/
theorem lem_B_3_kunneth_ring
    {R : Type*} [CommRing R] {p m : ℕ} (hp : 1 ≤ p)
    (n : Fin m → ℕ) :
    (∀ f : DPSeries R m, IsTruncated p n f →
      (extD0 f = 0 ↔ ∃ c : R, f = fun α => if α = 0 then c else 0)) ∧
    (∀ η : Omega1 R m, IsTruncated1 p n η → IsClosed1 η →
      ((∃ f : DPSeries R m, IsTruncated p n f ∧ extD0 f = η) ↔ cohomVec1 p n η = 0) ∧
      ∃ f : DPSeries R m, IsTruncated p n f ∧
        η = (fun j α => (∑ i : Fin m, cohomVec1 p n η i * cohomGen1 p n i j α)) + extD0 f) ∧
    (∀ ω : Omega2 R m, IsAltOmega2 ω → IsTruncated2 p n ω → IsClosed2 ω →
      ((∃ η : Omega1 R m, IsTruncated1 p n η ∧ extD1 η = ω) ↔ cohomMatrix2 p n ω = 0) ∧
      ∃ η : Omega1 R m, IsTruncated1 p n η ∧
        ω = (fun a b α =>
              ∑ i : Fin m, ∑ j : Fin m,
                if i < j then cohomMatrix2 p n ω i j * wedge1 (cohomGen1 p n i) (cohomGen1 p n j) a b α
                else 0) + extD1 η) := by
  refine ⟨fun f _ => kunneth_H0 f, ?_, ?_⟩
  · intro η htr hcl
    let η_rep : Omega1 R m := fun j α => ∑ i : Fin m, cohomVec1 p n η i * cohomGen1 p n i j α
    have hrep_tr : IsTruncated1 p n η_rep := by
      intro j α hα
      by_contra hnot
      have h0 : ∀ i : Fin m, cohomVec1 p n η i * cohomGen1 p n i j α = 0 := fun i => by
        have : cohomGen1 (F := R) p n i j α = 0 := by
          by_contra hne; exact hnot (cohomGen1_isTruncated hp i j α hne)
        simp [this]
      exact hα (Finset.sum_eq_zero fun i _ => h0 i)
    have hrep_cl : IsClosed1 η_rep := by
      funext a b α
      simp only [extD1, Pi.sub_apply, Pi.zero_apply, dpPartial, η_rep, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hci := congrFun (congrFun (congrFun (cohomGen1_isClosed1 (R := R) p n i) a) b) α
      simp only [extD1, Pi.sub_apply, Pi.zero_apply, dpPartial] at hci
      linear_combination cohomVec1 p n η i * hci
    have hrep_coh : cohomVec1 p n η_rep = cohomVec1 p n η := by
      funext j
      simp only [cohomVec1, η_rep]
      rw [Finset.sum_eq_single j]
      · simp [cohomGen1, dpSeriesMonomial]
      · intro i _ hij; simp [cohomGen1, Ne.symm hij]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    constructor
    · constructor
      · rintro ⟨f, hf, rfl⟩; exact cohomVec1_extD0 hp hf
      · intro h0; exact ⟨dpPrim1 p n η, dpPrim1_spec hp htr hcl h0⟩
    · let η₀ : Omega1 R m := η - η_rep
      have h₀_tr : IsTruncated1 p n η₀ := by
        intro j α hα
        by_contra hnot
        have h1 : η j α = 0 := by by_contra hne; exact hnot (htr j α hne)
        have h2 : η_rep j α = 0 := by by_contra hne; exact hnot (hrep_tr j α hne)
        exact hα (by simp [η₀, h1, h2])
      have h₀_cl : IsClosed1 η₀ := by
        funext a b α
        have h1 := congrFun (congrFun (congrFun hcl a) b) α
        have h2 := congrFun (congrFun (congrFun hrep_cl a) b) α
        simp only [extD1, Pi.sub_apply, Pi.zero_apply, dpPartial, η₀] at h1 h2 ⊢
        linear_combination h1 - h2
      have h₀_coh : cohomVec1 p n η₀ = 0 := by
        rw [cohomVec1_sub, hrep_coh, sub_self]
      obtain ⟨hf_tr, hf_eq⟩ := dpPrim1_spec hp h₀_tr h₀_cl h₀_coh
      refine ⟨dpPrim1 p n η₀, hf_tr, ?_⟩
      funext j α
      have hsub := congrFun (congrFun hf_eq j) α
      simp only [η₀, Pi.sub_apply] at hsub
      change η j α = η_rep j α + extD0 (dpPrim1 p n η₀) j α
      rw [hsub]
      ring
  · intro ω halt htr hcl
    let ω_rep : Omega2 R m := fun a b α =>
      ∑ i : Fin m, ∑ j : Fin m,
        if i < j then cohomMatrix2 p n ω i j * wedge1 (cohomGen1 p n i) (cohomGen1 p n j) a b α
        else 0
    have hrep_alt : IsAltOmega2 ω_rep := by
      constructor
      · intro a; funext α
        simp only [ω_rep, Pi.zero_apply]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hij
        · simp [(isAltOmega2_wedge1 (cohomGen1 (F := R) p n i) (cohomGen1 p n j)).1 a]
        · rfl
      · intro a b; funext α
        simp only [ω_rep, Pi.neg_apply, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        split_ifs with hij
        · have hsw := congrFun
            ((isAltOmega2_wedge1 (cohomGen1 (F := R) p n i) (cohomGen1 p n j)).2 a b) α
          simp only [Pi.neg_apply] at hsw
          rw [hsw]; ring
        · simp
    have hrep_tr : IsTruncated2 p n ω_rep := by
      intro a b α hα
      by_contra hnot
      have h0 : ω_rep a b α = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        split_ifs with hij
        · have : wedge1 (cohomGen1 (F := R) p n i) (cohomGen1 p n j) a b α = 0 := by
            by_contra hne; exact hnot (wedge1_cohomGen1_isTruncated2 hp hij a b α hne)
          simp [this]
        · rfl
      exact hα h0
    have hrep_cl : IsClosed2 ω_rep := by
      intro a b c; funext α
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, dpPartial, ω_rep,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hij
      · have hcij := congrFun (wedge1_cohomGen1_isClosed2 (R := R) p n hij a b c) α
        simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, dpPartial] at hcij
        linear_combination cohomMatrix2 p n ω i j * hcij
      · simp
    have hrep_coh : cohomMatrix2 p n ω_rep = cohomMatrix2 p n ω := by
      ext a b
      simp only [cohomMatrix2]
      split_ifs with hab
      · rfl
      · have hne : a ≠ b := hab
        simp only [ω_rep]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single b]
            · simp [hlt, wedge1_cohomGen1 p n hlt, dpSeriesMonomial, cohomMatrix2, hne]
            · intro j _ hjb
              split_ifs with haj
              · rw [wedge1_cohomGen1 p n haj]
                have hne_aj : a ≠ j := ne_of_lt haj
                simp [hjb.symm, hne_aj]
              · rfl
            · intro hb; exact absurd (Finset.mem_univ b) hb
          · intro i _ hia
            refine Finset.sum_eq_zero fun j _ => ?_
            split_ifs with hij
            · rw [wedge1_cohomGen1 p n hij]
              by_cases hja : j = a
              · subst hja
                have hbi : b ≠ i := fun h => by subst h; exact lt_asymm hlt hij
                simp [hia.symm, hbi]
              · simp [hia.symm, Ne.symm hja]
            · rfl
          · intro ha; exact absurd (Finset.mem_univ a) ha
        · rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single a]
            · have hupd : Function.update (dpPureVec a (p ^ (n a) - 1)) b (p ^ (n b) - 1) =
                  Function.update (dpPureVec b (p ^ (n b) - 1)) a (p ^ (n a) - 1) := by
                funext l
                by_cases hlb : l = b
                · subst hlb; simp [dpPureVec, Function.update_of_ne hne.symm]
                · by_cases hla : l = a
                  · subst hla; simp [dpPureVec, Function.update_of_ne hlb]
                  · simp [dpPureVec, Function.update_of_ne hlb, Function.update_of_ne hla]
              have hskew : cohomMatrix2 p n ω b a = -cohomMatrix2 p n ω a b := by
                simp only [cohomMatrix2, hne, hne.symm, ↓reduceIte, hupd]
                have := congrFun (halt.2 a b)
                  (Function.update (dpPureVec b (p ^ (n b) - 1)) a (p ^ (n a) - 1))
                simpa using this
              simp only [hgt, ↓reduceIte, wedge1_cohomGen1 p n hgt, hne, hne.symm, and_self,
                Pi.neg_apply, dpSeriesMonomial, hupd, mul_neg, mul_one]
              rw [hskew, neg_neg]
              simp [cohomMatrix2, hne, hupd]
            · intro j _ hja
              split_ifs with hbj
              · rw [wedge1_cohomGen1 p n hbj]
                simp [hne, hja.symm]
              · rfl
            · intro ha; exact absurd (Finset.mem_univ a) ha
          · intro i _ hib
            refine Finset.sum_eq_zero fun j _ => ?_
            split_ifs with hij
            · rw [wedge1_cohomGen1 p n hij]
              by_cases hia : i = a
              · subst hia
                have hjb : j ≠ b := fun h => by subst h; exact lt_asymm hgt hij
                simp [hjb.symm, hib.symm]
              · simp [Ne.symm hia, hib.symm]
            · rfl
          · intro hb; exact absurd (Finset.mem_univ b) hb
    constructor
    · constructor
      · rintro ⟨η, hη, rfl⟩; exact cohomMatrix2_extD1 hp hη
      · intro h0; exact ⟨dpPrim2 p n ω, dpPrim2_spec hp halt htr hcl h0⟩
    · let ω₀ : Omega2 R m := ω - ω_rep
      have h₀_alt : IsAltOmega2 ω₀ := isAltOmega2_sub halt hrep_alt
      have h₀_tr : IsTruncated2 p n ω₀ := isTruncated2_sub htr hrep_tr
      have h₀_cl : IsClosed2 ω₀ := isClosed2_sub hcl hrep_cl
      have h₀_coh : cohomMatrix2 p n ω₀ = 0 := by
        rw [cohomMatrix2_sub, hrep_coh, sub_self]
      obtain ⟨hη_tr, hη_eq⟩ := dpPrim2_spec hp h₀_alt h₀_tr h₀_cl h₀_coh
      refine ⟨dpPrim2 p n ω₀, hη_tr, ?_⟩
      funext a b α
      have hsub := congrFun (congrFun (congrFun hη_eq a) b) α
      simp only [ω₀, Pi.sub_apply] at hsub
      change ω a b α = ω_rep a b α + extD1 (dpPrim2 p n ω₀) a b α
      rw [hsub]
      ring

/-- **Lemma B.3 (Künneth Isomorphism for `H^0, H^1, H^2`)**: proof matching `Paper/Statements.lean`. -/
theorem lem_B_3_kunneth_proof
    {F : Type*} [Field F] {p m : ℕ} [CharP F p] (hp : Nat.Prime p) (_hp2 : 2 < p)
    (n : Fin m → ℕ) (_hn : ∀ i : Fin m, 0 < n i) :
    (∀ f : DPSeries F m, IsTruncated p n f →
      (extD0 f = 0 ↔ ∃ c : F, f = fun α => if α = 0 then c else 0)) ∧
    (∀ η : Omega1 F m, IsTruncated1 p n η → IsClosed1 η →
      ((∃ f : DPSeries F m, IsTruncated p n f ∧ extD0 f = η) ↔ cohomVec1 p n η = 0) ∧
      ∃ f : DPSeries F m, IsTruncated p n f ∧
        η = (fun j α => (∑ i : Fin m, cohomVec1 p n η i * cohomGen1 p n i j α)) + extD0 f) ∧
    (∀ ω : Omega2 F m, IsAltOmega2 ω → IsTruncated2 p n ω → IsClosed2 ω →
      ((∃ η : Omega1 F m, IsTruncated1 p n η ∧ extD1 η = ω) ↔ cohomMatrix2 p n ω = 0) ∧
      ∃ η : Omega1 F m, IsTruncated1 p n η ∧
        ω = (fun a b α =>
              ∑ i : Fin m, ∑ j : Fin m,
                if i < j then cohomMatrix2 p n ω i j * wedge1 (cohomGen1 p n i) (cohomGen1 p n j) a b α
                else 0) + extD1 η) :=
  lem_B_3_kunneth_ring hp.one_le n

/-! ### Part 2: Explicit Power-Killing Exactness (Lemma B.4) over Any Commutative Ring `R` -/

/-- Auxiliary target multi-index `γ(i, j, t) = p^t ε_j + ε_i` for power-killing `x_j^{(p^t)} dx_i`. -/
def powerKillIdx (p : ℕ) {m : ℕ} (i j : Fin m) (t : ℕ) : Fin m → ℕ :=
  Function.update (dpPureVec j (p ^ t)) i ((dpPureVec j (p ^ t)) i + 1)

/-- Explicit `R`-linear map `h : Ω^1_{k+1} → O_{k+2}` removing all power monomials
`x_j^{(p^t)} dx_i` (`t ≥ 1`) in degree `k + 1`. -/
noncomputable def powerKillH (p : ℕ) {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (η : Omega1 R m) : DPSeries R m := by
  classical
  exact if h : ∃ t : ℕ, 1 ≤ t ∧ p ^ t = k + 1 then
    let t := Nat.find h
    fun α =>
      ∑ i : Fin m, ∑ j : Fin m,
        η i (dpPureVec j (p ^ t)) * dpSeriesMonomial (powerKillIdx p i j t) α
  else 0

lemma powerKillH_zero (p : ℕ) {m : ℕ} (k : ℕ) {R : Type*} [CommRing R] :
    powerKillH p k (0 : Omega1 R m) = 0 := by
  classical
  funext α
  simp only [powerKillH]
  split_ifs with h
  · simp
  · rfl

lemma powerKillH_add (p : ℕ) {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (η₁ η₂ : Omega1 R m) :
    powerKillH p k (η₁ + η₂) = powerKillH p k η₁ + powerKillH p k η₂ := by
  classical
  funext α
  simp only [powerKillH, Pi.add_apply]
  split_ifs with h
  · simp only [add_mul, Finset.sum_add_distrib]
  · simp

lemma powerKillH_smul (p : ℕ) {m : ℕ} (k : ℕ) {R : Type*} [CommRing R]
    (c : R) (η : Omega1 R m) :
    powerKillH p k (fun j α => c * η j α) = fun α => c * powerKillH p k η α := by
  classical
  funext α
  simp only [powerKillH]
  split_ifs with h
  · simp only [mul_assoc, ← Finset.mul_sum]
  · simp

lemma powerKillH_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (p : ℕ) {m : ℕ} (k : ℕ) (η : Omega1 R m) :
    dpSeriesMap φ (powerKillH p k η) = powerKillH p k (omega1Map φ η) := by
  classical
  funext α
  simp only [dpSeriesMap, powerKillH]
  split_ifs with h
  · simp only [map_sum, map_mul, omega1Map, dpSeriesMap]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simp only [dpSeriesMonomial]
    split_ifs <;> simp
  · simp

lemma powerKillIdx_deg (p : ℕ) {m : ℕ} (i j : Fin m) (t : ℕ) :
    dpTotalDeg (powerKillIdx p i j t) = p ^ t + 1 := by
  simp only [dpTotalDeg, powerKillIdx]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  rw [Function.update_self]
  have hrest : ∑ l ∈ Finset.univ.erase i,
      Function.update (dpPureVec j (p ^ t)) i (dpPureVec j (p ^ t) i + 1) l =
      ∑ l ∈ Finset.univ.erase i, dpPureVec j (p ^ t) l := by
    refine Finset.sum_congr rfl fun l hl => Function.update_of_ne (Finset.ne_of_mem_erase hl) _ _
  rw [hrest]
  have htot : dpPureVec j (p ^ t) i + ∑ l ∈ Finset.univ.erase i, dpPureVec j (p ^ t) l =
      ∑ l : Fin m, dpPureVec j (p ^ t) l :=
    Finset.add_sum_erase _ _ (Finset.mem_univ i)
  have hpure : ∑ l : Fin m, dpPureVec j (p ^ t) l = p ^ t := by
    rw [Finset.sum_eq_single j]
    · simp [dpPureVec]
    · intro l _ hlj; simp [dpPureVec, Function.update_of_ne hlj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  omega

lemma powerKillIdx_eq_iff {p m : ℕ} (hp2 : 2 < p) {i j l r : Fin m} {t s : ℕ}
    (ht : 1 ≤ t) (hs : 1 ≤ s) :
    Function.update (dpPureVec r (p ^ s)) l ((dpPureVec r (p ^ s)) l + 1) = powerKillIdx p i j t ↔
      i = l ∧ j = r ∧ s = t := by
  have hp1 : 1 < p := by omega
  have hpt : 3 ≤ p ^ t := by
    calc 3 ≤ p := by omega
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ t := Nat.pow_le_pow_right (by omega) ht
  have hps : 3 ≤ p ^ s := by
    calc 3 ≤ p := by omega
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ s := Nat.pow_le_pow_right (by omega) hs
  constructor
  · intro heq
    by_cases hlr : l = r
    · subst hlr
      by_cases hij : i = j
      · subst hij
        have hli : l = i := by
          by_contra hne
          have h := congrFun heq l
          simp [powerKillIdx, dpPureVec, Function.update_of_ne hne] at h
        subst hli
        have h := congrFun heq l
        simp only [powerKillIdx, dpPureVec, Function.update_self] at h
        have hpow : p ^ s = p ^ t := by omega
        exact ⟨rfl, rfl, (Nat.pow_right_inj hp1).mp hpow⟩
      · have h := congrFun heq i
        simp only [powerKillIdx, dpPureVec, Function.update_self, Function.update_of_ne hij,
          Pi.zero_apply, zero_add] at h
        by_cases hil : i = l
        · subst hil
          simp only [Function.update_self] at h
          omega
        · simp only [Function.update_of_ne hil, Pi.zero_apply] at h
          omega
    · by_cases hij : i = j
      · subst hij
        have h := congrFun heq l
        simp only [powerKillIdx, dpPureVec, Function.update_self, Function.update_of_ne hlr,
          Pi.zero_apply, zero_add] at h
        by_cases hli : l = i
        · subst hli
          simp only [Function.update_self] at h
          omega
        · simp only [Function.update_of_ne hli, Pi.zero_apply] at h
          omega
      · have hil : i = l := by
          by_contra hne
          have h := congrFun heq i
          simp only [powerKillIdx, dpPureVec, Function.update_self, Function.update_of_ne hij,
            Function.update_of_ne hne, Pi.zero_apply, zero_add] at h
          by_cases hir : i = r
          · subst hir; simp at h; omega
          · simp [Function.update_of_ne hir] at h
        subst hil
        have hjr : j = r := by
          by_contra hne
          have h := congrFun heq j
          simp only [powerKillIdx, dpPureVec, Function.update_of_ne (Ne.symm hij),
            Function.update_self, Function.update_of_ne hne, Pi.zero_apply] at h
          omega
        subst hjr
        have h := congrFun heq j
        simp only [powerKillIdx, dpPureVec, Function.update_of_ne (Ne.symm hij),
          Function.update_self] at h
        exact ⟨rfl, rfl, (Nat.pow_right_inj hp1).mp h⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

lemma powerKillH_spec {R : Type*} [CommRing R] {p m : ℕ} (hp2 : 2 < p)
    (n : Fin m → ℕ) (hn : ∀ i : Fin m, 0 < n i) (k : ℕ)
    {η : Omega1 R m} (htr : IsTruncated1 p n η) (hhom : IsHomogeneous1 (k + 1) η) :
    IsTruncated p n (powerKillH p k η) ∧
    IsHomogeneous (k + 2) (powerKillH p k η) ∧
    IsTruncated1 p n (η - extD0 (powerKillH p k η)) ∧
    IsHomogeneous1 (k + 1) (η - extD0 (powerKillH p k η)) ∧
    (∀ j : Fin m, HasNoPowerMonomials p ((η - extD0 (powerKillH p k η)) j)) ∧
    extD1 (η - extD0 (powerKillH p k η)) = extD1 η := by
  classical
  have hp1 : 1 < p := by omega
  have htrH : IsTruncated p n (powerKillH p k η) := by
    intro α hα
    simp only [powerKillH] at hα
    split_ifs at hα with hex
    · let t := Nat.find hex
      have ht_spec : 1 ≤ t ∧ p ^ t = k + 1 := Nat.find_spec hex
      have hex_ij : ∃ i j : Fin m,
          η i (dpPureVec j (p ^ t)) * dpSeriesMonomial (powerKillIdx p i j t) α ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hα (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => hall i j)
      obtain ⟨i, j, hij⟩ := hex_ij
      have hηne : η i (dpPureVec j (p ^ t)) ≠ 0 := left_ne_zero_of_mul hij
      have hmon : dpSeriesMonomial (F := R) (powerKillIdx p i j t) α ≠ 0 := right_ne_zero_of_mul hij
      simp only [dpSeriesMonomial, ne_eq, ite_eq_right_iff, not_forall] at hmon
      obtain ⟨rfl, _⟩ := hmon
      have hpt_lt : p ^ t < p ^ (n j) := by
        have := htr i _ hηne j
        simpa [dpPureVec] using this
      intro l
      simp only [powerKillIdx]
      by_cases hli : l = i
      · subst hli
        simp only [Function.update_self]
        by_cases hlj : l = j
        · subst hlj
          simp only [dpPureVec, Function.update_self]
          have htn : t < n l := (Nat.pow_lt_pow_iff_right hp1).mp hpt_lt
          have hpow : p ^ (t + 1) ≤ p ^ (n l) := Nat.pow_le_pow_right (by omega) htn
          have h3 : 3 * p ^ t ≤ p ^ (t + 1) := by
            rw [pow_succ']
            exact Nat.mul_le_mul_right _ (by omega)
          have hpos : 1 ≤ p ^ t := Nat.one_le_pow _ _ (by omega)
          omega
        · simp only [dpPureVec, Function.update_of_ne hlj, Pi.zero_apply, zero_add]
          calc 1 < p := by omega
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ (n l) := Nat.pow_le_pow_right (by omega) (hn l)
      · simp only [Function.update_of_ne hli]
        by_cases hlj : l = j
        · subst hlj; simpa [dpPureVec] using hpt_lt
        · simp only [dpPureVec, Function.update_of_ne hlj, Pi.zero_apply]
          exact Nat.pow_pos (by omega)
    · exact absurd rfl hα
  have hhomH : IsHomogeneous (k + 2) (powerKillH p k η) := by
    intro α hα
    simp only [powerKillH] at hα
    split_ifs at hα with hex
    · let t := Nat.find hex
      have ht_spec : 1 ≤ t ∧ p ^ t = k + 1 := Nat.find_spec hex
      have hex_ij : ∃ i j : Fin m,
          η i (dpPureVec j (p ^ t)) * dpSeriesMonomial (powerKillIdx p i j t) α ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hα (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => hall i j)
      obtain ⟨i, j, hij⟩ := hex_ij
      have hmon : dpSeriesMonomial (F := R) (powerKillIdx p i j t) α ≠ 0 := right_ne_zero_of_mul hij
      simp only [dpSeriesMonomial, ne_eq, ite_eq_right_iff, not_forall] at hmon
      rw [hmon.1, powerKillIdx_deg, ht_spec.2]
    · exact absurd rfl hα
  have htr_sub : IsTruncated1 p n (η - extD0 (powerKillH p k η)) := by
    intro j α hα
    by_contra hnot
    have h1 : η j α = 0 := by by_contra hne; exact hnot (htr j α hne)
    have h2 : extD0 (powerKillH p k η) j α = 0 := by
      by_contra hne; exact hnot (extD0_isTruncated htrH j α hne)
    exact hα (by simp [h1, h2])
  have hhom_extD0 : IsHomogeneous1 (k + 1) (extD0 (powerKillH p k η)) :=
    extD0_isHomogeneous hhomH
  have hhom_sub : IsHomogeneous1 (k + 1) (η - extD0 (powerKillH p k η)) := by
    intro j α hα
    by_cases h1 : η j α = 0
    · have h2 : extD0 (powerKillH p k η) j α ≠ 0 := by
        intro hz; exact hα (by simp [h1, hz])
      exact hhom_extD0 j α h2
    · exact hhom j α h1
  have hnopow : ∀ l : Fin m, HasNoPowerMonomials p ((η - extD0 (powerKillH p k η)) l) := by
    intro l α ⟨r, s, hs, hαeq⟩
    subst hαeq
    have hdeg_pure : dpTotalDeg (dpPureVec r (p ^ s)) = p ^ s := by
      simp only [dpTotalDeg]
      rw [Finset.sum_eq_single r]
      · simp [dpPureVec]
      · intro a _ har; simp [dpPureVec, Function.update_of_ne har]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    by_cases hps : p ^ s = k + 1
    · have hex : ∃ t : ℕ, 1 ≤ t ∧ p ^ t = k + 1 := ⟨s, hs, hps⟩
      let t := Nat.find hex
      have ht_spec : 1 ≤ t ∧ p ^ t = k + 1 := Nat.find_spec hex
      have hst : t = s := (Nat.pow_right_inj hp1).mp (ht_spec.2.trans hps.symm)
      simp only [Pi.sub_apply, extD0, dpPartial, powerKillH, hex, ↓reduceDIte]
      change η l (dpPureVec r (p ^ s)) -
          (∑ i : Fin m, ∑ j : Fin m,
            η i (dpPureVec j (p ^ t)) *
              dpSeriesMonomial (powerKillIdx p i j t)
                (Function.update (dpPureVec r (p ^ s)) l (dpPureVec r (p ^ s) l + 1))) = 0
      rw [hst]
      have hsum :
          (∑ i : Fin m, ∑ j : Fin m,
            η i (dpPureVec j (p ^ s)) *
              dpSeriesMonomial (powerKillIdx p i j s)
                (Function.update (dpPureVec r (p ^ s)) l (dpPureVec r (p ^ s) l + 1))) =
          η l (dpPureVec r (p ^ s)) := by
        rw [Finset.sum_eq_single l]
        · rw [Finset.sum_eq_single r]
          · simp [dpSeriesMonomial, powerKillIdx]
          · intro j _ hjr
            have hne : Function.update (dpPureVec r (p ^ s)) l (dpPureVec r (p ^ s) l + 1) ≠
                powerKillIdx p l j s := by
              rw [ne_eq, powerKillIdx_eq_iff hp2 hs hs]
              exact fun ⟨_, h, _⟩ => hjr h
            simp [dpSeriesMonomial, hne]
          · intro hr; exact absurd (Finset.mem_univ r) hr
        · intro i _ hil
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : Function.update (dpPureVec r (p ^ s)) l (dpPureVec r (p ^ s) l + 1) ≠
              powerKillIdx p i j s := by
            rw [ne_eq, powerKillIdx_eq_iff hp2 hs hs]
            exact fun ⟨h, _, _⟩ => hil h
          simp [dpSeriesMonomial, hne]
        · intro hl; exact absurd (Finset.mem_univ l) hl
      rw [hsum, sub_self]
    · by_contra hne
      have := hhom_sub l _ hne
      rw [hdeg_pure] at this
      exact hps this
  have hext : extD1 (η - extD0 (powerKillH p k η)) = extD1 η := by
    funext a b α
    have h0 := congrFun (congrFun (congrFun (extD1_extD0 (powerKillH p k η)) a) b) α
    simp only [extD1, Pi.sub_apply, Pi.zero_apply, dpPartial] at h0 ⊢
    linear_combination -h0
  exact ⟨htrH, hhomH, htr_sub, hhom_sub, hnopow, hext⟩

/-- **Lemma B.4 (Power-Killing Exactness)**: proof matching `Paper/Statements.lean`. -/
theorem lem_B_4_power_kill_proof
    {F : Type*} [Field F] {p m : ℕ} [CharP F p] (_hp : Nat.Prime p) (hp2 : 2 < p)
    (n : Fin m → ℕ) (hn : ∀ i : Fin m, 0 < n i) (k : ℕ) (_hk : 1 ≤ k) :
    ∃ h : Omega1 F m → DPSeries F m,
      (∀ η₁ η₂, h (η₁ + η₂) = h η₁ + h η₂) ∧
      (∀ (c : F) (η : Omega1 F m), h (fun j α => c * η j α) = fun α => c * h η α) ∧
      (∀ η : Omega1 F m, IsTruncated1 p n η → IsHomogeneous1 (k + 1) η →
        IsTruncated p n (h η) ∧
        IsHomogeneous (k + 2) (h η) ∧
        IsTruncated1 p n (η - extD0 (h η)) ∧
        IsHomogeneous1 (k + 1) (η - extD0 (h η)) ∧
        (∀ j : Fin m, HasNoPowerMonomials p ((η - extD0 (h η)) j)) ∧
        extD1 (η - extD0 (h η)) = extD1 η) :=
  ⟨powerKillH p k, powerKillH_add p k, powerKillH_smul p k,
    fun _ htr hhom => powerKillH_spec hp2 n hn k htr hhom⟩

end PremetStrade

end
