/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import PremetStrade.Defs.ExternalInputs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Data.Fintype.Card
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

namespace PremetStrade

/-- Over an infinite field `F`, for any nonzero integer `n ≠ 0` there exists `t : Fˣ` with `t ^ n ≠ 1`. -/
lemma exists_unit_zpow_ne_one {F : Type*} [Field F] [Infinite F] {n : ℤ} (hn : n ≠ 0) :
    ∃ t : Fˣ, t ^ n ≠ 1 := by
  classical
  have hfin : Set.Finite {x : F | x ^ n.natAbs = 1} := by
    have hne : (Polynomial.X ^ n.natAbs - 1 : Polynomial F) ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      rw [Polynomial.natDegree_zero] at hdeg
      have hpos : 0 < n.natAbs := Int.natAbs_pos.mpr hn
      have hdeg1 : (Polynomial.X ^ n.natAbs - 1 : Polynomial F).natDegree = n.natAbs := by
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow n.natAbs
        · rw [Polynomial.natDegree_one, Polynomial.natDegree_X_pow]; exact hpos
      omega
    have hsub : {x : F | x ^ n.natAbs = 1} ⊆
        (Polynomial.X ^ n.natAbs - 1 : Polynomial F).roots.toFinset := by
      intro x hx
      rw [Set.mem_ofPred_eq] at hx
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
        Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, sub_eq_zero]
      exact hx
    exact (Finset.finite_toSet _).subset hsub
  have hfin0 : Set.Finite ({(0 : F)} ∪ {x : F | x ^ n.natAbs = 1}) :=
    (Set.finite_singleton 0).union hfin
  have hinf : Set.Infinite (Set.univ : Set F) := Set.infinite_univ
  rcases (hinf.sdiff hfin0).nonempty with ⟨x, _, hx⟩
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq, not_or] at hx
  refine ⟨Units.mk0 x hx.1, ?_⟩
  intro hpow
  apply hx.2
  cases n with
  | ofNat k =>
    have h1 := congrArg Units.val hpow
    simpa [Int.ofNat_eq_natCast] using h1
  | negSucc k =>
    rw [zpow_negSucc] at hpow
    have hinv := inv_eq_one.mp hpow
    have h1 := congrArg Units.val hinv
    simpa using h1

private lemma lie_sum_left {L : Type*} [LieRing L] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → L) (y : L) :
    ⁅∑ i ∈ s, f i, y⁆ = ∑ i ∈ s, ⁅f i, y⁆ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_lie, ih]

private lemma lie_sum_right {L : Type*} [LieRing L] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (x : L) (g : ι → L) :
    ⁅x, ∑ i ∈ s, g i⁆ = ∑ i ∈ s, ⁅x, g i⁆ := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lie_add, ih]

/-- Forward direction of Proposition 2.1: nontrivial `ℤ`-grading implies nontrivial `G_m`-action. -/
lemma zGrading_to_gmAction
    {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    (hGrad : HasNontrivialZGrading F L) : HasNontrivialGmAction F L := by
  classical
  rcases hGrad with ⟨deg, hspan, hindep, hlie, i₀, x₀, hi₀_ne, hx₀_mem, hx₀_ne⟩
  let b := Module.finBasis F L
  have hb_span : ∀ k, ∃ (Sk : Finset ℤ) (ck : ℤ → L),
      (∀ i ∈ Sk, ck i ∈ deg i) ∧ b k = ∑ i ∈ Sk, ck i := fun k => hspan (b k)
  choose Sk ck hck_mem hck_sum using hb_span
  let S : Finset ℤ := (Finset.univ.biUnion Sk) ∪ {i₀}
  let P : ℤ → (L →ₗ[F] L) := fun i =>
    b.constr F fun k => if i ∈ Sk k then ck k i else 0
  have hP_mem : ∀ (i : ℤ) (x : L), P i x ∈ deg i := by
    intro i x
    rw [← b.sum_repr x, map_sum]
    apply Submodule.sum_mem
    intro k _
    rw [map_smul]
    apply Submodule.smul_mem
    simp only [P, Module.Basis.constr_basis]
    split_ifs with h
    · exact hck_mem k i h
    · exact Submodule.zero_mem _
  have hP_sum : ∀ x : L, ∑ i ∈ S, P i x = x := by
    intro x
    have hsum_map : (∑ i ∈ S, P i) x = x := by
      have hlin : (∑ i ∈ S, P i) = LinearMap.id := by
        apply b.ext
        intro k
        rw [LinearMap.sum_apply, LinearMap.id_apply]
        have hsub : Sk k ⊆ S := by
          intro i hi
          exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hi⟩)
        calc ∑ i ∈ S, P i (b k)
            = ∑ i ∈ S, (if i ∈ Sk k then ck k i else 0) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                simp only [P, Module.Basis.constr_basis]
          _ = ∑ i ∈ Sk k, ck k i := by
                rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
          _ = b k := (hck_sum k).symm
      rw [hlin, LinearMap.id_apply]
    simpa [LinearMap.sum_apply] using hsum_map
  have hP_on_deg : ∀ (k : ℤ) (v : L), v ∈ deg k →
      (∀ i ∈ S, P i v = if i = k then v else 0) ∧ (k ∉ S → v = 0) := by
    intro k v hv
    let T := insert k S
    let c : ℤ → L := fun i => (if i ∈ S then P i v else 0) - (if i = k then v else 0)
    have hc_mem : ∀ i ∈ T, c i ∈ deg i := by
      intro i _
      dsimp only [c]
      apply Submodule.sub_mem
      · split_ifs
        · exact hP_mem i v
        · exact Submodule.zero_mem _
      · split_ifs with hik
        · subst hik; exact hv
        · exact Submodule.zero_mem _
    have hc_sum : ∑ i ∈ T, c i = 0 := by
      dsimp only [c]
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ i ∈ T, (if i ∈ S then P i v else 0) = v := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (Finset.subset_insert k S)]
        exact hP_sum v
      have h2 : ∑ i ∈ T, (if i = k then v else 0) = v := by
        rw [Finset.sum_ite_eq' T k (fun _ => v)]
        simp only [T, Finset.mem_insert_self, ↓reduceIte]
      rw [h1, h2, sub_self]
    have hc_zero := hindep T c hc_mem hc_sum
    constructor
    · intro i hi
      have h0 := hc_zero i (Finset.mem_insert_of_mem hi)
      dsimp only [c] at h0
      simp only [hi, ↓reduceIte] at h0
      exact sub_eq_zero.mp h0
    · intro hk_not
      have h0 := hc_zero k (Finset.mem_insert_self k S)
      dsimp only [c] at h0
      simpa [hk_not] using h0
  have hP_idem : ∀ i ∈ S, ∀ j ∈ S, ∀ x : L, P i (P j x) = if i = j then P i x else 0 := by
    intro i hi j _ x
    have h1 := (hP_on_deg j (P j x) (hP_mem j x)).1 i hi
    split_ifs with hij
    · subst hij; simpa using h1
    · simpa [hij] using h1
  let act : Fˣ → (L →ₗ[F] L) := fun t => ∑ i ∈ S, ((t ^ i : Fˣ) : F) • P i
  have hact_apply : ∀ (t : Fˣ) (x : L), act t x = ∑ i ∈ S, ((t ^ i : Fˣ) : F) • P i x := by
    intro t x; simp [act]
  have hact_deg : ∀ (t : Fˣ) (k : ℤ) (v : L), v ∈ deg k → act t v = ((t ^ k : Fˣ) : F) • v := by
    intro t k v hv
    rw [hact_apply]
    by_cases hk : k ∈ S
    · rw [Finset.sum_eq_single k]
      · simp [(hP_on_deg k v hv).1 k hk]
      · intro i hi hik; simp [(hP_on_deg k v hv).1 i hi, hik]
      · intro hnk; exact absurd hk hnk
    · have hv0 := (hP_on_deg k v hv).2 hk
      subst hv0
      simp
  refine ⟨act, ?_, ?_, ?_, S, P, hP_sum, hP_idem, hact_apply, i₀,
    Finset.mem_union_right _ (Finset.mem_singleton_self i₀), hi₀_ne, x₀, ?_⟩
  · intro t x y
    conv_lhs => rw [← hP_sum x, ← hP_sum y]
    rw [lie_sum_left, map_sum]
    conv_rhs => rw [hact_apply, hact_apply, lie_sum_left]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [lie_sum_right, lie_sum_right, map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hact_deg t (i + j) ⁅P i x, P j y⁆ (hlie i j _ _ (hP_mem i x) (hP_mem j y)),
      smul_lie, lie_smul, smul_smul]
    congr 1
    rw [zpow_add, Units.val_mul]
  · intro s t x
    rw [hact_apply, hact_apply, hact_apply]
    have hcomp : ∀ i ∈ S, P i (∑ j ∈ S, ((t ^ j : Fˣ) : F) • P j x) = ((t ^ i : Fˣ) : F) • P i x := by
      intro i hi
      rw [map_sum, Finset.sum_eq_single i]
      · simp [map_smul, hP_idem i hi i hi x]
      · intro j hj hji; simp [map_smul, hP_idem i hi j hj x, Ne.symm hji]
      · intro hni; exact absurd hi hni
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hcomp i hi, smul_smul, mul_zpow, Units.val_mul]
  · intro x
    rw [hact_apply]
    simp only [one_zpow, Units.val_one, one_smul]
    exact hP_sum x
  · have h1 := (hP_on_deg i₀ x₀ hx₀_mem).1 i₀ (Finset.mem_union_right _ (Finset.mem_singleton_self i₀))
    simp only [↓reduceIte] at h1
    rw [h1]
    exact hx₀_ne

/-- Backward direction of Proposition 2.1: nontrivial `G_m`-action implies nontrivial `ℤ`-grading. -/
lemma gmAction_to_zGrading
    {F L : Type*} [Field F] [Infinite F] [LieRing L] [LieAlgebra F L]
    (hGm : HasNontrivialGmAction F L) : HasNontrivialZGrading F L := by
  classical
  rcases hGm with ⟨act, hlie, _, _, S, P, hP_sum, hP_idem, hact, i₀, hi₀_mem, hi₀_ne, x₀, hx₀_ne⟩
  let deg : ℤ → Submodule F L := fun i => if i ∈ S then LinearMap.range (P i) else ⊥
  have hP_fix : ∀ (i : ℤ) (v : L), i ∈ S → v ∈ deg i → P i v = v := by
    intro i v hi hv
    simp only [deg, hi, ↓reduceIte, LinearMap.mem_range] at hv
    rcases hv with ⟨u, rfl⟩
    simpa using hP_idem i hi i hi u
  have hP_kill : ∀ (i j : ℤ) (v : L), i ∈ S → j ≠ i → v ∈ deg j → P i v = 0 := by
    intro i j v hi hji hv
    by_cases hj : j ∈ S
    · simp only [deg, hj, ↓reduceIte, LinearMap.mem_range] at hv
      rcases hv with ⟨u, rfl⟩
      simpa [Ne.symm hji] using hP_idem i hi j hj u
    · simp only [deg, hj, ↓reduceIte, Submodule.mem_bot] at hv
      rw [hv, map_zero]
  have hact_deg : ∀ (t : Fˣ) (i : ℤ) (v : L), i ∈ S → v ∈ deg i →
      act t v = ((t ^ i : Fˣ) : F) • v := by
    intro t i v hi hv
    rw [hact, Finset.sum_eq_single i]
    · rw [hP_fix i v hi hv]
    · intro k hk hki; rw [hP_kill k i v hk (Ne.symm hki) hv, smul_zero]
    · intro hni; exact absurd hi hni
  refine ⟨deg, ?_, ?_, ?_, i₀, P i₀ x₀, hi₀_ne, ?_, hx₀_ne⟩
  · intro x
    refine ⟨S, fun i => P i x, ?_, (hP_sum x).symm⟩
    intro i hi
    simp only [deg, hi, ↓reduceIte, LinearMap.mem_range]
    exact ⟨x, rfl⟩
  · intro T c hc hsum j hj
    by_cases hjS : j ∈ S
    · have h0 := congrArg (P j) hsum
      rw [map_zero, map_sum, Finset.sum_eq_single j] at h0
      · rwa [hP_fix j (c j) hjS (hc j hj)] at h0
      · intro k hk hkj; exact hP_kill j k (c k) hjS hkj (hc k hk)
      · intro hnj; exact absurd hj hnj
    · have hmem := hc j hj
      simp only [deg, hjS, ↓reduceIte, Submodule.mem_bot] at hmem
      exact hmem
  · intro i j x y hx hy
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · have hPk_zero : ∀ k ∈ S, k ≠ i + j → P k ⁅x, y⁆ = 0 := by
          intro k hk hne
          rcases exists_unit_zpow_ne_one (F := F) (sub_ne_zero.mpr hne) with ⟨t, ht⟩
          have heq : act t ⁅x, y⁆ = ((t ^ (i + j) : Fˣ) : F) • ⁅x, y⁆ := by
            rw [hlie, hact_deg t i x hi hx, hact_deg t j y hj hy, smul_lie, lie_smul, smul_smul,
              ← Units.val_mul, ← zpow_add]
          have hPeq := congrArg (P k) heq
          rw [hact, map_sum, Finset.sum_eq_single k] at hPeq
          · simp only [map_smul, hP_idem k hk k hk, ↓reduceIte] at hPeq
            have hsub : (((t ^ k : Fˣ) : F) - ((t ^ (i + j) : Fˣ) : F)) • P k ⁅x, y⁆ = 0 := by
              rw [sub_smul, hPeq, sub_self]
            have hsc_ne : ((t ^ k : Fˣ) : F) - ((t ^ (i + j) : Fˣ) : F) ≠ 0 := by
              intro h0
              have hU : t ^ k = t ^ (i + j) := Units.ext (sub_eq_zero.mp h0)
              apply ht
              rw [zpow_sub, hU, mul_inv_cancel]
            exact (smul_eq_zero.mp hsub).resolve_left hsc_ne
          · intro r hr hrk
            simp only [map_smul, hP_idem k hk r hr, Ne.symm hrk, ↓reduceIte, smul_zero]
          · intro hnk; exact absurd hk hnk
        by_cases hij : i + j ∈ S
        · simp only [deg, hij, ↓reduceIte, LinearMap.mem_range]
          refine ⟨⁅x, y⁆, ?_⟩
          conv_rhs => rw [← hP_sum ⁅x, y⁆]
          rw [Finset.sum_eq_single (i + j)]
          · intro k hk hne; exact hPk_zero k hk hne
          · intro hnij; exact absurd hij hnij
        · simp only [deg, hij, ↓reduceIte, Submodule.mem_bot]
          rw [← hP_sum ⁅x, y⁆]
          apply Finset.sum_eq_zero
          intro k hk
          exact hPk_zero k hk (fun heq => hij (heq ▸ hk))
      · simp only [deg, hj, ↓reduceIte, Submodule.mem_bot] at hy
        rw [hy, lie_zero]; exact Submodule.zero_mem _
    · simp only [deg, hi, ↓reduceIte, Submodule.mem_bot] at hx
      rw [hx, zero_lie]; exact Submodule.zero_mem _
  · simp only [deg, hi₀_mem, ↓reduceIte, LinearMap.mem_range]
    exact ⟨x₀, rfl⟩

/-- Proof of Proposition 2.1 (`prop_2_1_equiv`). -/
theorem prop_2_1_equiv_proof
    {F L : Type*} [Field F] [IsAlgClosed F] [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    (aut : AutConnData F L) (hAlg : AlgebraicGroupStructure F L aut) :
    (HasNontrivialZGrading F L ↔ HasNontrivialGmAction F L) ∧
    (HasNontrivialGmAction F L ↔ ¬aut.IsUnipotent) :=
  ⟨⟨zGrading_to_gmAction, gmAction_to_zGrading⟩, hAlg.torus_iff_not_unipotent⟩

end PremetStrade

end
