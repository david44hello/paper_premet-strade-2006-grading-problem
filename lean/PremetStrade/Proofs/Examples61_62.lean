/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import PremetStrade.Defs.SkryabinForms
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.Interval

@[expose] public section

namespace PremetStrade

private lemma mem_dom_iff {m n a b : ℕ} :
    (a, b) ∈ (Finset.product (Finset.range m) (Finset.range n)).erase (0, 0) ↔
      (a ≠ 0 ∨ b ≠ 0) ∧ a < m ∧ b < n := by
  rw [Finset.product_eq_sprod, Finset.mem_erase, Finset.mem_product, Finset.mem_range,
    Finset.mem_range, ne_eq, Prod.mk.injEq, not_and_or]

private lemma ex61_card_dom :
    ((Finset.product (Finset.range 25) (Finset.range 5)).erase (0, 0)).card = 124 := by
  rw [Finset.product_eq_sprod]
  have hmem : (0, 0) ∈ Finset.range 25 ×ˢ Finset.range 5 := by decide
  rw [Finset.card_erase_of_mem hmem, Finset.card_product, Finset.card_range, Finset.card_range]

private lemma ex61_filter_zero :
    (((Finset.product (Finset.range 25) (Finset.range 5)).erase (0, 0)).filter
      fun ab => 6 * (ab.2 : ℤ) - (ab.1 : ℤ) - 5 = 0) =
      {(1, 1), (7, 2), (13, 3), (19, 4)} := by
  ext ⟨a, b⟩
  simp only [Finset.mem_filter, mem_dom_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  omega

private lemma ex61_image_deg :
    (((Finset.product (Finset.range 25) (Finset.range 5)).erase (0, 0)).image
      fun ab => 6 * (ab.2 : ℤ) - (ab.1 : ℤ) - 5) = Finset.Icc (-29 : ℤ) 19 := by
  ext d
  simp only [Finset.mem_image, Prod.exists, mem_dom_iff, Finset.mem_Icc]
  constructor
  · rintro ⟨a, b, ⟨_, ha, hb⟩, rfl⟩
    omega
  · intro ⟨hd1, hd2⟩
    by_cases h : d ≤ -6
    · exact ⟨(-d - 5).toNat, 0, ⟨Or.inl (by omega), by omega, by omega⟩, by omega⟩
    · exact ⟨(19 - d).toNat, 4, ⟨Or.inr (by omega), by omega, by omega⟩, by omega⟩

private lemma ex61_plateau (d : ℤ) (hd : d ∈ Finset.Icc (-11 : ℤ) 1) :
    (((Finset.product (Finset.range 25) (Finset.range 5)).erase (0, 0)).filter
      fun ab => 6 * (ab.2 : ℤ) - (ab.1 : ℤ) - 5 = d).card = 4 := by
  rw [Finset.mem_Icc] at hd
  by_cases h : d ≤ -6
  · have hset :
        (((Finset.product (Finset.range 25) (Finset.range 5)).erase (0, 0)).filter
          fun ab => 6 * (ab.2 : ℤ) - (ab.1 : ℤ) - 5 = d) =
        (Finset.range 4).image (fun (b : ℕ) => ((6 * (b : ℤ) - d - 5).toNat, b)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, mem_dom_iff, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
      constructor
      · intro ⟨⟨_, ha, hb⟩, heq⟩
        exact ⟨b, by omega, by omega, rfl⟩
      · rintro ⟨b', hb', ha', rfl⟩
        exact ⟨⟨Or.inl (by omega), by omega, by omega⟩, by omega⟩
    rw [hset, Finset.card_image_of_injective]
    · exact Finset.card_range 4
    · intro b₁ b₂ hpair
      exact congrArg Prod.snd hpair
  · have hset :
        (((Finset.product (Finset.range 25) (Finset.range 5)).erase (0, 0)).filter
          fun ab => 6 * (ab.2 : ℤ) - (ab.1 : ℤ) - 5 = d) =
        (Finset.Icc (1 : ℕ) 4).image (fun (b : ℕ) => ((6 * (b : ℤ) - d - 5).toNat, b)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, mem_dom_iff, Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq]
      constructor
      · intro ⟨⟨hne, ha, hb⟩, heq⟩
        exact ⟨b, ⟨by omega, by omega⟩, by omega, rfl⟩
      · rintro ⟨b', ⟨hb1, hb2⟩, ha', rfl⟩
        exact ⟨⟨Or.inr (by omega), by omega, by omega⟩, by omega⟩
    rw [hset, Finset.card_image_of_injective]
    · decide
    · intro b₁ b₂ hpair
      exact congrArg Prod.snd hpair

/-- Proof of Example 6.1 (`ex_6_1_type3`). -/
theorem ex_6_1_type3_proof :
    let b := ex61TypeIIIBlock
    let nf : SkryabinNormalForm (ZMod 5) := ⟨[.typeIII b], List.cons_ne_nil _ _⟩
    let prim : (Fin 2 → ℤ) × ℤ := thm31PrimitiveWeights 5 nf
    let dom := (Finset.product (Finset.range 25) (Finset.range 5)).erase (0, 0)
    let deg : ℕ × ℕ → ℤ := fun ab => 6 * (ab.2 : ℤ) - (ab.1 : ℤ) - 5
    b.denomD 5 = 20 ∧
    b.cMin 5 = 5 ∧
    nf.L_III 5 = 5 ∧
    prim.1 0 = -1 ∧ prim.1 1 = 6 ∧ prim.2 = 5 ∧
    dom.card = 124 ∧
    (dom.filter fun ab => deg ab = 0).card = 4 ∧
    (dom.image deg).card = 49 ∧
    (∀ ab ∈ dom, -29 ≤ deg ab ∧ deg ab ≤ 19) ∧
    (∀ d ∈ Finset.Icc (-11 : ℤ) 1, (dom.filter fun ab => deg ab = d).card = 4) := by
  dsimp only
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ex61_card_dom, ?_, ?_, ?_, ?_⟩
  · rw [ex61_filter_zero]
    decide
  · rw [ex61_image_deg]
    decide
  · intro ⟨a, b⟩ hab
    rw [mem_dom_iff] at hab
    omega
  · intro d hd
    exact ex61_plateau d hd

private lemma ex62_card_dom :
    ((Finset.product (Finset.range 5) (Finset.range 5)).erase (0, 0)).card = 24 := by
  rw [Finset.product_eq_sprod]
  have hmem : (0, 0) ∈ Finset.range 5 ×ˢ Finset.range 5 := by decide
  rw [Finset.card_erase_of_mem hmem, Finset.card_product, Finset.card_range]

private lemma ex62_image_deg :
    (((Finset.product (Finset.range 5) (Finset.range 5)).erase (0, 0)).image
      fun ab => (ab.1 : ℤ) - (ab.2 : ℤ)) = Finset.Icc (-4 : ℤ) 4 := by
  ext d
  simp only [Finset.mem_image, Prod.exists, mem_dom_iff, Finset.mem_Icc]
  constructor
  · rintro ⟨a, b, ⟨_, ha, hb⟩, rfl⟩
    omega
  · intro ⟨hd1, hd2⟩
    by_cases h0 : d = 0
    · exact ⟨1, 1, ⟨Or.inl (by omega), by omega, by omega⟩, by omega⟩
    · by_cases hpos : 0 < d
      · exact ⟨d.toNat, 0, ⟨Or.inl (by omega), by omega, by omega⟩, by omega⟩
      · exact ⟨0, (-d).toNat, ⟨Or.inr (by omega), by omega, by omega⟩, by omega⟩

private lemma ex62_fiber_card (d : ℤ) (hd : d ∈ Finset.Icc (-4 : ℤ) 4) :
    (((Finset.product (Finset.range 5) (Finset.range 5)).erase (0, 0)).filter
      fun ab => (ab.1 : ℤ) - (ab.2 : ℤ) = d).card =
      if d = 0 then 4 else 5 - d.natAbs := by
  rw [Finset.mem_Icc] at hd
  by_cases h0 : d = 0
  · subst h0
    simp only [↓reduceIte]
    have hset :
        (((Finset.product (Finset.range 5) (Finset.range 5)).erase (0, 0)).filter
          fun ab => (ab.1 : ℤ) - (ab.2 : ℤ) = 0) =
        {(1, 1), (2, 2), (3, 3), (4, 4)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, mem_dom_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega
    rw [hset]
    decide
  · simp only [h0, ↓reduceIte]
    by_cases hpos : 0 < d
    · have hset :
          (((Finset.product (Finset.range 5) (Finset.range 5)).erase (0, 0)).filter
            fun ab => (ab.1 : ℤ) - (ab.2 : ℤ) = d) =
          (Finset.range (5 - d.natAbs)).image (fun (b : ℕ) => (b + d.natAbs, b)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, mem_dom_iff, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
        constructor
        · intro ⟨⟨_, ha, hb⟩, heq⟩
          exact ⟨b, by omega, by omega, rfl⟩
        · rintro ⟨b', hb', ha', rfl⟩
          exact ⟨⟨Or.inl (by omega), by omega, by omega⟩, by omega⟩
      rw [hset, Finset.card_image_of_injective, Finset.card_range]
      intro b₁ b₂ hpair
      exact congrArg Prod.snd hpair
    · have hset :
          (((Finset.product (Finset.range 5) (Finset.range 5)).erase (0, 0)).filter
            fun ab => (ab.1 : ℤ) - (ab.2 : ℤ) = d) =
          (Finset.range (5 - d.natAbs)).image (fun (a : ℕ) => (a, a + d.natAbs)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, mem_dom_iff, Finset.mem_image, Finset.mem_range, Prod.mk.injEq]
        constructor
        · intro ⟨⟨_, ha, hb⟩, heq⟩
          exact ⟨a, by omega, rfl, by omega⟩
        · rintro ⟨a', ha', rfl, hb'⟩
          exact ⟨⟨Or.inr (by omega), by omega, by omega⟩, by omega⟩
      rw [hset, Finset.card_image_of_injective, Finset.card_range]
      intro a₁ a₂ hpair
      exact congrArg Prod.fst hpair

/-- Proof of Example 6.2 (`ex_6_2_type2`). -/
theorem ex_6_2_type2_proof :
    let h2 : (2 : ZMod 5) ≠ 0 := fun h => Nat.noConfusion (congrArg ZMod.val h)
    let b := ex62TypeIIBlock (ZMod 5) h2
    let nf : SkryabinNormalForm (ZMod 5) := ⟨[.typeII b], List.cons_ne_nil _ _⟩
    let prim : (Fin 2 → ℤ) × ℤ := thm31PrimitiveWeights 5 nf
    let dom := (Finset.product (Finset.range 5) (Finset.range 5)).erase (0, 0)
    let deg : ℕ × ℕ → ℤ := fun ab => (ab.1 : ℤ) - (ab.2 : ℤ)
    b.isSelfDual ∧
    prim.1 0 = 1 ∧ prim.1 1 = -1 ∧ prim.2 = 0 ∧
    dom.card = 24 ∧
    (dom.image deg).card = 9 ∧
    (dom.filter fun ab => deg ab = 0).card = 4 ∧
    (∀ d ∈ Finset.Icc (-4 : ℤ) 4,
      (dom.filter fun ab => deg ab = d).card =
        if d = 0 then 4 else 5 - d.natAbs) := by
  dsimp only
  refine ⟨⟨⟨0, Nat.one_pos⟩, fun i => rfl⟩, by decide, by decide, by decide, ex62_card_dom, ?_, ?_, ?_⟩
  · rw [ex62_image_deg]
    decide
  · simpa using ex62_fiber_card 0 (by decide)
  · intro d hd
    exact ex62_fiber_card d hd

end PremetStrade

end
