/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import PremetStrade.Defs.ReductiveModel
public import PremetStrade.Proofs.Prop52
public import PremetStrade.Proofs.Thm31
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace PremetStrade

/-! ### Subgroup Generator and Type I Divisibility Lemmas -/

lemma int_subgroup_generator {S : ℤ → Prop}
    (h0 : S 0) (hadd : ∀ a b, S a → S b → S (a + b)) (hneg : ∀ a, S a → S (-a))
    {N : ℕ} (hN_pos : 0 < N) (hSN : S (N : ℤ)) :
    ∃ g : ℕ, 0 < g ∧ g ∣ N ∧ ∀ c : ℤ, S c ↔ (g : ℤ) ∣ c := by
  classical
  have hmul : ∀ (k : ℤ) (a : ℤ), S a → S (k * a) := by
    intro k a ha
    have hnat : ∀ n : ℕ, S ((n : ℤ) * a) := by
      intro n
      induction n with
      | zero => simpa using h0
      | succ n ih =>
        have : ((n + 1 : ℕ) : ℤ) * a = (n : ℤ) * a + a := by push_cast; ring
        rw [this]; exact hadd _ _ ih ha
    cases k with
    | ofNat n => exact hnat n
    | negSucc n =>
      have : Int.negSucc n * a = -(((n + 1 : ℕ) : ℤ) * a) := by
        rw [Int.negSucc_eq]; push_cast; ring
      rw [this]; exact hneg _ (hnat (n + 1))
  have hex : ∃ n : ℕ, 0 < n ∧ S (n : ℤ) := ⟨N, hN_pos, hSN⟩
  let g := Nat.find hex
  have hg_spec : 0 < g ∧ S (g : ℤ) := Nat.find_spec hex
  have hg_min : ∀ m : ℕ, 0 < m → m < g → ¬S (m : ℤ) := fun m hm hlt hSm =>
    Nat.find_min hex hlt ⟨hm, hSm⟩
  have hiff : ∀ c : ℤ, S c ↔ (g : ℤ) ∣ c := by
    intro c
    constructor
    · intro hSc
      have hrem : S (c % (g : ℤ)) := by
        have hdecomp : c % (g : ℤ) = c + (-(c / (g : ℤ))) * (g : ℤ) := by
          have := Int.mul_ediv_add_emod c (g : ℤ); linarith
        rw [hdecomp]
        exact hadd _ _ hSc (hmul _ _ hg_spec.2)
      have hnn : 0 ≤ c % (g : ℤ) := Int.emod_nonneg c (by omega)
      have hlt : c % (g : ℤ) < (g : ℤ) := Int.emod_lt_of_pos c (by omega)
      have hrem0 : c % (g : ℤ) = 0 := by
        by_contra hne
        have hpos : 0 < (c % (g : ℤ)).toNat := by omega
        have hlt_nat : (c % (g : ℤ)).toNat < g := by omega
        have hcast : (((c % (g : ℤ)).toNat : ℕ) : ℤ) = c % (g : ℤ) := Int.toNat_of_nonneg hnn
        exact hg_min _ hpos hlt_nat (hcast.symm ▸ hrem)
      exact Int.dvd_of_emod_eq_zero hrem0
    · rintro ⟨q, rfl⟩
      rw [mul_comm]; exact hmul q (g : ℤ) hg_spec.2
  exact ⟨g, hg_spec.1, Int.ofNat_dvd.mp ((hiff (N : ℤ)).mp hSN), hiff⟩

/-- Homogeneous Type I recurrence forces `u α = p^{f_α} * u α0`. -/
lemma typeI_homog_sol {p : ℕ} (hp : 0 < p) (b : TypeIBlock)
    {u v : Fin b.n → ℤ}
    (huv : ∀ α : Fin b.n, u α + v α = 0)
    (hedge : ∀ (α : Fin b.n) (h : α.val + 1 < b.n),
      (p : ℤ) ^ b.k α * u α + (p : ℤ) ^ b.l ⟨α.val + 1, h⟩ * v ⟨α.val + 1, h⟩ = 0)
    (α0 : Fin b.n) (hα0 : frobExp b.hn b.k b.l α0 = 0) :
    ∀ α : Fin b.n, u α = u α0 * (p : ℤ) ^ frobExp b.hn b.k b.l α := by
  have hrel : ∀ (m : ℕ) (hm : m < b.n),
      (p : ℤ) ^ frobExp b.hn b.k b.l ⟨0, b.hn⟩ * u ⟨m, hm⟩ =
      (p : ℤ) ^ frobExp b.hn b.k b.l ⟨m, hm⟩ * u ⟨0, b.hn⟩ := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hm' : m < b.n := Nat.lt_of_succ_lt hm
      have hih := ih hm'
      have hstep := frobExp_step b.hn b.k b.l ⟨m, hm'⟩ hm
      have he := hedge ⟨m, hm'⟩ hm
      have hv := huv ⟨m + 1, hm⟩
      dsimp only at he hstep
      have hv' : v ⟨m + 1, hm⟩ = -u ⟨m + 1, hm⟩ := by linarith
      rw [hv', mul_neg] at he
      have hu_step : (p : ℤ) ^ b.l ⟨m + 1, hm⟩ * u ⟨m + 1, hm⟩ =
          (p : ℤ) ^ b.k ⟨m, hm'⟩ * u ⟨m, hm'⟩ := by linarith
      apply Int.eq_of_mul_eq_mul_left (show (p : ℤ) ^ b.l ⟨m + 1, hm⟩ ≠ 0 by positivity)
      calc (p : ℤ) ^ b.l ⟨m + 1, hm⟩ * ((p : ℤ) ^ frobExp b.hn b.k b.l ⟨0, b.hn⟩ * u ⟨m + 1, hm⟩)
          = (p : ℤ) ^ frobExp b.hn b.k b.l ⟨0, b.hn⟩ * ((p : ℤ) ^ b.l ⟨m + 1, hm⟩ * u ⟨m + 1, hm⟩) := by ring
        _ = (p : ℤ) ^ frobExp b.hn b.k b.l ⟨0, b.hn⟩ * ((p : ℤ) ^ b.k ⟨m, hm'⟩ * u ⟨m, hm'⟩) := by rw [hu_step]
        _ = (p : ℤ) ^ b.k ⟨m, hm'⟩ * ((p : ℤ) ^ frobExp b.hn b.k b.l ⟨0, b.hn⟩ * u ⟨m, hm'⟩) := by ring
        _ = (p : ℤ) ^ b.k ⟨m, hm'⟩ * ((p : ℤ) ^ frobExp b.hn b.k b.l ⟨m, hm'⟩ * u ⟨0, b.hn⟩) := by rw [hih]
        _ = (p : ℤ) ^ (b.k ⟨m, hm'⟩ + frobExp b.hn b.k b.l ⟨m, hm'⟩) * u ⟨0, b.hn⟩ := by
            rw [← mul_assoc, ← pow_add]
        _ = (p : ℤ) ^ (b.l ⟨m + 1, hm⟩ + frobExp b.hn b.k b.l ⟨m + 1, hm⟩) * u ⟨0, b.hn⟩ := by
            rw [hstep]
        _ = (p : ℤ) ^ b.l ⟨m + 1, hm⟩ * ((p : ℤ) ^ frobExp b.hn b.k b.l ⟨m + 1, hm⟩ * u ⟨0, b.hn⟩) := by
            rw [pow_add, mul_assoc]
  have h0 := hrel α0.val α0.isLt
  have h0' : (p : ℤ) ^ frobExp b.hn b.k b.l ⟨0, b.hn⟩ * u α0 = u ⟨0, b.hn⟩ := by
    have : (⟨α0.val, α0.isLt⟩ : Fin b.n) = α0 := rfl
    rw [this, hα0, pow_zero, one_mul] at h0
    exact h0
  intro α
  have hα := hrel α.val α.isLt
  have hα_eq : (⟨α.val, α.isLt⟩ : Fin b.n) = α := rfl
  rw [hα_eq, ← h0'] at hα
  apply Int.eq_of_mul_eq_mul_left (show (p : ℤ) ^ frobExp b.hn b.k b.l ⟨0, b.hn⟩ ≠ 0 by positivity)
  calc (p : ℤ) ^ frobExp b.hn b.k b.l ⟨0, b.hn⟩ * u α
      = (p : ℤ) ^ frobExp b.hn b.k b.l α * ((p : ℤ) ^ frobExp b.hn b.k b.l ⟨0, b.hn⟩ * u α0) := hα
    _ = (p : ℤ) ^ frobExp b.hn b.k b.l ⟨0, b.hn⟩ * (u α0 * (p : ℤ) ^ frobExp b.hn b.k b.l α) := by ring

private def typeIPowU (p : ℕ) (b : TypeIBlock) (c : ℤ) : (m : ℕ) → m < b.n → ℤ
  | 0, _ => c
  | m + 1, hm =>
    let prev := typeIPowU p b c m (Nat.lt_of_succ_lt hm)
    ((p : ℤ) ^ b.k ⟨m, Nat.lt_of_succ_lt hm⟩ * prev +
      c * ((p : ℤ) ^ b.l ⟨m + 1, hm⟩ - 1)) / (p : ℤ) ^ b.l ⟨m + 1, hm⟩

private lemma typeI_exists_pow_sol {p : ℕ} (hp : 0 < p) (b : TypeIBlock) :
    let c : ℤ := ((p ^ (∑ r : Fin b.n, b.l r) : ℕ) : ℤ)
    ∃ u v : Fin b.n → ℤ,
      (∀ α : Fin b.n, u α + v α = c) ∧
      (∀ (α : Fin b.n) (h : α.val + 1 < b.n),
        (p : ℤ) ^ b.k α * u α + (p : ℤ) ^ b.l ⟨α.val + 1, h⟩ * v ⟨α.val + 1, h⟩ = c) := by
  set M := ∑ r : Fin b.n, b.l r
  set c : ℤ := ((p ^ M : ℕ) : ℤ)
  have htail_le : ∀ m : ℕ, (∑ r : Fin b.n, if m < r.val then b.l r else 0) ≤ M := fun m =>
    Finset.sum_le_sum fun r _ => by split_ifs <;> omega
  have htail_split : ∀ (m : ℕ) (hm : m + 1 < b.n),
      (∑ r : Fin b.n, if m < r.val then b.l r else 0) =
      b.l ⟨m + 1, hm⟩ + ∑ r : Fin b.n, if m + 1 < r.val then b.l r else 0 := by
    intro m hm
    let m1 : Fin b.n := ⟨m + 1, hm⟩
    have hpt : ∀ r : Fin b.n,
        (if m < r.val then b.l r else 0) =
        (if r = m1 then b.l r else 0) + (if m + 1 < r.val then b.l r else 0) := by
      intro r
      by_cases hr : r = m1
      · subst hr; dsimp only [m1]; split_ifs <;> omega
      · have : r.val ≠ m + 1 := fun heq => hr (Fin.ext heq)
        split_ifs <;> omega
    simp_rw [hpt, Finset.sum_add_distrib]
    simp [m1]
  have hdvd_tail : ∀ (m : ℕ) (hm : m < b.n),
      (p : ℤ) ^ (∑ r : Fin b.n, if m < r.val then b.l r else 0) ∣ typeIPowU p b c m hm := by
    intro m
    induction m with
    | zero =>
      intro hm
      change (p : ℤ) ^ (∑ r : Fin b.n, if 0 < r.val then b.l r else 0) ∣ (p : ℤ) ^ M
      exact pow_dvd_pow (p : ℤ) (htail_le 0)
    | succ m ih =>
      intro hm
      have hm' : m < b.n := Nat.lt_of_succ_lt hm
      have hih := ih hm'
      have hsp := htail_split m hm
      have hnum : (p : ℤ) ^ (b.l ⟨m + 1, hm⟩ + ∑ r : Fin b.n, if m + 1 < r.val then b.l r else 0) ∣
          ((p : ℤ) ^ b.k ⟨m, hm'⟩ * typeIPowU p b c m hm' +
            c * ((p : ℤ) ^ b.l ⟨m + 1, hm⟩ - 1)) := by
        rw [← hsp]
        apply dvd_add
        · exact dvd_mul_of_dvd_right hih _
        · have hc_dvd : (p : ℤ) ^ (∑ r : Fin b.n, if m < r.val then b.l r else 0) ∣ c := by
            change _ ∣ (p : ℤ) ^ M
            exact pow_dvd_pow (p : ℤ) (htail_le m)
          exact dvd_mul_of_dvd_left hc_dvd _
      rw [pow_add] at hnum
      rcases hnum with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      dsimp only [typeIPowU]
      rw [hq, mul_assoc, Int.mul_ediv_cancel_left _ (show (p : ℤ) ^ b.l ⟨m + 1, hm⟩ ≠ 0 by positivity)]
  refine ⟨fun α => typeIPowU p b c α.val α.isLt, fun α => c - typeIPowU p b c α.val α.isLt, ?_, ?_⟩
  · intro α; ring
  · intro α h
    have hsp := htail_split α.val h
    have hprev_dvd : (p : ℤ) ^ b.l ⟨α.val + 1, h⟩ ∣ typeIPowU p b c α.val α.isLt := by
      have h1 := hdvd_tail α.val α.isLt
      rw [hsp, pow_add] at h1
      exact dvd_trans (dvd_mul_right _ _) h1
    have hc_dvd : (p : ℤ) ^ b.l ⟨α.val + 1, h⟩ ∣ c := by
      have hle : b.l ⟨α.val + 1, h⟩ ≤ M :=
        Finset.single_le_sum (f := b.l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
      exact pow_dvd_pow (p : ℤ) hle
    have hnum_dvd : (p : ℤ) ^ b.l ⟨α.val + 1, h⟩ ∣
        ((p : ℤ) ^ b.k α * typeIPowU p b c α.val α.isLt +
          c * ((p : ℤ) ^ b.l ⟨α.val + 1, h⟩ - 1)) :=
      dvd_add (dvd_mul_of_dvd_right hprev_dvd _) (dvd_mul_of_dvd_left hc_dvd _)
    have hnext : (p : ℤ) ^ b.l ⟨α.val + 1, h⟩ * typeIPowU p b c (α.val + 1) h =
        (p : ℤ) ^ b.k α * typeIPowU p b c α.val α.isLt +
          c * ((p : ℤ) ^ b.l ⟨α.val + 1, h⟩ - 1) := by
      dsimp only [typeIPowU]
      exact Int.mul_ediv_cancel' hnum_dvd
    have hmul : (p : ℤ) ^ b.l ⟨α.val + 1, h⟩ * (c - typeIPowU p b c (α.val + 1) h) =
        (p : ℤ) ^ b.l ⟨α.val + 1, h⟩ * c - (p : ℤ) ^ b.l ⟨α.val + 1, h⟩ * typeIPowU p b c (α.val + 1) h := by ring
    dsimp only at hnext ⊢
    rw [hmul, hnext]
    ring

lemma typeI_nsd_conformal_ideal {p : ℕ} (hp : Nat.Prime p) (b : TypeIBlock) :
    ∃ a : ℕ, ∀ c : ℤ,
      (∃ u v : Fin b.n → ℤ,
        (∀ α : Fin b.n, u α + v α = c) ∧
        (∀ (α : Fin b.n) (h : α.val + 1 < b.n),
          (p : ℤ) ^ b.k α * u α + (p : ℤ) ^ b.l ⟨α.val + 1, h⟩ * v ⟨α.val + 1, h⟩ = c)) ↔
      ((p ^ a : ℕ) : ℤ) ∣ c := by
  let S : ℤ → Prop := fun c =>
    ∃ u v : Fin b.n → ℤ,
      (∀ α : Fin b.n, u α + v α = c) ∧
      (∀ (α : Fin b.n) (h : α.val + 1 < b.n),
        (p : ℤ) ^ b.k α * u α + (p : ℤ) ^ b.l ⟨α.val + 1, h⟩ * v ⟨α.val + 1, h⟩ = c)
  have h0 : S 0 := ⟨fun _ => 0, fun _ => 0, fun _ => by simp, fun _ _ => by simp⟩
  have hadd : ∀ a c, S a → S c → S (a + c) := by
    rintro a c ⟨u1, v1, h1, e1⟩ ⟨u2, v2, h2, e2⟩
    refine ⟨fun α => u1 α + u2 α, fun α => v1 α + v2 α, fun α => by linarith [h1 α, h2 α],
      fun α h => by have := e1 α h; have := e2 α h; linarith⟩
  have hneg : ∀ a, S a → S (-a) := by
    rintro a ⟨u, v, h1, e1⟩
    refine ⟨fun α => -u α, fun α => -v α, fun α => by linarith [h1 α],
      fun α h => by have := e1 α h; linarith⟩
  have hpow := typeI_exists_pow_sol hp.pos b
  rcases int_subgroup_generator h0 hadd hneg (pow_pos hp.pos _) hpow with ⟨g, _, hgdvd, hiff⟩
  rcases (Nat.dvd_prime_pow hp).mp hgdvd with ⟨a, _, rfl⟩
  exact ⟨a, hiff⟩

lemma typeI_sd_even {p : ℕ} (b : TypeIBlock) (hsd : b.isSelfDual) {c : ℤ} {u : Fin b.n → ℤ}
    (huv : ∀ α : Fin b.n, u α + u α.rev = c)
    (hedge : ∀ (α : Fin b.n) (h : α.val + 1 < b.n),
      (p : ℤ) ^ b.k α * u α + (p : ℤ) ^ b.l ⟨α.val + 1, h⟩ * u (⟨α.val + 1, h⟩ : Fin b.n).rev = c) :
    (2 : ℤ) ∣ c := by
  by_cases hodd : b.n % 2 = 1
  · let μ : Fin b.n := ⟨b.n / 2, by have := b.hn; omega⟩
    have hrev : μ.rev = μ := by ext; simp [μ, Fin.val_rev]; omega
    have h := huv μ
    rw [hrev] at h
    exact ⟨u μ, by linarith⟩
  · have hge2 : 2 ≤ b.n := by have := b.hn; omega
    let μ : Fin b.n := ⟨b.n / 2 - 1, by omega⟩
    have hlt : μ.val + 1 < b.n := by dsimp [μ]; omega
    have hrev : (⟨μ.val + 1, hlt⟩ : Fin b.n).rev = μ := by
      ext; simp [μ, Fin.val_rev]; omega
    have hkl : b.l ⟨μ.val + 1, hlt⟩ = b.k μ := by
      have := hsd μ
      have hrev2 : μ.rev = ⟨μ.val + 1, hlt⟩ := by ext; simp [μ, Fin.val_rev]; omega
      rw [hrev2] at this; exact this.symm
    have h := hedge μ hlt
    rw [hrev, hkl] at h
    exact ⟨(p : ℤ) ^ b.k μ * u μ, by linarith⟩

lemma typeI_sd_conformal_ideal {p : ℕ} (hp : Nat.Prime p)
    (b : TypeIBlock) (hsd : b.isSelfDual) :
    ∃ a : ℕ, ∀ c : ℤ,
      (∃ u : Fin b.n → ℤ,
        (∀ α : Fin b.n, u α + u α.rev = c) ∧
        (∀ (α : Fin b.n) (h : α.val + 1 < b.n),
          (p : ℤ) ^ b.k α * u α + (p : ℤ) ^ b.l ⟨α.val + 1, h⟩ * u (⟨α.val + 1, h⟩ : Fin b.n).rev = c)) ↔
      ((2 * p ^ a : ℕ) : ℤ) ∣ c := by
  let S : ℤ → Prop := fun c =>
    ∃ u : Fin b.n → ℤ,
      (∀ α : Fin b.n, u α + u α.rev = c) ∧
      (∀ (α : Fin b.n) (h : α.val + 1 < b.n),
        (p : ℤ) ^ b.k α * u α + (p : ℤ) ^ b.l ⟨α.val + 1, h⟩ * u (⟨α.val + 1, h⟩ : Fin b.n).rev = c)
  have h0 : S 0 := ⟨fun _ => 0, fun _ => by simp, fun _ _ => by simp⟩
  have hadd : ∀ a c, S a → S c → S (a + c) := by
    rintro a c ⟨u1, h1, e1⟩ ⟨u2, h2, e2⟩
    refine ⟨fun α => u1 α + u2 α, fun α => by linarith [h1 α, h2 α],
      fun α h => by have := e1 α h; have := e2 α h; linarith⟩
  have hneg : ∀ a, S a → S (-a) := by
    rintro a ⟨u, h1, e1⟩
    refine ⟨fun α => -u α, fun α => by linarith [h1 α],
      fun α h => by have := e1 α h; linarith⟩
  have h2pow : S ((2 * p ^ (∑ r : Fin b.n, b.l r) : ℕ) : ℤ) := by
    rcases typeI_exists_pow_sol hp.pos b with ⟨u0, v0, h0uv, h0e⟩
    set c0 : ℤ := ((p ^ (∑ r : Fin b.n, b.l r) : ℕ) : ℤ)
    refine ⟨fun α => u0 α + v0 α.rev, ?_, ?_⟩
    · intro α
      have h1 := h0uv α
      have h2 := h0uv α.rev
      dsimp only
      rw [Fin.rev_rev]
      dsimp only [c0] at h1 h2
      push_cast at h1 h2 ⊢
      linarith
    · intro α h
      let β : Fin b.n := (⟨α.val + 1, h⟩ : Fin b.n).rev
      have hβ_lt : β.val + 1 < b.n := by simp [β, Fin.val_rev]; omega
      have hβ_succ : (⟨β.val + 1, hβ_lt⟩ : Fin b.n) = α.rev := by
        ext; simp [β, Fin.val_rev]; omega
      have h1 := h0e α h
      have h2 := h0e β hβ_lt
      rw [hβ_succ] at h2
      have hkα : b.k α = b.l α.rev := hsd α
      have hlα1 : b.l ⟨α.val + 1, h⟩ = b.k β := by
        have := hsd β
        simpa [β, Fin.rev_rev] using this.symm
      dsimp only
      rw [show (⟨α.val + 1, h⟩ : Fin b.n).rev.rev = ⟨α.val + 1, h⟩ from Fin.rev_rev _]
      push_cast
      calc (p : ℤ) ^ b.k α * (u0 α + v0 α.rev) +
            (p : ℤ) ^ b.l ⟨α.val + 1, h⟩ * (u0 β + v0 ⟨α.val + 1, h⟩)
          = ((p : ℤ) ^ b.k α * u0 α + (p : ℤ) ^ b.l ⟨α.val + 1, h⟩ * v0 ⟨α.val + 1, h⟩) +
            ((p : ℤ) ^ b.k β * u0 β + (p : ℤ) ^ b.l α.rev * v0 α.rev) := by
              rw [← hkα, ← hlα1]; ring
        _ = c0 + c0 := by rw [h1, h2]
        _ = 2 * c0 := by ring
  rcases int_subgroup_generator h0 hadd hneg (Nat.mul_pos (by omega) (pow_pos hp.pos _)) h2pow with
    ⟨g, _, hgdvd, hiff⟩
  have h2dvd : 2 ∣ g := by
    rcases (hiff (g : ℤ)).mpr (dvd_refl _) with ⟨u, huv, hedge⟩
    exact Int.ofNat_dvd.mp (typeI_sd_even b hsd huv hedge)
  rcases h2dvd with ⟨g', rfl⟩
  have hg'_dvd : g' ∣ p ^ (∑ r : Fin b.n, b.l r) :=
    (Nat.mul_dvd_mul_iff_left (show 0 < 2 by omega)).mp hgdvd
  rcases (Nat.dvd_prime_pow hp).mp hg'_dvd with ⟨a, _, rfl⟩
  exact ⟨a, hiff⟩

/-! ### Auxiliary Arithmetic for `cMin`, `L_III`, and `Fˣ` -/

lemma lcm_pow_prime_eq {p : ℕ} (hp : Nat.Prime p) (A L : ℕ) (hL : 0 < L) :
    ∃ κ : ℕ, Nat.lcm (p ^ A) L = p ^ κ * L := by
  let v := L.factorization p
  have hv_dvd : p ^ v ∣ L := Nat.ordProj_dvd L p
  set m := L / p ^ v
  have hL_eq : L = p ^ v * m := (Nat.mul_div_cancel' hv_dvd).symm
  have hm_cop : Nat.Coprime p m := by
    rw [hp.coprime_iff_not_dvd]
    exact Nat.not_dvd_ordCompl hp (Nat.ne_of_gt hL)
  refine ⟨A - v, ?_⟩
  have hlcm : Nat.lcm (p ^ A) (p ^ v * m) = p ^ max A v * m := by
    have h1 : Nat.lcm (p ^ A) (p ^ v) = p ^ max A v := by
      by_cases h : A ≤ v
      · rw [max_eq_right h, Nat.lcm_eq_right (Nat.pow_dvd_pow p h)]
      · rw [max_eq_left (by omega), Nat.lcm_eq_left (Nat.pow_dvd_pow p (by omega))]
    apply Nat.dvd_antisymm
    · apply Nat.lcm_dvd
      · exact dvd_trans (Nat.pow_dvd_pow p (le_max_left A v)) (dvd_mul_right _ _)
      · exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p (le_max_right A v)) m
    · have hpm : p ^ max A v ∣ Nat.lcm (p ^ A) (p ^ v * m) := by
        rw [← h1]
        exact Nat.lcm_dvd (Nat.dvd_lcm_left _ _) (dvd_trans (dvd_mul_right _ _) (Nat.dvd_lcm_right _ _))
      have hm_dvd : m ∣ Nat.lcm (p ^ A) (p ^ v * m) :=
        dvd_trans (dvd_mul_left _ _) (Nat.dvd_lcm_right _ _)
      exact (hm_cop.pow_left (max A v)).mul_dvd_of_dvd_of_dvd hpm hm_dvd
  conv_lhs => rw [hL_eq]
  rw [hlcm]
  conv_rhs => rw [hL_eq]
  rw [← mul_assoc, ← pow_add]
  congr 2
  omega

lemma units_pow_char_pow_eq_one {F : Type*} [Field F] {p : ℕ} [CharP F p]
    (hp : Nat.Prime p) (x : Fˣ) (κ : ℕ) (h : x ^ (p ^ κ) = 1) : x = 1 := by
  apply Units.ext
  have hF : (x : F) ^ (p ^ κ) = 1 := by
    rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
  have hsub : ((x : F) - 1) ^ (p ^ κ) = 0 := by
    have hadd : (((x : F) - 1) + 1) ^ (p ^ κ) = ((x : F) - 1) ^ (p ^ κ) + (1 : F) ^ (p ^ κ) :=
      pow_char_pow_add hp _ _ κ
    rw [sub_add_cancel, one_pow, hF] at hadd
    have : ((x : F) - 1) ^ (p ^ κ) + 1 = 1 := hadd.symm
    exact add_right_cancel (this.trans (zero_add 1).symm)
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)

lemma units_zpow_eq_one_of_gcd {F : Type*} [Field F] {m : ℕ} {w : Fin m → ℤ} {t : Fˣ}
    (h : ∀ i : Fin m, t ^ (w i) = 1) : t ^ (weightGcd w) = 1 := by
  have hnat : ∀ i : Fin m, t ^ ((w i).natAbs) = 1 := by
    intro i
    have hi := h i
    cases hw : w i with
    | ofNat n => simpa [hw] using hi
    | negSucc n =>
      rw [hw, zpow_negSucc] at hi
      have := inv_eq_one.mp hi
      simpa [hw] using this
  have hfin : ∀ s : Finset (Fin m), t ^ (s.gcd fun i => (w i).natAbs) = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.gcd_insert]
      have h1 : t ^ ((w a).natAbs) = 1 := hnat a
      have h2 : t ^ (s.gcd fun i => (w i).natAbs) = 1 := ih
      change t ^ (Nat.gcd (w a).natAbs (s.gcd fun i => (w i).natAbs)) = 1
      have hbez := Nat.gcd_eq_gcd_ab (w a).natAbs (s.gcd fun i => (w i).natAbs)
      have hz : t ^ ((Nat.gcd (w a).natAbs (s.gcd fun i => (w i).natAbs) : ℕ) : ℤ) = 1 := by
        rw [hbez, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, h1, h2,
          one_zpow, one_zpow, one_mul]
      simpa using hz
  exact hfin Finset.univ

lemma not_inSpLieAlg_one {F : Type*} [Field F] {p : ℕ} [CharP F p] (hp2 : 2 < p)
    {m : ℕ} (hm : 0 < m) : ¬InSpLieAlg (1 : Matrix (Fin (m + m)) (Fin (m + m)) F) := by
  intro h
  unfold InSpLieAlg at h
  have hent := congrFun (congrFun h ⟨0, by omega⟩) ⟨m, by omega⟩
  simp only [Matrix.add_apply, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one,
    Matrix.zero_apply, stdSympJ] at hent
  have h1 : (0 : ℕ) < m := hm
  rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true (Nat.add_zero m).symm)] at hent
  have h2ne : (2 : F) ≠ 0 := by
    intro h2z
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp (by simpa using h2z)
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  rw [one_add_one_eq_two] at hent
  exact h2ne hent

lemma spGroup_scalar_sq_eq_one {F : Type*} [Field F] {m : ℕ} (hm : 0 < m)
    {ζ : F} (hsp : InSpGroup (ζ • (1 : Matrix (Fin (m + m)) (Fin (m + m)) F))) :
    ζ * ζ = 1 := by
  unfold InSpGroup at hsp
  rw [Matrix.smul_mul, Matrix.one_mul, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.mul_smul, Matrix.mul_one, smul_smul] at hsp
  have hent := congrFun (congrFun hsp ⟨0, by omega⟩) ⟨m, by omega⟩
  simp only [Matrix.smul_apply, smul_eq_mul, stdSympJ] at hent
  rw [ite_eq_left_of_eq_true _ _ (eq_true hm), ite_eq_left_of_eq_true _ _ (eq_true (Nat.add_zero m).symm),
    mul_one] at hent
  exact hent

lemma sd_u_odd_of_cMin {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (b : TypeIBlock) (hsd : b.isSelfDual)
    {cMin : ℕ} (hcMin_half_odd : Odd (cMin / 2)) (hcMin_even : Even cMin)
    {u : Fin b.n → ℤ}
    (huv : ∀ α : Fin b.n, u α + u α.rev = (cMin : ℤ))
    (hedge : ∀ (α : Fin b.n) (h : α.val + 1 < b.n),
      (p : ℤ) ^ b.k α * u α + (p : ℤ) ^ b.l ⟨α.val + 1, h⟩ * u (⟨α.val + 1, h⟩ : Fin b.n).rev = (cMin : ℤ)) :
    ∀ α : Fin b.n, Odd (u α) := by
  have hp_odd : Odd (p : ℤ) := by
    rcases hp.odd_of_ne_two (by omega) with ⟨r, hr⟩
    exact ⟨(r : ℤ), by exact_mod_cast hr⟩
  have hstep_mod2 : ∀ (α : Fin b.n) (h : α.val + 1 < b.n), u α % 2 = u ⟨α.val + 1, h⟩ % 2 := by
    intro α h
    have he := hedge α h
    have hv := huv ⟨α.val + 1, h⟩
    have hpk : ((p : ℤ) ^ b.k α) % 2 = 1 := Int.odd_iff.mp (hp_odd.pow)
    have hpl : ((p : ℤ) ^ b.l ⟨α.val + 1, h⟩) % 2 = 1 := Int.odd_iff.mp (hp_odd.pow)
    have hc2 : (cMin : ℤ) % 2 = 0 := by rcases hcMin_even with ⟨r, hr⟩; omega
    have h1 : ((p : ℤ) ^ b.k α * u α + (p : ℤ) ^ b.l ⟨α.val + 1, h⟩ * ((cMin : ℤ) - u ⟨α.val + 1, h⟩)) % 2 = 0 := by
      have : u (⟨α.val + 1, h⟩ : Fin b.n).rev = (cMin : ℤ) - u ⟨α.val + 1, h⟩ := by linarith
      rw [← this, he]; exact hc2
    have h2 : (((p : ℤ) ^ b.k α % 2) * (u α % 2) +
        ((p : ℤ) ^ b.l ⟨α.val + 1, h⟩ % 2) * (((cMin : ℤ) - u ⟨α.val + 1, h⟩) % 2)) % 2 = 0 := by
      simpa [Int.add_emod, Int.mul_emod] using h1
    rw [hpk, hpl] at h2
    omega
  have hconst : ∀ (m : ℕ) (hm : m < b.n), u ⟨m, hm⟩ % 2 = u ⟨0, b.hn⟩ % 2 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hm' : m < b.n := Nat.lt_of_succ_lt hm
      rw [← hstep_mod2 ⟨m, hm'⟩ hm, ih hm']
  have hex_odd : ∃ μ : Fin b.n, u μ % 2 = 1 := by
    have hhalf : ((cMin / 2 : ℕ) : ℤ) % 2 = 1 := by
      rcases hcMin_half_odd with ⟨r, hr⟩; omega
    have hc2 : (cMin : ℤ) = 2 * ((cMin / 2 : ℕ) : ℤ) := by
      rcases hcMin_even with ⟨r, hr⟩; omega
    by_cases hodd : b.n % 2 = 1
    · let μ : Fin b.n := ⟨b.n / 2, by have := b.hn; omega⟩
      have hrev : μ.rev = μ := by ext; simp [μ, Fin.val_rev]; omega
      have h := huv μ
      rw [hrev, hc2] at h
      exact ⟨μ, by omega⟩
    · have hge2 : 2 ≤ b.n := by have := b.hn; omega
      let μ : Fin b.n := ⟨b.n / 2 - 1, by omega⟩
      have hlt : μ.val + 1 < b.n := by dsimp [μ]; omega
      have hrev : (⟨μ.val + 1, hlt⟩ : Fin b.n).rev = μ := by ext; simp [μ, Fin.val_rev]; omega
      have hkl : b.l ⟨μ.val + 1, hlt⟩ = b.k μ := by
        have := hsd μ
        have hrev2 : μ.rev = ⟨μ.val + 1, hlt⟩ := by ext; simp [μ, Fin.val_rev]; omega
        rw [hrev2] at this; exact this.symm
      have h := hedge μ hlt
      rw [hrev, hkl, hc2] at h
      have hmul : (p : ℤ) ^ b.k μ * u μ = ((cMin / 2 : ℕ) : ℤ) := by linarith
      have hpk : ((p : ℤ) ^ b.k μ) % 2 = 1 := Int.odd_iff.mp (hp_odd.pow)
      have hmod : (((p : ℤ) ^ b.k μ % 2) * (u μ % 2)) % 2 = 1 := by
        rw [← Int.mul_emod, hmul]; exact hhalf
      rw [hpk] at hmod
      exact ⟨μ, by omega⟩
  rcases hex_odd with ⟨μ, hμ⟩
  intro α
  rw [Int.odd_iff]
  have h1 := hconst α.val α.isLt
  have h2 := hconst μ.val μ.isLt
  have h1' : u α % 2 = u ⟨0, b.hn⟩ % 2 := h1
  have h2' : u μ % 2 = u ⟨0, b.hn⟩ % 2 := h2
  omega

end PremetStrade

end
