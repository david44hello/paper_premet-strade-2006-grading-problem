/-
Copyright (c) 2026 Dave Goel.
Licensed under the Apache License, Version 2.0. See LICENSE and NOTICE.
-/
module

public import PremetStrade.Defs.ReductiveModel
public import PremetStrade.Defs.ExternalInputs
public import PremetStrade.Proofs.Lemma51
public import PremetStrade.Proofs.Prop52
public import PremetStrade.Proofs.Thm31
public import PremetStrade.Proofs.Thm12Lattice
public import Mathlib.FieldTheory.IsAlgClosed.Basic

@[expose] public section

namespace PremetStrade

/-! ### Helper Operations on `CentralWeightVec` -/

private lemma matFrob_zero {F : Type*} [CommRing F] (p : ℕ) {ι κ : Type*} (M : Matrix ι κ F) :
    matFrob p 0 M = M := by
  ext a b; simp [matFrob]

private lemma L_III_pos {F : Type*} [Zero F] {p : ℕ} (hp2 : 2 < p) (prof : SkryabinProfile F) :
    0 < prof.L_III p := by
  unfold SkryabinProfile.L_III
  apply Nat.pos_of_ne_zero
  rw [Finset.lcm_ne_zero_iff]
  intro ν _
  exact Nat.ne_of_gt ((prof.typeIII ν).cMin_spec hp2).1

private lemma q1_sd_pos_iff {F : Type*} [Zero F] (prof : SkryabinProfile F) :
    0 < prof.q1_sd ↔ Nonempty (Fin prof.I_sd) := by
  unfold SkryabinProfile.q1_sd
  constructor
  · intro h
    by_contra hne
    have h0 : prof.I_sd = 0 := by
      by_contra hpos
      exact hne ⟨⟨0, Nat.pos_of_ne_zero hpos⟩⟩
    have : ∑ i : Fin prof.I_sd, prof.m_sd i = 0 := by
      apply Finset.sum_eq_zero; intro i _; exact absurd ⟨i⟩ hne
    omega
  · rintro ⟨i⟩
    exact lt_of_lt_of_le (prof.hm_sd i)
      (Finset.single_le_sum (f := prof.m_sd) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))

private lemma exists_block_of_q2_zero {F : Type*} [Zero F] (prof : SkryabinProfile F)
    (hq2 : prof.q2 = 0) :
    Nonempty (Fin prof.I_nsd) ∨ Nonempty (Fin prof.I_sd) ∨ Nonempty (Fin prof.q3) := by
  have hne := prof.nonempty
  unfold SkryabinProfile.q2 at hq2
  have hsum : 0 < (∑ j : Fin prof.I_nsd, prof.m_nsd j) + (∑ i : Fin prof.I_sd, prof.m_sd i) + prof.q3 := by
    omega
  by_cases h1 : 0 < prof.I_nsd
  · exact Or.inl ⟨⟨0, h1⟩⟩
  · by_cases h2 : 0 < prof.I_sd
    · exact Or.inr (Or.inl ⟨⟨0, h2⟩⟩)
    · by_cases h3 : 0 < prof.q3
      · exact Or.inr (Or.inr ⟨⟨0, h3⟩⟩)
      · have hs1 : ∑ j : Fin prof.I_nsd, prof.m_nsd j = 0 := by
          apply Finset.sum_eq_zero; intro j _; exfalso; have := j.isLt; omega
        have hs2 : ∑ i : Fin prof.I_sd, prof.m_sd i = 0 := by
          apply Finset.sum_eq_zero; intro i _; exfalso; have := i.isLt; omega
        omega

private lemma II_empty_of_q2_zero {F : Type*} [Zero F] (prof : SkryabinProfile F)
    (hq2 : prof.q2 = 0) : prof.II_nsd = 0 ∧ prof.II_sd = 0 := by
  unfold SkryabinProfile.q2 at hq2
  constructor
  · by_contra hne
    have hpos : 0 < prof.II_nsd := Nat.pos_of_ne_zero hne
    have hle := Finset.single_le_sum (f := prof.b_nsd) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (⟨0, hpos⟩ : Fin prof.II_nsd))
    have := prof.hb_nsd ⟨0, hpos⟩
    omega
  · by_contra hne
    have hpos : 0 < prof.II_sd := Nat.pos_of_ne_zero hne
    have hle := Finset.single_le_sum (f := prof.a_sd) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (⟨0, hpos⟩ : Fin prof.II_sd))
    have := prof.ha_sd ⟨0, hpos⟩
    omega

/-- Kernel at `c = 0` for `Λ_cent`. -/
private lemma lambdaCent_zero_iff {F : Type*} [Zero F] {p : ℕ} (hp2 : 2 < p)
    (prof : SkryabinProfile F) (w : CentralWeightVec prof) :
    InLambdaCent p prof w 0 ↔
    ∃ z : Fin prof.I_nsd → ℤ,
      (∀ j α, w.u_nsd j α = z j * (centralCocharI_nsd p prof j).u_nsd j α ∧
              w.v_nsd j α = z j * (centralCocharI_nsd p prof j).v_nsd j α) ∧
      (∀ i α, w.u_sd i α = 0) ∧
      (∀ ν α, w.u_III ν α = 0 ∧ w.v_III ν α = 0) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    have hz : ∀ j : Fin prof.I_nsd, ∃ zj : ℤ, ∀ α,
        w.u_nsd j α = zj * (centralCocharI_nsd p prof j).u_nsd j α ∧
        w.v_nsd j α = zj * (centralCocharI_nsd p prof j).v_nsd j α := by
      intro j
      rcases frobExp_exists_zero (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l with
        ⟨α0, hα0⟩
      refine ⟨w.u_nsd j α0, fun α => ?_⟩
      have hu := typeI_homog_sol (by omega) (prof.typeI_nsd j) (h1 j) (h2 j) α0 hα0 α
      have hv : w.v_nsd j α = -w.u_nsd j α := by linarith [h1 j α]
      simp only [centralCocharI_nsd, ↓reduceIte]
      exact ⟨hu, by rw [hv, hu]; ring⟩
    choose z hz using hz
    refine ⟨z, hz, ?_, ?_⟩
    · intro i α
      rcases frobExp_exists_zero (prof.typeI_sd i).hn (prof.typeI_sd i).k (prof.typeI_sd i).l with
        ⟨α0, hα0⟩
      have huv : ∀ β, w.u_sd i β + (-w.u_sd i β) = 0 := fun β => add_neg_cancel _
      have hedge : ∀ (β : Fin (prof.typeI_sd i).n) (h : β.val + 1 < (prof.typeI_sd i).n),
          (p : ℤ) ^ (prof.typeI_sd i).k β * w.u_sd i β +
          (p : ℤ) ^ (prof.typeI_sd i).l ⟨β.val + 1, h⟩ * (-w.u_sd i ⟨β.val + 1, h⟩) = 0 := by
        intro β h
        have hrev : w.u_sd i (⟨β.val + 1, h⟩ : Fin _).rev = -w.u_sd i ⟨β.val + 1, h⟩ := by
          linarith [h3 i ⟨β.val + 1, h⟩]
        rw [← hrev]
        exact h4 i β h
      have hu := typeI_homog_sol (by omega) (prof.typeI_sd i) huv hedge α0 hα0
      have hα := hu α
      have hαr := hu α.rev
      rw [frobExp_rev_selfDual (prof.typeI_sd i) (prof.hSdI i) α] at hαr
      linarith [h3 i α]
    · intro ν α
      have hrec : ∀ β, (p : ℤ) ^ (prof.typeIII ν).k β * w.u_III ν β =
          (p : ℤ) ^ (prof.typeIII ν).l (cycIdx (prof.typeIII ν).ht (β.val + 1)) *
            w.u_III ν (cycIdx (prof.typeIII ν).ht (β.val + 1)) := by
        intro β
        have hv : w.v_III ν (cycIdx (prof.typeIII ν).ht (β.val + 1)) =
            -w.u_III ν (cycIdx (prof.typeIII ν).ht (β.val + 1)) := by
          linarith [h5 ν (cycIdx (prof.typeIII ν).ht (β.val + 1))]
        have he := h6 ν β
        rw [hv] at he
        linarith
      have hu := (prof.typeIII ν).homog_eq_zero hp2 (w.u_III ν) hrec α
      exact ⟨hu, by linarith [h5 ν α]⟩
  · rintro ⟨z, hnsd, hsd, hIII⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j α
      rcases hnsd j α with ⟨hu, hv⟩
      rw [hu, hv]; simp [centralCocharI_nsd]
    · intro j α h
      rcases hnsd j α with ⟨hu, _⟩
      rcases hnsd j ⟨α.val + 1, h⟩ with ⟨_, hv⟩
      rw [hu, hv]
      simp only [centralCocharI_nsd, ↓reduceIte]
      have hstep := frobExp_step (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l α h
      calc (p : ℤ) ^ (prof.typeI_nsd j).k α *
              (z j * (p : ℤ) ^ frobExp (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l α) +
            (p : ℤ) ^ (prof.typeI_nsd j).l ⟨α.val + 1, h⟩ *
              (z j * -((p : ℤ) ^ frobExp (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l ⟨α.val + 1, h⟩))
          = z j * ((p : ℤ) ^ ((prof.typeI_nsd j).k α +
              frobExp (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l α) -
            (p : ℤ) ^ ((prof.typeI_nsd j).l ⟨α.val + 1, h⟩ +
              frobExp (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l ⟨α.val + 1, h⟩)) := by
              rw [pow_add, pow_add]; ring
        _ = 0 := by rw [hstep, sub_self, mul_zero]
    · intro i α; simp [hsd i]
    · intro i α h; simp [hsd i]
    · intro ν α; simp [(hIII ν α).1, (hIII ν α).2]
    · intro ν α; simp [(hIII ν α).1, (hIII ν _).2]

/-- Existence and formula for the minimal positive conformal weight `cMin` when `q_2 = 0`. -/
private lemma lambdaCent_cMin_exists {F : Type*} [Zero F] {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p)
    (prof : SkryabinProfile F) :
    ∃ κ : ℕ,
      let cMin : ℕ :=
        if 0 < prof.q1_sd ∧ Odd (prof.L_III p) then 2 * p ^ κ * prof.L_III p
        else p ^ κ * prof.L_III p
      0 < cMin ∧
      ∀ c : ℤ, (∃ w : CentralWeightVec prof, InLambdaCent p prof w c) ↔ ((cMin : ℤ) ∣ c) := by
  classical
  have hnsd : ∀ j : Fin prof.I_nsd, ∃ a : ℕ, ∀ c : ℤ,
      (∃ u v : Fin (prof.typeI_nsd j).n → ℤ,
        (∀ α, u α + v α = c) ∧
        (∀ α h, (p : ℤ) ^ (prof.typeI_nsd j).k α * u α +
          (p : ℤ) ^ (prof.typeI_nsd j).l ⟨α.val + 1, h⟩ * v ⟨α.val + 1, h⟩ = c)) ↔
      ((p ^ a : ℕ) : ℤ) ∣ c := fun j => typeI_nsd_conformal_ideal hp (prof.typeI_nsd j)
  have hsd : ∀ i : Fin prof.I_sd, ∃ b : ℕ, ∀ c : ℤ,
      (∃ u : Fin (prof.typeI_sd i).n → ℤ,
        (∀ α, u α + u α.rev = c) ∧
        (∀ α h, (p : ℤ) ^ (prof.typeI_sd i).k α * u α +
          (p : ℤ) ^ (prof.typeI_sd i).l ⟨α.val + 1, h⟩ * u (⟨α.val + 1, h⟩ : Fin _).rev = c)) ↔
      ((2 * p ^ b : ℕ) : ℤ) ∣ c := fun i => typeI_sd_conformal_ideal hp (prof.typeI_sd i) (prof.hSdI i)
  choose a ha using hnsd
  choose b hb using hsd
  set A1 : ℕ := Finset.univ.sup a
  set A2 : ℕ := Finset.univ.sup b
  set A : ℕ := max A1 A2
  have hLpos : 0 < prof.L_III p := L_III_pos hp2 prof
  rcases lcm_pow_prime_eq hp A (prof.L_III p) hLpos with ⟨κ, hκ⟩
  refine ⟨κ, ?_⟩
  dsimp only
  set M := p ^ κ * prof.L_III p
  have hMpos : 0 < M := Nat.mul_pos (pow_pos hp.pos κ) hLpos
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  have hcomb : ∀ c : ℤ, (∃ w : CentralWeightVec prof, InLambdaCent p prof w c) ↔
      (((p ^ A : ℕ) : ℤ) ∣ c ∧ (0 < prof.q1_sd → (2 : ℤ) ∣ c) ∧ ((prof.L_III p : ℕ) : ℤ) ∣ c) := by
    intro c
    constructor
    · rintro ⟨w, h1, h2, h3, h4, h5, h6⟩
      refine ⟨?_, ?_, ?_⟩
      · have hA1 : ∀ j : Fin prof.I_nsd, p ^ a j ∣ c.natAbs := fun j =>
          Int.natCast_dvd.mp ((ha j c).mp ⟨w.u_nsd j, w.v_nsd j, h1 j, h2 j⟩)
        have hA2 : ∀ i : Fin prof.I_sd, p ^ b i ∣ c.natAbs := fun i =>
          dvd_trans (dvd_mul_left _ 2) (Int.natCast_dvd.mp ((hb i c).mp ⟨w.u_sd i, h3 i, h4 i⟩))
        have h1_dvd : p ^ A1 ∣ c.natAbs := by
          by_cases hne : (Finset.univ : Finset (Fin prof.I_nsd)).Nonempty
          · rcases Finset.exists_mem_eq_sup _ hne a with ⟨j, _, hj⟩
            rw [show A1 = a j from hj]; exact hA1 j
          · dsimp only [A1]; rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
        have h2_dvd : p ^ A2 ∣ c.natAbs := by
          by_cases hne : (Finset.univ : Finset (Fin prof.I_sd)).Nonempty
          · rcases Finset.exists_mem_eq_sup _ hne b with ⟨i, _, hi⟩
            rw [show A2 = b i from hi]; exact hA2 i
          · dsimp only [A2]; rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
        apply Int.natCast_dvd.mpr
        by_cases hle : A1 ≤ A2
        · rw [show A = A2 from max_eq_right hle]; exact h2_dvd
        · rw [show A = A1 from max_eq_left (by omega)]; exact h1_dvd
      · intro hq1
        rcases (q1_sd_pos_iff prof).mp hq1 with ⟨i⟩
        exact typeI_sd_even (prof.typeI_sd i) (prof.hSdI i) (h3 i) (h4 i)
      · apply Int.natCast_dvd.mpr
        unfold SkryabinProfile.L_III
        rw [Finset.lcm_dvd_iff]
        intro ν _
        exact Int.natCast_dvd.mp (((prof.typeIII ν).cMin_spec hp2).2.2 c |>.mp ⟨w.u_III ν, w.v_III ν, h5 ν, h6 ν⟩)
    · rintro ⟨hpA, h2c, hLc⟩
      have h1 : ∀ j : Fin prof.I_nsd, ∃ uv : (Fin (prof.typeI_nsd j).n → ℤ) × (Fin (prof.typeI_nsd j).n → ℤ),
          (∀ α, uv.1 α + uv.2 α = c) ∧
          (∀ α h, (p : ℤ) ^ (prof.typeI_nsd j).k α * uv.1 α +
            (p : ℤ) ^ (prof.typeI_nsd j).l ⟨α.val + 1, h⟩ * uv.2 ⟨α.val + 1, h⟩ = c) := by
        intro j
        have hle : a j ≤ A := le_trans (Finset.le_sup (f := a) (Finset.mem_univ j)) (le_max_left _ _)
        have hd : ((p ^ a j : ℕ) : ℤ) ∣ c := dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p hle)) hpA
        rcases (ha j c).mpr hd with ⟨u, v, huv, hedge⟩
        exact ⟨(u, v), huv, hedge⟩
      have h2 : ∀ i : Fin prof.I_sd, ∃ u : Fin (prof.typeI_sd i).n → ℤ,
          (∀ α, u α + u α.rev = c) ∧
          (∀ α h, (p : ℤ) ^ (prof.typeI_sd i).k α * u α +
            (p : ℤ) ^ (prof.typeI_sd i).l ⟨α.val + 1, h⟩ * u (⟨α.val + 1, h⟩ : Fin _).rev = c) := by
        intro i
        have hle : b i ≤ A := le_trans (Finset.le_sup (f := b) (Finset.mem_univ i)) (le_max_right _ _)
        have hpb : p ^ b i ∣ c.natAbs := dvd_trans (Nat.pow_dvd_pow p hle) (Int.natCast_dvd.mp hpA)
        have h2n : 2 ∣ c.natAbs := Int.natCast_dvd.mp (h2c ((q1_sd_pos_iff prof).mpr ⟨i⟩))
        have hcop : Nat.Coprime 2 (p ^ b i) := by
          have : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr (by
            intro h2p; rcases hp_odd with ⟨r, hr⟩; omega)
          exact this.pow_right (b i)
        have h2pb : ((2 * p ^ b i : ℕ) : ℤ) ∣ c :=
          Int.natCast_dvd.mpr (hcop.mul_dvd_of_dvd_of_dvd h2n hpb)
        exact (hb i c).mpr h2pb
      have h3 : ∀ ν : Fin prof.q3, ∃ uv : (Fin (prof.typeIII ν).t → ℤ) × (Fin (prof.typeIII ν).t → ℤ),
          (∀ α, uv.1 α + uv.2 α = c) ∧
          (∀ α, (p : ℤ) ^ (prof.typeIII ν).k α * uv.1 α +
            (p : ℤ) ^ (prof.typeIII ν).l (cycIdx (prof.typeIII ν).ht (α.val + 1)) *
              uv.2 (cycIdx (prof.typeIII ν).ht (α.val + 1)) = c) := by
        intro ν
        have hd : ((prof.typeIII ν).cMin p : ℤ) ∣ c :=
          dvd_trans (Int.ofNat_dvd.mpr (Finset.dvd_lcm (f := fun μ => (prof.typeIII μ).cMin p) (Finset.mem_univ ν))) hLc
        rcases ((prof.typeIII ν).cMin_spec hp2).2.2 c |>.mpr hd with ⟨u, v, huv, hedge⟩
        exact ⟨(u, v), huv, hedge⟩
      choose uv1 huv1 using h1
      choose u2 hu2 using h2
      choose uv3 huv3 using h3
      exact ⟨⟨fun j => (uv1 j).1, fun j => (uv1 j).2, u2, fun ν => (uv3 ν).1, fun ν => (uv3 ν).2⟩,
        fun j => (huv1 j).1, fun j => (huv1 j).2, fun i => (hu2 i).1, fun i => (hu2 i).2,
        fun ν => (huv3 ν).1, fun ν => (huv3 ν).2⟩
  split_ifs with hcase
  · refine ⟨Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos hp.pos κ)) hLpos, fun c => ?_⟩
    rw [hcomb c]
    have hM_odd : Odd M := (hp_odd.pow).mul hcase.2
    have hcop : Nat.Coprime 2 M := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro h2M; rcases hM_odd with ⟨r, hr⟩; omega)
    constructor
    · rintro ⟨hpA, h2c, hLc⟩
      have hMdvd : M ∣ c.natAbs := by
        rw [← hκ]; exact Nat.lcm_dvd (Int.natCast_dvd.mp hpA) (Int.natCast_dvd.mp hLc)
      have h2dvd : 2 ∣ c.natAbs := Int.natCast_dvd.mp (h2c hcase.1)
      have h2M : 2 * M ∣ c.natAbs := hcop.mul_dvd_of_dvd_of_dvd h2dvd hMdvd
      have hcast : (2 * p ^ κ * prof.L_III p) = 2 * M := by ring
      rw [hcast]; exact Int.natCast_dvd.mpr h2M
    · intro h2M
      have h2Mn : 2 * M ∣ c.natAbs := by
        have hcast : (2 * p ^ κ * prof.L_III p) = 2 * M := by ring
        rw [← hcast]; exact Int.natCast_dvd.mp h2M
      have hMdvd : M ∣ c.natAbs := dvd_trans (dvd_mul_left M 2) h2Mn
      have h2dvd : 2 ∣ c.natAbs := dvd_trans (dvd_mul_right 2 M) h2Mn
      rw [← hκ] at hMdvd
      exact ⟨Int.natCast_dvd.mpr (dvd_trans (Nat.dvd_lcm_left _ _) hMdvd),
        fun _ => Int.natCast_dvd.mpr h2dvd,
        Int.natCast_dvd.mpr (dvd_trans (Nat.dvd_lcm_right _ _) hMdvd)⟩
  · refine ⟨hMpos, fun c => ?_⟩
    rw [hcomb c]
    constructor
    · rintro ⟨hpA, _, hLc⟩
      have hMdvd : M ∣ c.natAbs := by
        rw [← hκ]; exact Nat.lcm_dvd (Int.natCast_dvd.mp hpA) (Int.natCast_dvd.mp hLc)
      exact Int.natCast_dvd.mpr hMdvd
    · intro hM
      have hMdvd : M ∣ c.natAbs := Int.natCast_dvd.mp hM
      have hL_dvd_M : prof.L_III p ∣ c.natAbs := by
        rw [← hκ] at hMdvd; exact dvd_trans (Nat.dvd_lcm_right _ _) hMdvd
      have hpA_dvd : p ^ A ∣ c.natAbs := by
        rw [← hκ] at hMdvd; exact dvd_trans (Nat.dvd_lcm_left _ _) hMdvd
      refine ⟨Int.natCast_dvd.mpr hpA_dvd, fun hq1 => ?_, Int.natCast_dvd.mpr hL_dvd_M⟩
      have hnotodd : ¬Odd (prof.L_III p) := fun ho => hcase ⟨hq1, ho⟩
      have h2L : 2 ∣ prof.L_III p := by
        rcases Nat.even_or_odd (prof.L_III p) with ⟨r, hr⟩ | ho
        · exact ⟨r, by omega⟩
        · exact absurd ho hnotodd
      exact Int.natCast_dvd.mpr (dvd_trans h2L hL_dvd_M)

/-! ### Full Proof of `thm_1_2_algebraic_core` and `thm_1_2_main2` -/

/-- Proof of Theorem 1.2 Algebraic Core (`thm_1_2_algebraic_core`). -/
theorem thm_1_2_algebraic_core_proof
    {F : Type*} [Field F] {p : ℕ} [CharP F p] (hp : Nat.Prime p) (hp3 : 3 < p)
    (prof : SkryabinProfile F) :
    (1 ≤ prof.expectedToralRank) ∧
    (prof.expectedToralRank = 1 ↔ prof.q1 = 0 ∧ prof.q2 ≤ 1) ∧
    (prof.q2 = 0 →
      (∀ w : CentralWeightVec prof,
        InLambdaCent p prof w 0 ↔
        ∃ z : Fin prof.I_nsd → ℤ,
          (∀ j α, w.u_nsd j α = z j * (centralCocharI_nsd p prof j).u_nsd j α ∧
                  w.v_nsd j α = z j * (centralCocharI_nsd p prof j).v_nsd j α) ∧
          (∀ i α, w.u_sd i α = 0) ∧
          (∀ ν α, w.u_III ν α = 0 ∧ w.v_III ν α = 0)) ∧
      ∃ (κ : ℕ) (w0 : CentralWeightVec prof),
        let cMin : ℕ :=
          if 0 < prof.q1_sd ∧ Odd (prof.L_III p) then 2 * p ^ κ * prof.L_III p
          else p ^ κ * prof.L_III p
        0 < cMin ∧
        InLambdaCent p prof w0 (cMin : ℤ) ∧
        (∀ c : ℤ, (∃ w : CentralWeightVec prof, InLambdaCent p prof w c) ↔ ((cMin : ℤ) ∣ c)) ∧
        (∀ tdot X Y, InDiffMultKernel prof w0 tdot X Y →
          tdot = 0 ∧ (∀ j, X j = 0) ∧ (∀ i, Y i = 0)) ∧
        (if 0 < prof.q1_sd ∧ Odd (prof.L_III p) then
          ∀ (t : Fˣ) (g : LStrictElem prof), InCentralMultKernel p prof w0 t g ↔
            (t = 1 ∧ g = LStrictElem.one prof) ∨ (t = -1 ∧ g = LStrictElem.mu2DiagPart prof)
        else
          ∀ (t : Fˣ) (g : LStrictElem prof), InCentralMultKernel p prof w0 t g ↔
            t = 1 ∧ g = LStrictElem.one prof)) := by
  have hp2 : 2 < p := by omega
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  refine ⟨?_, ?_, ?_⟩
  · unfold SkryabinProfile.expectedToralRank; split_ifs <;> omega
  · unfold SkryabinProfile.expectedToralRank; split_ifs <;> omega
  · intro hq2
    refine ⟨lambdaCent_zero_iff hp2 prof, ?_⟩
    rcases lambdaCent_cMin_exists hp hp2 prof with ⟨κ, hcMin_pos, hcMin_iff⟩
    set cMin : ℕ :=
      if 0 < prof.q1_sd ∧ Odd (prof.L_III p) then 2 * p ^ κ * prof.L_III p
      else p ^ κ * prof.L_III p
    rcases (hcMin_iff (cMin : ℤ)).mpr (dvd_refl _) with ⟨w0', hw0'⟩
    -- Pick minimum-exponent anchor α0 j for each non-sd Type I class and parity-normalize w0
    have hα0_nsd : ∀ j : Fin prof.I_nsd, ∃ α0 : Fin (prof.typeI_nsd j).n,
        frobExp (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l α0 = 0 :=
      fun j => frobExp_exists_zero (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l
    choose α0_nsd hα0_nsd using hα0_nsd
    let shift : Fin prof.I_nsd → ℤ := fun j => if w0'.u_nsd j (α0_nsd j) % 2 = 0 then 0 else 1
    let w0 : CentralWeightVec prof :=
      { u_nsd := fun j α => w0'.u_nsd j α + shift j * (p : ℤ) ^ frobExp (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l α
        v_nsd := fun j α => w0'.v_nsd j α - shift j * (p : ℤ) ^ frobExp (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l α
        u_sd := w0'.u_sd
        u_III := w0'.u_III
        v_III := w0'.v_III }
    have hw0 : InLambdaCent p prof w0 (cMin : ℤ) := by
      rcases hw0' with ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨?_, ?_, h3, h4, h5, h6⟩
      · intro j α; dsimp [w0]; linarith [h1 j α]
      · intro j α h
        dsimp [w0]
        have hstep := frobExp_step (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l α h
        have hmul : (p : ℤ) ^ (prof.typeI_nsd j).k α *
              (shift j * (p : ℤ) ^ frobExp (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l α) =
            (p : ℤ) ^ (prof.typeI_nsd j).l ⟨α.val + 1, h⟩ *
              (shift j * (p : ℤ) ^ frobExp (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l ⟨α.val + 1, h⟩) := by
          calc _ = shift j * (p : ℤ) ^ ((prof.typeI_nsd j).k α +
                    frobExp (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l α) := by
                      rw [pow_add]; ring
            _ = shift j * (p : ℤ) ^ ((prof.typeI_nsd j).l ⟨α.val + 1, h⟩ +
                    frobExp (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l ⟨α.val + 1, h⟩) := by
                      rw [hstep]
            _ = _ := by rw [pow_add]; ring
        linarith [h2 j α h]
    have hw0_even : ∀ j : Fin prof.I_nsd, Even (w0.u_nsd j (α0_nsd j)) := by
      intro j
      dsimp only [w0, shift]
      rw [hα0_nsd j, pow_zero, mul_one]
      split_ifs with hev
      · rw [add_zero]; exact Int.even_iff.mpr hev
      · exact Int.even_iff.mpr (by omega)
    -- Proof of ker(dm) = 0
    have hdiff : ∀ tdot X Y, InDiffMultKernel prof w0 tdot X Y →
        tdot = 0 ∧ (∀ j, X j = 0) ∧ (∀ i, Y i = 0) := by
      intro tdot X Y ⟨hYsp, hnsd_k, hsd_k, hIII_k⟩
      have hY0 : ∀ i : Fin prof.I_sd, Y i = 0 ∧ (w0.u_sd i (frobExp_exists_zero (prof.typeI_sd i).hn (prof.typeI_sd i).k (prof.typeI_sd i).l).choose : F) * tdot = 0 := by
        intro i
        set α0 := (frobExp_exists_zero (prof.typeI_sd i).hn (prof.typeI_sd i).k (prof.typeI_sd i).l).choose
        have hα0 : frobExp (prof.typeI_sd i).hn (prof.typeI_sd i).k (prof.typeI_sd i).l α0 = 0 :=
          (frobExp_exists_zero (prof.typeI_sd i).hn (prof.typeI_sd i).k (prof.typeI_sd i).l).choose_spec
        have heq := hsd_k i α0
        simp only [hα0, ↓reduceIte] at heq
        have hYeq : Y i = -(((w0.u_sd i α0 : F) * tdot) • (1 : Matrix _ _ F)) := eq_neg_of_add_eq_zero_right heq
        have hsc0 : (w0.u_sd i α0 : F) * tdot = 0 := by
          by_contra hne
          apply not_inSpLieAlg_one (F := F) hp2 (prof.hm_sd i)
          have hsp := hYsp i
          rw [hYeq] at hsp
          unfold InSpLieAlg at hsp ⊢
          have hsmul : (-((w0.u_sd i α0 : F) * tdot)) •
              ((1 : Matrix _ _ F) * stdSympJ F (prof.m_sd i) +
               stdSympJ F (prof.m_sd i) * (1 : Matrix _ _ F).transpose) = 0 := by
            simpa [Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_smul, neg_smul, smul_add] using hsp
          exact (smul_eq_zero.mp hsmul).resolve_left (neg_ne_zero.mpr hne)
        rw [hsc0, zero_smul, neg_zero] at hYeq
        exact ⟨hYeq, hsc0⟩
      have hX_eq : ∀ j : Fin prof.I_nsd,
          X j = -(((w0.u_nsd j (α0_nsd j) : F) * tdot) • (1 : Matrix (Fin (prof.m_nsd j)) (Fin (prof.m_nsd j)) F)) := by
        intro j
        have heq := (hnsd_k j (α0_nsd j)).1
        simp only [hα0_nsd j, ↓reduceIte] at heq
        exact eq_neg_of_add_eq_zero_right heq
      have htdot : tdot = 0 := by
        by_contra htdot_ne
        -- Show p divides every entry of w1 := w0 - ∑_j z_j • centralCocharI_nsd j
        have hz_dvd_cast : ∀ a : ℤ, (a : F) = 0 → (p : ℤ) ∣ a := fun a ha =>
          (CharP.intCast_eq_zero_iff F p a).mp ha
        let w1 : CentralWeightVec prof :=
          { u_nsd := fun j α => w0.u_nsd j α - w0.u_nsd j (α0_nsd j) *
              (p : ℤ) ^ frobExp (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l α
            v_nsd := fun j α => w0.v_nsd j α + w0.u_nsd j (α0_nsd j) *
              (p : ℤ) ^ frobExp (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l α
            u_sd := w0.u_sd
            u_III := w0.u_III
            v_III := w0.v_III }
        have hw1_in : InLambdaCent p prof w1 (cMin : ℤ) := by
          rcases hw0 with ⟨h1, h2, h3, h4, h5, h6⟩
          refine ⟨?_, ?_, h3, h4, h5, h6⟩
          · intro j α; dsimp [w1]; linarith [h1 j α]
          · intro j α h
            dsimp [w1]
            have hstep := frobExp_step (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l α h
            have hmul : (p : ℤ) ^ (prof.typeI_nsd j).k α *
                  (w0.u_nsd j (α0_nsd j) * (p : ℤ) ^ frobExp (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l α) =
                (p : ℤ) ^ (prof.typeI_nsd j).l ⟨α.val + 1, h⟩ *
                  (w0.u_nsd j (α0_nsd j) * (p : ℤ) ^ frobExp (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l ⟨α.val + 1, h⟩) := by
              calc _ = w0.u_nsd j (α0_nsd j) * (p : ℤ) ^ ((prof.typeI_nsd j).k α +
                        frobExp (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l α) := by
                          rw [pow_add]; ring
                _ = w0.u_nsd j (α0_nsd j) * (p : ℤ) ^ ((prof.typeI_nsd j).l ⟨α.val + 1, h⟩ +
                        frobExp (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l ⟨α.val + 1, h⟩) := by
                          rw [hstep]
                _ = _ := by rw [pow_add]; ring
            linarith [h2 j α h]
        have hp_u_nsd : ∀ j α, (p : ℤ) ∣ w1.u_nsd j α := by
          intro j α
          have h1 := (hnsd_k j α).1
          have h00 := congrFun (congrFun h1 ⟨0, prof.hm_nsd j⟩) ⟨0, prof.hm_nsd j⟩
          dsimp only [w1]
          by_cases hf : frobExp (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l α = 0
          · rw [hf, pow_zero, mul_one]
            simp only [hf, ↓reduceIte, hX_eq j, Matrix.add_apply, Matrix.neg_apply,
              Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply] at h00
            have hcast : ((w0.u_nsd j α - w0.u_nsd j (α0_nsd j) : ℤ) : F) * tdot = 0 := by
              rw [← h00]; push_cast; ring
            exact hz_dvd_cast _ ((mul_eq_zero.mp hcast).resolve_right htdot_ne)
          · simp only [hf, ↓reduceIte, add_zero, Matrix.smul_apply, Matrix.one_apply_eq,
              smul_eq_mul, mul_one, Matrix.zero_apply] at h00
            have hdiv1 : (p : ℤ) ∣ w0.u_nsd j α := hz_dvd_cast _ ((mul_eq_zero.mp h00).resolve_right htdot_ne)
            have hdiv2 : (p : ℤ) ∣ (p : ℤ) ^ frobExp (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l α :=
              dvd_pow_self (p : ℤ) hf
            exact dvd_sub hdiv1 (dvd_mul_of_dvd_right hdiv2 _)
        have hp_v_nsd : ∀ j α, (p : ℤ) ∣ w1.v_nsd j α := by
          intro j α
          have h2 := (hnsd_k j α).2
          have h00 := congrFun (congrFun h2 ⟨0, prof.hm_nsd j⟩) ⟨0, prof.hm_nsd j⟩
          dsimp only [w1]
          by_cases hf : frobExp (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l α = 0
          · rw [hf, pow_zero, mul_one]
            simp only [hf, ↓reduceIte, hX_eq j, Matrix.sub_apply, Matrix.transpose_neg,
              Matrix.transpose_smul, Matrix.transpose_one, Matrix.neg_apply, Matrix.smul_apply,
              Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply] at h00
            have hcast : ((w0.v_nsd j α + w0.u_nsd j (α0_nsd j) : ℤ) : F) * tdot = 0 := by
              rw [← h00]; push_cast; ring
            exact hz_dvd_cast _ ((mul_eq_zero.mp hcast).resolve_right htdot_ne)
          · simp only [hf, ↓reduceIte, sub_zero, Matrix.smul_apply, Matrix.one_apply_eq,
              smul_eq_mul, mul_one, Matrix.zero_apply] at h00
            have hdiv1 : (p : ℤ) ∣ w0.v_nsd j α := hz_dvd_cast _ ((mul_eq_zero.mp h00).resolve_right htdot_ne)
            have hdiv2 : (p : ℤ) ∣ (p : ℤ) ^ frobExp (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l α :=
              dvd_pow_self (p : ℤ) hf
            exact dvd_add hdiv1 (dvd_mul_of_dvd_right hdiv2 _)
        have hp_u_sd : ∀ i α, (p : ℤ) ∣ w1.u_sd i α := by
          intro i α
          have h1 := hsd_k i α
          rw [(hY0 i).1] at h1
          have h00 := congrFun (congrFun h1 ⟨0, by have := prof.hm_sd i; omega⟩) ⟨0, by have := prof.hm_sd i; omega⟩
          simp only [ite_self, add_zero, Matrix.smul_apply, Matrix.one_apply_eq,
            smul_eq_mul, mul_one, Matrix.zero_apply] at h00
          exact hz_dvd_cast _ ((mul_eq_zero.mp h00).resolve_right htdot_ne)
        have hp_u_III : ∀ ν α, (p : ℤ) ∣ w1.u_III ν α := fun ν α =>
          hz_dvd_cast _ ((mul_eq_zero.mp (hIII_k ν α).1).resolve_right htdot_ne)
        have hp_v_III : ∀ ν α, (p : ℤ) ∣ w1.v_III ν α := fun ν α =>
          hz_dvd_cast _ ((mul_eq_zero.mp (hIII_k ν α).2).resolve_right htdot_ne)
        have hp_cMin : (p : ℤ) ∣ (cMin : ℤ) := by
          rcases exists_block_of_q2_zero prof hq2 with h1 | h2 | h3
          · rcases h1 with ⟨j⟩
            rw [← hw1_in.1 j ⟨0, (prof.typeI_nsd j).hn⟩]
            exact dvd_add (hp_u_nsd j _) (hp_v_nsd j _)
          · rcases h2 with ⟨i⟩
            rw [← hw1_in.2.2.1 i ⟨0, (prof.typeI_sd i).hn⟩]
            exact dvd_add (hp_u_sd i _) (hp_u_sd i _)
          · rcases h3 with ⟨ν⟩
            rw [← hw1_in.2.2.2.2.1 ν ⟨0, (prof.typeIII ν).ht⟩]
            exact dvd_add (hp_u_III ν _) (hp_v_III ν _)
        let wStar : CentralWeightVec prof :=
          { u_nsd := fun j α => w1.u_nsd j α / (p : ℤ)
            v_nsd := fun j α => w1.v_nsd j α / (p : ℤ)
            u_sd := fun i α => w1.u_sd i α / (p : ℤ)
            u_III := fun ν α => w1.u_III ν α / (p : ℤ)
            v_III := fun ν α => w1.v_III ν α / (p : ℤ) }
        have hpneZ : (p : ℤ) ≠ 0 := by omega
        have hwStar : InLambdaCent p prof wStar ((cMin : ℤ) / (p : ℤ)) := by
          rcases hw1_in with ⟨h1, h2, h3, h4, h5, h6⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro j α
            apply Int.eq_of_mul_eq_mul_left hpneZ
            rw [mul_add, Int.mul_ediv_cancel' (hp_u_nsd j α), Int.mul_ediv_cancel' (hp_v_nsd j α),
              Int.mul_ediv_cancel' hp_cMin]; exact h1 j α
          · intro j α h
            apply Int.eq_of_mul_eq_mul_left hpneZ
            rw [mul_add, Int.mul_ediv_cancel' hp_cMin]
            calc (p : ℤ) * ((p : ℤ) ^ (prof.typeI_nsd j).k α * (w1.u_nsd j α / (p : ℤ))) +
                  (p : ℤ) * ((p : ℤ) ^ (prof.typeI_nsd j).l ⟨α.val + 1, h⟩ * (w1.v_nsd j ⟨α.val + 1, h⟩ / (p : ℤ)))
                = (p : ℤ) ^ (prof.typeI_nsd j).k α * ((p : ℤ) * (w1.u_nsd j α / (p : ℤ))) +
                  (p : ℤ) ^ (prof.typeI_nsd j).l ⟨α.val + 1, h⟩ * ((p : ℤ) * (w1.v_nsd j ⟨α.val + 1, h⟩ / (p : ℤ))) := by ring
              _ = _ := by rw [Int.mul_ediv_cancel' (hp_u_nsd j α), Int.mul_ediv_cancel' (hp_v_nsd j _)]; exact h2 j α h
          · intro i α
            apply Int.eq_of_mul_eq_mul_left hpneZ
            rw [mul_add, Int.mul_ediv_cancel' (hp_u_sd i α), Int.mul_ediv_cancel' (hp_u_sd i α.rev),
              Int.mul_ediv_cancel' hp_cMin]; exact h3 i α
          · intro i α h
            apply Int.eq_of_mul_eq_mul_left hpneZ
            rw [mul_add, Int.mul_ediv_cancel' hp_cMin]
            calc (p : ℤ) * ((p : ℤ) ^ (prof.typeI_sd i).k α * (w1.u_sd i α / (p : ℤ))) +
                  (p : ℤ) * ((p : ℤ) ^ (prof.typeI_sd i).l ⟨α.val + 1, h⟩ * (w1.u_sd i (⟨α.val + 1, h⟩ : Fin _).rev / (p : ℤ)))
                = (p : ℤ) ^ (prof.typeI_sd i).k α * ((p : ℤ) * (w1.u_sd i α / (p : ℤ))) +
                  (p : ℤ) ^ (prof.typeI_sd i).l ⟨α.val + 1, h⟩ * ((p : ℤ) * (w1.u_sd i (⟨α.val + 1, h⟩ : Fin _).rev / (p : ℤ))) := by ring
              _ = _ := by rw [Int.mul_ediv_cancel' (hp_u_sd i α), Int.mul_ediv_cancel' (hp_u_sd i _)]; exact h4 i α h
          · intro ν α
            apply Int.eq_of_mul_eq_mul_left hpneZ
            rw [mul_add, Int.mul_ediv_cancel' (hp_u_III ν α), Int.mul_ediv_cancel' (hp_v_III ν α),
              Int.mul_ediv_cancel' hp_cMin]; exact h5 ν α
          · intro ν α
            apply Int.eq_of_mul_eq_mul_left hpneZ
            rw [mul_add, Int.mul_ediv_cancel' hp_cMin]
            calc (p : ℤ) * ((p : ℤ) ^ (prof.typeIII ν).k α * (w1.u_III ν α / (p : ℤ))) +
                  (p : ℤ) * ((p : ℤ) ^ (prof.typeIII ν).l (cycIdx (prof.typeIII ν).ht (α.val + 1)) *
                    (w1.v_III ν (cycIdx (prof.typeIII ν).ht (α.val + 1)) / (p : ℤ)))
                = (p : ℤ) ^ (prof.typeIII ν).k α * ((p : ℤ) * (w1.u_III ν α / (p : ℤ))) +
                  (p : ℤ) ^ (prof.typeIII ν).l (cycIdx (prof.typeIII ν).ht (α.val + 1)) *
                    ((p : ℤ) * (w1.v_III ν (cycIdx (prof.typeIII ν).ht (α.val + 1)) / (p : ℤ))) := by ring
              _ = _ := by rw [Int.mul_ediv_cancel' (hp_u_III ν α), Int.mul_ediv_cancel' (hp_v_III ν _)]; exact h6 ν α
        have hcMin_dvd_div : (cMin : ℤ) ∣ (cMin : ℤ) / (p : ℤ) :=
          (hcMin_iff ((cMin : ℤ) / (p : ℤ))).mp ⟨wStar, hwStar⟩
        have hnat_p : p ∣ cMin := Int.ofNat_dvd.mp hp_cMin
        have hnat_div : cMin ∣ cMin / p := by
          have hcast : ((cMin / p : ℕ) : ℤ) = (cMin : ℤ) / (p : ℤ) := by
            rw [Int.natCast_ediv]
          rw [← hcast] at hcMin_dvd_div
          exact Int.ofNat_dvd.mp hcMin_dvd_div
        have hle := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hcMin_pos hnat_p) hp.pos) hnat_div
        have hlt := Nat.div_lt_self hcMin_pos (by omega : 1 < p)
        omega
      refine ⟨htdot, fun j => ?_, fun i => (hY0 i).1⟩
      rw [hX_eq j, htdot, mul_zero, zero_smul, neg_zero]
    -- Helper: any (t, g) in InCentralMultKernel satisfies t ^ (cMin / prof.L_III p) = 1
    have hker_t_pow : ∀ (t : Fˣ) (g : LStrictElem prof), InCentralMultKernel p prof w0 t g →
        t ^ (cMin / prof.L_III p) = 1 := by
      intro t g ⟨hg_mem, hnsd_m, hsd_m, hIII_m⟩
      -- First: t ^ cMin = 1
      have ht_cMin : t ^ cMin = 1 := by
        rcases exists_block_of_q2_zero prof hq2 with hb1 | hb2 | hb3
        · rcases hb1 with ⟨j⟩
          rcases hnsd_m j (α0_nsd j) with ⟨h1, h2⟩
          simp only [hα0_nsd j, matFrob_zero] at h1 h2
          have htr : ((t ^ w0.v_nsd j (α0_nsd j) : Fˣ) : F) • (1 : Matrix (Fin (prof.m_nsd j)) (Fin (prof.m_nsd j)) F) =
              g.g_I_nsd j := by
            have := congrArg Matrix.transpose h2
            simpa [Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_transpose] using this
          rw [← htr, smul_smul] at h1
          have h00 := congrFun (congrFun h1 ⟨0, prof.hm_nsd j⟩) ⟨0, prof.hm_nsd j⟩
          simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
          have hz : t ^ (w0.u_nsd j (α0_nsd j) + w0.v_nsd j (α0_nsd j)) = 1 := by
            apply Units.ext; rw [zpow_add, Units.val_mul]; exact h00
          rw [hw0.1 j (α0_nsd j), zpow_natCast] at hz
          exact hz
        · rcases hb2 with ⟨i⟩
          rcases frobExp_exists_zero (prof.typeI_sd i).hn (prof.typeI_sd i).k (prof.typeI_sd i).l with ⟨α0, hα0⟩
          have h1 := hsd_m i α0
          simp only [hα0, matFrob_zero] at h1
          have hg_eq : g.g_I_sd i = ((t ^ (-w0.u_sd i α0) : Fˣ) : F) • (1 : Matrix _ _ F) := by
            have := congrArg (fun M => ((t ^ (-w0.u_sd i α0) : Fˣ) : F) • M) h1
            simp only [smul_smul] at this
            have hinv : ((t ^ (-w0.u_sd i α0) : Fˣ) : F) * ((t ^ w0.u_sd i α0 : Fˣ) : F) = 1 := by
              rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
            rw [hinv, one_smul] at this
            exact this
          have hsq : ((t ^ (-w0.u_sd i α0) : Fˣ) : F) * ((t ^ (-w0.u_sd i α0) : Fˣ) : F) = 1 :=
            spGroup_scalar_sq_eq_one (prof.hm_sd i) (hg_eq ▸ hg_mem.2.1 i)
          set ζ : Fˣ := t ^ (-w0.u_sd i α0)
          have hζ_sq : ζ * ζ = 1 := Units.ext (by simpa [ζ] using hsq)
          have hζ_frob : ∀ f : ℕ, ζ ^ (p ^ f) = ζ := by
            intro f
            have hodd : Odd (p ^ f) := hp_odd.pow
            rcases hodd with ⟨r, hr⟩
            rw [hr, pow_add, pow_one, pow_mul, show ζ ^ 2 = 1 by rw [sq]; exact hζ_sq, one_pow, one_mul]
          have hAll : ∀ α : Fin (prof.typeI_sd i).n, t ^ (w0.u_sd i α) = ζ⁻¹ := by
            intro α
            have hα := hsd_m i α
            have hmf : matFrob p (frobExp (prof.typeI_sd i).hn (prof.typeI_sd i).k (prof.typeI_sd i).l α)
                (g.g_I_sd i) = (ζ : F) • (1 : Matrix _ _ F) := by
              rw [hg_eq]
              ext a b
              simp only [matFrob, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
              split_ifs
              · rw [mul_one, ← Units.val_pow_eq_pow_val]; exact congrArg Units.val (hζ_frob _)
              · rw [mul_zero]; exact zero_pow (pow_ne_zero _ hp.ne_zero)
            dsimp only at hα
            rw [hmf, smul_smul] at hα
            have h00 := congrFun (congrFun hα ⟨0, by have := prof.hm_sd i; omega⟩) ⟨0, by have := prof.hm_sd i; omega⟩
            simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
            have hmul : t ^ w0.u_sd i α * ζ = 1 := Units.ext (by simpa using h00)
            exact eq_inv_of_mul_eq_one_left hmul
          have hprod : t ^ (w0.u_sd i α0 + w0.u_sd i α0.rev) = 1 := by
            rw [zpow_add, hAll α0, hAll α0.rev, ← mul_inv, hζ_sq, inv_one]
          rw [hw0.2.2.1 i α0, zpow_natCast] at hprod
          exact hprod
        · rcases hb3 with ⟨ν⟩
          have h1 := (hIII_m ν ⟨0, (prof.typeIII ν).ht⟩).1
          have h2 := (hIII_m ν ⟨0, (prof.typeIII ν).ht⟩).2
          have hprod : t ^ (w0.u_III ν ⟨0, (prof.typeIII ν).ht⟩ + w0.v_III ν ⟨0, (prof.typeIII ν).ht⟩) = 1 := by
            rw [zpow_add, h1, h2, mul_one]
          rw [hw0.2.2.2.2.1 ν ⟨0, (prof.typeIII ν).ht⟩, zpow_natCast] at hprod
          exact hprod
      -- Second: for each ν : Fin prof.q3, t ^ (cMin / c_ν) = 1
      have ht_nu : ∀ ν : Fin prof.q3, t ^ (cMin / (prof.typeIII ν).cMin p) = 1 := by
        intro ν
        set b := prof.typeIII ν
        have hspec := b.cMin_spec hp2
        set absD := (b.denomD p).natAbs
        set wD := b.weights3B p (absD : ℤ)
        set wP := primitiveVec wD
        have hwD_ne : ∃ idx, wD idx ≠ 0 := by
          by_contra hall; push Not at hall
          have h1 := hall (Fin.castAdd b.t ⟨0, b.ht⟩)
          have h2 := hall (Fin.natAdd b.t ⟨0, b.ht⟩)
          have hsum : wD (Fin.castAdd b.t ⟨0, b.ht⟩) + wD (Fin.natAdd b.t ⟨0, b.ht⟩) = (absD : ℤ) := by
            simp only [wD, TypeIIIBlock.weights3B, Fin.append_left, Fin.append_right, TypeIIIBlock.weights3B_v]
            ring
          have habs_pos : 0 < absD := Int.natAbs_pos.mpr (b.denomD_ne_zero hp2)
          omega
        have hwP_prim : weightGcd wP = 1 := weightGcd_primitiveVec hwD_ne
        have hc_dvd : b.cMin p ∣ cMin := by
          have h1 : b.cMin p ∣ prof.L_III p := Finset.dvd_lcm (Finset.mem_univ ν)
          have h2 : prof.L_III p ∣ cMin := by
            dsimp only [cMin]; split_ifs
            · exact dvd_mul_left _ _
            · exact dvd_mul_left _ _
          exact dvd_trans h1 h2
        set q := cMin / b.cMin p
        have hq_mul : (cMin : ℤ) = (q : ℤ) * (b.cMin p : ℤ) := by
          exact_mod_cast (Nat.div_mul_cancel hc_dvd).symm
        -- By uniqueness, (w0.u_III ν, w0.v_III ν) = q • wP
        have hw0_eq : ∀ idx : Fin (b.t + b.t),
            Fin.append (w0.u_III ν) (w0.v_III ν) idx = (q : ℤ) * wP idx := by
          have hDne : b.denomD p ≠ 0 := b.denomD_ne_zero hp2
          have hg_pos : 0 < weightGcd wD := weightGcd_pos_of_ne_zero hwD_ne
          have hD_dvd_abs : b.denomD p ∣ (absD : ℤ) := Int.dvd_natAbs.mpr (dvd_refl _)
          have hu_c := b.weights3B_unique hp2 (hw0.2.2.2.2.1 ν) (hw0.2.2.2.2.2 ν)
          have hu_D := b.weights3B_unique hp2
            (u := fun α => wD (Fin.castAdd b.t α)) (v := fun α => wD (Fin.natAdd b.t α))
            (fun α => by simp only [wD, TypeIIIBlock.weights3B, Fin.append_left, Fin.append_right, TypeIIIBlock.weights3B_v]; ring)
            (fun α => by simpa only [wD, TypeIIIBlock.weights3B, Fin.append_left, Fin.append_right] using b.weights3B_edge hD_dvd_abs α)
          have hwP_mul : ∀ idx, (weightGcd wD : ℤ) * wP idx = wD idx := fun idx =>
            Int.mul_ediv_cancel' (weightGcd_dvd wD idx)
          have hcMin_mulZ : (b.cMin p : ℤ) * (weightGcd wD : ℤ) = (absD : ℤ) := by exact_mod_cast hspec.2.1
          intro idx
          refine Fin.addCases (fun α => ?_) (fun α => ?_) idx
          · rw [Fin.append_left]
            apply Int.eq_of_mul_eq_mul_left hDne
            apply Int.eq_of_mul_eq_mul_left (show (weightGcd wD : ℤ) ≠ 0 by omega)
            calc (weightGcd wD : ℤ) * (b.denomD p * w0.u_III ν α)
                = (weightGcd wD : ℤ) * ((cMin : ℤ) * b.weights3B_u p 1 α) := by rw [(hu_c α).1]
              _ = (q : ℤ) * (((b.cMin p : ℤ) * (weightGcd wD : ℤ)) * b.weights3B_u p 1 α) := by rw [hq_mul]; ring
              _ = (q : ℤ) * ((absD : ℤ) * b.weights3B_u p 1 α) := by rw [hcMin_mulZ]
              _ = (q : ℤ) * (b.denomD p * wD (Fin.castAdd b.t α)) := by rw [← (hu_D α).1]
              _ = (weightGcd wD : ℤ) * (b.denomD p * ((q : ℤ) * wP (Fin.castAdd b.t α))) := by
                  rw [← hwP_mul]; ring
          · rw [Fin.append_right]
            apply Int.eq_of_mul_eq_mul_left hDne
            apply Int.eq_of_mul_eq_mul_left (show (weightGcd wD : ℤ) ≠ 0 by omega)
            calc (weightGcd wD : ℤ) * (b.denomD p * w0.v_III ν α)
                = (weightGcd wD : ℤ) * ((cMin : ℤ) * (b.denomD p - b.weights3B_u p 1 α)) := by rw [(hu_c α).2]
              _ = (q : ℤ) * (((b.cMin p : ℤ) * (weightGcd wD : ℤ)) * (b.denomD p - b.weights3B_u p 1 α)) := by rw [hq_mul]; ring
              _ = (q : ℤ) * ((absD : ℤ) * (b.denomD p - b.weights3B_u p 1 α)) := by rw [hcMin_mulZ]
              _ = (q : ℤ) * (b.denomD p * wD (Fin.natAdd b.t α)) := by rw [← (hu_D α).2]
              _ = (weightGcd wD : ℤ) * (b.denomD p * ((q : ℤ) * wP (Fin.natAdd b.t α))) := by
                  rw [← hwP_mul]; ring
        have ht_all : ∀ idx : Fin (b.t + b.t), t ^ (Fin.append (w0.u_III ν) (w0.v_III ν) idx) = 1 := by
          intro idx
          refine Fin.addCases (fun α => ?_) (fun α => ?_) idx
          · rw [Fin.append_left]; exact (hIII_m ν α).1
          · rw [Fin.append_right]; exact (hIII_m ν α).2
        have hg_one := units_zpow_eq_one_of_gcd ht_all
        have hgcd_eq : weightGcd (Fin.append (w0.u_III ν) (w0.v_III ν)) = q := by
          have heq : Fin.append (w0.u_III ν) (w0.v_III ν) = fun idx => (q : ℤ) * wP idx := funext hw0_eq
          rw [heq, weightGcd_smul, Int.natAbs_natCast, hwP_prim, mul_one]
        rw [hgcd_eq] at hg_one
        exact hg_one
      -- Combine t ^ cMin = 1 and t ^ (cMin / c_ν) = 1 across s : Finset (Fin prof.q3)
      have hfin : ∀ s : Finset (Fin prof.q3),
          t ^ (cMin / s.lcm fun ν => (prof.typeIII ν).cMin p) = 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using ht_cMin
        | insert ν s hν ih =>
          rw [Finset.lcm_insert]
          have ha_pos : 0 < (prof.typeIII ν).cMin p := ((prof.typeIII ν).cMin_spec hp2).1
          have hb_pos : 0 < s.lcm fun μ => (prof.typeIII μ).cMin p := by
            apply Nat.pos_of_ne_zero; rw [Finset.lcm_ne_zero_iff]
            intro μ _; exact Nat.ne_of_gt ((prof.typeIII μ).cMin_spec hp2).1
          have hL_dvd_cMin : prof.L_III p ∣ cMin := by
            dsimp only [cMin]; split_ifs <;> exact dvd_mul_left _ _
          have ha_dvd : (prof.typeIII ν).cMin p ∣ cMin :=
            dvd_trans (Finset.dvd_lcm (f := fun μ => (prof.typeIII μ).cMin p) (Finset.mem_univ ν)) hL_dvd_cMin
          have hb_dvd : (s.lcm fun μ => (prof.typeIII μ).cMin p) ∣ cMin := by
            have hsub : (s.lcm fun μ => (prof.typeIII μ).cMin p) ∣ prof.L_III p := by
              unfold SkryabinProfile.L_III
              rw [Finset.lcm_dvd_iff]
              intro μ _
              exact Finset.dvd_lcm (Finset.mem_univ μ)
            exact dvd_trans hsub hL_dvd_cMin
          have h1 := ht_nu ν
          have h2 := ih
          change t ^ (cMin / Nat.lcm ((prof.typeIII ν).cMin p) (s.lcm fun μ => (prof.typeIII μ).cMin p)) = 1
          have hdiv_gcd : Nat.gcd (cMin / (prof.typeIII ν).cMin p)
              (cMin / s.lcm fun μ => (prof.typeIII μ).cMin p) =
              cMin / Nat.lcm ((prof.typeIII ν).cMin p) (s.lcm fun μ => (prof.typeIII μ).cMin p) := by
            -- Reuse the same elementary gcd/lcm divisibility proof
            set a := (prof.typeIII ν).cMin p
            set b := s.lcm fun μ => (prof.typeIII μ).cMin p
            have hlcm_dvd : Nat.lcm a b ∣ cMin := Nat.lcm_dvd ha_dvd hb_dvd
            set g := Nat.gcd (cMin / a) (cMin / b)
            apply Nat.dvd_antisymm
            · have ha' : g * a ∣ cMin := by
                rw [mul_comm]
                calc a * g ∣ a * (cMin / a) := Nat.mul_dvd_mul_left a (Nat.gcd_dvd_left _ _)
                  _ = cMin := Nat.mul_div_cancel' ha_dvd
              have hb' : g * b ∣ cMin := by
                rw [mul_comm]
                calc b * g ∣ b * (cMin / b) := Nat.mul_dvd_mul_left b (Nat.gcd_dvd_right _ _)
                  _ = cMin := Nat.mul_div_cancel' hb_dvd
              have hgc : g ∣ cMin := dvd_trans (dvd_mul_right g a) ha'
              have h3 : g * Nat.lcm a b ∣ cMin :=
                (Nat.dvd_div_iff_mul_dvd hgc).mp (Nat.lcm_dvd
                  ((Nat.dvd_div_iff_mul_dvd hgc).mpr ha') ((Nat.dvd_div_iff_mul_dvd hgc).mpr hb'))
              rw [mul_comm] at h3
              exact (Nat.dvd_div_iff_mul_dvd hlcm_dvd).mpr h3
            · apply Nat.dvd_gcd
              · rw [Nat.dvd_div_iff_mul_dvd ha_dvd]
                calc a * (cMin / Nat.lcm a b) ∣ Nat.lcm a b * (cMin / Nat.lcm a b) :=
                      Nat.mul_dvd_mul_right (Nat.dvd_lcm_left a b) _
                  _ = cMin := Nat.mul_div_cancel' hlcm_dvd
              · rw [Nat.dvd_div_iff_mul_dvd hb_dvd]
                calc b * (cMin / Nat.lcm a b) ∣ Nat.lcm a b * (cMin / Nat.lcm a b) :=
                      Nat.mul_dvd_mul_right (Nat.dvd_lcm_right a b) _
                  _ = cMin := Nat.mul_div_cancel' hlcm_dvd
          rw [← hdiv_gcd]
          have hbez := Nat.gcd_eq_gcd_ab (cMin / (prof.typeIII ν).cMin p)
            (cMin / s.lcm fun μ => (prof.typeIII μ).cMin p)
          have hz : t ^ ((Nat.gcd (cMin / (prof.typeIII ν).cMin p)
              (cMin / s.lcm fun μ => (prof.typeIII μ).cMin p) : ℕ) : ℤ) = 1 := by
            rw [hbez, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, h1, h2,
              one_zpow, one_zpow, one_mul]
          simpa using hz
      exact hfin Finset.univ
    -- Helper: if t = 1 and InCentralMultKernel, then g = one
    have hker_one_g : ∀ g : LStrictElem prof, InCentralMultKernel p prof w0 1 g → g = LStrictElem.one prof := by
      intro g ⟨_, hnsd_m, hsd_m, _⟩
      rcases II_empty_of_q2_zero prof hq2 with ⟨hII1, hII2⟩
      cases g with
      | mk g1 g2 g3 g4 =>
        unfold LStrictElem.one
        congr 1
        · funext j
          have h1 := (hnsd_m j (α0_nsd j)).1
          simp only [hα0_nsd j, one_zpow, Units.val_one, one_smul, matFrob_zero] at h1
          exact h1
        · funext i
          rcases frobExp_exists_zero (prof.typeI_sd i).hn (prof.typeI_sd i).k (prof.typeI_sd i).l with ⟨α0, hα0⟩
          have h1 := hsd_m i α0
          simp only [hα0, one_zpow, Units.val_one, one_smul, matFrob_zero] at h1
          exact h1
        · funext c; exact absurd c.isLt (by omega)
        · funext c; exact absurd c.isLt (by omega)
    -- Helper: (1, one) is always in InCentralMultKernel
    have hone_in : InCentralMultKernel p prof w0 1 (LStrictElem.one prof) := by
      refine ⟨⟨fun _ => by simp [LStrictElem.one], fun _ => by simp [LStrictElem.one, InSpGroup],
        fun _ => by simp [LStrictElem.one], fun _ => by simp [LStrictElem.one, InSpGroup]⟩, ?_, ?_, ?_⟩
      · intro j α
        simp only [LStrictElem.one, one_zpow, Units.val_one, one_smul, matFrob_one hp, Matrix.transpose_one, and_self]
      · intro i α
        simp only [LStrictElem.one, one_zpow, Units.val_one, one_smul, matFrob_one hp]
      · intro ν α; simp
    refine ⟨κ, w0, hcMin_pos, hw0, hcMin_iff, hdiff, ?_⟩
    have hLpos : 0 < prof.L_III p := L_III_pos hp2 prof
    split_ifs with hcase
    · -- Case: 0 < q1_sd ∧ Odd L_III ⇒ K = μ_2^{diag}
      have hcMin_eq : cMin = 2 * p ^ κ * prof.L_III p := by simp [cMin, hcase]
      have hdiv_eq : cMin / prof.L_III p = 2 * p ^ κ := by
        rw [hcMin_eq, Nat.mul_div_cancel _ hLpos]
      have hmu2_odd_sd : ∀ (i : Fin prof.I_sd) (α : Fin (prof.typeI_sd i).n), Odd (w0.u_sd i α) := by
        intro i
        have hc_even : Even cMin := ⟨p ^ κ * prof.L_III p, by rw [hcMin_eq]; ring⟩
        have hc_half : Odd (cMin / 2) := by
          have : cMin / 2 = p ^ κ * prof.L_III p := by
            rw [hcMin_eq, mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
          rw [this]; exact (hp_odd.pow).mul hcase.2
        exact sd_u_odd_of_cMin hp hp2 (prof.typeI_sd i) (prof.hSdI i) hc_half hc_even
          (hw0.2.2.1 i) (hw0.2.2.2.1 i)
      have hneg1_sq : (-1 : Fˣ) ^ (2 : ℤ) = 1 := by simp
      have hneg1_zpow_even : ∀ z : ℤ, Even z → ((-1 : Fˣ) ^ z) = 1 := by
        rintro z ⟨r, rfl⟩
        rw [show r + r = 2 * r by ring, zpow_mul, hneg1_sq, one_zpow]
      have hneg1_zpow_odd : ∀ z : ℤ, Odd z → ((-1 : Fˣ) ^ z) = -1 := by
        rintro z ⟨r, rfl⟩
        rw [zpow_add, zpow_one, zpow_mul, hneg1_sq, one_zpow, one_mul]
      have hw0_nsd_even_all : ∀ (j : Fin prof.I_nsd) (α : Fin (prof.typeI_nsd j).n),
          Even (w0.u_nsd j α) ∧ Even (w0.v_nsd j α) := by
        intro j
        have hstep_mod2 : ∀ (α : Fin (prof.typeI_nsd j).n) (h : α.val + 1 < (prof.typeI_nsd j).n),
            w0.u_nsd j α % 2 = w0.u_nsd j ⟨α.val + 1, h⟩ % 2 := by
          intro α h
          have he := hw0.2.1 j α h
          have hv := hw0.1 j ⟨α.val + 1, h⟩
          have hp_oddZ : Odd (p : ℤ) := by rcases hp_odd with ⟨r, hr⟩; exact ⟨(r : ℤ), by exact_mod_cast hr⟩
          have hpk : ((p : ℤ) ^ (prof.typeI_nsd j).k α) % 2 = 1 := Int.odd_iff.mp hp_oddZ.pow
          have hpl : ((p : ℤ) ^ (prof.typeI_nsd j).l ⟨α.val + 1, h⟩) % 2 = 1 := Int.odd_iff.mp hp_oddZ.pow
          have hc2 : (cMin : ℤ) % 2 = 0 := by
            have h2c : (2 : ℤ) ∣ (cMin : ℤ) := ⟨(p ^ κ * prof.L_III p : ℕ), by rw [hcMin_eq]; push_cast; ring⟩
            exact Int.emod_eq_zero_of_dvd h2c
          have h1 : ((p : ℤ) ^ (prof.typeI_nsd j).k α * w0.u_nsd j α +
              (p : ℤ) ^ (prof.typeI_nsd j).l ⟨α.val + 1, h⟩ * ((cMin : ℤ) - w0.u_nsd j ⟨α.val + 1, h⟩)) % 2 = 0 := by
            have : w0.v_nsd j ⟨α.val + 1, h⟩ = (cMin : ℤ) - w0.u_nsd j ⟨α.val + 1, h⟩ := by linarith
            rw [← this, he]; exact hc2
          have h2 : (((p : ℤ) ^ (prof.typeI_nsd j).k α % 2) * (w0.u_nsd j α % 2) +
              ((p : ℤ) ^ (prof.typeI_nsd j).l ⟨α.val + 1, h⟩ % 2) *
                (((cMin : ℤ) - w0.u_nsd j ⟨α.val + 1, h⟩) % 2)) % 2 = 0 := by
            simpa [Int.add_emod, Int.mul_emod] using h1
          rw [hpk, hpl] at h2; omega
        have hconst : ∀ (m : ℕ) (hm : m < (prof.typeI_nsd j).n),
            w0.u_nsd j ⟨m, hm⟩ % 2 = w0.u_nsd j ⟨0, (prof.typeI_nsd j).hn⟩ % 2 := by
          intro m; induction m with
          | zero => intro _; rfl
          | succ m ih => intro hm; rw [← hstep_mod2 ⟨m, Nat.lt_of_succ_lt hm⟩ hm, ih _]
        intro α
        have h0 := Int.even_iff.mp (hw0_even j)
        have h1 : w0.u_nsd j α % 2 = w0.u_nsd j ⟨0, (prof.typeI_nsd j).hn⟩ % 2 := hconst α.val α.isLt
        have h2 : w0.u_nsd j (α0_nsd j) % 2 = w0.u_nsd j ⟨0, (prof.typeI_nsd j).hn⟩ % 2 := hconst (α0_nsd j).val (α0_nsd j).isLt
        have hu_ev : Even (w0.u_nsd j α) := Int.even_iff.mpr (by omega)
        have hv_ev : Even (w0.v_nsd j α) := Int.even_iff.mpr (by
          have h2c : (2 : ℤ) ∣ (cMin : ℤ) := ⟨(p ^ κ * prof.L_III p : ℕ), by rw [hcMin_eq]; push_cast; ring⟩
          have hc2 : (cMin : ℤ) % 2 = 0 := Int.emod_eq_zero_of_dvd h2c
          have hsum := hw0.1 j α
          omega)
        exact ⟨hu_ev, hv_ev⟩
      have hw0_III_even : ∀ (ν : Fin prof.q3) (α : Fin (prof.typeIII ν).t),
          Even (w0.u_III ν α) ∧ Even (w0.v_III ν α) := by
        intro ν α0
        have hstep_u : (2 : ℤ) ∣ w0.u_III ν α0 ∧ (2 : ℤ) ∣ w0.v_III ν α0 := by
          let b := prof.typeIII ν
          have hc_dvd_L : b.cMin p ∣ prof.L_III p :=
            Finset.dvd_lcm (f := fun μ => (prof.typeIII μ).cMin p) (Finset.mem_univ ν)
          have hspec := b.cMin_spec hp2
          set absD := (b.denomD p).natAbs
          set wD := b.weights3B p (absD : ℤ)
          set wP := primitiveVec wD
          have hDne : b.denomD p ≠ 0 := b.denomD_ne_zero hp2
          have hwD_ne : ∃ idx, wD idx ≠ 0 := by
            by_contra hall; push Not at hall
            have h1 := hall (Fin.castAdd b.t ⟨0, b.ht⟩)
            have h2 := hall (Fin.natAdd b.t ⟨0, b.ht⟩)
            have hsum : wD (Fin.castAdd b.t ⟨0, b.ht⟩) + wD (Fin.natAdd b.t ⟨0, b.ht⟩) = (absD : ℤ) := by
              simp only [wD, TypeIIIBlock.weights3B, Fin.append_left, Fin.append_right, TypeIIIBlock.weights3B_v]; ring
            have := Int.natAbs_pos.mpr hDne; omega
          have hg_pos : 0 < weightGcd wD := weightGcd_pos_of_ne_zero hwD_ne
          have hD_dvd_abs : b.denomD p ∣ (absD : ℤ) := Int.dvd_natAbs.mpr (dvd_refl _)
          have hu_c := b.weights3B_unique hp2 (hw0.2.2.2.2.1 ν) (hw0.2.2.2.2.2 ν)
          have hu_D := b.weights3B_unique hp2
            (u := fun β => wD (Fin.castAdd b.t β)) (v := fun β => wD (Fin.natAdd b.t β))
            (fun β => by simp only [wD, TypeIIIBlock.weights3B, Fin.append_left, Fin.append_right, TypeIIIBlock.weights3B_v]; ring)
            (fun β => by simpa only [wD, TypeIIIBlock.weights3B, Fin.append_left, Fin.append_right] using b.weights3B_edge hD_dvd_abs β)
          have hwP_mul : ∀ idx, (weightGcd wD : ℤ) * wP idx = wD idx := fun idx =>
            Int.mul_ediv_cancel' (weightGcd_dvd wD idx)
          have hcMin_mulZ : (b.cMin p : ℤ) * (weightGcd wD : ℤ) = (absD : ℤ) := by exact_mod_cast hspec.2.1
          set q := 2 * p ^ κ * (prof.L_III p / b.cMin p)
          have hq_mul : (cMin : ℤ) = (q : ℤ) * (b.cMin p : ℤ) := by
            have : cMin = q * b.cMin p := by
              rw [hcMin_eq]; dsimp only [q]
              rw [Nat.mul_assoc (2 * p ^ κ), Nat.div_mul_cancel hc_dvd_L]
            exact_mod_cast this
          have hu_eq : w0.u_III ν α0 = (q : ℤ) * wP (Fin.castAdd b.t α0) := by
            apply Int.eq_of_mul_eq_mul_left hDne
            apply Int.eq_of_mul_eq_mul_left (show (weightGcd wD : ℤ) ≠ 0 by omega)
            calc (weightGcd wD : ℤ) * (b.denomD p * w0.u_III ν α0)
                = (weightGcd wD : ℤ) * ((cMin : ℤ) * b.weights3B_u p 1 α0) := by rw [(hu_c α0).1]
              _ = (q : ℤ) * (((b.cMin p : ℤ) * (weightGcd wD : ℤ)) * b.weights3B_u p 1 α0) := by rw [hq_mul]; ring
              _ = (q : ℤ) * ((absD : ℤ) * b.weights3B_u p 1 α0) := by rw [hcMin_mulZ]
              _ = (q : ℤ) * (b.denomD p * wD (Fin.castAdd b.t α0)) := by rw [← (hu_D α0).1]
              _ = (weightGcd wD : ℤ) * (b.denomD p * ((q : ℤ) * wP (Fin.castAdd b.t α0))) := by
                  rw [← hwP_mul]; ring
          have hv_eq : w0.v_III ν α0 = (q : ℤ) * wP (Fin.natAdd b.t α0) := by
            apply Int.eq_of_mul_eq_mul_left hDne
            apply Int.eq_of_mul_eq_mul_left (show (weightGcd wD : ℤ) ≠ 0 by omega)
            calc (weightGcd wD : ℤ) * (b.denomD p * w0.v_III ν α0)
                = (weightGcd wD : ℤ) * ((cMin : ℤ) * (b.denomD p - b.weights3B_u p 1 α0)) := by rw [(hu_c α0).2]
              _ = (q : ℤ) * (((b.cMin p : ℤ) * (weightGcd wD : ℤ)) * (b.denomD p - b.weights3B_u p 1 α0)) := by rw [hq_mul]; ring
              _ = (q : ℤ) * ((absD : ℤ) * (b.denomD p - b.weights3B_u p 1 α0)) := by rw [hcMin_mulZ]
              _ = (q : ℤ) * (b.denomD p * wD (Fin.natAdd b.t α0)) := by rw [← (hu_D α0).2]
              _ = (weightGcd wD : ℤ) * (b.denomD p * ((q : ℤ) * wP (Fin.natAdd b.t α0))) := by
                  rw [← hwP_mul]; ring
          have h2q : (2 : ℤ) ∣ (q : ℤ) := ⟨(p ^ κ * (prof.L_III p / b.cMin p) : ℕ), by push_cast [q]; ring⟩
          exact ⟨by rw [hu_eq]; exact dvd_mul_of_dvd_left h2q _,
            by rw [hv_eq]; exact dvd_mul_of_dvd_left h2q _⟩
        exact ⟨even_iff_two_dvd.mpr hstep_u.1, even_iff_two_dvd.mpr hstep_u.2⟩
      intro t g
      constructor
      · intro hker
        have htpow := hker_t_pow t g hker
        rw [hdiv_eq, pow_mul] at htpow
        have ht2 : t ^ 2 = 1 := units_pow_char_pow_eq_one hp (t ^ 2) κ htpow
        have htor : t = 1 ∨ t = -1 := by
          have hF : (t : F) ^ 2 = 1 := by
            rw [← Units.val_pow_eq_pow_val, ht2, Units.val_one]
          rcases sq_eq_one_iff.mp hF with h1 | h2
          · exact Or.inl (Units.ext h1)
          · exact Or.inr (Units.ext h2)
        rcases htor with rfl | rfl
        · exact Or.inl ⟨rfl, hker_one_g g hker⟩
        · refine Or.inr ⟨rfl, ?_⟩
          rcases hker with ⟨_, hnsd_m, hsd_m, _⟩
          rcases II_empty_of_q2_zero prof hq2 with ⟨hII1, hII2⟩
          cases g with
          | mk g1 g2 g3 g4 =>
            unfold LStrictElem.mu2DiagPart
            congr 1
            · funext j
              have h1 := (hnsd_m j (α0_nsd j)).1
              rw [hneg1_zpow_even _ (hw0_even j)] at h1
              simp only [hα0_nsd j, Units.val_one, one_smul, matFrob_zero] at h1
              exact h1
            · funext i
              rcases frobExp_exists_zero (prof.typeI_sd i).hn (prof.typeI_sd i).k (prof.typeI_sd i).l with ⟨α0, hα0⟩
              have h1 := hsd_m i α0
              rw [hneg1_zpow_odd _ (hmu2_odd_sd i α0)] at h1
              simp only [hα0, Units.val_neg, Units.val_one, neg_smul, one_smul, matFrob_zero] at h1
              exact neg_eq_iff_eq_neg.mp h1
            · funext c; exact absurd c.isLt (by omega)
            · funext c; exact absurd c.isLt (by omega)
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hone_in
        · refine ⟨⟨fun _ => by simp [LStrictElem.mu2DiagPart],
            fun _ => by simp [LStrictElem.mu2DiagPart, InSpGroup],
            fun _ => by simp [LStrictElem.mu2DiagPart],
            fun _ => by simp [LStrictElem.mu2DiagPart, InSpGroup]⟩, ?_, ?_, ?_⟩
          · intro j α
            rw [hneg1_zpow_even _ (hw0_nsd_even_all j α).1, hneg1_zpow_even _ (hw0_nsd_even_all j α).2]
            simp only [LStrictElem.mu2DiagPart, Units.val_one, one_smul, matFrob_one hp, Matrix.transpose_one, and_self]
          · intro i α
            rw [hneg1_zpow_odd _ (hmu2_odd_sd i α)]
            have hmf : matFrob p (frobExp (prof.typeI_sd i).hn (prof.typeI_sd i).k (prof.typeI_sd i).l α)
                (-1 : Matrix (Fin (prof.m_sd i + prof.m_sd i)) (Fin (prof.m_sd i + prof.m_sd i)) F) = -1 := by
              ext a b
              simp only [matFrob, Matrix.neg_apply, Matrix.one_apply]
              split_ifs
              · exact (hp_odd.pow).neg_one_pow
              · rw [neg_zero]; exact zero_pow (pow_ne_zero _ hp.ne_zero)
            simp only [LStrictElem.mu2DiagPart, hmf, Units.val_neg, Units.val_one, neg_smul, one_smul, neg_neg]
          · intro ν α
            exact ⟨hneg1_zpow_even _ (hw0_III_even ν α).1, hneg1_zpow_even _ (hw0_III_even ν α).2⟩
    · -- Case: q1_sd = 0 ∨ Even L_III ⇒ K = {1}
      have hcMin_eq : cMin = p ^ κ * prof.L_III p := by simp [cMin, hcase]
      have hdiv_eq : cMin / prof.L_III p = p ^ κ := by
        rw [hcMin_eq, Nat.mul_div_cancel _ hLpos]
      intro t g
      constructor
      · intro hker
        have htpow := hker_t_pow t g hker
        rw [hdiv_eq] at htpow
        have ht1 : t = 1 := units_pow_char_pow_eq_one hp t κ htpow
        subst ht1
        exact ⟨rfl, hker_one_g g hker⟩
      · rintro ⟨rfl, rfl⟩
        exact hone_in

/-- Proof of Main Theorem 2 (`thm_1_2_main2`). -/
theorem thm_1_2_main2_proof
    {F L : Type*} [Field F] [IsAlgClosed F] [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    {p : ℕ} [CharP F p] (hp : Nat.Prime p) (hp3 : 3 < p)
    (prof : SkryabinProfile F) (aut : AutConnData F L)
    (hDesc : ReductiveQuotientDescent F L p prof aut) :
    aut.reductiveQuotient = some (prof.regime p) ∧
    aut.toralRank = prof.expectedToralRank ∧
    1 ≤ aut.toralRank ∧
    aut.diagTorusIsMaximal ∧
    (aut.IsSolvable ↔ prof.isSolvableCriterion) ∧
    (aut.toralRank = 1 ↔ prof.q1 = 0 ∧ prof.q2 ≤ 1) := by
  have hcore := thm_1_2_algebraic_core_proof hp hp3 prof
  by_cases hq2 : 0 < prof.q2
  · have hexII : ∃ b : TypeIIBlock F, True := by
      unfold SkryabinProfile.q2 at hq2
      by_cases h1 : 0 < prof.II_nsd
      · exact ⟨prof.typeII_nsd ⟨0, h1⟩, trivial⟩
      · by_cases h2 : 0 < prof.II_sd
        · exact ⟨prof.typeII_sd ⟨0, h2⟩, trivial⟩
        · have hs1 : ∑ c : Fin prof.II_nsd, prof.b_nsd c = 0 := by
            apply Finset.sum_eq_zero; intro c _; exfalso; have := c.isLt; omega
          have hs2 : ∑ c : Fin prof.II_sd, prof.a_sd c = 0 := by
            apply Finset.sum_eq_zero; intro c _; exfalso; have := c.isLt; omega
          omega
    rcases hexII with ⟨b, _⟩
    have hrig := lem_5_1_conformal_rigidity_proof (p := p) (by omega) b
    have hd := hDesc.from_conformal_rigidity hp hp3
      ⟨b, rigidityExponentN p b.ht b.k b.l, hrig.1, hrig.2⟩ hq2
    have hreg : prof.regime p = .rigidStrict := by unfold SkryabinProfile.regime; simp [hq2]
    have hrank : prof.expectedToralRank = prof.q1 + prof.q2 := by
      unfold SkryabinProfile.expectedToralRank; simp [hq2]
    rw [hreg, hrank, hd.2.1]
    exact ⟨hd.1, rfl, hrank ▸ hcore.1, hd.2.2.2, hd.2.2.1, hrank ▸ hcore.2.1⟩
  · have hq2_zero : prof.q2 = 0 := by omega
    rcases (hcore.2.2 hq2_zero).2 with ⟨κ, w0, hcMin_pos, hw0, hcMin_min, hdiff, hker⟩
    have hrank : prof.expectedToralRank = prof.q1 + 1 := by
      unfold SkryabinProfile.expectedToralRank; simp [hq2]
    by_cases hcase : 0 < prof.q1_sd ∧ Odd (prof.L_III p)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hcase)] at hker
      have hd := hDesc.from_mu2_kernel hp hp3 hq2_zero ⟨w0, _, hcMin_pos, hw0, hcMin_min, hdiff, hker⟩
      have hreg : prof.regime p = .mu2Coupled := by
        unfold SkryabinProfile.regime; simp [hq2, hcase]
      rw [hreg, hrank, hd.2.1]
      exact ⟨hd.1, rfl, hrank ▸ hcore.1, hd.2.2.2, hd.2.2.1, hrank ▸ hcore.2.1⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hcase)] at hker
      have hd := hDesc.from_trivial_kernel hp hp3 hq2_zero ⟨w0, _, hcMin_pos, hw0, hcMin_min, hdiff, hker⟩
      have hreg : prof.regime p = .directProduct := by
        unfold SkryabinProfile.regime; simp [hq2, hcase]
      rw [hreg, hrank, hd.2.1]
      exact ⟨hd.1, rfl, hrank ▸ hcore.1, hd.2.2.2, hd.2.2.1, hrank ▸ hcore.2.1⟩

private lemma centralMultKernel_t_pow_eq_one
    {F : Type*} [Field F] {p : ℕ} [CharP F p] (hp : Nat.Prime p) (hp3 : 3 < p)
    (prof : SkryabinProfile F) (hq2 : prof.q2 = 0)
    (cMin : ℕ) (hL_dvd : prof.L_III p ∣ cMin)
    (w0 : CentralWeightVec prof) (hw0 : InLambdaCent p prof w0 (cMin : ℤ))
    (t : Fˣ) (g : LStrictElem prof) (hker : InCentralMultKernel p prof w0 t g) :
    t ^ (cMin / prof.L_III p) = 1 := by
  have hp2 : 2 < p := by omega
  have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
  rcases hker with ⟨hg_mem, hnsd_m, hsd_m, hIII_m⟩
  have ht_cMin : t ^ cMin = 1 := by
    rcases exists_block_of_q2_zero prof hq2 with hb1 | hb2 | hb3
    · rcases hb1 with ⟨j⟩
      rcases frobExp_exists_zero (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l with ⟨α0, hα0⟩
      rcases hnsd_m j α0 with ⟨h1, h2⟩
      simp only [hα0, matFrob_zero] at h1 h2
      have htr : ((t ^ w0.v_nsd j α0 : Fˣ) : F) •
          (1 : Matrix (Fin (prof.m_nsd j)) (Fin (prof.m_nsd j)) F) = g.g_I_nsd j := by
        have := congrArg Matrix.transpose h2
        simpa [Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_transpose] using this
      rw [← htr, smul_smul] at h1
      have h00 := congrFun (congrFun h1 ⟨0, prof.hm_nsd j⟩) ⟨0, prof.hm_nsd j⟩
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
      have hz : t ^ (w0.u_nsd j α0 + w0.v_nsd j α0) = 1 := by
        apply Units.ext; rw [zpow_add, Units.val_mul]; exact h00
      rw [hw0.1 j α0, zpow_natCast] at hz
      exact hz
    · rcases hb2 with ⟨i⟩
      rcases frobExp_exists_zero (prof.typeI_sd i).hn (prof.typeI_sd i).k (prof.typeI_sd i).l with ⟨α0, hα0⟩
      have h1 := hsd_m i α0
      simp only [hα0, matFrob_zero] at h1
      have hg_eq : g.g_I_sd i = ((t ^ (-w0.u_sd i α0) : Fˣ) : F) • (1 : Matrix _ _ F) := by
        have := congrArg (fun M => ((t ^ (-w0.u_sd i α0) : Fˣ) : F) • M) h1
        simp only [smul_smul] at this
        have hinv : ((t ^ (-w0.u_sd i α0) : Fˣ) : F) * ((t ^ w0.u_sd i α0 : Fˣ) : F) = 1 := by
          rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
        rw [hinv, one_smul] at this
        exact this
      have hsq : ((t ^ (-w0.u_sd i α0) : Fˣ) : F) * ((t ^ (-w0.u_sd i α0) : Fˣ) : F) = 1 :=
        spGroup_scalar_sq_eq_one (prof.hm_sd i) (hg_eq ▸ hg_mem.2.1 i)
      set ζ : Fˣ := t ^ (-w0.u_sd i α0)
      have hζ_sq : ζ * ζ = 1 := Units.ext (by simpa [ζ] using hsq)
      have hζ_frob : ∀ f : ℕ, ζ ^ (p ^ f) = ζ := by
        intro f
        rcases hp_odd.pow (n := f) with ⟨r, hr⟩
        rw [hr, pow_add, pow_one, pow_mul, show ζ ^ 2 = 1 by rw [sq]; exact hζ_sq, one_pow, one_mul]
      have hAll : ∀ α : Fin (prof.typeI_sd i).n, t ^ (w0.u_sd i α) = ζ⁻¹ := by
        intro α
        have hα := hsd_m i α
        have hmf : matFrob p (frobExp (prof.typeI_sd i).hn (prof.typeI_sd i).k (prof.typeI_sd i).l α)
            (g.g_I_sd i) = (ζ : F) • (1 : Matrix _ _ F) := by
          rw [hg_eq]
          ext a b
          simp only [matFrob, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
          split_ifs
          · rw [mul_one, ← Units.val_pow_eq_pow_val]; exact congrArg Units.val (hζ_frob _)
          · rw [mul_zero]; exact zero_pow (pow_ne_zero _ hp.ne_zero)
        dsimp only at hα
        rw [hmf, smul_smul] at hα
        have h00 := congrFun (congrFun hα ⟨0, by have := prof.hm_sd i; omega⟩) ⟨0, by have := prof.hm_sd i; omega⟩
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
        have hmul : t ^ w0.u_sd i α * ζ = 1 := Units.ext (by simpa using h00)
        exact eq_inv_of_mul_eq_one_left hmul
      have hprod : t ^ (w0.u_sd i α0 + w0.u_sd i α0.rev) = 1 := by
        rw [zpow_add, hAll α0, hAll α0.rev, ← mul_inv, hζ_sq, inv_one]
      rw [hw0.2.2.1 i α0, zpow_natCast] at hprod
      exact hprod
    · rcases hb3 with ⟨ν⟩
      have h1 := (hIII_m ν ⟨0, (prof.typeIII ν).ht⟩).1
      have h2 := (hIII_m ν ⟨0, (prof.typeIII ν).ht⟩).2
      have hprod : t ^ (w0.u_III ν ⟨0, (prof.typeIII ν).ht⟩ + w0.v_III ν ⟨0, (prof.typeIII ν).ht⟩) = 1 := by
        rw [zpow_add, h1, h2, mul_one]
      rw [hw0.2.2.2.2.1 ν ⟨0, (prof.typeIII ν).ht⟩, zpow_natCast] at hprod
      exact hprod
  have ht_nu : ∀ ν : Fin prof.q3, t ^ (cMin / (prof.typeIII ν).cMin p) = 1 := by
    intro ν
    set b := prof.typeIII ν
    have hspec := b.cMin_spec hp2
    set absD := (b.denomD p).natAbs
    set wD := b.weights3B p (absD : ℤ)
    set wP := primitiveVec wD
    have hwD_ne : ∃ idx, wD idx ≠ 0 := by
      by_contra hall; push Not at hall
      have h1 := hall (Fin.castAdd b.t ⟨0, b.ht⟩)
      have h2 := hall (Fin.natAdd b.t ⟨0, b.ht⟩)
      have hsum : wD (Fin.castAdd b.t ⟨0, b.ht⟩) + wD (Fin.natAdd b.t ⟨0, b.ht⟩) = (absD : ℤ) := by
        simp only [wD, TypeIIIBlock.weights3B, Fin.append_left, Fin.append_right, TypeIIIBlock.weights3B_v]
        ring
      have habs_pos : 0 < absD := Int.natAbs_pos.mpr (b.denomD_ne_zero hp2)
      omega
    have hwP_prim : weightGcd wP = 1 := weightGcd_primitiveVec hwD_ne
    have hc_dvd : b.cMin p ∣ cMin :=
      dvd_trans (Finset.dvd_lcm (f := fun μ => (prof.typeIII μ).cMin p) (Finset.mem_univ ν)) hL_dvd
    set q := cMin / b.cMin p
    have hq_mul : (cMin : ℤ) = (q : ℤ) * (b.cMin p : ℤ) := by
      exact_mod_cast (Nat.div_mul_cancel hc_dvd).symm
    have hw0_eq : ∀ idx : Fin (b.t + b.t),
        Fin.append (w0.u_III ν) (w0.v_III ν) idx = (q : ℤ) * wP idx := by
      have hDne : b.denomD p ≠ 0 := b.denomD_ne_zero hp2
      have hg_pos : 0 < weightGcd wD := weightGcd_pos_of_ne_zero hwD_ne
      have hD_dvd_abs : b.denomD p ∣ (absD : ℤ) := Int.dvd_natAbs.mpr (dvd_refl _)
      have hu_c := b.weights3B_unique hp2 (hw0.2.2.2.2.1 ν) (hw0.2.2.2.2.2 ν)
      have hu_D := b.weights3B_unique hp2
        (u := fun α => wD (Fin.castAdd b.t α)) (v := fun α => wD (Fin.natAdd b.t α))
        (fun α => by simp only [wD, TypeIIIBlock.weights3B, Fin.append_left, Fin.append_right, TypeIIIBlock.weights3B_v]; ring)
        (fun α => by simpa only [wD, TypeIIIBlock.weights3B, Fin.append_left, Fin.append_right] using b.weights3B_edge hD_dvd_abs α)
      have hwP_mul : ∀ idx, (weightGcd wD : ℤ) * wP idx = wD idx := fun idx =>
        Int.mul_ediv_cancel' (weightGcd_dvd wD idx)
      have hcMin_mulZ : (b.cMin p : ℤ) * (weightGcd wD : ℤ) = (absD : ℤ) := by exact_mod_cast hspec.2.1
      intro idx
      refine Fin.addCases (fun α => ?_) (fun α => ?_) idx
      · rw [Fin.append_left]
        apply Int.eq_of_mul_eq_mul_left hDne
        apply Int.eq_of_mul_eq_mul_left (show (weightGcd wD : ℤ) ≠ 0 by omega)
        calc (weightGcd wD : ℤ) * (b.denomD p * w0.u_III ν α)
            = (weightGcd wD : ℤ) * ((cMin : ℤ) * b.weights3B_u p 1 α) := by rw [(hu_c α).1]
          _ = (q : ℤ) * (((b.cMin p : ℤ) * (weightGcd wD : ℤ)) * b.weights3B_u p 1 α) := by rw [hq_mul]; ring
          _ = (q : ℤ) * ((absD : ℤ) * b.weights3B_u p 1 α) := by rw [hcMin_mulZ]
          _ = (q : ℤ) * (b.denomD p * wD (Fin.castAdd b.t α)) := by rw [← (hu_D α).1]
          _ = (weightGcd wD : ℤ) * (b.denomD p * ((q : ℤ) * wP (Fin.castAdd b.t α))) := by
              rw [← hwP_mul]; ring
      · rw [Fin.append_right]
        apply Int.eq_of_mul_eq_mul_left hDne
        apply Int.eq_of_mul_eq_mul_left (show (weightGcd wD : ℤ) ≠ 0 by omega)
        calc (weightGcd wD : ℤ) * (b.denomD p * w0.v_III ν α)
            = (weightGcd wD : ℤ) * ((cMin : ℤ) * (b.denomD p - b.weights3B_u p 1 α)) := by rw [(hu_c α).2]
          _ = (q : ℤ) * (((b.cMin p : ℤ) * (weightGcd wD : ℤ)) * (b.denomD p - b.weights3B_u p 1 α)) := by rw [hq_mul]; ring
          _ = (q : ℤ) * ((absD : ℤ) * (b.denomD p - b.weights3B_u p 1 α)) := by rw [hcMin_mulZ]
          _ = (q : ℤ) * (b.denomD p * wD (Fin.natAdd b.t α)) := by rw [← (hu_D α).2]
          _ = (weightGcd wD : ℤ) * (b.denomD p * ((q : ℤ) * wP (Fin.natAdd b.t α))) := by
              rw [← hwP_mul]; ring
    have ht_all : ∀ idx : Fin (b.t + b.t), t ^ (Fin.append (w0.u_III ν) (w0.v_III ν) idx) = 1 := by
      intro idx
      refine Fin.addCases (fun α => ?_) (fun α => ?_) idx
      · rw [Fin.append_left]; exact (hIII_m ν α).1
      · rw [Fin.append_right]; exact (hIII_m ν α).2
    have hg_one := units_zpow_eq_one_of_gcd ht_all
    have hgcd_eq : weightGcd (Fin.append (w0.u_III ν) (w0.v_III ν)) = q := by
      have heq : Fin.append (w0.u_III ν) (w0.v_III ν) = fun idx => (q : ℤ) * wP idx := funext hw0_eq
      rw [heq, weightGcd_smul, Int.natAbs_natCast, hwP_prim, mul_one]
    rw [hgcd_eq] at hg_one
    exact hg_one
  have hfin : ∀ s : Finset (Fin prof.q3),
      t ^ (cMin / s.lcm fun ν => (prof.typeIII ν).cMin p) = 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using ht_cMin
    | insert ν s hν ih =>
      rw [Finset.lcm_insert]
      have ha_dvd : (prof.typeIII ν).cMin p ∣ cMin :=
        dvd_trans (Finset.dvd_lcm (f := fun μ => (prof.typeIII μ).cMin p) (Finset.mem_univ ν)) hL_dvd
      have hb_dvd : (s.lcm fun μ => (prof.typeIII μ).cMin p) ∣ cMin := by
        have hsub : (s.lcm fun μ => (prof.typeIII μ).cMin p) ∣ prof.L_III p := by
          unfold SkryabinProfile.L_III
          rw [Finset.lcm_dvd_iff]
          intro μ _
          exact Finset.dvd_lcm (Finset.mem_univ μ)
        exact dvd_trans hsub hL_dvd
      have h1 := ht_nu ν
      have h2 := ih
      change t ^ (cMin / Nat.lcm ((prof.typeIII ν).cMin p) (s.lcm fun μ => (prof.typeIII μ).cMin p)) = 1
      have hdiv_gcd : Nat.gcd (cMin / (prof.typeIII ν).cMin p)
          (cMin / s.lcm fun μ => (prof.typeIII μ).cMin p) =
          cMin / Nat.lcm ((prof.typeIII ν).cMin p) (s.lcm fun μ => (prof.typeIII μ).cMin p) := by
        set a := (prof.typeIII ν).cMin p
        set b := s.lcm fun μ => (prof.typeIII μ).cMin p
        have hlcm_dvd : Nat.lcm a b ∣ cMin := Nat.lcm_dvd ha_dvd hb_dvd
        set g := Nat.gcd (cMin / a) (cMin / b)
        apply Nat.dvd_antisymm
        · have ha' : g * a ∣ cMin := by
            rw [mul_comm]
            calc a * g ∣ a * (cMin / a) := Nat.mul_dvd_mul_left a (Nat.gcd_dvd_left _ _)
              _ = cMin := Nat.mul_div_cancel' ha_dvd
          have hb' : g * b ∣ cMin := by
            rw [mul_comm]
            calc b * g ∣ b * (cMin / b) := Nat.mul_dvd_mul_left b (Nat.gcd_dvd_right _ _)
              _ = cMin := Nat.mul_div_cancel' hb_dvd
          have hgc : g ∣ cMin := dvd_trans (dvd_mul_right g a) ha'
          have h3 : g * Nat.lcm a b ∣ cMin :=
            (Nat.dvd_div_iff_mul_dvd hgc).mp (Nat.lcm_dvd
              ((Nat.dvd_div_iff_mul_dvd hgc).mpr ha') ((Nat.dvd_div_iff_mul_dvd hgc).mpr hb'))
          rw [mul_comm] at h3
          exact (Nat.dvd_div_iff_mul_dvd hlcm_dvd).mpr h3
        · apply Nat.dvd_gcd
          · rw [Nat.dvd_div_iff_mul_dvd ha_dvd]
            calc a * (cMin / Nat.lcm a b) ∣ Nat.lcm a b * (cMin / Nat.lcm a b) :=
                  Nat.mul_dvd_mul_right (Nat.dvd_lcm_left a b) _
              _ = cMin := Nat.mul_div_cancel' hlcm_dvd
          · rw [Nat.dvd_div_iff_mul_dvd hb_dvd]
            calc b * (cMin / Nat.lcm a b) ∣ Nat.lcm a b * (cMin / Nat.lcm a b) :=
                  Nat.mul_dvd_mul_right (Nat.dvd_lcm_right a b) _
              _ = cMin := Nat.mul_div_cancel' hlcm_dvd
      rw [← hdiv_gcd]
      have hbez := Nat.gcd_eq_gcd_ab (cMin / (prof.typeIII ν).cMin p)
        (cMin / s.lcm fun μ => (prof.typeIII μ).cMin p)
      have hz : t ^ ((Nat.gcd (cMin / (prof.typeIII ν).cMin p)
          (cMin / s.lcm fun μ => (prof.typeIII μ).cMin p) : ℕ) : ℤ) = 1 := by
        rw [hbez, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, h1, h2,
          one_zpow, one_zpow, one_mul]
      simpa using hz
  exact hfin Finset.univ

/-- Consistency / non-vacuity check: the repaired `ReductiveQuotientDescent` hypothesis is
inhabited for every `(F, L, p, prof)` (with zero contradictions across its three branches). -/
theorem reductiveQuotientDescent_inhabited
    {F L : Type*} [Field F] [LieRing L] [LieAlgebra F L]
    {p : ℕ} [CharP F p] (prof : SkryabinProfile F) :
    ∃ aut : AutConnData F L, ReductiveQuotientDescent F L p prof aut := by
  refine ⟨⟨False, prof.isSolvableCriterion, prof.expectedToralRank, some (prof.regime p), True⟩, ?_⟩
  have hneg1_ne_one : ∀ (hp : Nat.Prime p) (hp3 : 3 < p), (-1 : Fˣ) ≠ 1 := by
    intro hp hp3 h
    have hF : (-1 : F) = 1 := congrArg Units.val h
    have h2 : ((2 : ℕ) : F) = 0 := by
      push_cast; linear_combination -hF
    have hdvd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    omega
  constructor
  · intro _ _ _ hq2
    simp [SkryabinProfile.regime, SkryabinProfile.expectedToralRank, hq2]
  · intro hp hp3 hq2 ⟨w0, cMin, hcMin_pos, hw0, hcMin_min, _, hker⟩
    by_cases hcase : 0 < prof.q1_sd ∧ Odd (prof.L_III p)
    · simp [SkryabinProfile.regime, SkryabinProfile.expectedToralRank, hq2, hcase]
    · exfalso
      have hp2 : 2 < p := by omega
      have hcore := thm_1_2_algebraic_core_proof (F := F) hp hp3 prof
      rcases (hcore.2.2 hq2).2 with ⟨κ, _, _, _, hcCore_min, _, _⟩
      set cCore : ℕ := p ^ κ * prof.L_III p
      have hcCore_min' : ∀ c : ℤ, (∃ w : CentralWeightVec prof, InLambdaCent p prof w c) ↔ ((cCore : ℤ) ∣ c) := by
        simpa [cCore, hcase] using hcCore_min
      have hd1 : (cMin : ℤ) ∣ (cCore : ℤ) := (hcMin_min (cCore : ℤ)).mp ((hcCore_min' (cCore : ℤ)).mpr (dvd_refl _))
      have hd2 : (cCore : ℤ) ∣ (cMin : ℤ) := (hcCore_min' (cMin : ℤ)).mp ((hcMin_min (cMin : ℤ)).mpr (dvd_refl _))
      have hcEq : cMin = cCore := Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp hd1) (Int.natCast_dvd_natCast.mp hd2)
      have hLpos : 0 < prof.L_III p := L_III_pos hp2 prof
      have hL_dvd : prof.L_III p ∣ cMin := by rw [hcEq]; exact dvd_mul_left _ _
      have hmu2_in : InCentralMultKernel p prof w0 (-1) (LStrictElem.mu2DiagPart prof) :=
        (hker (-1) (LStrictElem.mu2DiagPart prof)).mpr (Or.inr ⟨rfl, rfl⟩)
      have htpow := centralMultKernel_t_pow_eq_one hp hp3 prof hq2 cMin hL_dvd w0 hw0 (-1) _ hmu2_in
      have hdiv_eq : cMin / prof.L_III p = p ^ κ := by
        rw [hcEq]; exact Nat.mul_div_cancel _ hLpos
      rw [hdiv_eq] at htpow
      exact hneg1_ne_one hp hp3 (units_pow_char_pow_eq_one hp (-1) κ htpow)
  · intro hp hp3 hq2 ⟨w0, cMin, hcMin_pos, hw0, hcMin_min, _, hker⟩
    by_cases hcase : 0 < prof.q1_sd ∧ Odd (prof.L_III p)
    · exfalso
      have hp2 : 2 < p := by omega
      have hp_odd : Odd p := hp.odd_of_ne_two (by omega)
      have hcore := thm_1_2_algebraic_core_proof (F := F) hp hp3 prof
      rcases (hcore.2.2 hq2).2 with ⟨κ, _, _, _, hcCore_min, _, _⟩
      set cCore : ℕ := 2 * p ^ κ * prof.L_III p
      have hcCore_min' : ∀ c : ℤ, (∃ w : CentralWeightVec prof, InLambdaCent p prof w c) ↔ ((cCore : ℤ) ∣ c) := by
        simpa [cCore, hcase] using hcCore_min
      have hd1 : (cMin : ℤ) ∣ (cCore : ℤ) := (hcMin_min (cCore : ℤ)).mp ((hcCore_min' (cCore : ℤ)).mpr (dvd_refl _))
      have hd2 : (cCore : ℤ) ∣ (cMin : ℤ) := (hcCore_min' (cMin : ℤ)).mp ((hcMin_min (cMin : ℤ)).mpr (dvd_refl _))
      have hcEq : cMin = cCore := Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp hd1) (Int.natCast_dvd_natCast.mp hd2)
      have hneg1_sq : (-1 : Fˣ) ^ (2 : ℤ) = 1 := by simp
      have hneg1_zpow_even : ∀ z : ℤ, Even z → ((-1 : Fˣ) ^ z) = 1 := by
        rintro z ⟨r, rfl⟩
        rw [show r + r = 2 * r by ring, zpow_mul, hneg1_sq, one_zpow]
      have hneg1_zpow_odd : ∀ z : ℤ, Odd z → ((-1 : Fˣ) ^ z) = -1 := by
        rintro z ⟨r, rfl⟩
        rw [zpow_add, zpow_one, zpow_mul, hneg1_sq, one_zpow, one_mul]
      have hneg1_zpow_mod2 : ∀ a b : ℤ, a % 2 = b % 2 → ((-1 : Fˣ) ^ a) = ((-1 : Fˣ) ^ b) := by
        intro a b hmod
        rcases Int.even_or_odd a with ha | ha
        · have hb : Even b := Int.even_iff.mpr (by rw [← hmod]; exact Int.even_iff.mp ha)
          rw [hneg1_zpow_even a ha, hneg1_zpow_even b hb]
        · have hb : Odd b := Int.odd_iff.mpr (by rw [← hmod]; exact Int.odd_iff.mp ha)
          rw [hneg1_zpow_odd a ha, hneg1_zpow_odd b hb]
      have h2c : (2 : ℤ) ∣ (cMin : ℤ) := ⟨(p ^ κ * prof.L_III p : ℕ), by rw [hcEq]; dsimp only [cCore]; push_cast; ring⟩
      have hc2 : (cMin : ℤ) % 2 = 0 := Int.emod_eq_zero_of_dvd h2c
      have hnsd_mod2 : ∀ (j : Fin prof.I_nsd) (α : Fin (prof.typeI_nsd j).n),
          w0.u_nsd j α % 2 = w0.u_nsd j ⟨0, (prof.typeI_nsd j).hn⟩ % 2 ∧
          w0.v_nsd j α % 2 = w0.u_nsd j ⟨0, (prof.typeI_nsd j).hn⟩ % 2 := by
        intro j
        have hstep : ∀ (α : Fin (prof.typeI_nsd j).n) (h : α.val + 1 < (prof.typeI_nsd j).n),
            w0.u_nsd j α % 2 = w0.u_nsd j ⟨α.val + 1, h⟩ % 2 := by
          intro α h
          have he := hw0.2.1 j α h
          have hv := hw0.1 j ⟨α.val + 1, h⟩
          have hp_oddZ : Odd (p : ℤ) := by rcases hp_odd with ⟨r, hr⟩; exact ⟨(r : ℤ), by exact_mod_cast hr⟩
          have hpk : ((p : ℤ) ^ (prof.typeI_nsd j).k α) % 2 = 1 := Int.odd_iff.mp hp_oddZ.pow
          have hpl : ((p : ℤ) ^ (prof.typeI_nsd j).l ⟨α.val + 1, h⟩) % 2 = 1 := Int.odd_iff.mp hp_oddZ.pow
          have h1 : ((p : ℤ) ^ (prof.typeI_nsd j).k α * w0.u_nsd j α +
              (p : ℤ) ^ (prof.typeI_nsd j).l ⟨α.val + 1, h⟩ * ((cMin : ℤ) - w0.u_nsd j ⟨α.val + 1, h⟩)) % 2 = 0 := by
            have : w0.v_nsd j ⟨α.val + 1, h⟩ = (cMin : ℤ) - w0.u_nsd j ⟨α.val + 1, h⟩ := by linarith
            rw [← this, he]; exact hc2
          have h2 : (((p : ℤ) ^ (prof.typeI_nsd j).k α % 2) * (w0.u_nsd j α % 2) +
              ((p : ℤ) ^ (prof.typeI_nsd j).l ⟨α.val + 1, h⟩ % 2) *
                (((cMin : ℤ) - w0.u_nsd j ⟨α.val + 1, h⟩) % 2)) % 2 = 0 := by
            simpa [Int.add_emod, Int.mul_emod] using h1
          rw [hpk, hpl] at h2; omega
        have hconst : ∀ (m : ℕ) (hm : m < (prof.typeI_nsd j).n),
            w0.u_nsd j ⟨m, hm⟩ % 2 = w0.u_nsd j ⟨0, (prof.typeI_nsd j).hn⟩ % 2 := by
          intro m; induction m with
          | zero => intro _; rfl
          | succ m ih => intro hm; rw [← hstep ⟨m, Nat.lt_of_succ_lt hm⟩ hm, ih _]
        intro α
        have hu : w0.u_nsd j α % 2 = w0.u_nsd j ⟨0, (prof.typeI_nsd j).hn⟩ % 2 := hconst α.val α.isLt
        have hsum := hw0.1 j α
        exact ⟨hu, by omega⟩
      have hsd_odd : ∀ (i : Fin prof.I_sd) (α : Fin (prof.typeI_sd i).n), Odd (w0.u_sd i α) := by
        intro i
        have hc_even : Even cMin := ⟨p ^ κ * prof.L_III p, by rw [hcEq]; dsimp only [cCore]; ring⟩
        have hc_half : Odd (cMin / 2) := by
          have : cMin / 2 = p ^ κ * prof.L_III p := by
            rw [hcEq]; dsimp only [cCore]; rw [mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
          rw [this]; exact (hp_odd.pow).mul hcase.2
        exact sd_u_odd_of_cMin hp hp2 (prof.typeI_sd i) (prof.hSdI i) hc_half hc_even
          (hw0.2.2.1 i) (hw0.2.2.2.1 i)
      have hIII_even : ∀ (ν : Fin prof.q3) (α : Fin (prof.typeIII ν).t),
          Even (w0.u_III ν α) ∧ Even (w0.v_III ν α) := by
        intro ν α0
        have hstep_u : (2 : ℤ) ∣ w0.u_III ν α0 ∧ (2 : ℤ) ∣ w0.v_III ν α0 := by
          let b := prof.typeIII ν
          have hc_dvd_L : b.cMin p ∣ prof.L_III p :=
            Finset.dvd_lcm (f := fun μ => (prof.typeIII μ).cMin p) (Finset.mem_univ ν)
          have hspec := b.cMin_spec hp2
          set absD := (b.denomD p).natAbs
          set wD := b.weights3B p (absD : ℤ)
          set wP := primitiveVec wD
          have hDne : b.denomD p ≠ 0 := b.denomD_ne_zero hp2
          have hwD_ne : ∃ idx, wD idx ≠ 0 := by
            by_contra hall; push Not at hall
            have h1 := hall (Fin.castAdd b.t ⟨0, b.ht⟩)
            have h2 := hall (Fin.natAdd b.t ⟨0, b.ht⟩)
            have hsum : wD (Fin.castAdd b.t ⟨0, b.ht⟩) + wD (Fin.natAdd b.t ⟨0, b.ht⟩) = (absD : ℤ) := by
              simp only [wD, TypeIIIBlock.weights3B, Fin.append_left, Fin.append_right, TypeIIIBlock.weights3B_v]; ring
            have := Int.natAbs_pos.mpr hDne; omega
          have hg_pos : 0 < weightGcd wD := weightGcd_pos_of_ne_zero hwD_ne
          have hD_dvd_abs : b.denomD p ∣ (absD : ℤ) := Int.dvd_natAbs.mpr (dvd_refl _)
          have hu_c := b.weights3B_unique hp2 (hw0.2.2.2.2.1 ν) (hw0.2.2.2.2.2 ν)
          have hu_D := b.weights3B_unique hp2
            (u := fun β => wD (Fin.castAdd b.t β)) (v := fun β => wD (Fin.natAdd b.t β))
            (fun β => by simp only [wD, TypeIIIBlock.weights3B, Fin.append_left, Fin.append_right, TypeIIIBlock.weights3B_v]; ring)
            (fun β => by simpa only [wD, TypeIIIBlock.weights3B, Fin.append_left, Fin.append_right] using b.weights3B_edge hD_dvd_abs β)
          have hwP_mul : ∀ idx, (weightGcd wD : ℤ) * wP idx = wD idx := fun idx =>
            Int.mul_ediv_cancel' (weightGcd_dvd wD idx)
          have hcMin_mulZ : (b.cMin p : ℤ) * (weightGcd wD : ℤ) = (absD : ℤ) := by exact_mod_cast hspec.2.1
          set q := 2 * p ^ κ * (prof.L_III p / b.cMin p)
          have hq_mul : (cMin : ℤ) = (q : ℤ) * (b.cMin p : ℤ) := by
            have : cMin = q * b.cMin p := by
              rw [hcEq]; dsimp only [cCore, q]
              rw [Nat.mul_assoc (2 * p ^ κ), Nat.div_mul_cancel hc_dvd_L]
            exact_mod_cast this
          have hu_eq : w0.u_III ν α0 = (q : ℤ) * wP (Fin.castAdd b.t α0) := by
            apply Int.eq_of_mul_eq_mul_left hDne
            apply Int.eq_of_mul_eq_mul_left (show (weightGcd wD : ℤ) ≠ 0 by omega)
            calc (weightGcd wD : ℤ) * (b.denomD p * w0.u_III ν α0)
                = (weightGcd wD : ℤ) * ((cMin : ℤ) * b.weights3B_u p 1 α0) := by rw [(hu_c α0).1]
              _ = (q : ℤ) * (((b.cMin p : ℤ) * (weightGcd wD : ℤ)) * b.weights3B_u p 1 α0) := by rw [hq_mul]; ring
              _ = (q : ℤ) * ((absD : ℤ) * b.weights3B_u p 1 α0) := by rw [hcMin_mulZ]
              _ = (q : ℤ) * (b.denomD p * wD (Fin.castAdd b.t α0)) := by rw [← (hu_D α0).1]
              _ = (weightGcd wD : ℤ) * (b.denomD p * ((q : ℤ) * wP (Fin.castAdd b.t α0))) := by
                  rw [← hwP_mul]; ring
          have hv_eq : w0.v_III ν α0 = (q : ℤ) * wP (Fin.natAdd b.t α0) := by
            apply Int.eq_of_mul_eq_mul_left hDne
            apply Int.eq_of_mul_eq_mul_left (show (weightGcd wD : ℤ) ≠ 0 by omega)
            calc (weightGcd wD : ℤ) * (b.denomD p * w0.v_III ν α0)
                = (weightGcd wD : ℤ) * ((cMin : ℤ) * (b.denomD p - b.weights3B_u p 1 α0)) := by rw [(hu_c α0).2]
              _ = (q : ℤ) * (((b.cMin p : ℤ) * (weightGcd wD : ℤ)) * (b.denomD p - b.weights3B_u p 1 α0)) := by rw [hq_mul]; ring
              _ = (q : ℤ) * ((absD : ℤ) * (b.denomD p - b.weights3B_u p 1 α0)) := by rw [hcMin_mulZ]
              _ = (q : ℤ) * (b.denomD p * wD (Fin.natAdd b.t α0)) := by rw [← (hu_D α0).2]
              _ = (weightGcd wD : ℤ) * (b.denomD p * ((q : ℤ) * wP (Fin.natAdd b.t α0))) := by
                  rw [← hwP_mul]; ring
          have h2q : (2 : ℤ) ∣ (q : ℤ) := ⟨(p ^ κ * (prof.L_III p / b.cMin p) : ℕ), by push_cast [q]; ring⟩
          exact ⟨by rw [hu_eq]; exact dvd_mul_of_dvd_left h2q _,
            by rw [hv_eq]; exact dvd_mul_of_dvd_left h2q _⟩
        exact ⟨even_iff_two_dvd.mpr hstep_u.1, even_iff_two_dvd.mpr hstep_u.2⟩
      let ε : Fin prof.I_nsd → Fˣ := fun j => (-1 : Fˣ) ^ (w0.u_nsd j ⟨0, (prof.typeI_nsd j).hn⟩)
      have hε_sq : ∀ j : Fin prof.I_nsd, ε j * ε j = 1 := by
        intro j; dsimp only [ε]; rw [← zpow_add, show w0.u_nsd j ⟨0, (prof.typeI_nsd j).hn⟩ +
          w0.u_nsd j ⟨0, (prof.typeI_nsd j).hn⟩ = 2 * w0.u_nsd j ⟨0, (prof.typeI_nsd j).hn⟩ by ring,
          zpow_mul, hneg1_sq, one_zpow]
      have hε_frob : ∀ (j : Fin prof.I_nsd) (f : ℕ), ((ε j : Fˣ) : F) ^ (p ^ f) = ((ε j : Fˣ) : F) := by
        intro j f
        rcases hp_odd.pow (n := f) with ⟨r, hr⟩
        have hsqF : ((ε j : Fˣ) : F) ^ 2 = 1 := by
          rw [sq, ← Units.val_mul, hε_sq j, Units.val_one]
        rw [hr, pow_add, pow_one, pow_mul, hsqF, one_pow, one_mul]
      let g : LStrictElem prof :=
        { g_I_nsd := fun j => ((ε j : Fˣ) : F) • 1
          g_I_sd := fun _ => -1
          g_II_nsd := fun _ => 1
          g_II_sd := fun _ => 1 }
      have hg_in : InCentralMultKernel p prof w0 (-1) g := by
        refine ⟨⟨fun j => ?_, fun _ => by simp [g, InSpGroup],
          fun _ => by simp [g], fun _ => by simp [g, InSpGroup]⟩, ?_, ?_, ?_⟩
        · simp only [g, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
          exact ((ε j).isUnit).pow _
        · intro j α
          have hmf : matFrob p (frobExp (prof.typeI_nsd j).hn (prof.typeI_nsd j).k (prof.typeI_nsd j).l α)
              (g.g_I_nsd j) = ((ε j : Fˣ) : F) • (1 : Matrix (Fin (prof.m_nsd j)) (Fin (prof.m_nsd j)) F) := by
            ext a b
            simp only [g, matFrob, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
            split_ifs
            · rw [mul_one]; exact hε_frob j _
            · rw [mul_zero]; exact zero_pow (pow_ne_zero _ hp.ne_zero)
          dsimp only
          rw [hmf, hneg1_zpow_mod2 _ _ (hnsd_mod2 j α).1, hneg1_zpow_mod2 _ _ (hnsd_mod2 j α).2]
          constructor
          · rw [smul_smul, ← Units.val_mul, hε_sq j, Units.val_one, one_smul]
          · simp [Matrix.transpose_smul, Matrix.transpose_one, ε]
        · intro i α
          rw [hneg1_zpow_odd _ (hsd_odd i α)]
          have hmf : matFrob p (frobExp (prof.typeI_sd i).hn (prof.typeI_sd i).k (prof.typeI_sd i).l α)
              (-1 : Matrix (Fin (prof.m_sd i + prof.m_sd i)) (Fin (prof.m_sd i + prof.m_sd i)) F) = -1 := by
            ext a b
            simp only [matFrob, Matrix.neg_apply, Matrix.one_apply]
            split_ifs
            · exact (hp_odd.pow).neg_one_pow
            · rw [neg_zero]; exact zero_pow (pow_ne_zero _ hp.ne_zero)
          simp only [g, hmf, Units.val_neg, Units.val_one, neg_smul, one_smul, neg_neg]
        · intro ν α
          exact ⟨hneg1_zpow_even _ (hIII_even ν α).1, hneg1_zpow_even _ (hIII_even ν α).2⟩
      exact hneg1_ne_one hp hp3 ((hker (-1) g).mp hg_in).1
    · simp [SkryabinProfile.regime, SkryabinProfile.expectedToralRank, hq2, hcase]

end PremetStrade

end
