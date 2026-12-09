import OMAStatements.S_mo_289114
import Mathlib

theorem dc_289114 {α : Type*} [Fintype α] [DecidableEq α] (S : Finset (Finset α)) :
    ∑ t ∈ S, t.card = ∑ i, (S.filter (fun t => i ∈ t)).card := by
  calc ∑ t ∈ S, t.card = ∑ t ∈ S, ∑ i, (if i ∈ t then 1 else 0) := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]; simp
    _ = ∑ i, ∑ t ∈ S, (if i ∈ t then 1 else 0) := Finset.sum_comm
    _ = ∑ i, (S.filter (fun t => i ∈ t)).card := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_boole]; simp

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_289114.main := by
  intro q T hT G
  constructor
  · rintro ⟨C, hCT, hC⟩
    have hsum := dc_289114 C
    have h1 : ∑ t ∈ C, t.card = C.card * 3 := by
      rw [Finset.sum_congr rfl (fun t ht => hT t (hCT ht)), Finset.sum_const, smul_eq_mul]
    have h2 : ∑ i : Fin (3 * q), (C.filter (fun t => i ∈ t)).card = 3 * q := by
      rw [Finset.sum_congr rfl (fun i _ => hC i)]; simp
    refine ⟨C, fun t ht => Finset.mem_union_left _ (hCT ht), by omega, fun _ => 1, fun i => ?_⟩
    have := hC i
    rw [Finset.sum_boole]
    exact_mod_cast this
  · rintro ⟨S, hSG, hScard, a, ha⟩
    have hcov : ∀ i, 1 ≤ (S.filter (fun t => i ∈ t)).card := by
      intro i
      by_contra h0
      push Not at h0
      have hempty : S.filter (fun t => i ∈ t) = ∅ := Finset.card_eq_zero.1 (by omega)
      have := ha i
      rw [Finset.sum_eq_zero (fun t ht => ?_)] at this
      · exact absurd this (by norm_num)
      · rw [if_neg]
        intro hit
        have : t ∈ S.filter (fun t => i ∈ t) := Finset.mem_filter.2 ⟨ht, hit⟩
        rw [hempty] at this; simp at this
    have hsize : ∀ t ∈ S, t.card ≤ 3 := by
      intro t ht
      rcases Finset.mem_union.1 (hSG ht) with h | h
      · rw [hT t h]
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h; simp
    have hsum := dc_289114 S
    have hle : ∑ t ∈ S, t.card ≤ S.card * 3 := by
      calc ∑ t ∈ S, t.card ≤ ∑ t ∈ S, 3 := Finset.sum_le_sum hsize
        _ = S.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
    have hge : 3 * q ≤ ∑ i : Fin (3 * q), (S.filter (fun t => i ∈ t)).card := by
      calc 3 * q = ∑ _i : Fin (3 * q), 1 := by simp
        _ ≤ _ := Finset.sum_le_sum (fun i _ => hcov i)
    have hexact : ∀ i, (S.filter (fun t => i ∈ t)).card = 1 := by
      intro i
      by_contra hne
      have hlt : ∑ _i : Fin (3 * q), 1 < ∑ i : Fin (3 * q), (S.filter (fun t => i ∈ t)).card :=
        Finset.sum_lt_sum (fun j _ => hcov j) ⟨i, Finset.mem_univ _, by have := hcov i; omega⟩
      simp at hlt
      omega
    have h3 : ∀ t ∈ S, t.card = 3 := by
      intro t ht
      by_contra hne
      have hlt : ∑ t ∈ S, t.card < ∑ _t ∈ S, 3 :=
        Finset.sum_lt_sum hsize ⟨t, ht, by have := hsize t ht; omega⟩
      rw [Finset.sum_const, smul_eq_mul] at hlt
      omega
    refine ⟨S, fun t ht => ?_, hexact⟩
    rcases Finset.mem_union.1 (hSG ht) with h | h
    · exact h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 h
      have := h3 _ ht
      simp at this
