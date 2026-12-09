import OMAStatements.S_mo_266591
import Mathlib

open Classical in
theorem OMA.ball_bound (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (hdeg : ∀ w, G.degree w ≤ 3) :
    ∀ d : ℕ, (Finset.univ.filter (fun w => ∃ p : G.Walk w v, p.length ≤ d)).card
      ≤ ∑ i ∈ Finset.range (d + 1), 3 ^ i := by
  intro d
  induction d with
  | zero =>
    have hsub : Finset.univ.filter (fun w => ∃ p : G.Walk w v, p.length ≤ 0) ⊆ {v} := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨p, hp⟩ := hw
      cases p with
      | nil => simp
      | cons h q => simp at hp
    calc _ ≤ ({v} : Finset V).card := Finset.card_le_card hsub
      _ = _ := by simp
  | succ d ih =>
    set B := Finset.univ.filter (fun w => ∃ p : G.Walk w v, p.length ≤ d) with hB
    have hsub : Finset.univ.filter (fun w => ∃ p : G.Walk w v, p.length ≤ d + 1) ⊆
        insert v (B.biUnion (fun u => G.neighborFinset u)) := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨p, hp⟩ := hw
      cases p with
      | nil => simp
      | @cons _ u _ h q =>
        apply Finset.mem_insert_of_mem
        rw [Finset.mem_biUnion]
        refine ⟨u, ?_, ?_⟩
        · rw [hB, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, q, ?_⟩
          simp at hp; omega
        · rw [SimpleGraph.mem_neighborFinset]; exact h.symm
    have h1 : (B.biUnion (fun u => G.neighborFinset u)).card ≤ 3 * B.card := by
      calc _ ≤ ∑ u ∈ B, (G.neighborFinset u).card := Finset.card_biUnion_le
        _ ≤ ∑ u ∈ B, 3 := by
          apply Finset.sum_le_sum
          intro u _
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact hdeg u
        _ = 3 * B.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum : ∑ i ∈ Finset.range (d + 1 + 1), 3 ^ i = 1 + 3 * ∑ i ∈ Finset.range (d + 1), 3 ^ i := by
      rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    calc _ ≤ (insert v (B.biUnion (fun u => G.neighborFinset u))).card := Finset.card_le_card hsub
      _ ≤ (B.biUnion (fun u => G.neighborFinset u)).card + 1 := Finset.card_insert_le _ _
      _ ≤ _ := by rw [hsum]; omega

theorem OMA.solution : type_of% @OMA.S_mo_266591.main := by
  intro V _ _ G _ D v hdeg hreach
  classical
  have h := OMA.ball_bound V G v hdeg D
  have hsub : (Finset.univ : Finset V) ⊆ Finset.univ.filter (fun w => ∃ p : G.Walk w v, p.length ≤ D) := by
    intro w _
    rw [Finset.mem_filter]
    obtain ⟨p, hp⟩ := hreach w
    exact ⟨Finset.mem_univ _, p.reverse, by rw [SimpleGraph.Walk.length_reverse]; exact hp⟩
  calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := by convert h
