import OMAStatements.S_arxiv_1902_07301
import Mathlib

open OMA.S_arxiv_1902_07301

theorem OMA.key_max {P : Type} [PartialOrder P] (J : LowerSet P) (p : P) :
    Maximal (· ∈ row J) p ↔ Minimal (· ∉ J) p := by
  have anti : ∀ a b, Minimal (· ∉ J) a → Minimal (· ∉ J) b → a ≤ b → a = b := by
    intro a b ha hb hab
    exact le_antisymm hab (hb.2 ha.1 hab)
  constructor
  · intro h
    have h1 := h.1
    simp only [row, mem_lowerClosure, Set.mem_setOf_eq] at h1
    obtain ⟨s, hs, hps⟩ := h1
    have hsm : s ∈ row J := by
      simp only [row, mem_lowerClosure, Set.mem_setOf_eq]
      exact ⟨s, hs, le_rfl⟩
    have : s ≤ p := h.2 hsm hps
    have : p = s := le_antisymm hps this
    rw [this]; exact hs
  · intro h
    refine ⟨?_, ?_⟩
    · simp only [row, mem_lowerClosure, Set.mem_setOf_eq]
      exact ⟨p, h, le_rfl⟩
    · intro q hq hpq
      simp only [row, mem_lowerClosure, Set.mem_setOf_eq] at hq
      obtain ⟨s, hs, hqs⟩ := hq
      have := anti p s h hs (le_trans hpq hqs)
      rw [this]; exact hqs

theorem OMA.leave_row {P : Type} [PartialOrder P] (J : LowerSet P) (p : P) :
    leave p (row J) = enter p J := by
  by_cases h : Minimal (· ∉ J) p
  · have h' := (OMA.key_max J p).mpr h
    simp [leave, enter, h, h']
  · have h' : ¬ Maximal (· ∈ row J) p := fun hh => h ((OMA.key_max J p).mp hh)
    simp [leave, enter, h, h']

open Classical in
theorem OMA.wsum {P : Type} [PartialOrder P] [Fintype P] (I : LowerSet P) (k : ℕ)
    (f : LowerSet P → ℝ) :
    (∑ J, (∑ i ∈ Finset.range k, if (row^[i]) I = J then (1:ℝ) else 0) * f J)
      = ∑ i ∈ Finset.range k, f ((row^[i]) I) := by
  simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

open Classical in
theorem OMA.solution : type_of% @OMA.S_arxiv_1902_07301.main := by
  intro P _ _ δ hT I k hk hper
  have hw := hT (fun J => ∑ i ∈ Finset.range k, if (row^[i]) I = J then (1:ℝ) else 0)
    (by intro J; apply Finset.sum_nonneg; intro i _; split_ifs <;> norm_num)
    (by
      intro p
      rw [OMA.wsum I k (enter p), OMA.wsum I k (leave p)]
      have e1 : ∀ i, enter p ((row^[i]) I) = leave p ((row^[i+1]) I) := by
        intro i
        rw [Function.iterate_succ_apply', OMA.leave_row]
      simp only [e1]
      have h1 := Finset.sum_range_succ' (fun i => leave p ((row^[i]) I)) k
      have h2 := Finset.sum_range_succ (fun i => leave p ((row^[i]) I)) k
      simp only [hper, Function.iterate_zero, id] at h1 h2
      linarith)
  have hone := OMA.wsum I k (fun _ => (1:ℝ))
  simp only [mul_one] at hone
  rw [OMA.wsum I k downDegree, hone] at hw
  simp at hw
  linarith
