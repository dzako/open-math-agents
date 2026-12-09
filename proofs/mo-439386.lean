import OMAStatements.S_mo_439386
import Mathlib

open OMA.S_mo_439386 in
theorem OMA.solution : type_of% @OMA.S_mo_439386.main := by
  intro G _ H hTI x hx hx1 g hg
  rw [Subgroup.mem_centralizer_singleton_iff] at hg
  rcases hTI g with h | h
  · exfalso; apply hx1
    have : x ∈ H ⊓ conjSub g H := by
      refine ⟨hx, ?_⟩
      refine ⟨x, hx, ?_⟩
      simp [MulAut.conj_apply, hg]
    rw [h] at this; simpa using this
  · intro n
    constructor
    · intro hn
      rw [← h]; exact ⟨n, hn, by simp [MulAut.conj_apply]⟩
    · intro hn
      rw [← h] at hn
      obtain ⟨m, hm, hm'⟩ := hn
      simp [MulAut.conj_apply] at hm'
      have : m = n := by simpa using hm'
      rwa [← this]
