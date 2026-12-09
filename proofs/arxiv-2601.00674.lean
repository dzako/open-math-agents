import OMAStatements.S_arxiv_2601_00674
import Mathlib

namespace OMA.P_arxiv_2601_00674

open OMA.S_arxiv_2601_00674

theorem step_of {a b c d : ℤ} {rest X Y : Multisegment} (h : LinkedBefore a b c d)
    (hX : X = seg a b + seg c d + rest) (hY : Y = merged a b c d + rest) : Step X Y := by
  subst hX
  subst hY
  exact Step.merge a b c d rest h

theorem inner1 (b c e f : ℤ) (hec : e ≤ c) (hcb : c ≤ b + 1) (hbf : b < f)
    (r : Multisegment) :
    Relation.ReflTransGen Step (seg c f + seg e b + r) (seg c b + seg e f + r) := by
  rcases lt_or_eq_of_le hec with hlt | heq
  · exact Relation.ReflTransGen.single
      (step_of (a := e) (b := b) (c := c) (d := f) (rest := r) ⟨hlt, hcb, hbf⟩
        (by abel) (by simp only [merged]; abel))
  · rw [heq]
    have e1 : seg c f + seg c b + r = seg c b + seg c f + r := by abel
    rw [e1]

theorem inner2 (b c e f : ℤ) (hec : e < c) (hcb : c ≤ b + 1) (hbf : b ≤ f)
    (r : Multisegment) :
    Relation.ReflTransGen Step (seg e b + seg c f + r) (seg c b + seg e f + r) := by
  rcases lt_or_eq_of_le hbf with hlt | heq
  · exact Relation.ReflTransGen.single
      (step_of (a := e) (b := b) (c := c) (d := f) (rest := r) ⟨hec, hcb, hlt⟩
        rfl (by simp only [merged]; abel))
  · rw [heq]
    have e1 : seg e f + seg c f + r = seg c f + seg e f + r := by abel
    rw [e1]

theorem part1a (a b c d e f : ℤ) (h : LinkedBefore a b c d) (hec : e ≤ c)
    (hfd : f ≤ d) (h2 : LinkedBefore a b e f) :
    Below (merged a b c d + seg e f) (merged a b e f + seg c d) := by
  obtain ⟨h1, h2', h3⟩ := h
  obtain ⟨k1, k2, k3⟩ := h2
  unfold Below
  rcases lt_or_eq_of_le hfd with hlt | heq
  · refine Relation.ReflTransGen.head
      (step_of (a := a) (b := f) (c := c) (d := d) (rest := seg e b) ⟨h1, by omega, hlt⟩
        (by simp only [merged]; abel) rfl) ?_
    have e1 : merged a f c d + seg e b = seg c f + seg e b + seg a d := by
      simp only [merged]; abel
    have e2 : merged a b c d + seg e f = seg c b + seg e f + seg a d := by
      simp only [merged]; abel
    rw [e1, e2]
    exact inner1 b c e f hec h2' k3 _
  · subst heq
    have e1 : merged a b e f + seg c f = seg c f + seg e b + seg a f := by
      simp only [merged]; abel
    have e2 : merged a b c f + seg e f = seg c b + seg e f + seg a f := by
      simp only [merged]; abel
    rw [e1, e2]
    exact inner1 b c e f hec h2' k3 _

theorem part1b (a b c d e f : ℤ) (h2 : LinkedBefore a b e f) :
    Below (merged a b e f + seg c d) (seg a b + seg c d + seg e f) := by
  unfold Below
  exact Relation.ReflTransGen.single
    (step_of (a := a) (b := b) (c := e) (d := f) (rest := seg c d) h2 (by abel) rfl)

theorem part2a (a b c d e f : ℤ) (h : LinkedBefore a b c d) (hae : a ≤ e) (hec : e ≤ c)
    (hbf : b ≤ f) (h2 : LinkedBefore e f c d) :
    Below (merged a b c d + seg e f) (merged e f c d + seg a b) := by
  obtain ⟨h1, h2', h3⟩ := h
  obtain ⟨k1, k2, k3⟩ := h2
  unfold Below
  rcases lt_or_eq_of_le hae with hlt | heq
  · refine Relation.ReflTransGen.head
      (step_of (a := a) (b := b) (c := e) (d := d) (rest := seg c f) ⟨hlt, by omega, h3⟩
        (by simp only [merged]; abel) rfl) ?_
    have e1 : merged a b e d + seg c f = seg e b + seg c f + seg a d := by
      simp only [merged]; abel
    have e2 : merged a b c d + seg e f = seg c b + seg e f + seg a d := by
      simp only [merged]; abel
    rw [e1, e2]
    exact inner2 b c e f k1 h2' hbf _
  · subst heq
    have e1 : merged a f c d + seg a b = seg a b + seg c f + seg a d := by
      simp only [merged]; abel
    have e2 : merged a b c d + seg a f = seg c b + seg a f + seg a d := by
      simp only [merged]; abel
    rw [e1, e2]
    exact inner2 b c a f k1 h2' hbf _

theorem part2b (a b c d e f : ℤ) (h2 : LinkedBefore e f c d) :
    Below (merged e f c d + seg a b) (seg a b + seg c d + seg e f) := by
  unfold Below
  exact Relation.ReflTransGen.single
    (step_of (a := e) (b := f) (c := c) (d := d) (rest := seg a b) h2 (by abel) rfl)

theorem solution_main : type_of% @OMA.S_arxiv_2601_00674.main := by
  intro a b c d e f h hae hec hbf hfd
  exact ⟨fun h2 => ⟨part1a a b c d e f h hec hfd h2, part1b a b c d e f h2⟩,
    fun h2 => ⟨part2a a b c d e f h hae hec hbf h2, part2b a b c d e f h2⟩⟩

end OMA.P_arxiv_2601_00674

theorem OMA.solution : type_of% @OMA.S_arxiv_2601_00674.main :=
  OMA.P_arxiv_2601_00674.solution_main
