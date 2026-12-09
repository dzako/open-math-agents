import OMAStatements.S_mo_76657
import Mathlib

/-!
A satisfying assignment `B` is one-hot, so it is the graph of a function `g`, and the clauses
translate directly into the extension conditions; conversely `B t s := decide (g t = s)`.
The proof is purely logical and never unfolds `good`, `slots` or `val`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_76657.main := by
  intro n rank f
  unfold OMA.S_mo_76657.sat OMA.S_mo_76657.extension OMA.S_mo_76657.rankClauses
    OMA.S_mo_76657.alternating
  constructor
  · rintro ⟨B, hex, huniq, hf, hgood, hrank⟩
    choose g hg using hex
    have hu : ∀ t s, B t s = true → s = g t := by
      intro t s h
      by_contra hne
      rcases huniq t s (g t) hne with h' | h'
      · simp [h] at h'
      · simp [hg] at h'
    refine ⟨g, fun t s h => (hu t s (hf t s h)).symm, ?_, ?_⟩
    · intro k a b c d ha hb hc hd
      by_contra hng
      obtain ⟨i, hi⟩ := hgood k a b c d ha hb hc hd (fun i => g (OMA.S_mo_76657.slots k a b c d i)) hng
      simp [hg] at hi
    · intro hr
      obtain ⟨h1, h2, h3, t, s, hs, hB⟩ := hrank hr
      refine ⟨⟨?_, ?_, ?_⟩, t, ?_⟩
      · intro a b c hdeg
        by_contra hv
        have := h1 a b c (g (a, b, c)) hdeg hv
        simp [hg] at this
      · intro a b c
        by_contra hv
        rcases h2 a b c (g (a, b, c)) (g (b, a, c)) hv with h | h <;> simp [hg] at h
      · intro a b c
        by_contra hv
        rcases h3 a b c (g (a, b, c)) (g (a, c, b)) hv with h | h <;> simp [hg] at h
      · rw [← hu t s hB]
        exact hs
  · rintro ⟨g, hfg, hgood, hrank⟩
    refine ⟨fun t s => decide (g t = s), fun t => ⟨g t, by simp⟩, ?_, ?_, ?_, ?_⟩
    · intro t s r hsr
      by_cases h : g t = s
      · right
        exact decide_eq_false (fun h' => hsr (h.symm.trans h'))
      · left
        exact decide_eq_false h
    · intro t s h
      exact decide_eq_true (hfg t s h)
    · intro k a b c d ha hb hc hd p hp
      by_contra hall
      rw [not_exists] at hall
      have hpg : (fun i => g (OMA.S_mo_76657.slots k a b c d i)) = p :=
        funext fun i => by simpa using hall i
      have hg' := hgood k a b c d ha hb hc hd
      rw [hpg] at hg'
      exact hp hg'
    · intro hr
      obtain ⟨⟨a1, a2, a3⟩, t, ht⟩ := hrank hr
      refine ⟨?_, ?_, ?_, t, g t, ht, decide_eq_true rfl⟩
      · intro a b c s hdeg hs
        exact decide_eq_false (fun h => hs (by rw [← h]; exact a1 a b c hdeg))
      · intro a b c s r hv
        by_cases e1 : g (a, b, c) = s
        · right
          exact decide_eq_false (fun e2 => hv (by rw [← e1, ← e2]; exact a2 a b c))
        · left
          exact decide_eq_false e1
      · intro a b c s r hv
        by_cases e1 : g (a, b, c) = s
        · right
          exact decide_eq_false (fun e2 => hv (by rw [← e1, ← e2]; exact a3 a b c))
        · left
          exact decide_eq_false e1
