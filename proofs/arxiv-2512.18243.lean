import OMAStatements.S_arxiv_2512_18243
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_2512_18243.main := by
  intro d _hd C R S height hray hterminal hsingular w hw hw2 u hu ⟨a, haC, hwa⟩
  have hmem : ∀ v, v ∈ C → height v ≤ 1 → v = 0 ∨ v ∈ R := by
    intro v hv hle
    have : v ∈ {v | v ∈ C ∧ height v ≤ 1} := ⟨hv, hle⟩
    rw [hterminal] at this
    rcases this with h | h
    · left; exact h
    · right; exact h
  have hu1 : 1 < height u := by
    obtain ⟨huC, hun⟩ := hsingular hu
    by_contra hle
    push Not at hle
    rcases hmem u huC hle with h | h
    · exact hun (Or.inl h)
    · exact hun (Or.inr h)
  by_contra hne
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hne (by rw [hwa, add_zero])
  have ha1 : 1 ≤ height a := by
    by_contra hlt
    push Not at hlt
    rcases hmem a haC hlt.le with h | h
    · exact ha0 h
    · rw [hray a h] at hlt; exact lt_irrefl _ hlt
  have : height w = height u + height a := by rw [hwa, map_add]
  linarith
