import OMAStatements.S_mo_224992
import Mathlib

def M224992 := {l : List Bool // l ≠ []}

def M224992cat (x y : M224992) : M224992 := ⟨x.1 ++ y.1, by simp [x.2]⟩

theorem M224992len (x : M224992) : 1 ≤ x.1.length := List.length_pos_of_ne_nil x.2

theorem OMA.solution : type_of% @OMA.S_mo_224992.main := by
  refine ⟨M224992, M224992cat, ⟨[true], by simp⟩, ⟨[false], by simp⟩,
    fun x y => y = x ∨ ∃ z w, x = M224992cat y z ∨ x = M224992cat z y ∨
      x = M224992cat (M224992cat z y) w, ?_, ?_, ?_, ?_, fun x y => Iff.rfl⟩
  · intro x y z
    apply Subtype.ext
    simp [M224992cat]
  · intro x y z w h
    have h' := congrArg Subtype.val h
    simp only [M224992cat] at h'
    rcases List.append_eq_append_iff.1 h' with ⟨a', hz, hy⟩ | ⟨c', hx, hw⟩
    · by_cases ha : a' = []
      · subst ha
        left
        exact ⟨Subtype.ext (by simpa using hz.symm), Subtype.ext (by simpa using hy)⟩
      · right
        refine ⟨⟨a', ha⟩, Or.inl ⟨Subtype.ext hz.symm, Subtype.ext hy⟩⟩
    · by_cases hc : c' = []
      · subst hc
        left
        exact ⟨Subtype.ext (by simpa using hx), Subtype.ext (by simpa using hw.symm)⟩
      · right
        refine ⟨⟨c', hc⟩, Or.inr ⟨Subtype.ext hx, Subtype.ext hw.symm⟩⟩
  · intro x y h
    have := congrArg (fun m : M224992 => m.1.length) h
    simp only [M224992cat, List.length_append, List.length_singleton] at this
    have := M224992len x
    have := M224992len y
    omega
  · intro x y h
    have := congrArg (fun m : M224992 => m.1.length) h
    simp only [M224992cat, List.length_append, List.length_singleton] at this
    have := M224992len x
    have := M224992len y
    omega
