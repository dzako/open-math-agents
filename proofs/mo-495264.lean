import OMAStatements.S_mo_495264
import Mathlib

namespace OMA.Aux495264

open OMA.S_mo_495264

lemma cyc_zero {A : Type} (mem : A → A → Prop) (a : A) : Cyc mem a 0 :=
  ⟨fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩

lemma cyc_add {A : Type} (mem : A → A → Prop) (a : A) (m n : ℕ)
    (hm : Cyc mem a m) (hn : Cyc mem a n) : Cyc mem a (m + n) := by
  obtain ⟨x, hx0, hxm, hx⟩ := hm
  obtain ⟨y, hy0, hyn, hy⟩ := hn
  refine ⟨fun i => if i < m then x i else y (i - m), ?_, ?_, ?_⟩
  · by_cases h : 0 < m
    · simp [h, hx0]
    · simp [h, hy0]
  · have h : ¬ (m + n < m) := by omega
    simp [hyn]
  · intro i hi
    by_cases h1 : i + 1 < m
    · have h2 : i < m := by omega
      simp only [h1, h2, if_true]
      exact hx i h2
    · by_cases h2 : i < m
      · have h3 : i + 1 = m := by omega
        simp only [h1, h2, if_true, if_false]
        have h4 : i + 1 - m = 0 := by omega
        have h5 : y (i + 1 - m) = x (i + 1) := by rw [h4, hy0, h3, hxm]
        rw [h5]
        exact hx i h2
      · simp only [h1, h2, if_false]
        have h4 : i + 1 - m = (i - m) + 1 := by omega
        rw [h4]
        exact hy (i - m) (by omega)

lemma cyc_mul {A : Type} (mem : A → A → Prop) (a : A) (p : ℕ) (hp : Cyc mem a p) :
    ∀ k : ℕ, Cyc mem a (p * k) := by
  intro k
  induction k with
  | zero => exact cyc_zero mem a
  | succ k ih =>
    rw [Nat.mul_succ]
    exact cyc_add mem a _ _ ih hp

end OMA.Aux495264

theorem OMA.solution : type_of% @OMA.S_mo_495264.main := by
  intro A mem
  constructor
  · intro h a b
    exact h mem (fun c _ => OMA.Aux495264.cyc_zero mem c) a b (fun y => Iff.rfl) (fun y => Iff.rfl)
  · intro _ h a b hp hq
    obtain ⟨p, hp1, hp⟩ := hp
    obtain ⟨q, hq1, hq⟩ := hq
    have hn : 1 ≤ p * q := Nat.mul_pos hp1 hq1
    refine h (p * q) hn
      (fun y z => ((z = a ∨ z = b) ∧ mem y z) ∨ ((z ≠ a ∧ z ≠ b) ∧ ¬ mem y z)) ?_ a b ?_ ?_
    · intro c hc
      by_cases h1 : c = a
      · rw [h1]
        exact OMA.Aux495264.cyc_mul mem a p hp q
      · by_cases h2 : c = b
        · rw [h2, Nat.mul_comm]
          exact OMA.Aux495264.cyc_mul mem b q hq p
        · exfalso
          have h3 := hc a
          by_cases h4 : mem a c
          · rcases h3.mp h4 with ⟨h5, _⟩ | ⟨_, h5⟩
            · rcases h5 with h5 | h5
              · exact h1 h5
              · exact h2 h5
            · exact h5 h4
          · exact h4 (h3.mpr (Or.inr ⟨⟨h1, h2⟩, h4⟩))
    · intro y
      constructor
      · intro hm
        exact Or.inl ⟨Or.inl rfl, hm⟩
      · rintro (⟨_, hm⟩ | ⟨⟨h1, _⟩, _⟩)
        · exact hm
        · exact absurd rfl h1
    · intro y
      constructor
      · intro hm
        exact Or.inl ⟨Or.inr rfl, hm⟩
      · rintro (⟨_, hm⟩ | ⟨⟨_, h1⟩, _⟩)
        · exact hm
        · exact absurd rfl h1
