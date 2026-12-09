import OMAStatements.S_arxiv_2111_05782
import Mathlib

namespace OMA.P_arxiv_2111_05782
open OMA.S_arxiv_2111_05782

lemma two_eq (x : ZMod 2) : x + x = 0 := by
  revert x; decide

lemma c4 (a b c d : ZMod 2) (h : a + b = c + d) : a + c = b + d := by
  revert a b c d; decide

lemma c5 (a b x y : ZMod 2) : b = a + (x + y) + (x + a + (y + b)) := by
  revert a b x y; decide

lemma c6 (x y z w r : ZMod 2) : x + z + w + (y + w + r) = x + y + z + r := by
  revert x y z w r; decide

lemma pp_comp {V : Type} [Quiver V] (ε : ∀ {u v : V}, Quiver.Hom u v → ZMod 2)
    {a b : V} (p : Quiver.Path a b) : ∀ {c : V} (q : Quiver.Path b c),
    pathParity ε (p.comp q) = pathParity ε p + pathParity ε q
  | _, .nil => by simp [pathParity]
  | _, .cons q e => by
      rw [Quiver.Path.comp_cons]
      simp only [pathParity]
      rw [pp_comp ε p q, add_assoc]

lemma pp_gauge {V : Type} [Quiver V] (ε₁ ε₂ : ∀ {u v : V}, Quiver.Hom u v → ZMod 2)
    (η : V → ZMod 2) (h : ∀ (u v : V) (e : Quiver.Hom u v), ε₂ e = ε₁ e + η u + η v)
    {a : V} : ∀ {b : V} (p : Quiver.Path a b),
    pathParity ε₂ p = pathParity ε₁ p + η a + η b
  | _, .nil => by
      simp only [pathParity]
      rw [zero_add, two_eq]
  | _, .cons p e => by
      simp only [pathParity]
      rw [pp_gauge ε₁ ε₂ η h p, h]
      exact c6 _ _ _ _ _

theorem solution_main : type_of% @OMA.S_arxiv_2111_05782.main := by
  intro V _ source sink ε₁ ε₂ hreach
  constructor
  · rintro ⟨η, hη0, hη⟩
    refine ⟨fun s t hs ht p => ?_, fun v p => ?_⟩
    · rw [pp_gauge ε₁ ε₂ η hη p, hη0 s (Or.inl hs), hη0 t (Or.inr ht)]
      simp
    · rw [pp_gauge ε₁ ε₂ η hη p, add_assoc, two_eq, add_zero]
  · rintro ⟨hst, _⟩
    classical
    have hA : ∀ (s w t : V), source s → sink t → ∀ (p : Quiver.Path s w)
        (q : Quiver.Path w t),
        pathParity ε₁ p + pathParity ε₂ p = pathParity ε₁ q + pathParity ε₂ q := by
      intro s w t hs ht p q
      have := hst s t hs ht (p.comp q)
      rw [pp_comp, pp_comp] at this
      exact c4 _ _ _ _ this
    obtain ⟨η, hηdef⟩ : ∃ η : V → ZMod 2, ∀ v, η v =
        (if source v ∨ sink v then 0 else
          if h : ∃ s, source s ∧ Nonempty (Quiver.Path s v) then
            pathParity ε₁ (Classical.choice h.choose_spec.2) +
              pathParity ε₂ (Classical.choice h.choose_spec.2)
          else 0) := ⟨_, fun _ => rfl⟩
    have key : ∀ (w s t : V), source s → sink t → ∀ (p : Quiver.Path s w)
        (_ : Quiver.Path w t), η w = pathParity ε₁ p + pathParity ε₂ p := by
      intro w s t hs ht p q
      rw [hηdef]
      by_cases hw : source w ∨ sink w
      · rw [if_pos hw]
        rcases hw with hw | hw
        · have h1 := hA s w t hs ht p q
          have h2 := hA w w t hw ht Quiver.Path.nil q
          simp only [pathParity] at h2
          rw [h1, ← h2, add_zero]
        · have h1 := hA s w w hs hw p Quiver.Path.nil
          simp only [pathParity] at h1
          rw [h1, add_zero]
      · rw [if_neg hw]
        have h : ∃ s, source s ∧ Nonempty (Quiver.Path s w) := ⟨s, hs, ⟨p⟩⟩
        rw [dif_pos h]
        rw [hA _ w t h.choose_spec.1 ht _ q, hA s w t hs ht p q]
    refine ⟨η, fun v hv => ?_, fun u v e => ?_⟩
    · rw [hηdef, if_pos hv]
    · obtain ⟨s, t, hs, ht, ⟨p⟩, ⟨q⟩⟩ := hreach u v e
      have k1 := key u s t hs ht p ((Quiver.Hom.toPath e).comp q)
      have k2 := key v s t hs ht (p.cons e) q
      rw [k1, k2]
      simp only [pathParity]
      exact c5 _ _ _ _
end OMA.P_arxiv_2111_05782

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_05782.main :=
  OMA.P_arxiv_2111_05782.solution_main
