import OMAStatements.S_arxiv_2501_08735
import Mathlib

namespace OMA.Aux2501

lemma other_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c : V → Bool)
    (hd : ∀ v, (Finset.univ.filter (fun w => G.Adj v w ∧ c w ≠ c v)).card ≤ d)
    (v : V) (S : Finset V) (hS : ∀ x ∈ S, c x ≠ c v → G.Adj v x) :
    (S.filter (fun x => c x ≠ c v)).card ≤ d := by
  refine le_trans (Finset.card_le_card ?_) (hd v)
  intro x hx
  rw [Finset.mem_filter] at hx ⊢
  exact ⟨Finset.mem_univ _, hS x hx.1 hx.2, hx.2⟩

lemma two_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (c : V → Bool)
    (hd : ∀ v, (Finset.univ.filter (fun w => G.Adj v w ∧ c w ≠ c v)).card ≤ d)
    (v w : V) (hvw : c v ≠ c w) (S : Finset V)
    (hv : ∀ x ∈ S, c x ≠ c v → G.Adj v x) (hw : ∀ x ∈ S, c x ≠ c w → G.Adj w x) :
    S.card ≤ 2 * d := by
  have h1 := other_le G d c hd v S hv
  have h2 := other_le G d c hd w S hw
  have hsub : S ⊆ S.filter (fun x => c x ≠ c v) ∪ S.filter (fun x => c x ≠ c w) := by
    intro x hx
    by_cases hxv : c x = c v
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨hx, fun h => hvw (hxv.symm.trans h)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hxv⟩)
  have h3 := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  omega

lemma all_other_le {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (c : V → Bool)
    (hd : ∀ v, (Finset.univ.filter (fun w => G.Adj v w ∧ c w ≠ c v)).card ≤ d)
    (v : V) (S : Finset V) (hadj : ∀ x ∈ S, G.Adj v x) (hcol : ∀ x ∈ S, c x ≠ c v) :
    S.card ≤ d := by
  have h1 := other_le G d c hd v S (fun x hx _ => hadj x hx)
  have h2 : S.filter (fun x => c x ≠ c v) = S := Finset.filter_true_of_mem hcol
  rw [h2] at h1
  exact h1

lemma mono_side {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (c : V → Bool)
    (hd : ∀ v, (Finset.univ.filter (fun w => G.Adj v w ∧ c w ≠ c v)).card ≤ d)
    (hd1 : 1 ≤ d) (A B : Finset V) (hAB : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hA : 2 * d ≤ A.card) (hB : 2 * d ≤ B.card)
    (hmax : 2 * d + 1 ≤ A.card ∨ 2 * d + 1 ≤ B.card) :
    ∀ a1 ∈ A, ∀ a2 ∈ A, c a1 = c a2 := by
  intro a1 ha1 a2 ha2
  by_contra hne
  have hBle : B.card ≤ 2 * d := two_le G d c hd a1 a2 hne B
    (fun x hx _ => hAB a1 ha1 x hx) (fun x hx _ => hAB a2 ha2 x hx)
  have hBnm : ∃ b1 ∈ B, ∃ b2 ∈ B, c b1 ≠ c b2 := by
    by_contra hcon
    push_neg at hcon
    have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨b0, hb0⟩ := hBne
    by_cases h1 : c a1 = c b0
    · have h2 : ∀ x ∈ B, c x ≠ c a2 :=
        fun x hx h => hne (h1.trans ((hcon b0 hb0 x hx).trans h))
      have h3 := all_other_le G d c hd a2 B (fun x hx => hAB a2 ha2 x hx) h2
      omega
    · have h2 : ∀ x ∈ B, c x ≠ c a1 :=
        fun x hx h => h1 (((hcon b0 hb0 x hx).trans h).symm)
      have h3 := all_other_le G d c hd a1 B (fun x hx => hAB a1 ha1 x hx) h2
      omega
  obtain ⟨b1, hb1, b2, hb2, hb⟩ := hBnm
  have hAle : A.card ≤ 2 * d := two_le G d c hd b1 b2 hb A
    (fun x hx _ => (hAB x hx b1 hb1).symm) (fun x hx _ => (hAB x hx b2 hb2).symm)
  omega

end OMA.Aux2501

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_08735.main := by
  intro V _ _ G _ d c hd1 hcol
  obtain ⟨-, -, hd⟩ := hcol
  constructor
  · intro r K hr hK v hv w hw
    by_contra hne
    have hcl := hK.isClique
    have hcard := hK.card_eq
    have h1 : K.card ≤ 2 * d := OMA.Aux2501.two_le G d c hd v w hne K
      (fun x hx hxv => hcl (Finset.mem_coe.mpr hv) (Finset.mem_coe.mpr hx)
        (fun h => hxv (by rw [h])))
      (fun x hx hxw => hcl (Finset.mem_coe.mpr hw) (Finset.mem_coe.mpr hx)
        (fun h => hxw (by rw [h])))
    omega
  · intro r s A B hdisj hA hB hAB hmin hmax v hv w hw
    have hA2 : 2 * d ≤ A.card := by rw [hA]; exact le_trans hmin (min_le_left _ _)
    have hB2 : 2 * d ≤ B.card := by rw [hB]; exact le_trans hmin (min_le_right _ _)
    have hmax' : 2 * d + 1 ≤ A.card ∨ 2 * d + 1 ≤ B.card := by
      rw [hA, hB]
      exact le_max_iff.mp hmax
    have hmA := OMA.Aux2501.mono_side G d c hd hd1 A B hAB hA2 hB2 hmax'
    have hmB := OMA.Aux2501.mono_side G d c hd hd1 B A
      (fun b hb a ha => (hAB a ha b hb).symm) hB2 hA2 hmax'.symm
    have hcross : ∀ a ∈ A, ∀ b ∈ B, c a = c b := by
      intro a ha b hb
      by_contra hne
      have h2 : ∀ x ∈ B, c x ≠ c a :=
        fun x hx h => hne (((hmB b hb x hx).trans h).symm)
      have h3 := OMA.Aux2501.all_other_le G d c hd a B (fun x hx => hAB a ha x hx) h2
      omega
    rcases Finset.mem_union.mp hv with hv | hv <;> rcases Finset.mem_union.mp hw with hw | hw
    · exact hmA v hv w hw
    · exact hcross v hv w hw
    · exact (hcross w hw v hv).symm
    · exact hmB v hv w hw
