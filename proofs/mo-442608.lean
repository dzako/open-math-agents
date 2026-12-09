import OMAStatements.S_mo_442608
open OMA.S_mo_442608

theorem OMA.solution : type_of% @OMA.S_mo_442608.main := by
  classical
  intro F laws
  dsimp only
  let V : Set (Alg F) := {A | ∀ e ∈ laws, Holds A e}
  change
    (∀ K : Set (Alg F), Generates K V → ∀ A ∈ V, InSPH K A) ↔
      ∀ A ∈ V, ∀ (a b : A.carrier), a ≠ b →
        ∃ e : Identity F, (∃ C ∈ V, ¬ Holds C e) ∧
          ∀ B ∈ V, ¬ Holds B e → Detects A B a b
  constructor
  · intro h A hA a b hab
    let K : Set (Alg F) := {B | B ∈ V ∧ ¬ Detects A B a b}
    have hKV : K ⊆ V := fun _ hB => hB.1
    have hgen : ¬ Generates K V := by
      intro hg
      obtain ⟨I, B, Q, hB, q, hq, g, hg_inj⟩ := h K hg A hA
      apply hab
      apply hg_inj
      funext i
      by_contra hne
      exact (hB i).2 ⟨Q i, q i, hq i, g i, hne⟩
    have hw : ∃ e : Identity F, (∀ B ∈ K, Holds B e) ∧ (∃ C ∈ V, ¬ Holds C e) := by
      by_contra hw
      apply hgen
      refine ⟨hKV, ?_⟩
      intro e he C hC
      by_contra hc
      exact hw ⟨e, he, C, hC, hc⟩
    obtain ⟨e, he, hC⟩ := hw
    refine ⟨e, hC, ?_⟩
    intro B hB hBe
    by_contra hn
    exact hBe (he B ⟨hB, hn⟩)
  · intro h K hK A hA
    let I := {p : A.carrier × A.carrier // p.1 ≠ p.2}
    have hsep : ∀ i : I, ∃ B : Alg F, B ∈ K ∧
        ∃ (Q : Alg F) (q : Hom B Q), Function.Surjective q.fn ∧
          ∃ g : Hom A Q, g.fn i.val.1 ≠ g.fn i.val.2 := by
      intro i
      obtain ⟨e, ⟨C, hC, hCe⟩, he⟩ := h A hA i.val.1 i.val.2 i.property
      have hw : ∃ B ∈ K, ¬ Holds B e := by
        by_contra hw
        apply hCe
        apply hK.2 e _ C hC
        intro B hB
        by_contra hBe
        exact hw ⟨B, hB, hBe⟩
      obtain ⟨B, hB, hBe⟩ := hw
      exact ⟨B, hB, he B (hK.1 hB) hBe⟩
    choose B hB Q q hq g hg using hsep
    refine ⟨I, B, Q, hB, q, hq, g, ?_⟩
    intro a b hab
    by_contra hne
    exact hg ⟨(a, b), hne⟩ (congrFun hab ⟨(a, b), hne⟩)
