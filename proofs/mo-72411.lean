import OMAStatements.S_mo_72411
import Mathlib

namespace OMA.S_mo_72411.Proof

open OMA.S_mo_72411

/-- Erdős–Szekeres: a set of at least `C(i+j, i)` vertices contains an `(i+1)`-clique of `G` or
an `(j+1)`-clique of the complement. -/
lemma ramsey : ∀ k : ℕ, ∀ i j : ℕ, i + j = k → ∀ {V : Type} [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V), (i + j).choose i ≤ S.card →
    (∃ t ⊆ S, G.IsNClique (i + 1) t) ∨ (∃ t ⊆ S, Gᶜ.IsNClique (j + 1) t) := by
  intro k
  induction k with
  | zero =>
    intro i j hij V _ G S hS
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
    obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.1 (by simpa using hS)
    exact Or.inl ⟨{v}, by simpa using hv, SimpleGraph.isNClique_one.2 ⟨v, rfl⟩⟩
  | succ k ih =>
    intro i j hij V _ G S hS
    classical
    rcases i with _ | i
    · obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.1 (by simpa using hS)
      exact Or.inl ⟨{v}, by simpa using hv, SimpleGraph.isNClique_one.2 ⟨v, rfl⟩⟩
    rcases j with _ | j
    · obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.1 (by simpa using hS)
      exact Or.inr ⟨{v}, by simpa using hv, SimpleGraph.isNClique_one.2 ⟨v, rfl⟩⟩
    have hpos : 0 < (i + 1 + (j + 1)).choose (i + 1) := Nat.choose_pos (by omega)
    obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.1 (lt_of_lt_of_le hpos hS)
    set N := (S.erase v).filter (G.Adj v) with hNdef
    set M := (S.erase v).filter (fun w => ¬ G.Adj v w) with hMdef
    have hNM : N.card + M.card = S.card - 1 := by
      rw [hNdef, hMdef, Finset.card_filter_add_card_filter_not,
        Finset.card_erase_of_mem hv]
    have hpas : (i + 1 + (j + 1)).choose (i + 1) =
        (i + (j + 1)).choose i + (i + 1 + j).choose (i + 1) := by
      rw [show i + 1 + (j + 1) = (i + j + 1) + 1 by ring, Nat.choose_succ_succ,
        show i + (j + 1) = i + j + 1 by ring, show i + 1 + j = i + j + 1 by ring]
    have hNS : N ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    have hMS : M ⊆ S := (Finset.filter_subset _ _).trans (Finset.erase_subset _ _)
    by_cases hN : (i + (j + 1)).choose i ≤ N.card
    · rcases ih i (j + 1) (by omega) G N hN with ⟨t, htN, ht⟩ | ⟨t, htN, ht⟩
      · left
        refine ⟨insert v t, Finset.insert_subset hv (htN.trans hNS), ht.insert ?_⟩
        intro b hb
        have := htN hb
        rw [hNdef, Finset.mem_filter] at this
        exact this.2
      · exact Or.inr ⟨t, htN.trans hNS, ht⟩
    · have hM : (i + 1 + j).choose (i + 1) ≤ M.card := by omega
      rcases ih (i + 1) j (by omega) G M hM with ⟨t, htM, ht⟩ | ⟨t, htM, ht⟩
      · exact Or.inl ⟨t, htM.trans hMS, ht⟩
      · right
        refine ⟨insert v t, Finset.insert_subset hv (htM.trans hMS), ht.insert ?_⟩
        intro b hb
        have := htM hb
        rw [hMdef, Finset.mem_filter, Finset.mem_erase] at this
        rw [SimpleGraph.compl_adj]
        exact ⟨this.1.1.symm, this.2⟩

lemma count_le (i j m : ℕ) : count i j m ≤ 2 ^ (m.choose 2) := by
  classical
  rw [count, ← Nat.card_coe_set_eq]
  let f : {G : SimpleGraph (Fin m) |
      (∃ s, G.IsNClique i s) ∧ G.CliqueFree (i + 1) ∧
        (∃ t, Gᶜ.IsNClique j t) ∧ Gᶜ.CliqueFree (j + 1)} →
      Finset {e : Sym2 (Fin m) // ¬ e.IsDiag} :=
    fun G => Finset.univ.filter (fun e => e.1 ∈ G.1.edgeSet)
  have hf : Function.Injective f := by
    intro G₁ G₂ h
    apply Subtype.ext
    rw [← SimpleGraph.edgeSet_inj]
    ext e
    constructor
    · intro he
      have hmem : (⟨e, G₁.1.not_isDiag_of_mem_edgeSet he⟩ :
          {e : Sym2 (Fin m) // ¬ e.IsDiag}) ∈ f G₁ := by simp [f, he]
      rw [h] at hmem
      simpa [f] using hmem
    · intro he
      have hmem : (⟨e, G₂.1.not_isDiag_of_mem_edgeSet he⟩ :
          {e : Sym2 (Fin m) // ¬ e.IsDiag}) ∈ f G₂ := by simp [f, he]
      rw [← h] at hmem
      simpa [f] using hmem
  calc _ ≤ Nat.card (Finset {e : Sym2 (Fin m) // ¬ e.IsDiag}) :=
        Nat.card_le_card_of_injective f hf
    _ = 2 ^ (m.choose 2) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_finset, Sym2.card_subtype_not_diag,
          Fintype.card_fin]

end OMA.S_mo_72411.Proof

open OMA.S_mo_72411 OMA.S_mo_72411.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_72411.main := by
  intro i j
  dsimp only
  have hzero : ∀ n ≥ (i + j).choose i, count i j n = 0 := by
    intro n hn
    rw [count, Set.ncard_eq_zero]
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, hG1, -, hG2⟩
    rcases ramsey (i + j) i j rfl G Finset.univ (by simpa using hn) with
      ⟨t, -, ht⟩ | ⟨t, -, ht⟩
    · exact hG1 t ht
    · exact hG2 t ht
  refine ⟨hzero, ?_⟩
  rw [tsum_eq_sum (s := Finset.range ((i + j).choose i - 1))]
  · exact Finset.sum_le_sum fun n _ => count_le i j (n + 1)
  · intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    exact hzero (n + 1) (by omega)
