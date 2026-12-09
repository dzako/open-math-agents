import OMAStatements.S_mo_481782

open OMA.S_mo_481782

namespace MO481782Proof

private lemma compl_le_compl_iff {L : Type*} [OrthocomplementedLattice L] {a b : L} :
    bᶜ ≤ aᶜ ↔ a ≤ b := by
  constructor <;> intro h
  · simpa [OrthocomplementedLattice.compl_compl] using OrthocomplementedLattice.compl_antitone h
  · exact OrthocomplementedLattice.compl_antitone h

private lemma compl_sup_eq {L : Type*} [OrthocomplementedLattice L] (a b : L) :
    (a ⊔ b)ᶜ = aᶜ ⊓ bᶜ := by
  apply le_antisymm
  · exact le_inf
      (OrthocomplementedLattice.compl_antitone le_sup_left)
      (OrthocomplementedLattice.compl_antitone le_sup_right)
  · rw [← compl_le_compl_iff, OrthocomplementedLattice.compl_compl]
    exact sup_le
      (compl_le_compl_iff.mp (by rw [OrthocomplementedLattice.compl_compl]; exact inf_le_left))
      (compl_le_compl_iff.mp (by rw [OrthocomplementedLattice.compl_compl]; exact inf_le_right))

end MO481782Proof

open MO481782Proof in
theorem OMA.solution : type_of% @OMA.S_mo_481782.main := by
  intro L _
  constructor
  · intro hOM p q hC
    unfold Commutes at hC ⊢
    have hp_c := by
      have := congrArg Compl.compl hC
      rwa [compl_sup_eq] at this
    have hq_le : q ≤ (p ⊓ qᶜ)ᶜ := compl_le_compl_iff.mp (by rw [OrthocomplementedLattice.compl_compl]; exact inf_le_right)
    calc
      q = (p ⊓ q) ⊔ (q ⊓ (p ⊓ q)ᶜ) := hOM (p ⊓ q) q inf_le_right
      _ = (q ⊓ p) ⊔ (q ⊓ pᶜ) := by
        rw [← inf_comm p q, hp_c, inf_comm (p ⊓ q)ᶜ, ← inf_assoc, inf_eq_left.mpr hq_le]
  · intro hSym p q hpq
    have hC' := hSym p q (by
      unfold Commutes
      rw [inf_eq_left.mpr hpq,
        show p ⊓ qᶜ = ⊥ from by
          rw [← le_bot_iff]
          calc
            p ⊓ qᶜ ≤ q ⊓ qᶜ := inf_le_inf_right qᶜ hpq
            _ = ⊥ := OrthocomplementedLattice.inf_compl_eq_bot q,
        sup_bot_eq])
    unfold Commutes at hC'
    rwa [inf_eq_right.mpr hpq] at hC'
