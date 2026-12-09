import OMAStatements.S_mo_308344

namespace OMA.S_mo_308344.Disproof

lemma two_elem {α : Type*} (e : α ≃ Fin 2) (a b c : α) (hb : b ≠ a) (hc : c ≠ a) : b = c := by
  apply e.injective
  have hb' : e b ≠ e a := fun h => hb (e.injective h)
  have hc' : e c ≠ e a := fun h => hc (e.injective h)
  revert hb' hc'
  generalize e a = x
  generalize e b = y
  generalize e c = z
  revert x y z
  decide

end OMA.S_mo_308344.Disproof

open OMA.S_mo_308344.Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308344.main) := by
  intro h
  let e : ULift (Fin 2) ≃ Fin 2 := Equiv.ulift
  have hrot : ∀ d e' : (⊤ : SimpleGraph (ULift (Fin 2))).Dart,
      OMA.S_mo_308344.InSameOrbit 1 d e' ↔ d.fst = e'.fst := by
    intro d e'
    constructor
    · rintro ⟨k, hk⟩
      simp only [one_pow, Equiv.Perm.coe_one, id_eq] at hk
      rw [hk]
    · intro hfst
      refine ⟨0, ?_⟩
      simp only [pow_zero, Equiv.Perm.coe_one, id_eq]
      apply SimpleGraph.Dart.ext
      apply Prod.ext hfst
      exact two_elem e d.fst _ _ d.adj.ne.symm (hfst ▸ e'.adj.ne.symm)
  have key := @h (ULift (Fin 2)) _ ⊤ SimpleGraph.connected_top 1 hrot 2 (by norm_num)
    (fun _ => 0)
  have hL : Function.Surjective (fun _ : (⊤ : SimpleGraph (ULift (Fin 2))).Dart => (0 : Fin 2)) →
      (∀ d e' : (⊤ : SimpleGraph (ULift (Fin 2))).Dart,
        OMA.S_mo_308344.InSameOrbit (OMA.S_mo_308344.faceStep 1) d e' ↔
          (fun _ => (0 : Fin 2)) d = (fun _ => (0 : Fin 2)) e') →
      Fintype.card (ULift (Fin 2)) + 2 = (⊤ : SimpleGraph (ULift (Fin 2))).edgeSet.ncard + 2 →
      ∃ A : Set (ULift (Fin 2)), ((⊤ : SimpleGraph (ULift (Fin 2))).induce A).IsTree ∧
        ((⊤ : SimpleGraph (ULift (Fin 2))).induce Aᶜ).IsTree := by
    intro hs
    exfalso
    obtain ⟨d, hd⟩ := hs 1
    have h01 : (0 : Fin 2) = 1 := hd
    exact absurd h01 (by decide)
  obtain ⟨order, dart, hinj, -⟩ := key.1 hL
  have hedge : ∀ d : (⊤ : SimpleGraph (ULift (Fin 2))).Dart,
      d.edge = s(ULift.up 0, ULift.up 1) := by
    intro d
    have hne := d.adj.ne
    obtain ⟨⟨⟨p⟩, ⟨q⟩⟩, hpq⟩ := d
    have hne' : p ≠ q := fun h => hne (by simp [h])
    show s(ULift.up p, ULift.up q) = _
    clear hpq hne
    fin_cases p <;> fin_cases q
    · exact absurd rfl hne'
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hne'
  have := hinj (show (dart 0).edge = (dart 1).edge by rw [hedge, hedge])
  exact absurd this (by decide)
