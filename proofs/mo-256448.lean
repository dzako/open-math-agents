import OMAStatements.S_mo_256448
import Mathlib

open Order

theorem mo256448_inf1 {B : Type} [BooleanAlgebra B] (p q c : B) :
    (p ⊓ q) \ c = (p \ c) ⊓ (q \ c) := by
  rw [sdiff_eq, sdiff_eq, sdiff_eq, inf_inf_inf_comm, inf_idem]

theorem mo256448_inf2 {B : Type} [BooleanAlgebra B] (p q c : B) :
    (p ⊓ q) \ c = (p \ c) ⊓ (q ⊔ c) := by
  rw [sdiff_eq, sdiff_eq, inf_assoc, inf_assoc, inf_sup_left cᶜ q c, compl_inf_self, sup_bot_eq,
    inf_comm cᶜ q]

theorem mo256448_inf3 {B : Type} [BooleanAlgebra B] (p q c : B) :
    (p ⊓ q) \ c = (p ⊔ c) ⊓ (q \ c) := by
  rw [inf_comm p q, mo256448_inf2, inf_comm]

theorem mo256448_inf4 {B : Type} [BooleanAlgebra B] (p q c : B) :
    (p ⊓ q) ⊔ c = (p ⊔ c) ⊓ (q ⊔ c) := sup_inf_right _ _ _

theorem mo256448_sup1 {B : Type} [BooleanAlgebra B] (p q c : B) :
    (p ⊔ q) \ c = (p \ c) ⊔ (q \ c) := sup_sdiff

theorem mo256448_sup2 {B : Type} [BooleanAlgebra B] (p q c : B) :
    (p ⊔ q) ⊔ c = (p \ c) ⊔ (q ⊔ c) := by
  rw [← sup_assoc, sup_right_comm (p \ c) q c, sdiff_sup_self, sup_right_comm]

theorem mo256448_sup3 {B : Type} [BooleanAlgebra B] (p q c : B) :
    (p ⊔ q) ⊔ c = (p ⊔ c) ⊔ (q \ c) := by
  rw [sup_comm p q, mo256448_sup2, sup_comm]

theorem OMA.solution : type_of% @OMA.S_mo_256448.main := by
  classical
  intro A B _ _ _ h x y b
  constructor
  · rintro ⟨g, hg, hb⟩
    have hga : g (x \ y) = ⊥ := by rw [map_sdiff, sdiff_eq_bot_iff.mpr hg]
    refine ⟨fun htop => ?_, ?_⟩
    · rw [htop, map_top] at hga
      exact top_ne_bot hga
    · have := hb (x \ y)
      rwa [hga, symmDiff_bot] at this
  · rintro ⟨hne, hhb⟩
    set a := x \ y
    set c := h a
    have hprop : (Ideal.principal a).IsProper :=
      Ideal.isProper_of_notMem (p := ⊤) (by simpa [Ideal.mem_principal] using hne)
    obtain ⟨I, hIa, hImax⟩ := hprop.exists_le_maximal
    have hprime : I.IsPrime := @Order.Ideal.IsMaximal.isPrime _ _ I hImax
    have haI : a ∈ I := hIa (Ideal.mem_principal.mpr le_rfl)
    have hsup : ∀ z w, z ⊔ w ∈ I ↔ z ∈ I ∧ w ∈ I := fun z w =>
      ⟨fun h => ⟨I.lower le_sup_left h, I.lower le_sup_right h⟩, fun h => Ideal.sup_mem h.1 h.2⟩
    have hinf : ∀ z w, z ⊓ w ∈ I ↔ z ∈ I ∨ w ∈ I := fun z w =>
      ⟨hprime.mem_or_mem, fun h => h.elim (fun hz => I.lower inf_le_left hz)
        (fun hw => I.lower inf_le_right hw)⟩
    let g : BoundedLatticeHom A B :=
      { toFun := fun z => if z ∈ I then h z \ c else h z ⊔ c
        map_sup' := fun z w => by
          simp only [map_sup]
          by_cases hz : z ∈ I <;> by_cases hw : w ∈ I
          · rw [if_pos ((hsup z w).mpr ⟨hz, hw⟩), if_pos hz, if_pos hw, mo256448_sup1]
          · rw [if_neg (fun h => hw ((hsup z w).mp h).2), if_pos hz, if_neg hw, mo256448_sup2]
          · rw [if_neg (fun h => hz ((hsup z w).mp h).1), if_neg hz, if_pos hw, mo256448_sup3]
          · rw [if_neg (fun h => hz ((hsup z w).mp h).1), if_neg hz, if_neg hw,
              sup_sup_distrib_right]
        map_inf' := fun z w => by
          simp only [map_inf]
          by_cases hz : z ∈ I <;> by_cases hw : w ∈ I
          · rw [if_pos ((hinf z w).mpr (Or.inl hz)), if_pos hz, if_pos hw, mo256448_inf1]
          · rw [if_pos ((hinf z w).mpr (Or.inl hz)), if_pos hz, if_neg hw, mo256448_inf2]
          · rw [if_pos ((hinf z w).mpr (Or.inr hw)), if_neg hz, if_pos hw, mo256448_inf3]
          · rw [if_neg (fun h => ((hinf z w).mp h).elim hz hw), if_neg hz, if_neg hw,
              mo256448_inf4]
        map_top' := by
          show (if (⊤ : A) ∈ I then h ⊤ \ c else h ⊤ ⊔ c) = ⊤
          rw [if_neg (Order.Ideal.IsProper.top_notMem hImax.toIsProper), map_top, top_sup_eq]
        map_bot' := by
          show (if (⊥ : A) ∈ I then h ⊥ \ c else h ⊥ ⊔ c) = ⊥
          rw [if_pos I.bot_mem, map_bot, bot_sdiff] }
    have hg : ∀ z, g z = if z ∈ I then h z \ c else h z ⊔ c := fun z => rfl
    refine ⟨g, ?_, fun z => ?_⟩
    · have hga : g a = ⊥ := by rw [hg, if_pos haI, sdiff_self]
      have : g x \ g y = ⊥ := by rw [← map_sdiff]; exact hga
      exact sdiff_eq_bot_iff.mp this
    · refine le_trans ?_ hhb
      rw [hg]
      split_ifs
      · rw [symmDiff_comm, symmDiff_of_le sdiff_le, sdiff_sdiff_right_self]
        exact inf_le_right
      · rw [symmDiff_of_le le_sup_left, sup_sdiff_left_self]
        exact sdiff_le
