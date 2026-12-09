import OMAStatements.S_mo_375576
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.Tactic.FinCases

namespace OMA.P_mo_375576

open OMA.S_mo_375576

private lemma N_eq_top_of_exists_unit_sq_sub_one {A : Type} [CommRing A]
    (h : ∃ u : Aˣ, IsUnit ((u : A) ^ 2 - 1)) : N A = ⊤ := by
  obtain ⟨u, v, hv⟩ := h
  rw [eq_top_iff]
  intro a _
  have hmul : (u : A) ^ 2 * ((v⁻¹ : Aˣ) * a) - ((v⁻¹ : Aˣ) * a) = a := by
    calc (u : A) ^ 2 * ((v⁻¹ : Aˣ) * a) - ((v⁻¹ : Aˣ) * a)
        = (((u : A) ^ 2 - 1) * (v⁻¹ : Aˣ)) * a := by ring
      _ = ((v : A) * (v⁻¹ : Aˣ)) * a := by rw [hv]
      _ = 1 * a := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      _ = a := one_mul a
  rw [← hmul]
  exact AddSubgroup.subset_closure ⟨u, (v⁻¹ : Aˣ) * a, rfl⟩

/-- Coinvariants `V_T = A / N` vanish when some `u^2 - 1` is a unit, in particular when the
residue field of a local ring has at least four elements; for `ℤ/3` and `ℤ/2` every unit squares
to `1`, so `N = ⊥`. -/
theorem solution_main : type_of% @OMA.S_mo_375576.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A _ h
    exact N_eq_top_of_exists_unit_sq_sub_one h
  · intro A _ _ ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd⟩
    classical
    have hex : ∃ x ∈ ({a, b, c, d} : Finset (IsLocalRing.ResidueField A)),
        x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 := by
      by_contra hnone
      push Not at hnone
      have hsub : ({a, b, c, d} : Finset (IsLocalRing.ResidueField A)) ⊆ {0, 1, -1} := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hnotin
        push Not at hnotin
        exact hnotin.2.2 (hnone x hx hnotin.1 hnotin.2.1)
      have hcard4 : ({a, b, c, d} : Finset (IsLocalRing.ResidueField A)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [*]
      have hle3 : ({0, 1, -1} : Finset (IsLocalRing.ResidueField A)).card ≤ 3 := by
        calc ({0, 1, -1} : Finset (IsLocalRing.ResidueField A)).card
            ≤ ({1, -1} : Finset (IsLocalRing.ResidueField A)).card + 1 := Finset.card_insert_le _ _
          _ ≤ (({-1} : Finset (IsLocalRing.ResidueField A)).card + 1) + 1 :=
              Nat.add_le_add_right (Finset.card_insert_le _ _) 1
          _ = 3 := by simp
      have hle := (Finset.card_le_card hsub).trans hle3
      omega
    obtain ⟨x, _, hx0, hx1, hxm1⟩ := hex
    obtain ⟨u₀, hu₀⟩ := IsLocalRing.residue_surjective x
    have hu_unit : IsUnit u₀ := by
      by_contra hnu
      have hmax : u₀ ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.mem_maximalIdeal u₀).mpr hnu
      have hres0 : IsLocalRing.residue A u₀ = 0 := (IsLocalRing.residue_eq_zero_iff u₀).mpr hmax
      exact hx0 (hu₀.symm.trans hres0)
    obtain ⟨u, hu⟩ := hu_unit
    have hsq_unit : IsUnit ((u : A) ^ 2 - 1) := by
      by_contra hnu
      have hmax : (u : A) ^ 2 - 1 ∈ IsLocalRing.maximalIdeal A :=
        (IsLocalRing.mem_maximalIdeal _).mpr hnu
      have hres0 : IsLocalRing.residue A ((u : A) ^ 2 - 1) = 0 :=
        (IsLocalRing.residue_eq_zero_iff _).mpr hmax
      have hx2 : x ^ 2 - 1 = 0 := by
        rw [← hu₀, ← hu, ← map_one (IsLocalRing.residue A), ← map_pow, ← map_sub]
        exact hres0
      have hfac : (x - 1) * (x + 1) = 0 := by
        calc (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
          _ = 0 := hx2
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact hx1 (sub_eq_zero.mp h1)
      · exact hxm1 (eq_neg_iff_add_eq_zero.mpr h2)
    exact N_eq_top_of_exists_unit_sq_sub_one ⟨u, hsq_unit⟩
  · rw [eq_bot_iff]
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem _ hy =>
      rcases hy with ⟨u, a, rfl⟩
      have hZ3 : ∀ t : ZMod 3, t ≠ 0 → t ^ 2 = 1 := by decide
      have hu2 : (u : ZMod 3) ^ 2 = 1 := hZ3 _ u.ne_zero
      rw [hu2, one_mul, sub_self, AddSubgroup.mem_bot]
    | zero => exact AddSubgroup.zero_mem _
    | add _ _ _ _ hx hy =>
      rw [AddSubgroup.mem_bot] at hx hy ⊢
      rw [hx, hy, add_zero]
    | neg _ _ hx =>
      rw [AddSubgroup.mem_bot] at hx ⊢
      rw [hx, neg_zero]
  · rw [eq_bot_iff]
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem _ hy =>
      rcases hy with ⟨u, a, rfl⟩
      have hZ2 : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
      have hu1 : (u : ZMod 2) = 1 := hZ2 _ u.ne_zero
      rw [hu1, one_pow, one_mul, sub_self, AddSubgroup.mem_bot]
    | zero => exact AddSubgroup.zero_mem _
    | add _ _ _ _ hx hy =>
      rw [AddSubgroup.mem_bot] at hx hy ⊢
      rw [hx, hy, add_zero]
    | neg _ _ hx =>
      rw [AddSubgroup.mem_bot] at hx ⊢
      rw [hx, neg_zero]

end OMA.P_mo_375576

theorem OMA.solution : type_of% @OMA.S_mo_375576.main :=
  OMA.P_mo_375576.solution_main
