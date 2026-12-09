import OMAStatements.S_mo_195303
import Mathlib

namespace OMA.P195303

open OMA.S_mo_195303

theorem mem_some {U J : Type*} [Fintype U] [DecidableEq U] (cover : J → Finset U) (I : Finset J)
    (u : U) : some u ∈ retained cover I ↔ ∀ i ∈ I, u ∉ cover i := by
  classical
  unfold retained
  simp

theorem none_mem {U J : Type*} [Fintype U] [DecidableEq U] (cover : J → Finset U)
    (I : Finset J) : none ∈ retained cover I := by
  classical
  unfold retained
  simp

theorem sum_w {U : Type*} (s : Finset (Option U)) (h : none ∈ s) :
    ∑ x ∈ s, weight x = 2 * (s.card : ℝ) - 1 := by
  classical
  rw [← Finset.insert_erase h, Finset.sum_insert (Finset.notMem_erase _ _),
    Finset.card_insert_of_notMem (Finset.notMem_erase _ _)]
  have : ∑ x ∈ s.erase none, weight x = ∑ x ∈ s.erase none, (2 : ℝ) :=
    Finset.sum_congr rfl (fun x hx => by
      cases x with
      | none => simp at hx
      | some u => rfl)
  rw [this, Finset.sum_const, nsmul_eq_mul]
  simp only [weight]
  push_cast
  ring

theorem main' (U J : Type*) [Fintype U] [DecidableEq U] [Fintype J]
    (cover : J → Finset U) (s : ℕ) :
    (∃ I : Finset J, I.Nonempty ∧ I.card ≤ s ∧ ∀ u : U, ∃ i ∈ I, u ∈ cover i) ↔
    ∃ I : Finset J, I.Nonempty ∧ I.card ≤ s ∧
      (∑ x ∈ retained cover I, weight x) / (retained cover I).card ≤ 1 := by
  constructor
  · rintro ⟨I, hne, hc, hcov⟩
    refine ⟨I, hne, hc, ?_⟩
    have hR : retained cover I = {none} := by
      ext x
      cases x with
      | none => simp [none_mem]
      | some u =>
        rw [mem_some]
        simp only [Finset.mem_singleton, reduceCtorEq, iff_false]
        intro h
        obtain ⟨i, hi, hu⟩ := hcov u
        exact h i hi hu
    rw [hR]
    simp [weight]
  · rintro ⟨I, hne, hc, hr⟩
    refine ⟨I, hne, hc, fun u => ?_⟩
    by_contra hu
    push Not at hu
    have h1 : some u ∈ retained cover I := (mem_some cover I u).2 hu
    have hcard : 2 ≤ (retained cover I).card := by
      have hsub : ({none, some u} : Finset (Option U)) ⊆ retained cover I := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact none_mem cover I
        · exact h1
      calc 2 = ({none, some u} : Finset (Option U)).card := by simp
        _ ≤ _ := Finset.card_le_card hsub
    rw [sum_w _ (none_mem cover I)] at hr
    have h2 : (2 : ℝ) ≤ (retained cover I).card := by exact_mod_cast hcard
    have hpos : (0 : ℝ) < (retained cover I).card := by linarith
    rw [div_le_one hpos] at hr
    linarith

end OMA.P195303

theorem OMA.solution : type_of% @OMA.S_mo_195303.main := by
  intro U J _ _ _ cover s
  exact OMA.P195303.main' U J cover s
