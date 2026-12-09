import OMAReductions.R_Erdos1206_erdos_1206_parts_i_R1_H2_R1
import Mathlib

namespace Erdos1206R1H2R1H1

private lemma cube_lt_cube {x y : ℕ} (h : x < y) : x ^ 3 < y ^ 3 :=
  Nat.pow_lt_pow_left h (by norm_num)

private lemma sidon_ordered
    {A : Finset ℕ}
    (hord : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a < c → c ≤ d → d < b → a ^ 3 + b ^ 3 ≠ c ^ 3 + d ^ 3) :
    ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 → (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  intro a ha b hb c hc d hd heq
  by_contra hne
  have h1 : ¬ (a = c ∧ b = d) := fun h => hne (Or.inl h)
  have h2 : ¬ (a = d ∧ b = c) := fun h => hne (Or.inr h)
  have hneq_ac : a ≠ c := by
    intro hac; subst hac
    have hbd : b ^ 3 = d ^ 3 := by omega
    have : b = d := by
      by_contra hne_bd
      rcases lt_or_gt_of_ne hne_bd with hlt | hgt
      · have := cube_lt_cube hlt; omega
      · have := cube_lt_cube hgt; omega
    exact h1 ⟨rfl, this⟩
  have hneq_ad : a ≠ d := by
    intro had; subst had
    have hbc : b ^ 3 = c ^ 3 := by omega
    have : b = c := by
      by_contra hne_bc
      rcases lt_or_gt_of_ne hne_bc with hlt | hgt
      · have := cube_lt_cube hlt; omega
      · have := cube_lt_cube hgt; omega
    exact h2 ⟨rfl, this⟩
  have hneq_bc : b ≠ c := by
    intro hbc; subst hbc
    have had : a ^ 3 = d ^ 3 := by omega
    have : a = d := by
      by_contra hne_ad
      rcases lt_or_gt_of_ne hne_ad with hlt | hgt
      · have := cube_lt_cube hlt; omega
      · have := cube_lt_cube hgt; omega
    exact h2 ⟨this, rfl⟩
  have hneq_bd : b ≠ d := by
    intro hbd; subst hbd
    have hac : a ^ 3 = c ^ 3 := by omega
    have : a = c := by
      by_contra hne_ac
      rcases lt_or_gt_of_ne hne_ac with hlt | hgt
      · have := cube_lt_cube hlt; omega
      · have := cube_lt_cube hgt; omega
    exact h1 ⟨this, rfl⟩
  rcases le_total a b with hab | hba <;> rcases le_total c d with hcd | hdc
  · rcases lt_or_gt_of_ne hneq_ac with hac | hca
    · have hdb : d < b := by
        by_contra hge
        have hbd_le : b ≤ d := by omega
        have h1' : a ^ 3 < c ^ 3 := cube_lt_cube hac
        have h2' : b ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left hbd_le 3
        omega
      exact hord a ha b hb c hc d hd hac hcd hdb heq
    · have hbd : b < d := by
        by_contra hge
        have hdb_le : d ≤ b := by omega
        have h1' : c ^ 3 < a ^ 3 := cube_lt_cube hca
        have h2' : d ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left hdb_le 3
        omega
      exact hord c hc d hd a ha b hb hca hab hbd heq.symm
  · rcases lt_or_gt_of_ne hneq_ad with had | hda
    · have hcb : c < b := by
        by_contra hge
        have hbc_le : b ≤ c := by omega
        have h1' : a ^ 3 < d ^ 3 := cube_lt_cube had
        have h2' : b ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left hbc_le 3
        omega
      exact hord a ha b hb d hd c hc had hdc hcb (by omega)
    · have hbc : b < c := by
        by_contra hge
        have hcb_le : c ≤ b := by omega
        have h1' : d ^ 3 < a ^ 3 := cube_lt_cube hda
        have h2' : c ^ 3 ≤ b ^ 3 := Nat.pow_le_pow_left hcb_le 3
        omega
      exact hord d hd c hc a ha b hb hda hab hbc (by omega)
  · rcases lt_or_gt_of_ne hneq_bc with hbc | hcb
    · have hda : d < a := by
        by_contra hge
        have had_le : a ≤ d := by omega
        have h1' : b ^ 3 < c ^ 3 := cube_lt_cube hbc
        have h2' : a ^ 3 ≤ d ^ 3 := Nat.pow_le_pow_left had_le 3
        omega
      exact hord b hb a ha c hc d hd hbc hcd hda (by omega)
    · have had : a < d := by
        by_contra hge
        have hda_le : d ≤ a := by omega
        have h1' : c ^ 3 < b ^ 3 := cube_lt_cube hcb
        have h2' : d ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left hda_le 3
        omega
      exact hord c hc d hd b hb a ha hcb hba had (by omega)
  · rcases lt_or_gt_of_ne hneq_bd with hbd | hdb
    · have hca : c < a := by
        by_contra hge
        have hac_le : a ≤ c := by omega
        have h1' : b ^ 3 < d ^ 3 := cube_lt_cube hbd
        have h2' : a ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left hac_le 3
        omega
      exact hord b hb a ha d hd c hc hbd hdc hca (by omega)
    · have hac : a < c := by
        by_contra hge
        have hca_le : c ≤ a := by omega
        have h1' : d ^ 3 < b ^ 3 := cube_lt_cube hdb
        have h2' : c ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left hca_le 3
        omega
      exact hord d hd c hc b hb a ha hdb hba hac (by omega)

private theorem solve_H1 : OMA.R_Erdos1206_erdos_1206_parts_i_R1_H2_R1.H1 := by
  rintro ⟨K, hK, hcore⟩
  refine ⟨2 * K, by omega, fun N hN => ?_⟩
  let m : ℕ := Nat.log 2 N
  obtain ⟨A, hA_sub, hord, hcard⟩ := hcore m
  have hpow_le : 2 ^ m ≤ N := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hN_lt : N < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  refine ⟨A, Finset.Subset.trans hA_sub (Finset.Icc_subset_Icc_right hpow_le),
    sidon_ordered hord, ?_⟩
  have hpow_succ : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  calc N ≤ 2 * 2 ^ m := by omega
    _ ≤ 2 * (K * A.card) := by omega
    _ = 2 * K * A.card := by ring

end Erdos1206R1H2R1H1

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_i_R1_H2_R1.H1 :=
  Erdos1206R1H2R1H1.solve_H1
