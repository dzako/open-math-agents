import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3.H2 := by
  intro p q hpFact g hfree s
  classical
  let C : Finset (ZMod p) := Finset.univ.filter (fun x : ZMod p => g x = s)
  by_contra hnot
  have hge : p ≤ C.card := Nat.le_of_not_lt hnot
  have hle : C.card ≤ p := by
    simpa [Finset.card_univ, ZMod.card] using Finset.card_le_univ C
  have hceq : C.card = p := le_antisymm hle hge
  have hfin : C.card = Fintype.card (ZMod p) := by
    rw [ZMod.card]
    exact hceq
  have huniv : C = Finset.univ := Finset.eq_univ_of_card C hfin
  have hgall : ∀ x : ZMod p, g x = s := by
    intro x
    have hxmem : x ∈ C := by rw [huniv]; exact Finset.mem_univ x
    exact (Finset.mem_filter.mp hxmem).2
  have hpprime : p.Prime := Fact.out
  have hone : (1 : ZMod p) ≠ 0 := by
    intro hz
    have hzcast : ((1 : ℕ) : ZMod p) = 0 := by simpa using hz
    have hdvd : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp hzcast
    have hp1 : p ≤ 1 := Nat.le_of_dvd (by norm_num) hdvd
    have hp2 : 2 ≤ p := hpprime.two_le
    omega
  apply hfree
  refine ⟨0, 1, hone, ?_⟩
  intro i hi
  rw [hgall ((0 : ZMod p) + (i : ZMod p) * (1 : ZMod p)), hgall 0]
