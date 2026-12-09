import OMAStatements.S_mo_419675
import Mathlib
def hpot_419675 (k a : Fin 3) : ℤ := if a = k + 2 then 1 else 0

theorem pot_419675 : ∀ k a b : Fin 3, a ≠ k → b ≠ k →
    OMA.S_mo_419675.inc a b = hpot_419675 k b - hpot_419675 k a := by
  unfold OMA.S_mo_419675.inc hpot_419675
  decide

theorem OMA.solution : type_of% @OMA.S_mo_419675.main := by
  intro D V F _ _ _ flip rot vertex face c outer _ _ hv _ hc hout hother
  classical
  set g : D → ℤ := fun d => OMA.S_mo_419675.inc (c d) (c (rot (flip d))) with hg
  have htot : (∑ d, g d) ≠ 0 := by
    have e1 : (∑ d, g d) = ∑ f, ∑ d, if face d = f then g d else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.sum_ite_eq]
      simp
    rw [e1, Finset.sum_eq_single outer]
    · exact hout
    · intro f _ hf; exact hother f hf
    · simp
  have e2 : (∑ d, g d) = ∑ d, OMA.S_mo_419675.inc (c d) (c (rot d)) := by
    calc (∑ d, g d) = ∑ d, OMA.S_mo_419675.inc (c (flip d)) (c (rot (flip d))) := by
          apply Finset.sum_congr rfl
          intro d _
          simp only [hg, hc]
      _ = _ := Equiv.sum_comp flip (fun d => OMA.S_mo_419675.inc (c d) (c (rot d)))
  by_contra hno
  push Not at hno
  choose m hm using hno
  -- hm : ∀ v, ∀ d, vertex d = v → c d ≠ m v
  have key : ∀ d, OMA.S_mo_419675.inc (c d) (c (rot d)) =
      hpot_419675 (m (vertex d)) (c (rot d)) - hpot_419675 (m (vertex d)) (c d) := by
    intro d
    apply pot_419675
    · exact hm _ d rfl
    · exact hm _ (rot d) (hv d)
  have e3 : (∑ d, OMA.S_mo_419675.inc (c d) (c (rot d))) = 0 := by
    simp_rw [key]
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    have := Equiv.sum_comp rot (fun d => hpot_419675 (m (vertex d)) (c d))
    simp only [hv] at this
    exact this
  exact htot (e2.trans e3)
