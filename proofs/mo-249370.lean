import OMAStatements.S_mo_249370
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_249370.main := by
  rintro ⟨F, hup, hinf, hbot, hprime⟩
  have hm : sInf F ∈ F := hinf F (le_refl F)
  have hS : sSup {x : unitInterval | x < sInf F} = sInf F := by
    apply le_antisymm
    · exact sSup_le (fun x hx => le_of_lt hx)
    · by_contra hlt
      rw [not_le] at hlt
      obtain ⟨c, hc1, hc2⟩ := exists_between hlt
      exact absurd (le_sSup (show c ∈ {x : unitInterval | x < sInf F} from hc2)) (not_le.mpr hc1)
  obtain ⟨s, hs, hsF⟩ := hprime {x : unitInterval | x < sInf F} (by rw [hS]; exact hm)
  exact absurd (sInf_le hsF) (not_le.mpr hs)
