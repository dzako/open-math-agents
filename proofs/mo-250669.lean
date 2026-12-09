import OMAStatements.S_mo_250669
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_250669.main :=
  ⟨2, -1, 0, 0, -1, 2, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    fun _ => by ring_nf, fun _ => by ring_nf⟩
