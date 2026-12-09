import OMAStatements.S_mo_216280
import Mathlib

namespace OMA.P_mo_216280

open OMA.S_mo_216280

theorem foot1 : FootIn (1, 0) (0, 1) := by
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun s => ?_⟩
  simp only [normSq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]
  nlinarith [sq_nonneg (s - 1 / 2)]

theorem foot2 : FootIn (0, 1) (-1, -1) := by
  refine ⟨2 / 5, ⟨by norm_num, by norm_num⟩, fun s => ?_⟩
  simp only [normSq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]
  nlinarith [sq_nonneg (s - 2 / 5)]

theorem foot3 : FootIn (-1, -1) (1, 0) := by
  refine ⟨3 / 5, ⟨by norm_num, by norm_num⟩, fun s => ?_⟩
  simp only [normSq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul]
  nlinarith [sq_nonneg (s - 3 / 5)]

theorem nfoot : ¬ FootIn (1, 2) (0, 1) := by
  rintro ⟨t, ⟨ht0, ht1⟩, h⟩
  have := h (3 / 2)
  simp only [normSq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul] at this
  nlinarith

end OMA.P_mo_216280

theorem OMA.solution : type_of% @OMA.S_mo_216280.main := by
  refine ⟨⟨OMA.P_mo_216280.foot1, OMA.P_mo_216280.foot2, OMA.P_mo_216280.foot3⟩,
    OMA.P_mo_216280.nfoot, ?_, ?_⟩ <;>
  refine ⟨?_, ?_, ?_⟩ <;> simp [Matrix.det_fin_two]
