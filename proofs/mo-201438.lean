import OMAStatements.S_mo_201438
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_201438.main := by
  intro n P t h
  simp only [sub_mul, mul_sub, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, smul_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, smul_eq_mul]
  ring
