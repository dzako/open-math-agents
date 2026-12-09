import OMAStatements.S_mo_89047
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_89047.main := by
  intro Ω _ μ _ X Y hX hY hXY
  set a := ∫ z, X z ∂μ with ha
  set b := ∫ z, Y z ∂μ with hb
  have e : (fun ω => (X ω - a) * (Y ω - b)) = fun ω => X ω * Y ω - b * X ω - a * Y ω + a * b := by
    funext ω
    ring
  have i1 : MeasureTheory.Integrable (fun ω => X ω * Y ω - b * X ω) μ := hXY.sub (hX.const_mul b)
  have i2 : MeasureTheory.Integrable (fun ω => X ω * Y ω - b * X ω - a * Y ω) μ := i1.sub (hY.const_mul a)
  rw [e, MeasureTheory.integral_add i2 (MeasureTheory.integrable_const _), MeasureTheory.integral_sub i1 (hY.const_mul a),
    MeasureTheory.integral_sub hXY (hX.const_mul b), MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const]
  simp
  ring
