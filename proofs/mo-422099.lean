import OMAStatements.S_mo_422099
import Mathlib

open MeasureTheory in
theorem OMA.aux_int_mo_422099 {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a b c : Ω → ℝ) (haa : Integrable (fun ω => a ω * a ω) P)
    (hbb : Integrable (fun ω => b ω * b ω) P) (hcc : Integrable (fun ω => c ω * c ω) P)
    (hab : Integrable (fun ω => a ω * b ω) P) (hbc : Integrable (fun ω => b ω * c ω) P)
    (hac : Integrable (fun ω => a ω * c ω) P) :
    ∫ ω, (a ω - 2 * b ω + c ω) ^ 2 ∂P =
      (∫ ω, a ω * a ω ∂P) + 4 * (∫ ω, b ω * b ω ∂P) + (∫ ω, c ω * c ω ∂P)
        - 4 * (∫ ω, a ω * b ω ∂P) - 4 * (∫ ω, b ω * c ω ∂P) + 2 * (∫ ω, a ω * c ω ∂P) := by
  have e : (fun ω => (a ω - 2 * b ω + c ω) ^ 2) = fun ω =>
      a ω * a ω + 4 * (b ω * b ω) + c ω * c ω - 4 * (a ω * b ω) - 4 * (b ω * c ω)
        + 2 * (a ω * c ω) := by
    funext ω; ring
  rw [e, integral_add, integral_sub, integral_sub, integral_add, integral_add,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  all_goals first
    | exact haa | exact hcc | exact hbb.const_mul _ | exact hab.const_mul _
    | exact hbc.const_mul _ | exact hac.const_mul _
    | exact haa.add (hbb.const_mul _)
    | exact (haa.add (hbb.const_mul _)).add hcc
    | exact ((haa.add (hbb.const_mul _)).add hcc).sub (hab.const_mul _)
    | exact (((haa.add (hbb.const_mul _)).add hcc).sub (hab.const_mul _)).sub (hbc.const_mul _)

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_422099.main := by
  intro ε δ hε hεδ Ω _ P _
  rintro ⟨X, hX, hcov⟩
  let x0 : Set.Ici (0 : ℝ) := ⟨0, Set.mem_Ici.2 le_rfl⟩
  let x1 : Set.Ici (0 : ℝ) := ⟨ε, Set.mem_Ici.2 hε.le⟩
  let x2 : Set.Ici (0 : ℝ) := ⟨2 * ε, Set.mem_Ici.2 (by linarith)⟩
  have hi : ∀ s t, Integrable (fun ω => X s ω * X t ω) P := fun s t =>
    (hX s).integrable_mul (hX t)
  have key := OMA.aux_int_mo_422099 P (X x0) (X x1) (X x2) (hi _ _) (hi _ _) (hi _ _)
    (hi _ _) (hi _ _) (hi _ _)
  have hnn : 0 ≤ ∫ ω, (X x0 ω - 2 * X x1 ω + X x2 ω) ^ 2 ∂P :=
    integral_nonneg fun ω => sq_nonneg _
  rw [key, hcov, hcov, hcov, hcov, hcov, hcov] at hnn
  have hδ : 0 < δ := hε.trans hεδ
  have e00 : max ε (min |((x0 : ℝ)) - (x0 : ℝ)| δ) = ε := by
    simp [x0, hδ.le, hε.le]
  have e11 : max ε (min |((x1 : ℝ)) - (x1 : ℝ)| δ) = ε := by
    simp [x1, hδ.le, hε.le]
  have e22 : max ε (min |((x2 : ℝ)) - (x2 : ℝ)| δ) = ε := by
    simp [x2, hδ.le, hε.le]
  have e01 : max ε (min |((x1 : ℝ)) - (x0 : ℝ)| δ) = ε := by
    simp [x0, x1, abs_of_pos hε, hεδ.le]
  have e12 : max ε (min |((x2 : ℝ)) - (x1 : ℝ)| δ) = ε := by
    have : (2 * ε - ε) = ε := by ring
    simp [x1, x2, this, abs_of_pos hε, hεδ.le]
  have e02 : max ε (min |((x2 : ℝ)) - (x0 : ℝ)| δ) = min (2 * ε) δ := by
    have : |2 * ε| = 2 * ε := abs_of_pos (by linarith)
    simp only [x0, x2, sub_zero, this]
    exact max_eq_right (le_min (by linarith) hεδ.le)
  rw [e00, e11, e22, e01, e12, e02] at hnn
  have hm : ε < min (2 * ε) δ := lt_min (by linarith) hεδ
  have hlt : Real.log (δ / min (2 * ε) δ) < Real.log (δ / ε) := by
    apply Real.log_lt_log (div_pos hδ (hε.trans hm))
    exact div_lt_div_of_pos_left hδ hε hm
  linarith
