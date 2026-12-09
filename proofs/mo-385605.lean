import OMAStatements.S_mo_385605
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_385605.main := by
  intro n p Ω mΩ P _ x Y g hx hY hg hgY
  set m : MeasurableSpace Ω := MeasurableSpace.comap Y inferInstance with hmdef
  have hm : m ≤ mΩ := hY.comap_le
  set e : Fin n → Ω → ℝ := fun i => P[x i | m] with he
  have he2 : ∀ i, MemLp (e i) 2 P := fun i => (hx i).condExp (by norm_num)
  set d : Fin n → Ω → ℝ := fun i ω => e i ω - g i (Y ω) with hd
  set b : Fin n → Ω → ℝ := fun i ω => x i ω - e i ω with hb
  have hd2 : ∀ i, MemLp (d i) 2 P := fun i => (he2 i).sub (hgY i)
  have hb2 : ∀ i, MemLp (b i) 2 P := fun i => (hx i).sub (he2 i)
  have hdm : ∀ i, StronglyMeasurable[m] (d i) := by
    intro i
    refine stronglyMeasurable_condExp.sub ?_
    exact ((hg i).comp (comap_measurable Y)).stronglyMeasurable
  have mulint : ∀ f h : Ω → ℝ, MemLp f 2 P → MemLp h 2 P →
      Integrable (fun ω => f ω * h ω) P :=
    fun f h hf hh => hf.integrable_mul hh
  have orth : ∀ i j, ∫ ω, b i ω * d j ω ∂P = 0 := by
    intro i j
    have h1 : ∫ ω, x i ω * d j ω ∂P = ∫ ω, e i ω * d j ω ∂P := by
      have hpull := condExp_mul_of_stronglyMeasurable_right (μ := P) (m := m) (hdm j)
        (mulint _ _ (hx i) (hd2 j)) ((hx i).integrable one_le_two)
      calc ∫ ω, x i ω * d j ω ∂P = ∫ ω, (x i * d j) ω ∂P := rfl
        _ = ∫ ω, (P[x i * d j | m]) ω ∂P := (integral_condExp hm).symm
        _ = ∫ ω, (P[x i | m] * d j) ω ∂P := integral_congr_ae hpull
        _ = _ := rfl
    have : ∫ ω, b i ω * d j ω ∂P = ∫ ω, x i ω * d j ω ∂P - ∫ ω, e i ω * d j ω ∂P := by
      rw [← integral_sub (mulint _ _ (hx i) (hd2 j)) (mulint _ _ (he2 i) (hd2 j))]
      congr 1
      funext ω
      simp only [hb]
      ring
    rw [this, h1, sub_self]
  have key : ∀ i j, ∫ ω, (x i ω - g i (Y ω)) * (x j ω - g j (Y ω)) ∂P -
      ∫ ω, (x i ω - e i ω) * (x j ω - e j ω) ∂P = ∫ ω, d i ω * d j ω ∂P := by
    intro i j
    have ex : ∀ ω, (x i ω - g i (Y ω)) * (x j ω - g j (Y ω)) =
        b i ω * b j ω + (b i ω * d j ω + b j ω * d i ω) + d i ω * d j ω := by
      intro ω; simp only [hb, hd]; ring
    have hbb : ∫ ω, (x i ω - e i ω) * (x j ω - e j ω) ∂P = ∫ ω, b i ω * b j ω ∂P := rfl
    simp_rw [ex]
    have I1 : Integrable (fun ω => b i ω * b j ω) P := mulint _ _ (hb2 i) (hb2 j)
    have I2 : Integrable (fun ω => b i ω * d j ω) P := mulint _ _ (hb2 i) (hd2 j)
    have I3 : Integrable (fun ω => b j ω * d i ω) P := mulint _ _ (hb2 j) (hd2 i)
    have I4 : Integrable (fun ω => d i ω * d j ω) P := mulint _ _ (hd2 i) (hd2 j)
    have I23 : Integrable (fun ω => b i ω * d j ω + b j ω * d i ω) P := I2.add I3
    have I123 : Integrable (fun ω => b i ω * b j ω + (b i ω * d j ω + b j ω * d i ω)) P :=
      I1.add I23
    rw [hbb, integral_add I123 I4, integral_add I1 I23,
      integral_add (mulint _ _ (hb2 i) (hd2 j)) (mulint _ _ (hb2 j) (hd2 i)), orth i j, orth j i]
    ring
  let D : Fin n → Lp ℝ 2 P := fun i => (hd2 i).toLp (d i)
  have hgram : ((Matrix.of fun i j => ∫ ω, (x i ω - g i (Y ω)) * (x j ω - g j (Y ω)) ∂P)
        - (Matrix.of fun i j => ∫ ω, (x i ω - e i ω) * (x j ω - e j ω) ∂P)) =
      Matrix.gram ℝ D := by
    ext i j
    rw [Matrix.sub_apply, Matrix.of_apply, Matrix.of_apply, key, Matrix.gram_apply,
      MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(hd2 i).coeFn_toLp, (hd2 j).coeFn_toLp] with ω h1 h2
    simp only [D]
    rw [h1, h2]
    simp [mul_comm]
  rw [hgram]
  exact Matrix.posSemidef_gram ℝ D
