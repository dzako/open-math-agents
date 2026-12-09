import OMAStatements.S_mo_419454
import Mathlib

/-!
`2 + 3i - 1 = 1 + 3i` is the generator of `I`. The norm of `2 + 3i` is `13` by computation. If
`13 - 1 = 12` were a multiple `a * (1 + 3i)`, taking norms would give `144 = N(a) * 10`, impossible.
-/

theorem OMA.solution : type_of% @OMA.S_mo_419454.main := by
  have hn : Zsqrtd.norm (⟨2, 3⟩ : GaussianInt) = 13 := by rfl
  refine ⟨?_, hn, ?_⟩
  · have h : (⟨2, 3⟩ : GaussianInt) - 1 = ⟨1, 3⟩ := by
      ext <;> simp
    rw [h]
    exact Ideal.subset_span (Set.mem_singleton _)
  · rw [hn, Zsqrtd.norm_one]
    intro hmem
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hmem
    have h12 : ((13 : ℤ) : GaussianInt) - ((1 : ℤ) : GaussianInt) = ((12 : ℤ) : GaussianInt) := by
      rw [← Int.cast_sub]
      norm_num
    rw [h12] at ha
    have hc := congrArg Zsqrtd.norm ha
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_intCast] at hc
    have h10 : Zsqrtd.norm (⟨1, 3⟩ : GaussianInt) = 10 := by rfl
    rw [h10] at hc
    omega
