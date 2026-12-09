import OMAStatements.S_mo_278348
import Mathlib

namespace OMA.P278348

open OMA.S_mo_278348 Filter Topology

theorem exists_lim (U : Ultrafilter ℕ) (a : ℕ → ℝ) (ha : ∀ n, a n ∈ Set.Icc (0:ℝ) 1) :
    ∃ l, Tendsto a (U : Filter ℕ) (𝓝 l) := by
  obtain ⟨l, _, hl⟩ := isCompact_Icc.ultrafilter_le_nhds (Ultrafilter.map a U)
    (by
      rw [Ultrafilter.coe_map]
      exact le_principal_iff.2 (Filter.mem_map.2 (Filter.univ_mem' (fun n => ha n))))
  refine ⟨l, ?_⟩
  rw [Ultrafilter.coe_map] at hl
  exact hl

end OMA.P278348

open OMA.S_mo_278348 OMA.P278348 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_278348.main := by
  intro G _ S hS hcl X hX hwalk hpos x hx hp
  obtain ⟨p, hp⟩ := hp
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  let a : Set G → ℕ → ℝ := fun A n => p.mass ((x n * ·) ⁻¹' A)
  have ha : ∀ A n, a A n ∈ Set.Icc (0:ℝ) 1 := fun A n => p.bounds _
  let mm : Set G → ℝ := fun A => limUnder (U : Filter ℕ) (a A)
  have hT : ∀ A, Tendsto (a A) (U : Filter ℕ) (𝓝 (mm A)) :=
    fun A => tendsto_nhds_limUnder (exists_lim U (a A) (ha A))
  refine ⟨⟨mm, fun A => ?_, ?_, fun A B hAB => ?_⟩, fun g A => ?_⟩
  · exact isClosed_Icc.mem_of_tendsto (hT A) (Eventually.of_forall (ha A))
  · have h1 : a Set.univ = fun _ => 1 := by
      funext n
      simp only [a, Set.preimage_univ, p.full]
    have h2 := hT Set.univ
    rw [h1] at h2
    exact tendsto_nhds_unique h2 tendsto_const_nhds
  · have h : a (A ∪ B) = fun n => a A n + a B n := by
      funext n
      simp only [a, Set.preimage_union]
      exact p.add _ _ (Disjoint.preimage _ hAB)
    have h2 := hT (A ∪ B)
    rw [h] at h2
    exact tendsto_nhds_unique h2 ((hT A).add (hT B))
  · show mm ((g * ·) ⁻¹' A) = mm A
    have hr := hx (test p A) (hp A) g
    have e1 : ∀ n, test p A (g * x n) = 1 + a ((g * ·) ⁻¹' A) n := by
      intro n
      simp only [test, a]
      congr 2
      ext y
      simp [mul_assoc]
    have e2 : ∀ n, test p A (x n) = 1 + a A n := fun n => rfl
    have hdiff : Tendsto (fun n => a ((g * ·) ⁻¹' A) n - a A n) atTop (𝓝 0) := by
      have hr' : Tendsto (fun n => (1 + a ((g * ·) ⁻¹' A) n) / (1 + a A n) - 1) atTop (𝓝 0) := by
        have := hr.sub_const 1
        simp only [e1, e2, sub_self] at this
        exact this
      refine squeeze_zero_norm (fun n => ?_) (hr'.norm.const_mul 2 |>.trans_eq (by simp))
      have hA0 := (ha A n).1
      have hA1 := (ha A n).2
      have hpos' : 0 < 1 + a A n := by linarith
      have e : a ((g * ·) ⁻¹' A) n - a A n =
          ((1 + a ((g * ·) ⁻¹' A) n) / (1 + a A n) - 1) * (1 + a A n) := by
        field_simp
        ring
      rw [e, norm_mul, Real.norm_of_nonneg hpos'.le, mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    have h2 := (hT A).add (hdiff.mono_left hU)
    simp only [add_sub_cancel, add_zero] at h2
    exact tendsto_nhds_unique (hT _) h2
