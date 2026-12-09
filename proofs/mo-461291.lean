import OMAStatements.S_mo_461291

open MeasureTheory Set
open scoped ContDiff

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461291.main) := by
  intro hmain
  let L : ℝ → ℝ → ℝ := fun x y => 1 / 4 + 3 / 4 * x * (1 - y)
  let l : ℝ := 1 / 4
  have hl : l ∈ OMA.S_mo_461291.I := ⟨by norm_num, by norm_num⟩
  have hL_range : ∀ x ∈ OMA.S_mo_461291.I, ∀ y ∈ OMA.S_mo_461291.I,
      L x y ∈ OMA.S_mo_461291.I := by
    intro x hx y hy
    rcases hx with ⟨hx0, hx1⟩
    rcases hy with ⟨hy0, hy1⟩
    have hxy0 : 0 ≤ x * (1 - y) := mul_nonneg hx0 (sub_nonneg.mpr hy1)
    have hxy1 : x * (1 - y) ≤ 1 := by nlinarith
    exact ⟨by dsimp [L]; linarith, by dsimp [L]; linarith⟩
  have hL_cont : ContinuousOn (fun p : ℝ × ℝ => L p.1 p.2)
      (OMA.S_mo_461291.I ×ˢ OMA.S_mo_461291.I) := by
    have hc : Continuous (fun p : ℝ × ℝ => 1 / 4 + 3 / 4 * p.1 * (1 - p.2)) := by fun_prop
    exact hc.continuousOn
  have hL_diff1 : ∀ y ∈ OMA.S_mo_461291.I,
      ContDiffOn ℝ ∞ (fun x => L x y) OMA.S_mo_461291.I := by
    intro y _
    have hd : ContDiff ℝ ∞ (fun x : ℝ => 1 / 4 + 3 / 4 * x * (1 - y)) := by fun_prop
    exact hd.contDiffOn
  have hL_diff2 : ∀ x ∈ OMA.S_mo_461291.I,
      ∃ E : Finset ℝ, ContDiffOn ℝ ∞ (L x) (OMA.S_mo_461291.I \ (E : Set ℝ)) := by
    intro x _
    refine ⟨∅, ?_⟩
    have hd : ContDiff ℝ ∞ (fun y : ℝ => 1 / 4 + 3 / 4 * x * (1 - y)) := by fun_prop
    exact hd.contDiffOn
  have hL_exists : ∀ x ∈ OMA.S_mo_461291.I, ∃ y ∈ OMA.S_mo_461291.I, L x y = l := by
    intro x _
    refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩
    dsimp [L, l]
    ring
  have hL_zero : ∀ y ∈ OMA.S_mo_461291.I, L 0 y = l := by
    intro y _
    dsimp [L, l]
    ring
  obtain ⟨n, g, γ, _, hg_mem, hγ_nonneg, hγ_sum, heq⟩ :=
    hmain L l hl hL_range hL_cont hL_diff1 hL_diff2 hL_exists hL_zero
  have hx_mem : (1 / 2 : ℝ) ∈ OMA.S_mo_461291.I := ⟨by norm_num, by norm_num⟩
  have heq_half := heq (1 / 2) hx_mem
  have hterm : ∀ i : Fin n,
      (5 / 16 : ℝ) * γ i ≤
        γ i * ((∫ t in (0 : ℝ)..(1 / 2 : ℝ), g i t) +
          (1 - 1 / 2) * L (1 / 2) ((∫ t in (0 : ℝ)..(1 / 2 : ℝ), g i t) / (1 / 2))) := by
    intro i
    have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..(1 / 2 : ℝ), g i t := by
      apply intervalIntegral.integral_nonneg (by norm_num)
      intro t ht
      exact (hg_mem i t ⟨ht.1, by linarith [ht.2]⟩).1
    have hval : (∫ t in (0 : ℝ)..(1 / 2 : ℝ), g i t) +
        (1 - 1 / 2) * L (1 / 2) ((∫ t in (0 : ℝ)..(1 / 2 : ℝ), g i t) / (1 / 2)) =
        5 / 16 + 5 / 8 * (∫ t in (0 : ℝ)..(1 / 2 : ℝ), g i t) := by
      dsimp [L]
      ring
    rw [hval]
    nlinarith [hγ_nonneg i]
  have hsum : (5 / 16 : ℝ) ≤ l := by
    calc (5 / 16 : ℝ)
        = (5 / 16 : ℝ) * ∑ i : Fin n, γ i := by rw [hγ_sum, mul_one]
      _ = ∑ i : Fin n, (5 / 16 : ℝ) * γ i := by rw [Finset.mul_sum]
      _ ≤ ∑ i : Fin n, γ i * ((∫ t in (0 : ℝ)..(1 / 2 : ℝ), g i t) +
            (1 - 1 / 2) * L (1 / 2) ((∫ t in (0 : ℝ)..(1 / 2 : ℝ), g i t) / (1 / 2))) :=
          Finset.sum_le_sum (fun i _ => hterm i)
      _ = l := heq_half.symm
  dsimp [l] at hsum
  norm_num at hsum
