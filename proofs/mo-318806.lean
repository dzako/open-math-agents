import OMAStatements.S_mo_318806
import Mathlib

open Filter Topology

/-- Identity before time `1`; crossing time `1` sends every state to `true`. -/
theorem OMA.solution : type_of% @OMA.S_mo_318806.main := by
  refine ⟨fun s t i j => if s < 1 ∧ 1 ≤ t then (if j = true then 1 else 0)
      else (if i = j then 1 else 0), ?_, ?_, ?_, ?_, ?_⟩
  · intro s t _ i j; dsimp only; split_ifs <;> norm_num
  · intro s t _ i; dsimp only; split_ifs <;> cases i <;> simp
  · intro t i j
    have : ¬ (t < 1 ∧ 1 ≤ t) := fun h => absurd h.2 (not_le.mpr h.1)
    simp [this]
  · intro s u t hsu hut i j
    rcases lt_or_ge s 1 with hs | hs <;> rcases lt_or_ge u 1 with hu | hu <;>
      rcases lt_or_ge t 1 with ht | ht
    · -- s, u, t < 1
      have a1 : ¬ (1 ≤ t) := not_le.mpr ht
      have a2 : ¬ (1 ≤ u) := not_le.mpr hu
      cases i <;> cases j <;> simp [a1, a2]
    · -- s, u < 1 ≤ t
      have a2 : ¬ (1 ≤ u) := not_le.mpr hu
      cases i <;> cases j <;> simp [hs, hu, ht, a2]
    · exfalso; linarith
    · -- s < 1 ≤ u ≤ t
      have a3 : ¬ (u < 1) := not_lt.mpr hu
      cases i <;> cases j <;> simp [hs, hu, ht, a3]
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · -- 1 ≤ s ≤ u ≤ t
      have a1 : ¬ (s < 1) := not_lt.mpr hs
      have a3 : ¬ (u < 1) := not_lt.mpr hu
      cases i <;> cases j <;> simp [a1, a3]
  · intro hc
    have h1 : Tendsto (fun t : ℝ => if (0 : ℝ) < 1 ∧ 1 ≤ t then (1 : ℝ) else 0) (𝓝[<] 1) (𝓝 1) := by
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
      simpa using this
    have h2 : Tendsto (fun t : ℝ => if (0 : ℝ) < 1 ∧ 1 ≤ t then (1 : ℝ) else 0) (𝓝[<] 1) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have : ¬ (1 ≤ t) := not_le.mpr ht
      simp [this]
    have := tendsto_nhds_unique h1 h2
    norm_num at this
