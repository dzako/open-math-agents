import OMAStatements.S_mo_169091
import Mathlib

open scoped Pointwise
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_169091.main := by
  intro X V _ _ _ _ _ _ T C hT hC hcone hint
  set S : Set (WeakDual ℝ X) := C + Set.range T with hS
  have hdec : ∀ y, y ∈ S → ∃ c : WeakDual ℝ X, ∃ w : V, c ∈ C ∧ c + T w = y := by
    intro y hy
    obtain ⟨c, hc, b, ⟨w, rfl⟩, hcb⟩ := Set.mem_add.mp hy
    exact ⟨c, w, hc, hcb⟩
  choose! c w hc hw using hdec
  rw [isClosed_iff_ultrafilter]
  intro x U hUx hSU
  set s : WeakDual ℝ X → ℝ := fun y => (1 + ‖w y‖)⁻¹ with hs_def
  set u : WeakDual ℝ X → V := fun y => s y • w y with hu_def
  have hpos : ∀ y, 0 < 1 + ‖w y‖ := fun y => by positivity
  have hs_pos : ∀ y, 0 < s y := fun y => inv_pos.mpr (hpos y)
  have hs_le : ∀ y, s y ≤ 1 := fun y => inv_le_one_of_one_le₀ (by linarith [norm_nonneg (w y)])
  have hsum : ∀ y, ‖u y‖ + s y = 1 := by
    intro y
    simp only [hu_def, hs_def, norm_smul, Real.norm_eq_abs, abs_inv]
    rw [abs_of_pos (hpos y)]
    field_simp
    ring
  have hu_le : ∀ y, ‖u y‖ ≤ 1 := fun y => by linarith [hsum y, hs_pos y]
  obtain ⟨s0, hs0I, hs0⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).ultrafilter_le_nhds (U.map s) (by
    rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
    exact Filter.Eventually.of_forall (fun y => ⟨(hs_pos y).le, hs_le y⟩))
  obtain ⟨u0, hu0B, hu0⟩ := (isCompact_closedBall (0 : V) 1).ultrafilter_le_nhds (U.map u) (by
    rw [Ultrafilter.coe_map, Filter.le_principal_iff, Filter.mem_map]
    exact Filter.Eventually.of_forall (fun y => by simpa using hu_le y))
  rw [Ultrafilter.coe_map] at hs0 hu0
  have hsT : Tendsto s U (𝓝 s0) := hs0
  have huT : Tendsto u U (𝓝 u0) := hu0
  have hxT : Tendsto (fun y => y) (U : Filter (WeakDual ℝ X)) (𝓝 x) := tendsto_id.mono_left hUx
  have hsum0 : ‖u0‖ + s0 = 1 := by
    have h1 : Tendsto (fun y => ‖u y‖ + s y) U (𝓝 (‖u0‖ + s0)) := huT.norm.add hsT
    have h2 : Tendsto (fun y => ‖u y‖ + s y) U (𝓝 1) := by
      simp only [hsum]; exact tendsto_const_nhds
    exact tendsto_nhds_unique h1 h2
  have hzT : Tendsto (fun y => s y • y - T (u y)) U (𝓝 (s0 • x - T u0)) :=
    (hsT.smul hxT).sub ((T.continuous.tendsto u0).comp huT)
  have hzC : ∀ y ∈ S, s y • y - T (u y) ∈ C := by
    intro y hy
    have e : s y • y - T (u y) = s y • c y := by
      have h := hw y hy
      calc s y • y - T (u y) = s y • (c y + T (w y)) - T (s y • w y) := by rw [h]
        _ = s y • c y := by rw [map_smul, smul_add]; abel
    rw [e]
    exact hcone _ (hs_pos y) _ (hc y hy)
  have hlimC : s0 • x - T u0 ∈ C :=
    hC.mem_of_tendsto hzT (Filter.mem_of_superset hSU (fun y hy => hzC y hy))
  rcases eq_or_lt_of_le hs0I.1 with h0 | h0
  · exfalso
    rw [← h0] at hlimC hsum0
    have hm : T (-u0) ∈ C := by simpa using hlimC
    have hz := hint _ hm ⟨-u0, rfl⟩
    have : -u0 = 0 := hT (by rw [hz, map_zero])
    have : u0 = 0 := neg_eq_zero.mp this
    rw [this, norm_zero] at hsum0
    norm_num at hsum0
  · have h1 : s0⁻¹ • (s0 • x - T u0) ∈ C := hcone _ (inv_pos.mpr h0) _ hlimC
    have e : x = s0⁻¹ • (s0 • x - T u0) + T (s0⁻¹ • u0) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ h0.ne', one_smul, map_smul]
      abel
    rw [e]
    exact Set.add_mem_add h1 ⟨_, rfl⟩
