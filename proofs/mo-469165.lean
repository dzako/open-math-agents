import OMAStatements.S_mo_469165

open OMA.S_mo_469165

theorem OMA.solution : type_of% @OMA.S_mo_469165.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n f hf T
    have hsum : (∑ p ∈ T, f p.1 p.2) =
        ∑ i : Fin n, rectangle f {i} (Finset.univ.filter (fun j => (i, j) ∈ T)) := by
      have h1 : (∑ p ∈ T, f p.1 p.2) = ∑ p : Fin n × Fin n, if p ∈ T then f p.1 p.2 else 0 := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      rw [h1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [rectangle, Finset.sum_singleton, Finset.sum_filter]
    rw [hsum]
    calc (∑ i : Fin n, rectangle f {i} (Finset.univ.filter (fun j => (i, j) ∈ T)))
        ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact le_of_abs_le (hf.2 {i} _)
      _ = n := by simp
  · let f_int : Fin 4 → Fin 4 → ℤ := fun i j =>
      match i, j with
      | 0, 0 => 1  | 0, 1 => -1 | 0, 2 => -1 | 0, 3 => 1
      | 1, 0 => 1  | 1, 1 => 1  | 1, 2 => 0  | 1, 3 => -2
      | 2, 0 => -1 | 2, 1 => -1 | 2, 2 => 2  | 2, 3 => 0
      | 3, 0 => -1 | 3, 1 => 1  | 3, 2 => -1 | 3, 3 => 1
    let rect_bool : Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → ℤ :=
      fun a0 a1 a2 a3 b0 b1 b2 b3 =>
        (if a0 then (if b0 then 1 else 0) + (if b1 then -1 else 0) + (if b2 then -1 else 0) + (if b3 then 1 else 0) else 0) +
        (if a1 then (if b0 then 1 else 0) + (if b1 then 1 else 0) + (if b2 then 0 else 0) + (if b3 then -2 else 0) else 0) +
        (if a2 then (if b0 then -1 else 0) + (if b1 then -1 else 0) + (if b2 then 2 else 0) + (if b3 then 0 else 0) else 0) +
        (if a3 then (if b0 then -1 else 0) + (if b1 then 1 else 0) + (if b2 then -1 else 0) + (if b3 then 1 else 0) else 0)
    have h_bool : ∀ a0 a1 a2 a3 b0 b1 b2 b3,
        |rect_bool a0 a1 a2 a3 b0 b1 b2 b3| ≤ 2 := by decide
    let T_ex : Finset (Fin 4 × Fin 4) := {(0,0), (0,3), (1,0), (1,1), (2,2), (3,1), (3,3)}
    let f : Fin 4 → Fin 4 → ℝ := fun i j => (f_int i j : ℝ) / 2
    refine ⟨f, T_ex, ⟨?_, ?_⟩, ?_⟩
    · simp only [rectangle, Fin.sum_univ_four, f, f_int]
      norm_num
    · intro S T
      have hS_int : ∀ (U : Finset (Fin 4)) (g : Fin 4 → ℤ), (∑ i ∈ U, g i) =
          ∑ i : Fin 4, if decide (i ∈ U) then g i else 0 := by
        intro U g
        simp only [decide_eq_true_eq]
        rw [Finset.sum_ite_mem, Finset.univ_inter]
      have h_int_eq : (∑ i ∈ S, ∑ j ∈ T, f_int i j) =
          rect_bool (decide ((0 : Fin 4) ∈ S)) (decide ((1 : Fin 4) ∈ S))
            (decide ((2 : Fin 4) ∈ S)) (decide ((3 : Fin 4) ∈ S))
            (decide ((0 : Fin 4) ∈ T)) (decide ((1 : Fin 4) ∈ T))
            (decide ((2 : Fin 4) ∈ T)) (decide ((3 : Fin 4) ∈ T)) := by
        rw [hS_int S]
        simp_rw [hS_int T]
        rw [Fin.sum_univ_four]
        simp only [Fin.sum_univ_four]
        dsimp only [f_int, rect_bool]
      have h_eq : rectangle f S T = ((∑ i ∈ S, ∑ j ∈ T, f_int i j : ℤ) : ℝ) / 2 := by
        simp only [rectangle, f, ← Finset.sum_div, ← Int.cast_sum]
      rw [h_eq, h_int_eq]
      have hb : |(rect_bool (decide ((0 : Fin 4) ∈ S)) (decide ((1 : Fin 4) ∈ S))
            (decide ((2 : Fin 4) ∈ S)) (decide ((3 : Fin 4) ∈ S))
            (decide ((0 : Fin 4) ∈ T)) (decide ((1 : Fin 4) ∈ T))
            (decide ((2 : Fin 4) ∈ T)) (decide ((3 : Fin 4) ∈ T)) : ℝ)| ≤ 2 := by
        exact_mod_cast h_bool _ _ _ _ _ _ _ _
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    · have h_tex : (∑ p ∈ T_ex, f_int p.1 p.2) = 8 := by
        dsimp only [T_ex]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_singleton]
        simp only [f_int]
        norm_num
      have h_eq2 : (∑ p ∈ T_ex, f p.1 p.2) = ((∑ p ∈ T_ex, f_int p.1 p.2 : ℤ) : ℝ) / 2 := by
        simp only [f, ← Finset.sum_div, ← Int.cast_sum]
      rw [h_eq2, h_tex]
      norm_num
  · intro f hf
    have h_univ : rectangle f Finset.univ Finset.univ = 0 := hf.1
    have h01 : rectangle f {0, 1} {0, 1} ≤ 1 := le_of_abs_le (hf.2 {0, 1} {0, 1})
    have h02 : rectangle f {0, 2} {0, 2} ≤ 1 := le_of_abs_le (hf.2 {0, 2} {0, 2})
    have h03 : rectangle f {0, 3} {0, 3} ≤ 1 := le_of_abs_le (hf.2 {0, 3} {0, 3})
    have h12 : rectangle f {1, 2} {1, 2} ≤ 1 := le_of_abs_le (hf.2 {1, 2} {1, 2})
    have h13 : rectangle f {1, 3} {1, 3} ≤ 1 := le_of_abs_le (hf.2 {1, 3} {1, 3})
    have h23 : rectangle f {2, 3} {2, 3} ≤ 1 := le_of_abs_le (hf.2 {2, 3} {2, 3})
    simp only [rectangle, Fin.sum_univ_four] at h_univ ⊢
    simp only [rectangle, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1),
      Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2),
      Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3),
      Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2),
      Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)] at h01 h02 h03 h12 h13 h23
    linarith
