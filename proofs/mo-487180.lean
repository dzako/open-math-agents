import OMAStatements.S_mo_487180

open OMA.S_mo_487180 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487180.main) := fun h => by
  classical
  let f₁ := floorSum [1, 1, 1, 2, 3]; let f₂ := floorSum [1, 1, 2, 2, 2]
  let f₃ := floorSum [1, 1, 3, 3]; let f₄ := floorSum [2, 2, 2, 2]
  let S : Finset (ℝ → ℤ) := {f₁, f₂, f₃, f₄}
  obtain ⟨x, _, f, hf, uniq⟩ := h S (by simp [S]) fun g hg => by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> exact ⟨_, by decide, rfl⟩
  have bnd (k : ℕ) (hk : 0 < k) : (k : ℤ) * ⌊x⌋ ≤ ⌊(k : ℝ) * x⌋ ∧ ⌊(k : ℝ) * x⌋ < (k : ℤ) * (⌊x⌋ + 1) := by
    rw [Int.le_floor, Int.floor_lt]; push_cast
    exact ⟨mul_le_mul_of_nonneg_left (Int.floor_le x) (Nat.cast_nonneg k), mul_lt_mul_of_pos_left (Int.lt_floor_add_one x) (by exact_mod_cast hk)⟩
  have ⟨a, b⟩ := bnd 2 (by decide); have ⟨c, d⟩ := bnd 3 (by decide); norm_num at a b c d
  have e : 3 * ⌊2 * x⌋ < 2 * (⌊3 * x⌋ + 1) := by
    exact_mod_cast (by push_cast; linarith [Int.floor_le (2 * x), Int.lt_floor_add_one (3 * x)] : (↑(3 * ⌊2 * x⌋) : ℝ) < ↑(2 * (⌊3 * x⌋ + 1)))
  have tie {g k : ℝ → ℤ} (hg : g ∈ S) (hk : k ∈ S) (t : ℝ) (hn : g t ≠ k t) (he : g x = k x) (hle : g x ≤ f x) : False := by
    by_cases hh : g = f
    · subst f; exact (uniq k hk fun e => hn (congrFun e.symm t)).ne he
    · exact (uniq g hg hh).not_ge hle
  have h12 : ⌊(1 / 2 : ℝ)⌋ = 0 := Int.floor_eq_iff.2 (by norm_num)
  have h13 : ⌊(1 / 3 : ℝ)⌋ = 0 := Int.floor_eq_iff.2 (by norm_num)
  have h23 : ⌊(2 / 3 : ℝ)⌋ = 0 := Int.floor_eq_iff.2 (by norm_num)
  have h23' : ⌊2 * (1 / 3 : ℝ)⌋ = 0 := Int.floor_eq_iff.2 (by norm_num)
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hf
  by_cases hb : ⌊2 * x⌋ = 2 * ⌊x⌋
  · exact tie (g := f₂) (k := f₄) (by simp [S]) (by simp [S]) (1 / 2) (by norm_num [f₂, f₄, floorSum, h12])
      (by norm_num [f₂, f₄, floorSum]; omega) (by rcases hf with rfl | rfl | rfl | rfl <;> norm_num [f₁, f₂, f₃, f₄, floorSum] <;> omega)
  · by_cases hc : ⌊3 * x⌋ = 3 * ⌊x⌋ + 1
    · exact tie (g := f₁) (k := f₃) (by simp [S]) (by simp [S]) (1 / 3) (by norm_num [f₁, f₃, floorSum, h13, h23, h23'])
        (by norm_num [f₁, f₃, floorSum]; omega) (by rcases hf with rfl | rfl | rfl | rfl <;> norm_num [f₁, f₂, f₃, f₄, floorSum] <;> omega)
    · exact tie (g := f₁) (k := f₂) (by simp [S]) (by simp [S]) (1 / 3) (by norm_num [f₁, f₂, floorSum, h13, h23, h23'])
        (by norm_num [f₁, f₂, floorSum]; omega) (by rcases hf with rfl | rfl | rfl | rfl <;> norm_num [f₁, f₂, f₃, f₄, floorSum] <;> omega)
