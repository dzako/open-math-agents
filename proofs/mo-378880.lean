import OMAStatements.S_mo_378880
import Mathlib

open OMA.S_mo_378880 in
theorem OMA.solution : type_of% @OMA.S_mo_378880.main := by
  have hsum4 : ∀ (w : Fin 4 → ℝ) (z : Fin 4 → Fin 3 → ℝ) (k : Fin 3),
      (∑ i, w i • z i) k = w 0 * z 0 k + w 1 * z 1 k + w 2 * z 2 k + w 3 * z 3 k := by
    intro w z k
    simp [Fin.sum_univ_four]
  have hw4 : ∀ (w : Fin 4 → ℝ), ∑ i, w i = w 0 + w 1 + w 2 + w 3 := by
    intro w
    simp [Fin.sum_univ_four]
  have hall4 : ∀ (p : Fin 4 → Prop), p 0 → p 1 → p 2 → p 3 → ∀ i, p i := by
    intro p h0 h1 h2 h3 i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hext : ∀ u w : Fin 3 → ℝ, u 0 = w 0 → u 1 = w 1 → u 2 = w 2 → u = w := by
    intro u w h0 h1 h2
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  have v00 : vert 0 0 = 1 := by simp [vert]
  have v01 : vert 0 1 = 1 := by simp [vert]
  have v02 : vert 0 2 = 1 := by simp [vert]
  have v10 : vert 1 0 = -1 := by simp [vert]
  have v11 : vert 1 1 = 1 := by simp [vert]
  have v12 : vert 1 2 = 1 := by simp [vert]
  have v20 : vert 2 0 = -1 := by simp [vert]
  have v21 : vert 2 1 = -1 := by simp [vert]
  have v22 : vert 2 2 = 1 := by simp [vert]
  have v30 : vert 3 0 = -1 := by simp [vert]
  have v31 : vert 3 1 = -1 := by simp [vert]
  have v32 : vert 3 2 = -1 := by simp [vert]
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hsum⟩
    have hsum' : x 0 + x 1 + x 2 = 0 := hsum
    have hT : x ∈ {y : Fin 3 → ℝ | -1 ≤ y 0 ∧ y 0 ≤ y 1 ∧ y 1 ≤ y 2 ∧ y 2 ≤ 1} := by
      refine convexHull_min ?_ ?_ hx
      · rintro _ ⟨i, rfl⟩
        revert i
        apply hall4
        · show -1 ≤ vert 0 0 ∧ vert 0 0 ≤ vert 0 1 ∧ vert 0 1 ≤ vert 0 2 ∧ vert 0 2 ≤ 1
          rw [v00, v01, v02]
          norm_num
        · show -1 ≤ vert 1 0 ∧ vert 1 0 ≤ vert 1 1 ∧ vert 1 1 ≤ vert 1 2 ∧ vert 1 2 ≤ 1
          rw [v10, v11, v12]
          norm_num
        · show -1 ≤ vert 2 0 ∧ vert 2 0 ≤ vert 2 1 ∧ vert 2 1 ≤ vert 2 2 ∧ vert 2 2 ≤ 1
          rw [v20, v21, v22]
          norm_num
        · show -1 ≤ vert 3 0 ∧ vert 3 0 ≤ vert 3 1 ∧ vert 3 1 ≤ vert 3 2 ∧ vert 3 2 ≤ 1
          rw [v30, v31, v32]
          norm_num
      · intro y hy z hz a b ha hb hab
        obtain ⟨h1, h2, h3, h4⟩ := hy
        obtain ⟨g1, g2, g3, g4⟩ := hz
        show -1 ≤ (a • y + b • z) 0 ∧ (a • y + b • z) 0 ≤ (a • y + b • z) 1
          ∧ (a • y + b • z) 1 ≤ (a • y + b • z) 2 ∧ (a • y + b • z) 2 ≤ 1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
    obtain ⟨t1, t2, t3, t4⟩ := hT
    rcases le_total 0 (x 1) with h | h
    · refine mem_convexHull_of_exists_fintype (![x 2 - x 1, 2 * x 1, 0, 1 + x 0] : Fin 4 → ℝ)
        (![![-1, 0, 1], ![-1, 1 / 2, 1 / 2], ![-1 / 2, -1 / 2, 1], ![0, 0, 0]] :
          Fin 4 → (Fin 3 → ℝ)) ?_ ?_ ?_ ?_
      · apply hall4
        · show 0 ≤ x 2 - x 1
          linarith
        · show 0 ≤ 2 * x 1
          linarith
        · show (0 : ℝ) ≤ 0
          exact le_rfl
        · show 0 ≤ 1 + x 0
          linarith
      · rw [hw4]
        show x 2 - x 1 + 2 * x 1 + 0 + (1 + x 0) = 1
        linarith
      · apply hall4 <;> simp
      · apply hext
        · rw [hsum4]
          show (x 2 - x 1) * (-1) + 2 * x 1 * (-1) + 0 * (-1 / 2) + (1 + x 0) * 0 = x 0
          linarith
        · rw [hsum4]
          show (x 2 - x 1) * 0 + 2 * x 1 * (1 / 2) + 0 * (-1 / 2) + (1 + x 0) * 0 = x 1
          linarith
        · rw [hsum4]
          show (x 2 - x 1) * 1 + 2 * x 1 * (1 / 2) + 0 * 1 + (1 + x 0) * 0 = x 2
          linarith
    · refine mem_convexHull_of_exists_fintype (![x 1 - x 0, 0, -2 * x 1, 1 - x 2] : Fin 4 → ℝ)
        (![![-1, 0, 1], ![-1, 1 / 2, 1 / 2], ![-1 / 2, -1 / 2, 1], ![0, 0, 0]] :
          Fin 4 → (Fin 3 → ℝ)) ?_ ?_ ?_ ?_
      · apply hall4
        · show 0 ≤ x 1 - x 0
          linarith
        · show (0 : ℝ) ≤ 0
          exact le_rfl
        · show 0 ≤ -2 * x 1
          linarith
        · show 0 ≤ 1 - x 2
          linarith
      · rw [hw4]
        show x 1 - x 0 + 0 + -2 * x 1 + (1 - x 2) = 1
        linarith
      · apply hall4 <;> simp
      · apply hext
        · rw [hsum4]
          show (x 1 - x 0) * (-1) + 0 * (-1) + -2 * x 1 * (-1 / 2) + (1 - x 2) * 0 = x 0
          linarith
        · rw [hsum4]
          show (x 1 - x 0) * 0 + 0 * (1 / 2) + -2 * x 1 * (-1 / 2) + (1 - x 2) * 0 = x 1
          linarith
        · rw [hsum4]
          show (x 1 - x 0) * 1 + 0 * (1 / 2) + -2 * x 1 * 1 + (1 - x 2) * 0 = x 2
          linarith
  · apply convexHull_min
    · have hmem : ∀ (w0 w1 w2 w3 : ℝ) (p : Fin 3 → ℝ), 0 ≤ w0 → 0 ≤ w1 → 0 ≤ w2 → 0 ≤ w3 →
          w0 + w1 + w2 + w3 = 1 →
          w0 - w1 - w2 - w3 = p 0 → w0 + w1 - w2 - w3 = p 1 →
          w0 + w1 + w2 - w3 = p 2 → p 0 + p 1 + p 2 = 0 → p ∈ P2 := by
        intro w0 w1 w2 w3 p h0 h1 h2 h3 hw1 e0 e1 e2 hp
        refine ⟨mem_convexHull_of_exists_fintype (![w0, w1, w2, w3] : Fin 4 → ℝ) vert
          (hall4 (fun i => 0 ≤ (![w0, w1, w2, w3] : Fin 4 → ℝ) i) h0 h1 h2 h3) ?_
          (fun i => Set.mem_range_self i) ?_, hp⟩
        · rw [hw4]
          exact hw1
        · apply hext
          · rw [hsum4, v00, v10, v20, v30, ← e0]
            show w0 * 1 + w1 * -1 + w2 * -1 + w3 * -1 = w0 - w1 - w2 - w3
            ring
          · rw [hsum4, v01, v11, v21, v31, ← e1]
            show w0 * 1 + w1 * 1 + w2 * -1 + w3 * -1 = w0 + w1 - w2 - w3
            ring
          · rw [hsum4, v02, v12, v22, v32, ← e2]
            show w0 * 1 + w1 * 1 + w2 * 1 + w3 * -1 = w0 + w1 + w2 - w3
            ring
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · refine hmem 0 (1 / 2) (1 / 2) 0 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) ?_ ?_ ?_ ?_
        · show (0 : ℝ) - 1 / 2 - 1 / 2 - 0 = -1
          norm_num
        · show (0 : ℝ) + 1 / 2 - 1 / 2 - 0 = 0
          norm_num
        · show (0 : ℝ) + 1 / 2 + 1 / 2 - 0 = 1
          norm_num
        · show (-1 : ℝ) + 0 + 1 = 0
          norm_num
      · refine hmem 0 (3 / 4) 0 (1 / 4) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) ?_ ?_ ?_ ?_
        · show (0 : ℝ) - 3 / 4 - 0 - 1 / 4 = -1
          norm_num
        · show (0 : ℝ) + 3 / 4 - 0 - 1 / 4 = 1 / 2
          norm_num
        · show (0 : ℝ) + 3 / 4 + 0 - 1 / 4 = 1 / 2
          norm_num
        · show (-1 : ℝ) + 1 / 2 + 1 / 2 = 0
          norm_num
      · refine hmem (1 / 4) 0 (3 / 4) 0 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) ?_ ?_ ?_ ?_
        · show (1 / 4 : ℝ) - 0 - 3 / 4 - 0 = -1 / 2
          norm_num
        · show (1 / 4 : ℝ) + 0 - 3 / 4 - 0 = -1 / 2
          norm_num
        · show (1 / 4 : ℝ) + 0 + 3 / 4 - 0 = 1
          norm_num
        · show (-1 / 2 : ℝ) + -1 / 2 + 1 = 0
          norm_num
      · refine hmem (1 / 2) 0 0 (1 / 2) _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) ?_ ?_ ?_ ?_
        · show (1 / 2 : ℝ) - 0 - 0 - 1 / 2 = 0
          norm_num
        · show (1 / 2 : ℝ) + 0 - 0 - 1 / 2 = 0
          norm_num
        · show (1 / 2 : ℝ) + 0 + 0 - 1 / 2 = 0
          norm_num
        · show (0 : ℝ) + 0 + 0 = 0
          norm_num
    · apply (convex_convexHull ℝ _).inter
      intro y hy z hz a b ha hb hab
      have hy' : y 0 + y 1 + y 2 = 0 := hy
      have hz' : z 0 + z 1 + z 2 = 0 := hz
      show (a • y + b • z) 0 + (a • y + b • z) 1 + (a • y + b • z) 2 = 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination a * hy' + b * hz'
