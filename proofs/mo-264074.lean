import OMAStatements.S_mo_264074
import Mathlib.Tactic

open scoped BigOperators
open Matrix

/-- Disproof of `OMA.S_mo_264074.main`: for `m = n = 3`, `k = 2`, given any putative bound
`c > 0`, choosing `t = min (c / 3) (1 / 2)` and the orthogonal matrix
`V = ![![α, 0, β], ![0, 1, 0], ![-β, 0, α]]` with `α = 2t/(1+t²)` and `β = (1-t²)/(1+t²)`
yields `A = diag(1, 1, 0) * Vᵀ` satisfying all SVD and span/rank hypotheses while failing
the trailing-block singular-value bound for both `i = 0` (`x = ![0, 1, 0]`, giving `0`) and
`i = 1` (`x = ![0, 0, 1]`, giving `α² < c²`). -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_264074.main) := by
  intro hmain
  have hm : (3 : ℕ) ≤ 3 := le_rfl
  have hk : (0 : ℕ) < 2 := by decide
  have hkn : (2 : ℕ) ≤ 3 := by decide
  obtain ⟨c, hc_pos, hfor⟩ := hmain 3 3 2 hm hk hkn
  let t : ℝ := min (c / 3) (1 / 2)
  have ht_pos : 0 < t := lt_min (by linarith) (by norm_num)
  have ht_le_c : t ≤ c / 3 := min_le_left _ _
  have hden_pos : 0 < 1 + t ^ 2 := by positivity
  let α : ℝ := 2 * t / (1 + t ^ 2)
  let β : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
  have hα_pos : 0 < α := div_pos (by linarith) hden_pos
  have hα_lt_c : α < c := by
    have h1 : α ≤ 2 * t := div_le_self (by linarith) (by nlinarith)
    linarith
  have hpyth : α ^ 2 + β ^ 2 = 1 := by
    dsimp only [α, β]
    field_simp
    ring
  let U : Matrix (Fin 3) (Fin 3) ℝ := 1
  let V : Matrix (Fin 3) (Fin 3) ℝ := ![![α, 0, β], ![0, 1, 0], ![-β, 0, α]]
  let s : Fin 3 → ℝ := ![1, 1, 0]
  let D : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun (r : Fin 3) (j : Fin 3) => if r.val = j.val then s j else 0
  let A : Matrix (Fin 3) (Fin 3) ℝ := U * D * Vᵀ
  have hU : Uᵀ * U = 1 := by simp [U]
  have hV : Vᵀ * V = 1 := by
    ext r j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.transpose_apply]
    fin_cases r <;> fin_cases j <;> simp [V] <;> nlinarith [hpyth]
  have hs_anti : Antitone s := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | norm_num [s]
  have hs_nonneg : ∀ j, 0 ≤ s j := by
    intro j
    fin_cases j <;> simp [s]
  have hs_pos : ∀ j, 0 < s j ↔ j.val < 2 := by
    intro j
    fin_cases j <;> simp [s]
  have hA_svd : A = U * D * Vᵀ := rfl
  have hA_apply : ∀ r j : Fin 3, A r j = ∑ a : Fin 3, (if r.val = a.val then s a else 0) * V j a := by
    intro r j
    dsimp only [A, U]
    rw [Matrix.one_mul, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [D, Matrix.transpose_apply]
  have hcast0 : Fin.castLE hkn 0 = 0 := rfl
  have hcast1 : Fin.castLE hkn 1 = 1 := rfl
  have hA_lin : LinearIndependent ℝ (fun j : Fin 2 => A.col (Fin.castLE hkn j)) := by
    rw [Fintype.linearIndependent_iff]
    intro f hf i
    have h0 := congrFun hf 0
    have h1 := congrFun hf 1
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, Matrix.col_apply, hcast0, hcast1, hA_apply, Fin.sum_univ_three] at h0 h1
    simp only [s, V] at h0 h1
    norm_num at h0 h1
    have hf0 : f 0 = 0 := h0.resolve_right hα_pos.ne'
    have hf1 : f 1 = 0 := h1
    fin_cases i <;> assumption
  have hA_span : ∀ j, A.col j ∈ Submodule.span ℝ
      (Set.range fun l : Fin 2 => A.col (Fin.castLE hkn l)) := by
    intro j
    have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj_cases with rfl | rfl | rfl
    · exact Submodule.subset_span ⟨0, rfl⟩
    · exact Submodule.subset_span ⟨1, rfl⟩
    · have hcol2 : A.col 2 = (-β / α) • A.col (Fin.castLE hkn 0) := by
        ext r
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.col_apply, hcast0, hA_apply,
          Fin.sum_univ_three]
        fin_cases r <;> simp [s, V, hα_pos.ne']
      rw [hcol2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  obtain ⟨i, hi⟩ := hfor A U V s hU hV hs_anti hs_nonneg hs_pos hA_svd hA_lin hA_span
  have hi_cases : i = 0 ∨ i = 1 := by omega
  rcases hi_cases with rfl | rfl
  · have hx := hi ![0, 1, 0] (fun j hj => by
      fin_cases j <;> first | rfl | exact absurd hj (by decide))
    have hval : (∑ j : Fin 3, (![0, 1, 0] : Fin 3 → ℝ) j ^ 2) = 1 := by
      simp [Fin.sum_univ_three]
    have hrhs : ∑ r ∈ Finset.univ.filter (fun r : Fin 3 => 2 - 1 ≤ r.val),
        (∑ j : Fin 3, V (Equiv.swap (Fin.castLE hkn 0) ⟨2 - 1, by omega⟩ r) j *
          (![0, 1, 0] : Fin 3 → ℝ) j) ^ 2 = 0 := by
      have hfilt : Finset.univ.filter (fun r : Fin 3 => 2 - 1 ≤ r.val) = {1, 2} := by decide
      have hsw1 : Equiv.swap (Fin.castLE hkn 0) ⟨2 - 1, by omega⟩ 1 = 0 := by
        show Equiv.swap (0 : Fin 3) 1 1 = 0; decide
      have hsw2 : Equiv.swap (Fin.castLE hkn 0) ⟨2 - 1, by omega⟩ 2 = 2 := by
        show Equiv.swap (0 : Fin 3) 1 2 = 2; decide
      rw [hfilt, Finset.sum_pair (by decide), hsw1, hsw2]
      simp [V, Fin.sum_univ_three]
    rw [hval, hrhs] at hx
    nlinarith
  · have hx := hi ![0, 0, 1] (fun j hj => by
      fin_cases j <;> first | rfl | exact absurd hj (by decide))
    have hval : (∑ j : Fin 3, (![0, 0, 1] : Fin 3 → ℝ) j ^ 2) = 1 := by
      simp [Fin.sum_univ_three]
    have hrhs : ∑ r ∈ Finset.univ.filter (fun r : Fin 3 => 2 - 1 ≤ r.val),
        (∑ j : Fin 3, V (Equiv.swap (Fin.castLE hkn 1) ⟨2 - 1, by omega⟩ r) j *
          (![0, 0, 1] : Fin 3 → ℝ) j) ^ 2 = α ^ 2 := by
      have hfilt : Finset.univ.filter (fun r : Fin 3 => 2 - 1 ≤ r.val) = {1, 2} := by decide
      have hsw1 : Equiv.swap (Fin.castLE hkn 1) ⟨2 - 1, by omega⟩ 1 = 1 := by
        show Equiv.swap (1 : Fin 3) 1 1 = 1; decide
      have hsw2 : Equiv.swap (Fin.castLE hkn 1) ⟨2 - 1, by omega⟩ 2 = 2 := by
        show Equiv.swap (1 : Fin 3) 1 2 = 2; decide
      rw [hfilt, Finset.sum_pair (by decide), hsw1, hsw2]
      simp [V, Fin.sum_univ_three]
    rw [hval, hrhs] at hx
    nlinarith
