import OMAStatements.S_mo_257043
import Mathlib

namespace OMA257043

open OMA.S_mo_257043

theorem mem_supp {n : ℕ} (xs : Fin n → ℝ) (j : Fin n) : j ∈ supp xs ↔ xs j ≠ 0 := by
  simp [supp]

/-- A combination over the support columns, as a vector on all coordinates. -/
theorem comb_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (xs : Fin n → ℝ) (g : supp xs → ℝ) :
    A.mulVec (fun j => if h : j ∈ supp xs then g ⟨j, h⟩ else 0) = ∑ i, g i • cols A xs i := by
  funext r
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cols]
  rw [← Finset.sum_subset (Finset.subset_univ (supp xs))]
  · rw [← Finset.sum_coe_sort (supp xs)]
    apply Finset.sum_congr rfl
    intro i _
    rw [dif_pos i.2, mul_comm]
  · intro j _ hj
    rw [dif_neg hj, mul_zero]

end OMA257043

open OMA.S_mo_257043 OMA257043 in
theorem OMA.solution : type_of% @OMA.S_mo_257043.main := by
  intro m n A y xs hmn hA hy hxs hAx
  refine ⟨?_, ?_⟩
  · intro hdep
    rw [Fintype.not_linearIndependent_iff] at hdep
    obtain ⟨g, hg, i0, hi0⟩ := hdep
    set z : Fin n → ℝ := fun j => if h : j ∈ supp xs then g ⟨j, h⟩ else 0 with hz
    have hAz : A.mulVec z = 0 := by rw [hz, comb_eq, hg]
    have hne : (supp xs).Nonempty := ⟨i0.1, i0.2⟩
    obtain ⟨j0, hj0, hmin⟩ := Finset.exists_min_image (supp xs) xs hne
    have hxj0 : 0 < xs j0 := lt_of_le_of_ne (hxs j0) (Ne.symm ((mem_supp xs j0).mp hj0))
    set M := ∑ j, |z j| with hM
    have hM0 : 0 ≤ M := Finset.sum_nonneg (fun j _ => abs_nonneg _)
    set ε := xs j0 / (M + 1) with hε
    have hε0 : 0 < ε := div_pos hxj0 (by linarith)
    refine ⟨fun j => xs j + ε * z j, ?_, ?_, ?_⟩
    · intro j
      show 0 ≤ xs j + ε * z j
      by_cases hj : j ∈ supp xs
      · have h1 : |z j| ≤ M := Finset.single_le_sum (f := fun j => |z j|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ j)
        have h2 : xs j0 ≤ xs j := hmin j hj
        have h3 : ε * |z j| ≤ xs j0 := by
          calc ε * |z j| ≤ ε * (M + 1) := by
                apply mul_le_mul_of_nonneg_left (by linarith) hε0.le
            _ = xs j0 := by rw [hε]; field_simp
        have h4 : -(ε * |z j|) ≤ ε * z j := by
          rw [← mul_neg]
          exact mul_le_mul_of_nonneg_left (neg_abs_le _) hε0.le
        linarith
      · have : z j = 0 := by rw [hz]; simp [hj]
        rw [this, mul_zero, add_zero]
        exact hxs j
    · have : (fun j => xs j + ε * z j) = xs + ε • z := by
        funext j; simp
      rw [this, Matrix.mulVec_add, Matrix.mulVec_smul, hAz, smul_zero, add_zero, hAx]
    · intro h
      have := congrFun h i0.1
      have hz0 : z i0.1 = g i0 := by rw [hz]; simp [i0.2]
      rw [hz0] at this
      have : ε * g i0 = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hε0.ne'
      · exact hi0 h
  · intro hind
    constructor
    · intro huniq x hx hAx'
      rw [huniq x hx hAx']
    · intro hd x hx hAx'
      have hdxs : dvec xs ⬝ᵥ xs = 0 := by
        simp only [dotProduct, dvec]
        apply Finset.sum_eq_zero
        intro i _
        split_ifs with h
        · rw [h, mul_zero]
        · rw [zero_mul]
      have hdx := hd x hx hAx'
      rw [hdxs] at hdx
      have hoff : ∀ i, xs i = 0 → x i = 0 := by
        intro i hi
        have hsum : dvec xs ⬝ᵥ x = ∑ j, dvec xs j * x j := rfl
        have hnn : ∀ j, 0 ≤ dvec xs j * x j := by
          intro j; simp only [dvec]; split_ifs <;> nlinarith [hx j]
        have hle : dvec xs i * x i ≤ dvec xs ⬝ᵥ x := by
          rw [hsum]
          exact Finset.single_le_sum (f := fun j => dvec xs j * x j) (fun j _ => hnn j)
            (Finset.mem_univ i)
        simp only [dvec, hi, if_true, one_mul] at hle
        linarith [hx i]
      rw [Fintype.linearIndependent_iff] at hind
      set g : supp xs → ℝ := fun i => x i - xs i with hg
      have hcomb : ∑ i, g i • cols A xs i = 0 := by
        rw [← comb_eq]
        have : (fun j => if h : j ∈ supp xs then g ⟨j, h⟩ else 0) = x - xs := by
          funext j
          by_cases hj : j ∈ supp xs
          · simp [hj, hg]
          · have h0 : xs j = 0 := by
              by_contra h; exact hj ((mem_supp xs j).mpr h)
            simp [hj, h0, hoff j h0]
        rw [this, Matrix.mulVec_sub, hAx', hAx, sub_self]
      have hg0 := hind g hcomb
      funext j
      by_cases hj : j ∈ supp xs
      · have := hg0 ⟨j, hj⟩
        simp only [hg] at this
        linarith
      · have h0 : xs j = 0 := by
          by_contra h; exact hj ((mem_supp xs j).mpr h)
        rw [h0, hoff j h0]
