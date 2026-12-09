import OMAStatements.S_arxiv_2403_03754
import Mathlib

namespace OMA.P2403
open Polynomial Finset

noncomputable def qe (k i j : ℕ) : ℤ[X] :=
  if i = 0 then (if j < k then (1 - X) * X ^ j else if j = k then X ^ k else 0)
  else if i ≤ k then (if j + 1 = i then 1 else 0) else (if i = j then 1 else 0)

noncomputable def pe (n i j : ℕ) : ℤ[X] :=
  if i = 0 then (if j + 1 < n then (1 - X) * X ^ j else X ^ j)
  else (if j + 1 = i then 1 else 0)

noncomputable def re (n m i j : ℕ) : ℤ[X] :=
  if m ≤ i then (if j + m = i then 1 else 0)
  else (1 - X) * X ^ j + (if j + (m - i) = n then X ^ n else 0)

noncomputable def Qm (n k : ℕ) : Matrix (Fin n) (Fin n) ℤ[X] := Matrix.of fun i j => qe k i j
noncomputable def Pm (n : ℕ) : Matrix (Fin n) (Fin n) ℤ[X] := Matrix.of fun i j => pe n i j
noncomputable def Rm (n m : ℕ) : Matrix (Fin n) (Fin n) ℤ[X] := Matrix.of fun i j => re n m i j

noncomputable def A (k j : ℕ) : ℤ[X] := if j = k then 1 - X else if j = k + 1 then X else 0
noncomputable def B (k j : ℕ) : ℤ[X] := if j = k then 1 else 0
noncomputable def C (k j : ℕ) : ℤ[X] := if j ≠ k ∧ j ≠ k + 1 then 1 else 0

lemma sigma_eq (n k : ℕ) (t j : Fin n) :
    OMA.S_arxiv_2403_03754.sigma n (k + 1) t j =
      (if (t : ℕ) = k then A k j else 0) + (if (t : ℕ) = k + 1 then B k j else 0) +
        (if (t : ℕ) = (j : ℕ) then C k j else 0) := by
  unfold OMA.S_arxiv_2403_03754.sigma A B C
  split_ifs <;> first | (exfalso; omega) | (simp_all; done) | ring1

lemma sum_ind (n a : ℕ) (ha : a < n) (f : ℕ → ℤ[X]) :
    ∑ t : Fin n, (if (t : ℕ) = a then f t else 0) = f a := by
  rw [Fin.sum_univ_eq_sum_range (fun t => if t = a then f t else 0) n, sum_ite_eq',
    if_pos (mem_range.mpr ha)]

lemma step (n k : ℕ) (hk : k + 1 < n) :
    Qm n (k + 1) = Qm n k * OMA.S_arxiv_2403_03754.sigma n (k + 1) := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply]
  simp only [Qm, Matrix.of_apply]
  simp_rw [sigma_eq, mul_add, sum_add_distrib, mul_ite, mul_zero]
  rw [sum_ind n k (by omega) (fun t => qe k i t * A k j),
    sum_ind n (k + 1) hk (fun t => qe k i t * B k j),
    sum_ind n j j.isLt (fun t => qe k i t * C k j)]
  have hj := j.isLt
  have hi := i.isLt
  unfold qe A B C
  split_ifs <;> first | (exfalso; omega) | (simp_all; done) | ring1 | (subst_vars; ring1) | (rw [show (j : ℕ) = k by omega]; ring1)

lemma prodQ (n : ℕ) : ∀ k, k ≤ n - 1 →
    ((List.range k).map (fun k => OMA.S_arxiv_2403_03754.sigma n (k + 1))).prod =
      Qm n k := by
  intro k
  induction k with
  | zero =>
    intro _
    refine Matrix.ext fun i j => ?_
    simp only [List.range_zero, List.map_nil, List.prod_nil, Qm, Matrix.of_apply, qe]
    rw [Matrix.one_apply]
    split_ifs <;> first | (exfalso; omega) | simp_all | (exfalso; apply_assumption; ext; omega)
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.map_append, List.prod_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact (step n k (by omega)).symm

lemma QP (n : ℕ) (hn : 2 ≤ n) :
    Qm n (n - 1) = Pm n := by
  refine Matrix.ext fun i j => ?_
  simp only [Qm, Pm, Matrix.of_apply]
  have hj := j.isLt
  have hi := i.isLt
  unfold qe pe
  split_ifs <;> first | (exfalso; omega) | (simp_all; done) | ring_nf | (subst_vars; ring1)

lemma rowsum (n j : ℕ) (hn : 1 ≤ n) (hj : j < n) :
    ∑ t ∈ range n, X ^ t * pe n t j = X ^ j := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [sum_range_succ']
  have : ∀ t ∈ range n', X ^ (t + 1) * pe (n' + 1) (t + 1) j =
      if t = j then X ^ (j + 1) else 0 := by
    intro t _
    unfold pe
    split_ifs <;> first | (exfalso; omega) | (simp_all; done) | (subst_vars; simp)
  rw [sum_congr rfl this, sum_ite_eq']
  unfold pe
  split_ifs with h1 h2 h3 <;> first | (exfalso; omega) | (exfalso; simp only [mem_range] at *; omega) | (simp_all; done) | ring1 | skip

lemma powP (n : ℕ) (hn : 2 ≤ n) : ∀ m, m ≤ n →
    Pm n ^ m = Rm n m := by
  intro m
  induction m with
  | zero =>
    intro _
    refine Matrix.ext fun i j => ?_
    rw [pow_zero, Matrix.one_apply]
    simp only [Rm, Matrix.of_apply]
    unfold re
    simp only [zero_le, if_true, add_zero]
    split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; apply h1; ext; omega) | (exfalso; omega)
  | succ m ih =>
    intro hm
    rw [pow_succ, ih (by omega)]
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply]
    simp only [Rm, Pm, Matrix.of_apply]
    have hi := i.isLt
    have hj := j.isLt
    rw [Fin.sum_univ_eq_sum_range (fun t => re n m i t * pe n t j) n]
    rcases (show m + 1 ≤ (i : ℕ) ∨ m = (i : ℕ) ∨ (i : ℕ) < m by omega) with h | h | h
    · have : ∀ t ∈ range n, re n m i t * pe n t j = if t = (i : ℕ) - m then pe n t j else 0 := by
        intro t _
        unfold re
        rw [if_pos (by omega)]
        split_ifs <;> first | (exfalso; omega) | (simp_all; done)
      rw [sum_congr rfl this, sum_ite_eq', if_pos (mem_range.mpr (by omega))]
      unfold pe re
      split_ifs <;> first | (exfalso; omega) | rfl
    · have : ∀ t ∈ range n, re n m i t * pe n t j = if t = 0 then pe n t j else 0 := by
        intro t _
        unfold re
        rw [if_pos (by omega)]
        split_ifs <;> first | (exfalso; omega) | (simp_all; done)
      rw [sum_congr rfl this, sum_ite_eq', if_pos (mem_range.mpr (by omega))]
      unfold pe re
      rw [if_pos (show (0 : ℕ) = 0 from rfl), if_neg (show ¬ (m + 1 ≤ (i : ℕ)) by omega)]
      by_cases h1 : (j : ℕ) + 1 < n
      · rw [if_pos h1, if_neg (by omega)]
        ring
      · rw [if_neg h1, if_pos (by omega)]
        have : (X : ℤ[X]) ^ n = X ^ (j : ℕ) * X := by
          rw [← pow_succ]
          congr 1
          omega
        rw [this]
        ring
    · have : ∀ t ∈ range n, re n m i t * pe n t j =
          (1 - X) * (X ^ t * pe n t j) +
            (if t = n - (m - (i : ℕ)) then X ^ n * pe n t j else 0) := by
        intro t _
        unfold re
        rw [if_neg (by omega)]
        split_ifs <;> first | (exfalso; omega) | ring1
      rw [sum_congr rfl this, sum_add_distrib, ← mul_sum, rowsum n j (by omega) hj, sum_ite_eq',
        if_pos (mem_range.mpr (by omega))]
      unfold pe re
      rw [if_neg (show ¬ (n - (m - (i : ℕ)) = 0) by omega),
        if_neg (show ¬ (m + 1 ≤ (i : ℕ)) by omega)]
      split_ifs <;> first | (exfalso; omega) | ring1

end OMA.P2403

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2403_03754.main := by
  intro n hn i j
  unfold OMA.S_arxiv_2403_03754.fullTwist
  rw [OMA.P2403.prodQ n (n - 1) le_rfl, OMA.P2403.QP n hn, OMA.P2403.powP n hn n le_rfl]
  simp only [OMA.P2403.Rm, Matrix.of_apply]
  have hi := i.isLt
  have hj := j.isLt
  unfold OMA.P2403.re
  rw [if_neg (by omega)]
  have hgeom : (∑ m : Fin n, (X : ℤ[X]) ^ (m : ℕ)) * (1 - X) = 1 - X ^ n := by
    rw [Fin.sum_univ_eq_sum_range (fun m => (X : ℤ[X]) ^ m) n]
    exact geom_sum_mul_neg X n
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, if_pos (by omega)]
    have he := Finset.add_sum_erase (Finset.univ : Finset (Fin n)) (fun m => (X : ℤ[X]) ^ (m : ℕ))
      (Finset.mem_univ i)
    linear_combination (1 - (X : ℤ[X])) * he + hgeom
  · rw [if_neg hij, if_neg (by intro h; apply hij; ext; omega)]
    ring
