import OMAStatements.S_arxiv_1803_08472
import Mathlib

namespace OMA.P_arxiv_1803_08472

open OMA.S_arxiv_1803_08472

def halfPlanes : Set (ℝ × ℝ) :=
  {q | q.2 ≤ q.1 + 3 ∧ q.2 ≤ 8 - 4 * q.1 ∧ 6 ≤ 2 * q.2 + 3 * q.1}

lemma convex_halfPlanes : Convex ℝ halfPlanes := by
  intro p hp q hq a b ha hb hab
  obtain ⟨h1, h2, h3⟩ := hp
  obtain ⟨k1, k2, k3⟩ := hq
  simp only [halfPlanes, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left k1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left h2 ha, mul_le_mul_of_nonneg_left k2 hb]
  · nlinarith [mul_le_mul_of_nonneg_left h3 ha, mul_le_mul_of_nonneg_left k3 hb]

lemma triangle_sub : triangle ⊆ halfPlanes := by
  apply convexHull_min _ convex_halfPlanes
  intro q hq
  simp only [vertices, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  rcases hq with rfl | rfl | rfl <;>
    simp only [halfPlanes, Set.mem_ofPred_eq] <;> norm_num

lemma v1 : ((0 : ℝ), (3 : ℝ)) ∈ triangle :=
  subset_convexHull ℝ _ (by simp [vertices])

lemma v2 : ((1 : ℝ), (4 : ℝ)) ∈ triangle :=
  subset_convexHull ℝ _ (by simp [vertices])

lemma v3 : ((2 : ℝ), (0 : ℝ)) ∈ triangle :=
  subset_convexHull ℝ _ (by simp [vertices])

lemma seg_mem {p q : ℝ × ℝ} (hp : p ∈ triangle) (hq : q ∈ triangle) (t : ℝ)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : (1 - t) • p + t • q ∈ triangle :=
  (convex_convexHull ℝ vertices).segment_subset hp hq
    ⟨1 - t, t, by linarith, h0, by ring, rfl⟩

lemma mid_mem : ((1 : ℝ), (3 / 2 : ℝ)) ∈ triangle := by
  have h := seg_mem v1 v3 (1 / 2) (by norm_num) (by norm_num)
  convert h using 1
  ext <;> norm_num

lemma p13 : ((1 : ℝ), (3 : ℝ)) ∈ triangle := by
  have h := seg_mem mid_mem v2 (3 / 5) (by norm_num) (by norm_num)
  convert h using 1
  ext <;> norm_num

lemma p12 : ((1 : ℝ), (2 : ℝ)) ∈ triangle := by
  have h := seg_mem mid_mem v2 (1 / 5) (by norm_num) (by norm_num)
  convert h using 1
  ext <;> norm_num

theorem solution_main : type_of% @OMA.S_arxiv_1803_08472.main := by
  refine ⟨?_, ?_⟩
  · ext d
    simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro ⟨q, hq, hd⟩
      obtain ⟨h1, h2, h3⟩ := triangle_sub hq
      have a1 : (-2 : ℝ) ≤ d := by linarith
      have a2 : (d : ℝ) ≤ 3 := by linarith
      exact ⟨by exact_mod_cast a1, by exact_mod_cast a2⟩
    · rintro ⟨a1, a2⟩
      have b1 : (-2 : ℝ) ≤ d := by exact_mod_cast a1
      have b2 : (d : ℝ) ≤ 3 := by exact_mod_cast a2
      refine ⟨(1 - ((d : ℝ) + 2) / 5) • ((2 : ℝ), (0 : ℝ)) + (((d : ℝ) + 2) / 5) • ((0 : ℝ), (3 : ℝ)),
        seg_mem v3 v1 _ (by linarith) (by linarith), ?_⟩
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
  · ext d
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨x, y, hq, rfl⟩
      obtain ⟨h1, h2, h3⟩ := triangle_sub hq
      simp only at h1 h2 h3
      have i1 : y ≤ x + 3 := by
        have : (y : ℝ) ≤ ((x + 3 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have i2 : y ≤ 8 - 4 * x := by
        have : (y : ℝ) ≤ ((8 - 4 * x : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have i3 : 6 ≤ 2 * y + 3 * x := by
        have : ((6 : ℤ) : ℝ) ≤ ((2 * y + 3 * x : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      omega
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨2, 0, by exact_mod_cast v3, by norm_num⟩
      · exact ⟨1, 2, by exact_mod_cast p12, by norm_num⟩
      · exact ⟨1, 3, by exact_mod_cast p13, by norm_num⟩
      · exact ⟨0, 3, by exact_mod_cast v1, by norm_num⟩

end OMA.P_arxiv_1803_08472

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_08472.main :=
  OMA.P_arxiv_1803_08472.solution_main
