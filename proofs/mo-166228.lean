import OMAStatements.S_mo_166228
import Mathlib

namespace OMA.Aux166228

open OMA.S_mo_166228

lemma sep (T : Set (ℝ × ℝ)) (p : ℝ × ℝ) (a b c : ℝ)
    (h : ∀ q ∈ T, q ≠ p → c ≤ a * q.1 + b * q.2) (hp : a * p.1 + b * p.2 < c) :
    p ∉ convexHull ℝ (T \ {p}) := by
  intro hmem
  have hconv : Convex ℝ {q : ℝ × ℝ | c ≤ a * q.1 + b * q.2} := by
    intro x hx y hy s t hs ht hst
    simp only [Set.mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    have e : s * c + t * c = c := by rw [← add_mul, hst, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy ht, e]
  have hsub : T \ {p} ⊆ {q : ℝ × ℝ | c ≤ a * q.1 + b * q.2} := by
    intro q hq
    exact h q hq.1 (fun he => hq.2 (Set.mem_singleton_iff.mpr he))
  have h0 := convexHull_min hsub hconv hmem
  simp only [Set.mem_setOf_eq] at h0
  linarith

lemma mid (T : Set (ℝ × ℝ)) (p x y : ℝ × ℝ) (hx : x ∈ T) (hy : y ∈ T) (hxp : x ≠ p)
    (hyp : y ≠ p) (hmid : p = ((1 : ℝ) / 2) • x + ((1 : ℝ) / 2) • y) : ¬ OMA.S_mo_166228.IsCorner T p := by
  intro hc
  have hmem : ((1 : ℝ) / 2) • x + ((1 : ℝ) / 2) • y ∈ convexHull ℝ (T \ {p}) :=
    convex_convexHull ℝ _ (subset_convexHull ℝ _ (show x ∈ T \ {p} from ⟨hx, hxp⟩))
      (subset_convexHull ℝ _ (show y ∈ T \ {p} from ⟨hy, hyp⟩))
      (by norm_num) (by norm_num) (by norm_num)
  rw [← hmid] at hmem
  exact hc.2 hmem

lemma corner1 : ∀ p ∈ G₁, OMA.S_mo_166228.IsCorner G₁ p := by
  intro p hp
  unfold OMA.S_mo_166228.IsCorner
  refine ⟨hp, ?_⟩
  simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · apply sep G₁ _ (1) (1) (1)
    · intro q hq hne
      simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · norm_num
  · apply sep G₁ _ (-1) (1) (0)
    · intro q hq hne
      simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · norm_num
  · apply sep G₁ _ (-1) (-1) (-1)
    · intro q hq hne
      simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · norm_num
  · apply sep G₁ _ (1) (-1) (0)
    · intro q hq hne
      simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · norm_num

lemma corner2 : ∀ p ∈ G₂, OMA.S_mo_166228.IsCorner G₂ p := by
  intro p hp
  unfold OMA.S_mo_166228.IsCorner
  refine ⟨hp, ?_⟩
  simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · apply sep G₂ _ (1) (1) (3)
    · intro q hq hne
      simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · norm_num
  · apply sep G₂ _ (-1) (1) (-2)
    · intro q hq hne
      simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · norm_num
  · apply sep G₂ _ (-1) (-1) (-3)
    · intro q hq hne
      simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · norm_num
  · apply sep G₂ _ (1) (-1) (2)
    · intro q hq hne
      simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | norm_num
    · norm_num

end OMA.Aux166228

theorem OMA.solution : type_of% @OMA.S_mo_166228.main := by
  refine ⟨OMA.Aux166228.corner1, OMA.Aux166228.corner2, ?_⟩
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact OMA.Aux166228.mid _ _ (0, 0) (2, 0)
      (Or.inl (by simp [OMA.S_mo_166228.G₁])) (Or.inr (by simp [OMA.S_mo_166228.G₂]))
      (by simp) (by simp) (by refine Prod.ext ?_ ?_ <;> norm_num)
  · exact OMA.Aux166228.mid _ _ (0, 1) (2, 1)
      (Or.inl (by simp [OMA.S_mo_166228.G₁])) (Or.inr (by simp [OMA.S_mo_166228.G₂]))
      (by simp) (by simp) (by refine Prod.ext ?_ ?_ <;> norm_num)
  · exact OMA.Aux166228.mid _ _ (1, 0) (3, 0)
      (Or.inl (by simp [OMA.S_mo_166228.G₁])) (Or.inr (by simp [OMA.S_mo_166228.G₂]))
      (by simp) (by simp) (by refine Prod.ext ?_ ?_ <;> norm_num)
  · exact OMA.Aux166228.mid _ _ (1, 1) (3, 1)
      (Or.inl (by simp [OMA.S_mo_166228.G₁])) (Or.inr (by simp [OMA.S_mo_166228.G₂]))
      (by simp) (by simp) (by refine Prod.ext ?_ ?_ <;> norm_num)
