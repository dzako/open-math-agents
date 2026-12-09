import OMAStatements.S_mo_394189
import Mathlib

open scoped BigOperators Matrix
open OMA.S_mo_394189

theorem OMA.fwd {V : Type*} [Fintype V] [DecidableEq V] (E : V → V → Prop) (v : V)
    (p : V → ℝ) (h : ReductionExists E v p) :
    (0 < ∑ i : Retained v, p i.1) ∧
      (∀ i : Retained v, ∃ j : Retained v, reducedEdges E v i j) := by
  obtain ⟨D, q, ⟨⟨hq0, hq1⟩, _⟩, c, hc, hqc⟩ := h
  constructor
  · have hcs : ∑ i : Retained v, q i = c * ∑ i : Retained v, p i.1 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun i _ => hqc i)
    rw [hq1] at hcs
    by_contra hneg
    push_neg at hneg
    have := mul_nonpos_of_nonneg_of_nonpos hc.le hneg
    linarith
  · intro i
    by_contra hne
    push_neg at hne
    have hrow := (Matrix.mem_rowStochastic.mp D.stochastic_weights).2
    have h1 := congrFun hrow i
    have hz : ∀ j, D.weights i j = 0 := fun j => D.supported i j (hne j)
    simp [Matrix.mulVec, dotProduct, hz] at h1

theorem OMA.bwd {V : Type*} [Fintype V] [DecidableEq V] (E : V → V → Prop) (v : V)
    (p : V → ℝ) (hp : ∀ x, 0 ≤ p x) (hs : 0 < ∑ i : Retained v, p i.1)
    (he : ∀ i : Retained v, ∃ j : Retained v, reducedEdges E v i j) :
    ReductionExists E v p := by
  set s := ∑ i : Retained v, p i.1 with hsdef
  let f : Retained v → Retained v := fun i => Classical.choose (he i)
  have hf : ∀ i, reducedEdges E v i (f i) := fun i => Classical.choose_spec (he i)
  let r : Retained v → ℝ := fun j => p j.1 / s
  have hr : Probability r := by
    refine ⟨fun j => div_nonneg (hp _) hs.le, ?_⟩
    simp only [r]; rw [← Finset.sum_div]; exact div_self hs.ne'
  let D : PageRankData (reducedEdges E v) :=
    { restart := r
      follow := fun _ => 0
      weights := fun i j => if j = f i then 1 else 0
      restart_probability := hr
      follow_range := fun _ => ⟨le_refl _, zero_le_one⟩
      stochastic_weights := by
        refine Matrix.mem_rowStochastic.mpr ⟨fun i j => by split_ifs <;> norm_num, ?_⟩
        funext i
        simp [Matrix.mulVec, dotProduct]
      supported := by
        intro i j hij
        have : j ≠ f i := fun h => hij (h ▸ hf i)
        simp [this] }
  refine ⟨D, r, ⟨hr, ?_⟩, 1 / s, by positivity, fun i => by simp only [r]; ring⟩
  funext j
  simp only [Matrix.vecMul, dotProduct, PageRankData.transition, D]
  simp
  rw [← Finset.sum_mul, hr.2, one_mul]

theorem OMA.solution : type_of% @OMA.S_mo_394189.main := by
  refine ⟨?_, ?_⟩
  · intro V _ _ E D p hp v
    exact ⟨OMA.fwd E v p, fun ⟨h1, h2⟩ => OMA.bwd E v p hp.1.1 h1 h2⟩
  · refine ⟨fun _ b => b = 1,
      { restart := fun _ => 1 / 2
        follow := fun _ => 0
        weights := fun _ j => if j = 1 then 1 else 0
        restart_probability := ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_two]⟩
        follow_range := fun _ => ⟨le_refl _, zero_le_one⟩
        stochastic_weights := by
          refine Matrix.mem_rowStochastic.mpr ⟨fun i j => by split_ifs <;> norm_num, ?_⟩
          funext i
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        supported := by
          intro i j hij
          simp [hij] }, fun _ => 1 / 2, 1, ?_, ?_, ?_⟩
    · refine ⟨⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_two]⟩, ?_⟩
      funext j
      norm_num [Matrix.vecMul, dotProduct, PageRankData.transition, Fin.sum_univ_two]
    · exact Finset.sum_pos (fun _ _ => by norm_num) ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
    · intro h
      obtain ⟨_, h2⟩ := OMA.fwd _ _ _ h
      obtain ⟨⟨j, hj1⟩, hj⟩ := h2 ⟨0, by decide⟩
      simp [reducedEdges] at hj
      exact hj1 hj
