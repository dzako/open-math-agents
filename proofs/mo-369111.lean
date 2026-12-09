import OMAStatements.S_mo_369111
import Mathlib

/-!
# Counterexample to separation by a single component (MathOverflow 369111)

Proves `OMA.S_mo_369111.main`: take `U` to be `(0, 1) × [0, 1)` minus the closed
horizontal slit `[1/3, 2/3] × {1/2}`, and let `V = V₀ ∪ V₁` be the open vertical
strip `(1/3, 2/3) × ([0, 1) \ {1/2})`. Then `U \ V` misses `x = 1/2` completely
and disconnects `a = (1/4, 0)` from `b = (3/4, 0)`, whereas `connectedComponentIn V m = V₀`
allows a three-segment path around the top through `y = 3/4` inside `U \ V₀`.
-/

namespace OMA.P_mo_369111

private def Q : Set (ℝ × ℝ) := (Set.Icc (0 : ℝ) 1).prod (Set.Icc 0 1)
private def slit : Set (ℝ × ℝ) := Set.Icc (1 / 3 : ℝ) (2 / 3) ×ˢ {(1 / 2 : ℝ)}
private def U : Set (ℝ × ℝ) := (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ico 0 1) \ slit
private def V₀ : Set (ℝ × ℝ) := Set.Ioo (1 / 3 : ℝ) (2 / 3) ×ˢ Set.Ico 0 (1 / 2)
private def V₁ : Set (ℝ × ℝ) := Set.Ioo (1 / 3 : ℝ) (2 / 3) ×ˢ Set.Ioo (1 / 2) 1
private def V : Set (ℝ × ℝ) := V₀ ∪ V₁

private lemma Q_eq_prod : Q = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc 0 1 := Set.prod_eq _ _

private lemma frontier_Q : frontier Q =
    {p : ℝ × ℝ | (p.1 = 0 ∨ p.1 = 1) ∧ p.2 ∈ Set.Icc 0 1 ∨
      p.1 ∈ Set.Icc 0 1 ∧ (p.2 = 0 ∨ p.2 = 1)} := by
  rw [Q_eq_prod]
  have hQ_closed : IsClosed (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isClosed_Icc.prod isClosed_Icc
  have hQ_int : interior (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) =
      Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo 0 1 := by
    rw [interior_prod_eq, interior_Icc]
  rw [hQ_closed.frontier_eq, hQ_int]
  ext ⟨x, y⟩
  simp only [Set.mem_sdiff, Set.mem_prod, Set.mem_Icc, Set.mem_Ioo, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hx, hy⟩, hnot⟩
    by_cases hx0 : x = 0; · left; exact ⟨Or.inl hx0, hy⟩
    by_cases hx1 : x = 1; · left; exact ⟨Or.inr hx1, hy⟩
    by_cases hy0 : y = 0; · right; exact ⟨hx, Or.inl hy0⟩
    by_cases hy1 : y = 1; · right; exact ⟨hx, Or.inr hy1⟩
    exfalso
    apply hnot
    exact ⟨⟨lt_of_le_of_ne hx.1 (Ne.symm hx0), lt_of_le_of_ne hx.2 hx1⟩,
      ⟨lt_of_le_of_ne hy.1 (Ne.symm hy0), lt_of_le_of_ne hy.2 hy1⟩⟩
  · rintro (⟨hx01, hy⟩ | ⟨hx, hy01⟩)
    · refine ⟨⟨?_, hy⟩, ?_⟩
      · rcases hx01 with rfl | rfl <;> norm_num
      · rintro ⟨hx, _⟩; rcases hx01 with rfl | rfl <;> linarith
    · refine ⟨⟨hx, ?_⟩, ?_⟩
      · rcases hy01 with rfl | rfl <;> norm_num
      · rintro ⟨_, hy⟩; rcases hy01 with rfl | rfl <;> linarith

private lemma mem_segment_prod {x₁ y₁ x₂ y₂ : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (x₁, y₁) (x₂, y₂)) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧
      z.1 = s * x₁ + t * x₂ ∧ z.2 = s * y₁ + t * y₂ := by
  rcases hz with ⟨s, t, hs, ht, hst, rfl⟩
  exact ⟨s, t, hs, ht, hst, rfl, rfl⟩

private lemma connected_seg_in {S : Set (ℝ × ℝ)} {p q : ℝ × ℝ}
    (hS : segment ℝ p q ⊆ S) : q ∈ connectedComponentIn S p := by
  have hconn : IsConnected (segment ℝ p q) :=
    (convex_segment p q).isConnected ⟨p, left_mem_segment ℝ p q⟩
  exact hconn.isPreconnected.subset_connectedComponentIn
    (left_mem_segment ℝ p q) hS (right_mem_segment ℝ p q)

private lemma path_in_U_minus_V₀ :
    ((3 / 4 : ℝ), (0 : ℝ)) ∈ connectedComponentIn (U \ V₀) ((1 / 4 : ℝ), (0 : ℝ)) := by
  let a : ℝ × ℝ := (1 / 4, 0)
  let p₁ : ℝ × ℝ := (1 / 4, 3 / 4)
  let p₂ : ℝ × ℝ := (3 / 4, 3 / 4)
  let b : ℝ × ℝ := (3 / 4, 0)
  have hs1 : segment ℝ a p₁ ⊆ U \ V₀ := by
    intro ⟨x, y⟩ hz
    rcases mem_segment_prod hz with ⟨s, t, hs, ht, hst, hx, hy⟩
    dsimp only at hx hy
    simp only [U, slit, V₀, Set.mem_sdiff, Set.mem_prod, Set.mem_Ioo, Set.mem_Ico,
      Set.mem_Icc, Set.mem_singleton_iff]
    refine ⟨⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, ?_⟩, ?_⟩
    · rintro ⟨⟨h1, _⟩, _⟩; linarith
    · rintro ⟨⟨h1, _⟩, _⟩; linarith
  have hs2 : segment ℝ p₁ p₂ ⊆ U \ V₀ := by
    intro ⟨x, y⟩ hz
    rcases mem_segment_prod hz with ⟨s, t, hs, ht, hst, hx, hy⟩
    dsimp only at hx hy
    simp only [U, slit, V₀, Set.mem_sdiff, Set.mem_prod, Set.mem_Ioo, Set.mem_Ico,
      Set.mem_Icc, Set.mem_singleton_iff]
    refine ⟨⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, ?_⟩, ?_⟩
    · rintro ⟨_, h2⟩; linarith
    · rintro ⟨_, _, h2⟩; linarith
  have hs3 : segment ℝ p₂ b ⊆ U \ V₀ := by
    intro ⟨x, y⟩ hz
    rcases mem_segment_prod hz with ⟨s, t, hs, ht, hst, hx, hy⟩
    dsimp only at hx hy
    simp only [U, slit, V₀, Set.mem_sdiff, Set.mem_prod, Set.mem_Ioo, Set.mem_Ico,
      Set.mem_Icc, Set.mem_singleton_iff]
    refine ⟨⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, ?_⟩, ?_⟩
    · rintro ⟨⟨_, h1⟩, _⟩; linarith
    · rintro ⟨⟨_, h1⟩, _⟩; linarith
  have h1 : p₁ ∈ connectedComponentIn (U \ V₀) a := connected_seg_in hs1
  have h2 : p₂ ∈ connectedComponentIn (U \ V₀) p₁ := connected_seg_in hs2
  have h3 : b ∈ connectedComponentIn (U \ V₀) p₂ := connected_seg_in hs3
  rw [← connectedComponentIn_eq h1] at h2
  rw [← connectedComponentIn_eq h2] at h3
  exact h3

private lemma connected_U : IsConnected U := by
  have haU : ((1 / 4 : ℝ), (0 : ℝ)) ∈ U := by
    simp only [U, slit, Set.mem_sdiff, Set.mem_prod, Set.mem_Ioo, Set.mem_Ico,
      Set.mem_Icc, Set.mem_singleton_iff]
    refine ⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩, ?_⟩
    rintro ⟨⟨h1, _⟩, _⟩; norm_num at h1
  have connect_to_a : ∀ z ∈ U, z ∈ connectedComponentIn U ((1 / 4 : ℝ), (0 : ℝ)) := by
    intro ⟨x, y⟩ hxy
    simp only [U, slit, Set.mem_sdiff, Set.mem_prod, Set.mem_Ioo, Set.mem_Ico,
      Set.mem_Icc, Set.mem_singleton_iff] at hxy
    rcases hxy with ⟨⟨hx, hy⟩, hslit⟩
    by_cases hyhalf : y < 1 / 2
    · have hs1 : segment ℝ ((1 / 4 : ℝ), 0) (1 / 4, y) ⊆ U := by
        intro ⟨x', y'⟩ hz
        rcases mem_segment_prod hz with ⟨s, t, hs, ht, hst, hx', hy'⟩
        dsimp only at hx' hy'
        simp only [U, slit, Set.mem_sdiff, Set.mem_prod, Set.mem_Ioo, Set.mem_Ico,
          Set.mem_Icc, Set.mem_singleton_iff]
        refine ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩⟩, ?_⟩
        rintro ⟨⟨h1, _⟩, _⟩; linarith
      have hs2 : segment ℝ ((1 / 4 : ℝ), y) (x, y) ⊆ U := by
        intro ⟨x', y'⟩ hz
        rcases mem_segment_prod hz with ⟨s, t, hs, ht, hst, hx', hy'⟩
        dsimp only at hx' hy'
        simp only [U, slit, Set.mem_sdiff, Set.mem_prod, Set.mem_Ioo, Set.mem_Ico,
          Set.mem_Icc, Set.mem_singleton_iff]
        refine ⟨⟨⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩,
          ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩⟩, ?_⟩
        rintro ⟨_, h2⟩; nlinarith
      have h1 : ((1 / 4 : ℝ), y) ∈ connectedComponentIn U ((1 / 4 : ℝ), 0) := connected_seg_in hs1
      have h2 : (x, y) ∈ connectedComponentIn U ((1 / 4 : ℝ), y) := connected_seg_in hs2
      rw [← connectedComponentIn_eq h1] at h2
      exact h2
    · have hyge : 1 / 2 ≤ y := not_lt.mp hyhalf
      by_cases hygt : 1 / 2 < y
      · have hs0 : segment ℝ ((1 / 4 : ℝ), 0) ((1 / 4 : ℝ), 3 / 4) ⊆ U := by
          intro ⟨x', y'⟩ hz
          rcases mem_segment_prod hz with ⟨s, t, hs, ht, hst, hx', hy'⟩
          dsimp only at hx' hy'
          simp only [U, slit, Set.mem_sdiff, Set.mem_prod, Set.mem_Ioo, Set.mem_Ico,
            Set.mem_Icc, Set.mem_singleton_iff]
          refine ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, ?_⟩
          rintro ⟨⟨h1, _⟩, _⟩; linarith
        have hs1 : segment ℝ ((1 / 4 : ℝ), (3 / 4 : ℝ)) (x, 3 / 4) ⊆ U := by
          intro ⟨x', y'⟩ hz
          rcases mem_segment_prod hz with ⟨s, t, hs, ht, hst, hx', hy'⟩
          dsimp only at hx' hy'
          simp only [U, slit, Set.mem_sdiff, Set.mem_prod, Set.mem_Ioo, Set.mem_Ico,
            Set.mem_Icc, Set.mem_singleton_iff]
          refine ⟨⟨⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩,
            ⟨by nlinarith, by nlinarith⟩⟩, ?_⟩
          rintro ⟨_, h2⟩; linarith
        have hs2 : segment ℝ (x, (3 / 4 : ℝ)) (x, y) ⊆ U := by
          intro ⟨x', y'⟩ hz
          rcases mem_segment_prod hz with ⟨s, t, hs, ht, hst, hx', hy'⟩
          dsimp only at hx' hy'
          simp only [U, slit, Set.mem_sdiff, Set.mem_prod, Set.mem_Ioo, Set.mem_Ico,
            Set.mem_Icc, Set.mem_singleton_iff]
          refine ⟨⟨⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩,
            ⟨by nlinarith, by nlinarith [hy.2]⟩⟩, ?_⟩
          rintro ⟨_, h2⟩; nlinarith
        have hp1 := connected_seg_in hs0
        have h12 := connected_seg_in hs1
        have h23 := connected_seg_in hs2
        rw [← connectedComponentIn_eq hp1] at h12
        rw [← connectedComponentIn_eq h12] at h23
        exact h23
      · have hy_eq : y = 1 / 2 := le_antisymm (not_lt.mp hygt) hyge
        subst hy_eq
        have hx_out : ¬ (1 / 3 ≤ x ∧ x ≤ 2 / 3) := fun h => hslit ⟨h, rfl⟩
        rcases not_and_or.mp hx_out with hxlt | hxgt
        · have hxlt' : x < 1 / 3 := not_le.mp hxlt
          have hs1 : segment ℝ ((1 / 4 : ℝ), 0) ((1 / 4 : ℝ), 1 / 2) ⊆ U := by
            intro ⟨x', y'⟩ hz
            rcases mem_segment_prod hz with ⟨s, t, hs, ht, hst, hx', hy'⟩
            dsimp only at hx' hy'
            simp only [U, slit, Set.mem_sdiff, Set.mem_prod, Set.mem_Ioo, Set.mem_Ico,
              Set.mem_Icc, Set.mem_singleton_iff]
            refine ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, ?_⟩
            rintro ⟨⟨h1, _⟩, _⟩; linarith
          have hs2 : segment ℝ ((1 / 4 : ℝ), 1 / 2) (x, 1 / 2) ⊆ U := by
            intro ⟨x', y'⟩ hz
            rcases mem_segment_prod hz with ⟨s, t, hs, ht, hst, hx', hy'⟩
            dsimp only at hx' hy'
            simp only [U, slit, Set.mem_sdiff, Set.mem_prod, Set.mem_Ioo, Set.mem_Ico,
              Set.mem_Icc, Set.mem_singleton_iff]
            refine ⟨⟨⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩,
              ⟨by nlinarith, by nlinarith⟩⟩, ?_⟩
            rintro ⟨⟨h1, _⟩, _⟩; nlinarith
          have h1 := connected_seg_in hs1
          have h2 := connected_seg_in hs2
          rw [← connectedComponentIn_eq h1] at h2
          exact h2
        · have hxgt' : 2 / 3 < x := not_le.mp hxgt
          have hs1 : segment ℝ ((1 / 4 : ℝ), 0) ((3 / 4 : ℝ), 0) ⊆ U := by
            intro ⟨x', y'⟩ hz
            rcases mem_segment_prod hz with ⟨s, t, hs, ht, hst, hx', hy'⟩
            dsimp only at hx' hy'
            simp only [U, slit, Set.mem_sdiff, Set.mem_prod, Set.mem_Ioo, Set.mem_Ico,
              Set.mem_Icc, Set.mem_singleton_iff]
            refine ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, ?_⟩
            rintro ⟨_, h2⟩; linarith
          have hs2 : segment ℝ ((3 / 4 : ℝ), 0) ((3 / 4 : ℝ), 1 / 2) ⊆ U := by
            intro ⟨x', y'⟩ hz
            rcases mem_segment_prod hz with ⟨s, t, hs, ht, hst, hx', hy'⟩
            dsimp only at hx' hy'
            simp only [U, slit, Set.mem_sdiff, Set.mem_prod, Set.mem_Ioo, Set.mem_Ico,
              Set.mem_Icc, Set.mem_singleton_iff]
            refine ⟨⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩, ?_⟩
            rintro ⟨⟨_, h1⟩, _⟩; linarith
          have hs3 : segment ℝ ((3 / 4 : ℝ), 1 / 2) (x, 1 / 2) ⊆ U := by
            intro ⟨x', y'⟩ hz
            rcases mem_segment_prod hz with ⟨s, t, hs, ht, hst, hx', hy'⟩
            dsimp only at hx' hy'
            simp only [U, slit, Set.mem_sdiff, Set.mem_prod, Set.mem_Ioo, Set.mem_Ico,
              Set.mem_Icc, Set.mem_singleton_iff]
            refine ⟨⟨⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩,
              ⟨by nlinarith, by nlinarith⟩⟩, ?_⟩
            rintro ⟨⟨_, h1⟩, _⟩; nlinarith
          have h1 := connected_seg_in hs1
          have h2 := connected_seg_in hs2
          have h3 := connected_seg_in hs3
          rw [← connectedComponentIn_eq h1] at h2
          rw [← connectedComponentIn_eq h2] at h3
          exact h3
  have hU_eq : U = connectedComponentIn U ((1 / 4 : ℝ), (0 : ℝ)) :=
    Set.Subset.antisymm connect_to_a (connectedComponentIn_subset _ _)
  refine ⟨⟨(1 / 4, 0), haU⟩, ?_⟩
  rw [hU_eq]
  exact isPreconnected_connectedComponentIn

end OMA.P_mo_369111

theorem OMA.solution : type_of% @OMA.S_mo_369111.main := by
  dsimp only
  intro h
  have hU_open : ∃ O : Set (ℝ × ℝ), IsOpen O ∧ OMA.P_mo_369111.U = OMA.P_mo_369111.Q ∩ O := by
    refine ⟨(Set.Ioo (0 : ℝ) 1 ×ˢ Set.Iio 1) \ OMA.P_mo_369111.slit, ?_, ?_⟩
    · exact (isOpen_Ioo.prod isOpen_Iio).sdiff (isClosed_Icc.prod isClosed_singleton)
    · rw [OMA.P_mo_369111.Q_eq_prod]
      ext ⟨x, y⟩
      simp only [OMA.P_mo_369111.U, Set.mem_sdiff, Set.mem_inter_iff,
        Set.mem_prod, Set.mem_Icc, Set.mem_Ioo, Set.mem_Ico, Set.mem_Iio]
      constructor
      · rintro ⟨⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hs⟩
        exact ⟨⟨⟨hx0.le, hx1.le⟩, ⟨hy0, hy1.le⟩⟩, ⟨⟨⟨hx0, hx1⟩, hy1⟩, hs⟩⟩
      · rintro ⟨⟨_, ⟨hy0, _⟩⟩, ⟨⟨hx, hy1⟩, hs⟩⟩
        exact ⟨⟨hx, ⟨hy0, hy1⟩⟩, hs⟩
  have hU_fr : OMA.P_mo_369111.U ∩ frontier OMA.P_mo_369111.Q =
      Set.Ioo (0 : ℝ) 1 ×ˢ ({0} : Set ℝ) := by
    rw [OMA.P_mo_369111.frontier_Q]
    ext ⟨x, y⟩
    simp only [OMA.P_mo_369111.U, OMA.P_mo_369111.slit, Set.mem_inter_iff, Set.mem_sdiff,
      Set.mem_prod, Set.mem_Ioo, Set.mem_Ico, Set.mem_Icc, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨hx, hy⟩, _⟩, (⟨hx01, _⟩ | ⟨_, hy01⟩)⟩
      · rcases hx01 with rfl | rfl <;> linarith [hx.1, hx.2]
      · rcases hy01 with rfl | rfl
        · exact ⟨hx, rfl⟩
        · linarith [hy.2]
    · rintro ⟨hx, rfl⟩
      refine ⟨⟨⟨hx, ⟨le_rfl, by norm_num⟩⟩, ?_⟩, Or.inr ⟨⟨hx.1.le, hx.2.le⟩, Or.inl rfl⟩⟩
      rintro ⟨_, h0⟩; norm_num at h0
  have hVU : OMA.P_mo_369111.V ⊆ OMA.P_mo_369111.U := by
    rintro ⟨x, y⟩ (h0 | h1)
    · simp only [OMA.P_mo_369111.V₀, Set.mem_prod, Set.mem_Ioo, Set.mem_Ico] at h0
      simp only [OMA.P_mo_369111.U, OMA.P_mo_369111.slit, Set.mem_sdiff, Set.mem_prod,
        Set.mem_Ioo, Set.mem_Ico, Set.mem_Icc, Set.mem_singleton_iff]
      refine ⟨⟨⟨by linarith [h0.1.1], by linarith [h0.1.2]⟩,
        ⟨h0.2.1, by linarith [h0.2.2]⟩⟩, ?_⟩
      rintro ⟨_, hy⟩; linarith [h0.2.2]
    · simp only [OMA.P_mo_369111.V₁, Set.mem_prod, Set.mem_Ioo] at h1
      simp only [OMA.P_mo_369111.U, OMA.P_mo_369111.slit, Set.mem_sdiff, Set.mem_prod,
        Set.mem_Ioo, Set.mem_Ico, Set.mem_Icc, Set.mem_singleton_iff]
      refine ⟨⟨⟨by linarith [h1.1.1], by linarith [h1.1.2]⟩,
        ⟨by linarith [h1.2.1], h1.2.2⟩⟩, ?_⟩
      rintro ⟨_, hy⟩; linarith [h1.2.1]
  have hV_open : ∃ O : Set (ℝ × ℝ), IsOpen O ∧ OMA.P_mo_369111.V = OMA.P_mo_369111.Q ∩ O := by
    refine ⟨(Set.Ioo (1 / 3 : ℝ) (2 / 3) ×ˢ Set.Iio 1) \ (Set.univ ×ˢ {(1 / 2 : ℝ)}), ?_, ?_⟩
    · exact (isOpen_Ioo.prod isOpen_Iio).sdiff (isClosed_univ.prod isClosed_singleton)
    · rw [OMA.P_mo_369111.Q_eq_prod]
      ext ⟨x, y⟩
      simp only [OMA.P_mo_369111.V, OMA.P_mo_369111.V₀, OMA.P_mo_369111.V₁,
        Set.mem_union, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_prod,
        Set.mem_Icc, Set.mem_Ioo, Set.mem_Ico, Set.mem_Iio, Set.mem_univ, true_and,
        Set.mem_singleton_iff]
      constructor
      · rintro (⟨⟨hx1, hx2⟩, ⟨hy0, hy1⟩⟩ | ⟨⟨hx1, hx2⟩, ⟨hy0, hy1⟩⟩)
        · exact ⟨⟨⟨by linarith, by linarith⟩, ⟨hy0, by linarith⟩⟩,
            ⟨⟨⟨hx1, hx2⟩, by linarith⟩, by linarith⟩⟩
        · exact ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, hy1.le⟩⟩,
            ⟨⟨⟨hx1, hx2⟩, hy1⟩, by linarith⟩⟩
      · rintro ⟨⟨_, ⟨hy0, _⟩⟩, ⟨⟨hx, hy1⟩, hyne⟩⟩
        rcases lt_or_gt_of_ne hyne with hlt | hgt
        · left; exact ⟨hx, ⟨hy0, hlt⟩⟩
        · right; exact ⟨hx, ⟨hgt, hy1⟩⟩
  have hV_fr : OMA.P_mo_369111.V ∩ frontier OMA.P_mo_369111.Q =
      Set.Ioo (1 / 3 : ℝ) (2 / 3) ×ˢ ({0} : Set ℝ) := by
    rw [OMA.P_mo_369111.frontier_Q]
    ext ⟨x, y⟩
    simp only [OMA.P_mo_369111.V, OMA.P_mo_369111.V₀, OMA.P_mo_369111.V₁,
      Set.mem_inter_iff, Set.mem_union, Set.mem_prod, Set.mem_Ioo, Set.mem_Ico, Set.mem_Icc,
      Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨(⟨hx, hy⟩ | ⟨hx, hy⟩), (⟨hx01, _⟩ | ⟨_, hy01⟩)⟩
      · rcases hx01 with rfl | rfl <;> linarith [hx.1, hx.2]
      · rcases hy01 with rfl | rfl
        · exact ⟨hx, rfl⟩
        · linarith [hy.2]
      · rcases hx01 with rfl | rfl <;> linarith [hx.1, hx.2]
      · rcases hy01 with rfl | rfl <;> linarith [hy.1, hy.2]
    · rintro ⟨hx, rfl⟩
      exact ⟨Or.inl ⟨hx, ⟨le_rfl, by norm_num⟩⟩,
        Or.inr ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, Or.inl rfl⟩⟩
  have hsep_UV : ((3 / 4 : ℝ), (0 : ℝ)) ∉
      connectedComponentIn (OMA.P_mo_369111.U \ OMA.P_mo_369111.V) ((1 / 4 : ℝ), (0 : ℝ)) := by
    intro hmem
    let halfL : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < 1 / 2}
    let halfR : Set (ℝ × ℝ) := {p : ℝ × ℝ | 1 / 2 < p.1}
    have ha_UV : ((1 / 4 : ℝ), (0 : ℝ)) ∈ OMA.P_mo_369111.U \ OMA.P_mo_369111.V := by
      simp only [Set.mem_sdiff, OMA.P_mo_369111.U, OMA.P_mo_369111.slit, OMA.P_mo_369111.V,
        OMA.P_mo_369111.V₀, OMA.P_mo_369111.V₁, Set.mem_union, Set.mem_prod, Set.mem_Ioo,
        Set.mem_Ico, Set.mem_Icc, Set.mem_singleton_iff]
      refine ⟨⟨⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩,
        fun h => by norm_num at h⟩, fun h => ?_⟩
      rcases h with ⟨⟨h1, _⟩, _⟩ | ⟨⟨h1, _⟩, _⟩ <;> norm_num at h1
    have hsub := connectedComponentIn_subset (OMA.P_mo_369111.U \ OMA.P_mo_369111.V)
      ((1 / 4 : ℝ), (0 : ℝ))
    have ha_in := mem_connectedComponentIn ha_UV
    have hcov : connectedComponentIn (OMA.P_mo_369111.U \ OMA.P_mo_369111.V) ((1 / 4 : ℝ), (0 : ℝ)) ⊆
        halfL ∪ halfR := by
      intro ⟨x, y⟩ hxy
      have hUV := hsub hxy
      by_cases hlt : x < 1 / 2
      · left; exact hlt
      · right
        have hge : 1 / 2 ≤ x := not_lt.mp hlt
        refine lt_of_le_of_ne hge (Ne.symm ?_)
        intro rfl
        simp only [Set.mem_sdiff, OMA.P_mo_369111.U, OMA.P_mo_369111.slit, OMA.P_mo_369111.V,
          OMA.P_mo_369111.V₀, OMA.P_mo_369111.V₁, Set.mem_union, Set.mem_prod, Set.mem_Ioo,
          Set.mem_Ico, Set.mem_Icc, Set.mem_singleton_iff] at hUV
        rcases hUV with ⟨⟨⟨_, hy⟩, hslit⟩, hnotV⟩
        rcases lt_trichotomy y (1 / 2) with h1 | rfl | h2
        · exact hnotV (Or.inl ⟨⟨by norm_num, by norm_num⟩, ⟨hy.1, h1⟩⟩)
        · exact hslit ⟨⟨by norm_num, by norm_num⟩, rfl⟩
        · exact hnotV (Or.inr ⟨⟨by norm_num, by norm_num⟩, ⟨h2, hy.2⟩⟩)
    rcases (isPreconnected_connectedComponentIn (F := OMA.P_mo_369111.U \ OMA.P_mo_369111.V)
        (x := ((1 / 4 : ℝ), (0 : ℝ)))) halfL halfR
        (isOpen_lt continuous_fst continuous_const) (isOpen_lt continuous_const continuous_fst)
        hcov ⟨(1 / 4, 0), ha_in, by dsimp [halfL]; norm_num⟩
        ⟨(3 / 4, 0), hmem, by dsimp [halfR]; norm_num⟩ with ⟨p, _, hp1, hp2⟩
    simp only [halfL, halfR, Set.mem_ofPred_eq] at hp1 hp2
    linarith
  have hcomp_V : connectedComponentIn OMA.P_mo_369111.V ((1 / 2 : ℝ), (0 : ℝ)) =
      OMA.P_mo_369111.V₀ := by
    apply subset_antisymm
    · intro ⟨x, y⟩ hxy
      have hmV : ((1 / 2 : ℝ), (0 : ℝ)) ∈ OMA.P_mo_369111.V := by
        left; simp only [OMA.P_mo_369111.V₀, Set.mem_prod, Set.mem_Ioo, Set.mem_Ico]
        exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
      have hm_in := mem_connectedComponentIn hmV
      have hsub := connectedComponentIn_subset OMA.P_mo_369111.V ((1 / 2 : ℝ), (0 : ℝ))
      by_contra hnotV0
      have hy_gt : 1 / 2 < y := by
        rcases hsub hxy with hv0 | ⟨_, hy⟩
        · exact False.elim (hnotV0 hv0)
        · exact hy.1
      have hcov : connectedComponentIn OMA.P_mo_369111.V ((1 / 2 : ℝ), (0 : ℝ)) ⊆
          {p : ℝ × ℝ | p.2 < 1 / 2} ∪ {p : ℝ × ℝ | 1 / 2 < p.2} := by
        intro ⟨x', y'⟩ hxy'
        rcases hsub hxy' with ⟨_, hy'⟩ | ⟨_, hy'⟩
        · left; exact hy'.2
        · right; exact hy'.1
      rcases (isPreconnected_connectedComponentIn (F := OMA.P_mo_369111.V)
          (x := ((1 / 2 : ℝ), (0 : ℝ)))) {p | p.2 < 1 / 2} {p | 1 / 2 < p.2}
          (isOpen_lt continuous_snd continuous_const) (isOpen_lt continuous_const continuous_snd)
          hcov ⟨(1 / 2, 0), hm_in, by norm_num⟩ ⟨(x, y), hxy, hy_gt⟩ with ⟨p, _, hp1, hp2⟩
      simp only [Set.mem_ofPred_eq] at hp1 hp2
      linarith
    · have hV0_conn : IsPreconnected OMA.P_mo_369111.V₀ :=
        ((convex_Ioo _ _).prod (convex_Ico _ _)).isPreconnected
      refine hV0_conn.subset_connectedComponentIn ?_ Set.subset_union_left
      simp only [OMA.P_mo_369111.V₀, Set.mem_prod, Set.mem_Ioo, Set.mem_Ico]
      exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hbad := h OMA.P_mo_369111.U OMA.P_mo_369111.V
    hU_open OMA.P_mo_369111.connected_U hU_fr hVU hV_open hV_fr hsep_UV
  rw [hcomp_V] at hbad
  exact hbad OMA.P_mo_369111.path_in_U_minus_V₀
