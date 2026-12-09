import OMAStatements.S_arxiv_2001_00904
import Mathlib

namespace OMA.P_arxiv_2001_00904

open Set Topology Filter

def Sg (γ : ℝ → ℝ) : Set ℝ := {x ∈ Ico (0 : ℝ) 1 | 0 < γ x}

lemma loc (γ : ℝ → ℝ) (hγ : ∀ x ∈ Ico (0 : ℝ) 1, ContinuousWithinAt γ (Ici x) x) (x : ℝ)
    (hx : x ∈ Sg γ) : ∃ δ > 0, Ico x (x + δ) ⊆ Sg γ := by
  have hev : ∀ᶠ y in 𝓝[≥] x, 0 < γ y := (hγ x hx.1).eventually (lt_mem_nhds hx.2)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1 hev
  have hu' : x < u := hu
  have hx1 : x < 1 := hx.1.2
  refine ⟨min (u - x) (1 - x), lt_min (by linarith) (by linarith), fun y hy => ?_⟩
  have h1 := min_le_left (u - x) (1 - x)
  have h2 := min_le_right (u - x) (1 - x)
  have hy1 : x ≤ y := hy.1
  have hy2 : y < x + min (u - x) (1 - x) := hy.2
  refine ⟨⟨le_trans hx.1.1 hy1, by linarith⟩, hsub ⟨hy1, by linarith⟩⟩

lemma comp_loc (γ : ℝ → ℝ) (hγ : ∀ x ∈ Ico (0 : ℝ) 1, ContinuousWithinAt γ (Ici x) x) (x : ℝ)
    (hx : x ∈ Sg γ) : ∃ δ > 0, Ico x (x + δ) ⊆ connectedComponentIn (Sg γ) x := by
  obtain ⟨δ, hδ, hsub⟩ := loc γ hγ x hx
  exact ⟨δ, hδ, isPreconnected_Ico.subset_connectedComponentIn
    (left_mem_Ico.2 (by linarith)) hsub⟩

lemma shape (γ : ℝ → ℝ) (hγ : ∀ x ∈ Ico (0 : ℝ) 1, ContinuousWithinAt γ (Ici x) x) (y : ℝ)
    (hy : y ∈ Sg γ) : ∃ a b : ℝ, a < b ∧
      (connectedComponentIn (Sg γ) y = Ioo a b ∨ connectedComponentIn (Sg γ) y = Ico a b) := by
  set C := connectedComponentIn (Sg γ) y with hCdef
  have hCS : C ⊆ Sg γ := connectedComponentIn_subset _ _
  have hyC : y ∈ C := mem_connectedComponentIn hy
  have hoc : C.OrdConnected := isPreconnected_connectedComponentIn.ordConnected
  have hbdd : BddAbove C := ⟨1, fun z hz => (hCS hz).1.2.le⟩
  have hbddb : BddBelow C := ⟨0, fun z hz => (hCS hz).1.1⟩
  have hne : C.Nonempty := ⟨y, hyC⟩
  have hbC : sSup C ∉ C := by
    intro hb
    obtain ⟨δ, hδ, hsub⟩ := comp_loc γ hγ _ (hCS hb)
    have heq : connectedComponentIn (Sg γ) (sSup C) = C := (connectedComponentIn_eq hb).symm
    rw [heq] at hsub
    have hm : sSup C + δ / 2 ∈ C := hsub ⟨by linarith, by linarith⟩
    have := le_csSup hbdd hm
    linarith
  have hin : ∀ z ∈ C, sInf C ≤ z ∧ z < sSup C := fun z hz =>
    ⟨csInf_le hbddb hz, lt_of_le_of_ne (le_csSup hbdd hz) (fun h => hbC (h ▸ hz))⟩
  have hmid : ∀ z, sInf C < z → z < sSup C → z ∈ C := by
    intro z h1 h2
    obtain ⟨c, hc, hcz⟩ := exists_lt_of_csInf_lt hne h1
    obtain ⟨d, hd, hzd⟩ := exists_lt_of_lt_csSup hne h2
    exact hoc.out hc hd ⟨hcz.le, hzd.le⟩
  refine ⟨sInf C, sSup C, lt_of_le_of_lt (hin y hyC).1 (hin y hyC).2, ?_⟩
  by_cases ha : sInf C ∈ C
  · right
    ext z
    constructor
    · intro hz
      exact hin z hz
    · rintro ⟨h1, h2⟩
      rcases h1.lt_or_eq with h1 | h1
      · exact hmid z h1 h2
      · rw [← h1]; exact ha
  · left
    ext z
    constructor
    · intro hz
      refine ⟨lt_of_le_of_ne (hin z hz).1 ?_, (hin z hz).2⟩
      intro h
      rw [h] at ha
      exact ha hz
    · rintro ⟨h1, h2⟩
      exact hmid z h1 h2

open Classical in
noncomputable def pick (T : Set ℝ) : ℝ :=
  if h : ∃ q : ℚ, (q : ℝ) ∈ T then ((Classical.choose h : ℚ) : ℝ) else 0

lemma pick_rat (T : Set ℝ) : pick T ∈ range ((↑) : ℚ → ℝ) := by
  unfold pick
  split_ifs
  · exact ⟨_, rfl⟩
  · exact ⟨0, by simp⟩

lemma pick_mem (γ : ℝ → ℝ) (hγ : ∀ x ∈ Ico (0 : ℝ) 1, ContinuousWithinAt γ (Ici x) x) (x : ℝ)
    (hx : x ∈ Sg γ) : pick (connectedComponentIn (Sg γ) x) ∈ connectedComponentIn (Sg γ) x := by
  obtain ⟨δ, hδ, hsub⟩ := comp_loc γ hγ x hx
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + δ by linarith)
  have h : ∃ q : ℚ, (q : ℝ) ∈ connectedComponentIn (Sg γ) x := ⟨q, hsub ⟨hq1.le, hq2⟩⟩
  unfold pick
  rw [dif_pos h]
  exact Classical.choose_spec h

end OMA.P_arxiv_2001_00904

open Set OMA.P_arxiv_2001_00904 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2001_00904.main := by
  intro γ hγ
  have hAc : ((fun x => pick (connectedComponentIn (Sg γ) x)) '' Sg γ).Countable :=
    (countable_range ((↑) : ℚ → ℝ)).mono (by rintro _ ⟨x, _, rfl⟩; exact pick_rat _)
  refine ⟨(fun x => pick (connectedComponentIn (Sg γ) x)) '' Sg γ, hAc.to_subtype,
    fun i => connectedComponentIn (Sg γ) (i : ℝ), ?_, ?_, ?_⟩
  · rintro ⟨_, x, hx, rfl⟩ ⟨_, x', hx', rfl⟩ hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    apply hij
    apply Subtype.ext
    show pick (connectedComponentIn (Sg γ) x) = pick (connectedComponentIn (Sg γ) x')
    have e : connectedComponentIn (Sg γ) x = connectedComponentIn (Sg γ) x' := by
      have a1 := connectedComponentIn_eq (pick_mem γ hγ x hx)
      have a2 := connectedComponentIn_eq (pick_mem γ hγ x' hx')
      rw [a1, a2, connectedComponentIn_eq hzi, connectedComponentIn_eq hzj]
    rw [e]
  · rintro ⟨_, x, hx, rfl⟩
    exact shape γ hγ _ (connectedComponentIn_subset _ _ (pick_mem γ hγ x hx))
  · apply Subset.antisymm
    · intro x hx
      have hxS : x ∈ Sg γ := hx
      refine mem_iUnion.2 ⟨⟨pick (connectedComponentIn (Sg γ) x), x, hxS, rfl⟩, ?_⟩
      show x ∈ connectedComponentIn (Sg γ) (pick (connectedComponentIn (Sg γ) x))
      rw [← connectedComponentIn_eq (pick_mem γ hγ x hxS)]
      exact mem_connectedComponentIn hxS
    · exact iUnion_subset fun i => connectedComponentIn_subset _ _
