import OMAStatements.S_arxiv_2209_07352
import Mathlib

open scoped ContDiff

namespace OMA.P_arxiv_2209_07352

open Set Filter Topology

theorem sing_deriv (f : ℝ → ℝ) (c x : ℝ) : HasDerivWithinAt f c {x} x := by
  rw [hasDerivWithinAt_iff_isLittleO, nhdsWithin_singleton, Asymptotics.isLittleO_pure]
  simp

theorem upper_pt (I : Set ℝ) (a z : ℝ) (ha : a ∈ I) (hz : z ∈ I) :
    ∃ d ∈ I, a ≤ d ∧ z ≤ d ∧ ∃ hi, z < hi ∧ ∀ x ∈ I, x < hi → x ≤ d := by
  by_cases h : ∃ y ∈ I, z < y
  · obtain ⟨y, hy, hzy⟩ := h
    refine ⟨max y a, ?_, le_max_right _ _, (hzy.le.trans (le_max_left _ _)), y, hzy,
      fun x _ hx => hx.le.trans (le_max_left _ _)⟩
    rcases le_total y a with h1 | h1
    · rw [max_eq_right h1]; exact ha
    · rw [max_eq_left h1]; exact hy
  · simp only [not_exists, not_and, not_lt] at h
    refine ⟨max z a, ?_, le_max_right _ _, le_max_left _ _, z + 1, by linarith,
      fun x hx _ => (h x hx).trans (le_max_left _ _)⟩
    rcases le_total z a with h1 | h1
    · rw [max_eq_right h1]; exact ha
    · rw [max_eq_left h1]; exact hz

theorem lower_pt (I : Set ℝ) (a z : ℝ) (ha : a ∈ I) (hz : z ∈ I) :
    ∃ c ∈ I, c ≤ a ∧ c ≤ z ∧ ∃ lo, lo < z ∧ ∀ x ∈ I, lo < x → c ≤ x := by
  by_cases h : ∃ y ∈ I, y < z
  · obtain ⟨y, hy, hzy⟩ := h
    refine ⟨min y a, ?_, min_le_right _ _, ((min_le_left _ _).trans hzy.le), y, hzy,
      fun x _ hx => (min_le_left _ _).trans hx.le⟩
    rcases le_total y a with h1 | h1
    · rw [min_eq_left h1]; exact hy
    · rw [min_eq_right h1]; exact ha
  · simp only [not_exists, not_and, not_lt] at h
    refine ⟨min z a, ?_, min_le_right _ _, min_le_left _ _, z - 1, by linarith,
      fun x hx _ => (min_le_left _ _).trans (h x hx)⟩
    rcases le_total z a with h1 | h1
    · rw [min_eq_left h1]; exact hz
    · rw [min_eq_right h1]; exact ha

theorem local_box (I : Set ℝ) (hI : I.OrdConnected) (a z : ℝ) (ha : a ∈ I) (hz : z ∈ I) :
    ∃ c d, Icc c d ⊆ I ∧ a ∈ Icc c d ∧ z ∈ Icc c d ∧ Icc c d ∈ 𝓝[I] z := by
  obtain ⟨d, hd, had, hzd, hi, hzhi, hhi⟩ := upper_pt I a z ha hz
  obtain ⟨c, hc, hca, hcz, lo, hlo, hlo'⟩ := lower_pt I a z ha hz
  refine ⟨c, d, hI.out hc hd, ⟨hca, had⟩, ⟨hcz, hzd⟩, ?_⟩
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  exact ⟨Ioo lo hi, Ioo_mem_nhds hlo hzhi, fun x hx => ⟨hlo' x hx.2 hx.1.1, hhi x hx.2 hx.1.2⟩⟩

theorem prim_deriv (I : Set ℝ) (hI : I.OrdConnected) (g : ℝ → ℝ) (hg : ContinuousOn g I)
    (a : ℝ) (ha : a ∈ I) (z : ℝ) (hz : z ∈ I) :
    HasDerivWithinAt (fun u => ∫ t in a..u, g t) (g z) I z := by
  obtain ⟨c, d, hsub, hac, hzc, hnhds⟩ := local_box I hI a z ha hz
  have : Fact (z ∈ Icc c d) := ⟨hzc⟩
  have hgc : ContinuousOn g (Icc c d) := hg.mono hsub
  have hint : IntervalIntegrable g MeasureTheory.volume a z := by
    apply ContinuousOn.intervalIntegrable
    apply hgc.mono
    exact uIcc_subset_Icc hac hzc
  have h := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc c d) (t := Icc c d) hint
    (hgc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc z) (hgc z hzc)
  exact h.mono_of_mem_nhdsWithin hnhds

theorem main_nontriv (B : ℕ) (I : Set ℝ) (hI : I.OrdConnected) (h0 : (0 : ℝ) ∉ I)
    (V : ℝ → ℝ) (hV : ContDiffOn ℝ ∞ V I) (hnt : I.Nontrivial) :
    ∃ U : ℝ → ℝ, ContDiffOn ℝ ∞ U I ∧
      ∀ z ∈ I, HasDerivWithinAt (fun x => U x * x ^ (B + 1)) (V z * z ^ B) I z := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hnt
  have hU : UniqueDiffOn ℝ I := by
    apply uniqueDiffOn_convex hI.convex
    rcases lt_or_gt_of_ne hpq with h | h
    · exact ⟨(p + q) / 2, interior_mono (hI.out hp hq)
        (by rw [interior_Icc]; constructor <;> linarith)⟩
    · exact ⟨(p + q) / 2, interior_mono (hI.out hq hp)
        (by rw [interior_Icc]; constructor <;> linarith)⟩
  set g : ℝ → ℝ := fun t => V t * t ^ B with hgdef
  have hg : ContDiffOn ℝ ∞ g I := hV.mul (contDiffOn_id.pow B)
  set W : ℝ → ℝ := fun u => ∫ t in p..u, g t with hWdef
  have hW : ∀ z ∈ I, HasDerivWithinAt W (g z) I z :=
    fun z hz => prim_deriv I hI g hg.continuousOn p hp z hz
  have hWs : ContDiffOn ℝ ∞ W I := by
    rw [contDiffOn_infty_iff_derivWithin hU]
    refine ⟨fun z hz => (hW z hz).differentiableWithinAt, ?_⟩
    exact hg.congr (fun z hz => (hW z hz).derivWithin (hU z hz))
  have hne : ∀ x ∈ I, x ^ (B + 1) ≠ 0 := by
    intro x hx
    apply pow_ne_zero
    rintro rfl
    exact h0 hx
  refine ⟨fun x => W x / x ^ (B + 1), ?_, ?_⟩
  · exact hWs.div (contDiffOn_id.pow (B + 1)) hne
  · intro z hz
    apply (hW z hz).congr_of_mem _ hz
    intro x hx
    simp only
    rw [div_mul_cancel₀ _ (hne x hx)]

theorem solution_main : type_of% @OMA.S_arxiv_2209_07352.main := by
  intro B I hI h0 V hV
  rcases I.subsingleton_or_nontrivial with hs | hnt
  · refine ⟨fun _ => 0, contDiffOn_const, ?_⟩
    intro z hz
    apply (sing_deriv _ _ z).mono
    intro x hx
    exact hs hx hz
  · exact main_nontriv B I hI h0 V hV hnt

end OMA.P_arxiv_2209_07352

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_07352.main :=
  OMA.P_arxiv_2209_07352.solution_main
