import OMAStatements.S_arxiv_2008_08510
import Mathlib

namespace OMA.P_arxiv_2008_08510

theorem local_sign (f : ℝ → ℝ) (c d : ℝ) (h : HasDerivAt f d c) (hd : d < 0) (hc : f c = 0) :
    ∃ ε > 0, ∀ y, |y - c| < ε → (c < y → f y < 0) ∧ (y < c → 0 < f y) := by
  have ht := h.tendsto_slope
  have hev : ∀ᶠ y in nhdsWithin c {c}ᶜ, slope f c y < 0 := ht.eventually (gt_mem_nhds hd)
  rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨ε, hε, hsub⟩
  refine ⟨ε, hε, fun y hy => ?_⟩
  have hne : ∀ (hy2 : y ≠ c), slope f c y < 0 := fun hy2 =>
    hsub ⟨by rw [Metric.mem_ball, Real.dist_eq]; exact hy, hy2⟩
  constructor
  · intro hcy
    have := hne (ne_of_gt hcy)
    rw [slope_def_field, hc, sub_zero] at this
    exact (div_neg_iff.mp this).elim (fun h1 => absurd h1.2 (by linarith)) (fun h1 => h1.1)
  · intro hyc
    have := hne (ne_of_lt hyc)
    rw [slope_def_field, hc, sub_zero] at this
    exact (div_neg_iff.mp this).elim (fun h1 => h1.1) (fun h1 => absurd h1.2 (by linarith))

theorem no_two (b : ℝ) (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Set.Ioo 0 b))
    (hroot : ∀ x ∈ Set.Ioo 0 b, f x = 0 → deriv f x < 0)
    (x1 x2 : ℝ) (h1 : x1 ∈ Set.Ioo 0 b) (h2 : x2 ∈ Set.Ioo 0 b) (f1 : f x1 = 0) (f2 : f x2 = 0)
    (hlt : x1 < x2) : False := by
  have hdiff : ∀ x ∈ Set.Ioo 0 b, DifferentiableAt ℝ f x := fun x hx =>
    (hf.differentiableOn one_ne_zero x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)
  have hcont : ContinuousOn f (Set.Ioo 0 b) := hf.continuousOn
  obtain ⟨ε, hε, hs⟩ := local_sign f x1 (deriv f x1) (hdiff x1 h1).hasDerivAt (hroot x1 h1 f1) f1
  set y := min (x1 + ε / 2) ((x1 + x2) / 2) with hy
  have hy1 : x1 < y := lt_min (by linarith) (by linarith)
  have hy2 : y < x2 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hy3 : y ≤ x1 + ε / 2 := min_le_left _ _
  have fy : f y < 0 := (hs y (by rw [abs_lt]; constructor <;> linarith)).1 hy1
  have hsubI : Set.Icc y x2 ⊆ Set.Ioo 0 b := fun z hz =>
    ⟨by linarith [h1.1, hz.1], by linarith [h2.2, hz.2]⟩
  set T := Set.Icc y x2 ∩ f ⁻¹' {0} with hT
  have hTc : IsClosed T :=
    (hcont.mono hsubI).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hTne : T.Nonempty := ⟨x2, ⟨⟨hy2.le, le_rfl⟩, f2⟩⟩
  have hTb : BddBelow T := ⟨y, fun z hz => hz.1.1⟩
  have hcT : sInf T ∈ T := hTc.csInf_mem hTne hTb
  set c := sInf T with hc
  have hcy : y < c := by
    rcases eq_or_lt_of_le hcT.1.1 with h | h
    · exfalso
      have : f c = 0 := hcT.2
      rw [← h] at this
      linarith
    · exact h
  have hneg : ∀ z, y ≤ z → z < c → f z < 0 := by
    intro z hyz hzc
    by_contra hcon0
    have hcon : 0 ≤ f z := not_lt.mp hcon0
    have hivt := intermediate_value_Icc hyz (hcont.mono (fun w hw => hsubI ⟨hw.1, by linarith [hw.2, hcT.1.2]⟩))
    obtain ⟨w, hw, fw⟩ := hivt ⟨fy.le, hcon⟩
    have hwT : w ∈ T := ⟨⟨hw.1, by linarith [hw.2, hcT.1.2]⟩, fw⟩
    have : c ≤ w := csInf_le hTb hwT
    linarith [hw.2]
  have hcI : c ∈ Set.Ioo 0 b := hsubI hcT.1
  have fc : f c = 0 := hcT.2
  obtain ⟨ε2, hε2, hs2⟩ := local_sign f c (deriv f c) (hdiff c hcI).hasDerivAt (hroot c hcI fc) fc
  set z := max y (c - ε2 / 2) with hz
  have hz1 : y ≤ z := le_max_left _ _
  have hz2 : z < c := max_lt hcy (by linarith)
  have hz3 : c - ε2 / 2 ≤ z := le_max_right _ _
  have := (hs2 z (by rw [abs_lt]; constructor <;> linarith)).2 hz2
  linarith [hneg z hz1 hz2]

theorem solution_main : type_of% @OMA.S_arxiv_2008_08510.main := by
  intro b f hf _ _ hex hroot
  obtain ⟨x, hx, fx⟩ := hex
  refine ⟨x, ⟨hx, fx⟩, fun y ⟨hy, fy⟩ => ?_⟩
  rcases lt_trichotomy y x with h | h | h
  · exact (no_two b f hf hroot y x hy hx fy fx h).elim
  · exact h
  · exact (no_two b f hf hroot x y hx hy fx fy h).elim

end OMA.P_arxiv_2008_08510

theorem OMA.solution : type_of% @OMA.S_arxiv_2008_08510.main :=
  OMA.P_arxiv_2008_08510.solution_main
