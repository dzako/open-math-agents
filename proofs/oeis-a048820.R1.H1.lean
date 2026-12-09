import OMAReductions.R_oeis_a048820_R1

/-! Existence of a fixed point of Minkowski's question mark function in `(5/12, 3/7)` via IVT. -/

namespace OMA.P_oeis_a048820_R1_H1

open Set OMA.S_oeis_a048820

private lemma val_half {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) : f (1 / 2) = 1 / 2 := by
  have h := hf.2.2.2.2 1 ⟨by norm_num, le_rfl⟩
  rw [hf.2.2.1] at h
  norm_num at h
  exact h

private lemma val_third {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) : f (1 / 3) = 1 / 4 := by
  have h := hf.2.2.2.2 (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [val_half hf] at h
  norm_num at h
  exact h

private lemma val_two_thirds {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) : f (2 / 3) = 3 / 4 := by
  have h := hf.2.2.2.1 (1 / 3) ⟨by norm_num, by norm_num⟩
  rw [val_third hf] at h
  norm_num at h
  exact h

private lemma val_two_fifths {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) : f (2 / 5) = 3 / 8 := by
  have h := hf.2.2.2.2 (2 / 3) ⟨by norm_num, by norm_num⟩
  rw [val_two_thirds hf] at h
  norm_num at h
  exact h

private lemma val_two_sevenths {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) : f (2 / 7) = 3 / 16 := by
  have h := hf.2.2.2.2 (2 / 5) ⟨by norm_num, by norm_num⟩
  rw [val_two_fifths hf] at h
  norm_num at h
  exact h

private lemma val_five_sevenths {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) : f (5 / 7) = 13 / 16 := by
  have h := hf.2.2.2.1 (2 / 7) ⟨by norm_num, by norm_num⟩
  rw [val_two_sevenths hf] at h
  norm_num at h
  exact h

private lemma val_five_twelfths {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) : f (5 / 12) = 13 / 32 := by
  have h := hf.2.2.2.2 (5 / 7) ⟨by norm_num, by norm_num⟩
  rw [val_five_sevenths hf] at h
  norm_num at h
  exact h

private lemma val_quarter {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) : f (1 / 4) = 1 / 8 := by
  have h := hf.2.2.2.2 (1 / 3) ⟨by norm_num, by norm_num⟩
  rw [val_third hf] at h
  norm_num at h
  exact h

private lemma val_three_quarters {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) : f (3 / 4) = 7 / 8 := by
  have h := hf.2.2.2.1 (1 / 4) ⟨by norm_num, by norm_num⟩
  rw [val_quarter hf] at h
  norm_num at h
  exact h

private lemma val_three_sevenths {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) : f (3 / 7) = 7 / 16 := by
  have h := hf.2.2.2.2 (3 / 4) ⟨by norm_num, by norm_num⟩
  rw [val_three_quarters hf] at h
  norm_num at h
  exact h

end OMA.P_oeis_a048820_R1_H1

theorem OMA.solution : OMA.R_oeis_a048820_R1.H1 := by
  intro f hf
  have hsub : Set.Icc (5 / 12 : ℝ) (3 / 7) ⊆ Set.Icc 0 1 := fun x hx =>
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcont : ContinuousOn (fun x : ℝ => f x - x) (Set.Icc (5 / 12 : ℝ) (3 / 7)) :=
    (hf.1.mono hsub).sub continuousOn_id
  have hleft : (fun x : ℝ => f x - x) (5 / 12) < 0 := by
    dsimp only
    rw [OMA.P_oeis_a048820_R1_H1.val_five_twelfths hf]
    norm_num
  have hright : 0 < (fun x : ℝ => f x - x) (3 / 7) := by
    dsimp only
    rw [OMA.P_oeis_a048820_R1_H1.val_three_sevenths hf]
    norm_num
  have h0 : (0 : ℝ) ∈ Set.Ioo ((fun x : ℝ => f x - x) (5 / 12)) ((fun x : ℝ => f x - x) (3 / 7)) :=
    ⟨hleft, hright⟩
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo (by norm_num : (5 / 12 : ℝ) ≤ 3 / 7) hcont h0
  exact ⟨x, hx, sub_eq_zero.mp hfx⟩
