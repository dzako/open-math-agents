import OMAReductions.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Step wp-unique-games-conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction wp-unique-games-conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @ryanchard

open OMA.S_wp_unique_games_conjecture in
theorem OMA.solution : OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_wp_unique_games_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1
  intro h
  intro Mat mb frac trans ε δ hε _hε2 hδ _hδ2
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε + 1 / δ)
  have h1e : 0 ≤ 1 / ε := by positivity
  have h1d : 0 ≤ 1 / δ := by positivity
  have hm3 : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  have hmε : 1 / ((m : ℝ) + 3) ≤ ε := by
    rw [one_div_le hm3 hε]
    linarith
  have hmδ : 1 / ((m : ℝ) + 3) ≤ δ := by
    rw [one_div_le hm3 hδ]
    linarith
  obtain ⟨r, hr⟩ := h m
  refine ⟨1 / ((r : ℚ) + 1), by positivity, ?_⟩
  intro q s _hq hs c
  have hq' : q = 2 ^ s := by
    have := Fintype.card_congr c
    simpa using this
  subst hq'
  obtain ⟨k, g, hg, hz⟩ := hr s hs c
  refine ⟨k, g, hg, fun z => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · obtain ⟨a, ha⟩ := ha
    have hd : (((1 / ((r : ℚ) + 1)) : ℚ) : ℝ) = 1 / ((r : ℝ) + 1) := by push_cast; ring
    rw [hd] at ha
    obtain ⟨b, hb⟩ := (hz z).1 ⟨a, ha⟩
    exact ⟨b, by linarith⟩
  · intro a
    exact le_trans ((hz z).2 ha a) hmε
