import OMAStatements.S_mo_163062

open OMA.S_mo_163062

namespace OMA.P_mo_163062

lemma quad_Icc_iff {a c d : ℝ} (hc : 0 ≤ c) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a - d * t + c * t ^ 2) ↔
    (0 ≤ a ∧ d ≤ a + c ∧ (0 < d → d < 2 * c → d ^ 2 ≤ 4 * c * a)) := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · have h0 := h 0 ⟨le_rfl, zero_le_one⟩
      linarith
    · have h1 := h 1 ⟨zero_le_one, le_rfl⟩
      linarith
    · intro hd0 hd2c
      have hc0 : 0 < c := by linarith
      have ht0 : 0 ≤ d / (2 * c) := div_nonneg (le_of_lt hd0) (by positivity)
      have ht1 : d / (2 * c) ≤ 1 := (div_le_one (by positivity)).mpr (le_of_lt hd2c)
      have ht := h (d / (2 * c)) ⟨ht0, ht1⟩
      have hmul : 0 ≤ (4 * c) * (a - d * (d / (2 * c)) + c * (d / (2 * c)) ^ 2) :=
        mul_nonneg (by positivity) ht
      have heq : (4 * c) * (a - d * (d / (2 * c)) + c * (d / (2 * c)) ^ 2) = 4 * c * a - d ^ 2 := by
        field_simp
        ring
      linarith
  · rintro ⟨ha, hac, hdisc⟩ t ⟨ht0, ht1⟩
    rcases eq_or_lt_of_le hc with rfl | hc0
    · nlinarith
    · by_cases hd0 : d ≤ 0
      · nlinarith
      · push_neg at hd0
        by_cases hd2c : d < 2 * c
        · have hsq := hdisc hd0 hd2c
          have hid : (4 * c) * (a - d * t + c * t ^ 2) =
              (2 * c * t - d) ^ 2 + (4 * c * a - d ^ 2) := by ring
          have hnonneg : 0 ≤ (4 * c) * (a - d * t + c * t ^ 2) := by
            rw [hid]
            nlinarith [sq_nonneg (2 * c * t - d)]
          nlinarith
        · push_neg at hd2c
          have hid : a - d * t + c * t ^ 2 = (a - d + c) + (1 - t) * (d - c * (1 + t)) := by
            ring
          rw [hid]
          have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
          have h2 : 0 ≤ d - c * (1 + t) := by nlinarith
          nlinarith

lemma ray_eval (a : ℝ) (b : ℝ × ℝ) (q₁₁ q₁₂ q₂₂ : ℝ) (v : ℝ × ℝ) {t : ℝ} (ht : 0 ≤ t) :
    a + linearTerm b (t • v) + quadraticTerm q₁₁ q₁₂ q₂₂ (t • v) -
        Real.sqrt (squaredLength (t • v)) =
      a - (Real.sqrt (squaredLength v) - linearTerm b v) * t +
        quadraticTerm q₁₁ q₁₂ q₂₂ v * t ^ 2 := by
  have hsmul : t • v = (t * v.1, t * v.2) := rfl
  rw [hsmul]
  have hlin : linearTerm b (t * v.1, t * v.2) = t * linearTerm b v := by
    simp only [linearTerm]
    ring
  have hquad : quadraticTerm q₁₁ q₁₂ q₂₂ (t * v.1, t * v.2) =
      t ^ 2 * quadraticTerm q₁₁ q₁₂ q₂₂ v := by
    simp only [quadraticTerm]
    ring
  have hsq : squaredLength (t * v.1, t * v.2) = t ^ 2 * squaredLength v := by
    simp only [squaredLength]
    ring
  have hsqrt : Real.sqrt (squaredLength (t * v.1, t * v.2)) =
      t * Real.sqrt (squaredLength v) := by
    rw [hsq, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  rw [hlin, hquad, hsqrt]
  ring

theorem main :
    ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (p q : ι → ℝ × ℝ)
      (a : ℝ) (b : ℝ × ℝ) (q₁₁ q₁₂ q₂₂ : ℝ),
      let Q := quadraticTerm q₁₁ q₁₂ q₂₂
      (∀ v, 0 ≤ Q v) →
      let C : Set (ℝ × ℝ) := {x | ∃ (i : ι) (u t : ℝ), u ∈ Set.Icc (0 : ℝ) 1 ∧
        t ∈ Set.Icc (0 : ℝ) 1 ∧ x = t • edgePoint (p i) (q i) u}
      (∀ x ∈ C, 0 ≤ a + linearTerm b x + Q x - Real.sqrt (squaredLength x)) ↔
      (0 ≤ a ∧ ∀ i u, u ∈ Set.Icc (0 : ℝ) 1 →
        let v := edgePoint (p i) (q i) u
        let s := Real.sqrt (squaredLength v)
        let d := s - linearTerm b v
        d ≤ a + Q v ∧ (0 < d → d < 2 * Q v → d ^ 2 ≤ 4 * Q v * a)) := by
  intro ι _ hne p q a b q₁₁ q₁₂ q₂₂ Q hQ C
  constructor
  · intro h
    have ha : 0 ≤ a := by
      obtain ⟨i₀⟩ := hne
      have hmem : (0 : ℝ) • edgePoint (p i₀) (q i₀) 0 ∈ C :=
        ⟨i₀, 0, 0, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, rfl⟩
      have h0 := h _ hmem
      rw [ray_eval a b q₁₁ q₁₂ q₂₂ (edgePoint (p i₀) (q i₀) 0) le_rfl] at h0
      linarith
    refine ⟨ha, ?_⟩
    intro i u hu
    dsimp only
    set v := edgePoint (p i) (q i) u
    set s := Real.sqrt (squaredLength v)
    set d := s - linearTerm b v
    have hray : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ a - d * t + Q v * t ^ 2 := by
      intro t ht
      have hmem : t • v ∈ C := ⟨i, u, t, hu, ht, rfl⟩
      have ht0 := h _ hmem
      rwa [ray_eval a b q₁₁ q₁₂ q₂₂ v ht.1] at ht0
    exact ((quad_Icc_iff (hQ v)).mp hray).2
  · rintro ⟨ha, hedge⟩ x ⟨i, u, t, hu, ht, rfl⟩
    set v := edgePoint (p i) (q i) u
    set s := Real.sqrt (squaredLength v)
    set d := s - linearTerm b v
    have hv := hedge i u hu
    have hquad := (quad_Icc_iff (hQ v)).mpr ⟨ha, hv.1, hv.2⟩ t ht
    rw [ray_eval a b q₁₁ q₁₂ q₂₂ v ht.1]
    exact hquad

end OMA.P_mo_163062

theorem OMA.solution : type_of% @OMA.S_mo_163062.main :=
  OMA.P_mo_163062.main
