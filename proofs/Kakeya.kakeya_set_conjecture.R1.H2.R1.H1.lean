import OMAReductions.R_Kakeya_kakeya_set_conjecture_R1_H2_R1
import Mathlib

open MeasureTheory Metric
open scoped ENNReal

lemma kak_core {E : Type*} [PseudoMetricSpace E] [Inhabited E] (F : Set E) (s ε : ℝ) (hs : 0 < s) (hε : 0 < ε)
    (h : ∀ (x : ℕ → E) (r : ℕ → ℝ), F ⊆ ⋃ j, Metric.ball (x j) (r j) → (∀ j, 0 < r j ∧ r j ≤ 1) →
        ENNReal.ofReal ε ≤ ∑' j, ENNReal.ofReal (r j) ^ s)
    (x : ℕ → E) (r : ℕ → ℝ) (Z : Set E) (hZ : Z.Countable)
    (hF : F ⊆ Z ∪ ⋃ j, Metric.ball (x j) (r j)) (hr : ∀ j, 0 ≤ r j ∧ r j ≤ 1) :
    ENNReal.ofReal (ε / 2) ≤ ∑' j, ENNReal.ofReal (r j) ^ s := by
  set η : ℝ := min 1 (ε / 4) with hη
  have hη0 : 0 < η := lt_min one_pos (by linarith)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη4 : η ≤ ε / 4 := min_le_right _ _
  set δ : ℕ → ℝ := fun i => (η * (1 / 2) ^ (i + 1)) ^ s⁻¹ with hδ
  have hb0 : ∀ i : ℕ, 0 < η * (1 / 2 : ℝ) ^ (i + 1) := fun i => by positivity
  have hb1 : ∀ i : ℕ, η * (1 / 2 : ℝ) ^ (i + 1) ≤ 1 := fun i => by
    have : (1 / 2 : ℝ) ^ (i + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hδ0 : ∀ i, 0 < δ i := fun i => Real.rpow_pos_of_pos (hb0 i) _
  have hδ1 : ∀ i, δ i ≤ 1 := fun i => Real.rpow_le_one (hb0 i).le (hb1 i) (by positivity)
  have hδs : ∀ i, ENNReal.ofReal (δ i) ^ s = ENNReal.ofReal (η * (1 / 2) ^ (i + 1)) := by
    intro i
    rw [ENNReal.ofReal_rpow_of_nonneg (hδ0 i).le hs.le]
    congr 1
    exact Real.rpow_inv_rpow (hb0 i).le hs.ne'
  have hδsum : ∑' i, ENNReal.ofReal (δ i) ^ s = ENNReal.ofReal η := by
    simp_rw [hδs]
    have : ∀ i : ℕ, ENNReal.ofReal (η * (1 / 2) ^ (i + 1)) = ENNReal.ofReal η * (2⁻¹) ^ (i + 1) := by
      intro i
      rw [ENNReal.ofReal_mul hη0.le, ENNReal.ofReal_pow (by norm_num)]
      congr 2
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    simp_rw [this, ENNReal.tsum_mul_left, pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    rw [ENNReal.one_sub_inv_two, inv_inv]
    rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one]
  -- enumerate Z
  obtain ⟨z, hz⟩ : ∃ z : ℕ → E, Z ⊆ Set.range z := by
    rcases Z.eq_empty_or_nonempty with he | hne
    · exact ⟨fun _ => default, by simp [he]⟩
    · obtain ⟨f, hf⟩ := hZ.exists_eq_range hne
      exact ⟨f, hf.le⟩
  let X : ℕ → E := fun i => if i % 2 = 0 then x (i / 2) else z (i / 2)
  let R : ℕ → ℝ := fun i => if i % 2 = 0 then max (r (i / 2)) (δ (i / 2)) else δ (i / 2)
  have hcov : F ⊆ ⋃ j, Metric.ball (X j) (R j) := by
    intro p hp
    rcases hF hp with hpZ | hpU
    · obtain ⟨k, rfl⟩ := hz hpZ
      refine Set.mem_iUnion.mpr ⟨2 * k + 1, ?_⟩
      have h1 : (2 * k + 1) % 2 = 1 := by omega
      have h2 : (2 * k + 1) / 2 = k := by omega
      simp only [X, R, h1, h2]
      simpa using hδ0 k
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hpU
      refine Set.mem_iUnion.mpr ⟨2 * j, ?_⟩
      have h1 : (2 * j) % 2 = 0 := by omega
      have h2 : (2 * j) / 2 = j := by omega
      simp only [X, R, h1, h2, if_true]
      exact Metric.ball_subset_ball (le_max_left _ _) hj
  have hRpos : ∀ j, 0 < R j ∧ R j ≤ 1 := by
    intro j
    simp only [R]
    split_ifs
    · exact ⟨lt_max_of_lt_right (hδ0 _), max_le (hr _).2 (hδ1 _)⟩
    · exact ⟨hδ0 _, hδ1 _⟩
  have key := h X R hcov hRpos
  rw [← tsum_even_add_odd ENNReal.summable ENNReal.summable] at key
  have hev : ∀ k, ENNReal.ofReal (R (2 * k)) ^ s ≤ ENNReal.ofReal (r k) ^ s + ENNReal.ofReal (δ k) ^ s := by
    intro k
    have h1 : (2 * k) % 2 = 0 := by omega
    have h2 : (2 * k) / 2 = k := by omega
    simp only [R, h1, h2, if_true]
    rw [ENNReal.ofReal_max]
    rcases le_total (ENNReal.ofReal (r k)) (ENNReal.ofReal (δ k)) with hh | hh
    · rw [max_eq_right hh]; exact le_add_self
    · rw [max_eq_left hh]; exact le_self_add
  have hod : ∀ k, ENNReal.ofReal (R (2 * k + 1)) ^ s = ENNReal.ofReal (δ k) ^ s := by
    intro k
    have h1 : (2 * k + 1) % 2 = 1 := by omega
    have h2 : (2 * k + 1) / 2 = k := by omega
    simp only [R, h1, h2]
    simp
  have hle : ENNReal.ofReal ε ≤ (∑' j, ENNReal.ofReal (r j) ^ s) + ENNReal.ofReal (ε / 2) := by
    calc ENNReal.ofReal ε ≤ _ := key
      _ ≤ (∑' k, (ENNReal.ofReal (r k) ^ s + ENNReal.ofReal (δ k) ^ s)) + ∑' k, ENNReal.ofReal (δ k) ^ s := by
          exact add_le_add (ENNReal.tsum_le_tsum hev) (ENNReal.tsum_le_tsum fun k => (hod k).le)
      _ = (∑' j, ENNReal.ofReal (r j) ^ s) + (ENNReal.ofReal η + ENNReal.ofReal η) := by
          rw [ENNReal.tsum_add, hδsum, add_assoc]
      _ ≤ (∑' j, ENNReal.ofReal (r j) ^ s) + ENNReal.ofReal (ε / 2) := by
          gcongr
          rw [← ENNReal.ofReal_add hη0.le hη0.le]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  have hsplit : ENNReal.ofReal ε = ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
  rw [hsplit, add_comm (∑' j, _)] at hle
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hle

theorem OMA.solution : OMA.R_Kakeya_kakeya_set_conjecture_R1_H2_R1.H1 := by
  intro h n hn F hF s hs hsn
  obtain ⟨ε, hε, hcov⟩ := h hn F hF s hs hsn
  refine ⟨ENNReal.ofReal (ε / 2), ENNReal.ofReal_pos.mpr (by linarith), ?_⟩
  intro x r Z hZ hFZ hr
  exact kak_core F s ε hs hε hcov x r Z hZ hFZ hr
