import OMAStatements.S_arxiv_1909_00689
import Mathlib

open Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00689.main) := by
  rintro ⟨V, B, _, _, _, _, D, X, Y, Z, p, q, r, hfin, -, hproj, hrange, hYZ, -, -, ⟨C, hC⟩,
    -, hZ, hcomm⟩
  obtain ⟨u0, hu0⟩ : ∃ u0, D.trace u0 ≠ 0 := by
    by_contra h
    push_neg at h
    exact D.nonzeroTrace (LinearMap.ext h)
  set b := D.trace u0 with hb
  have key : ∀ n, r n b = 0 := by
    intro n
    have memX : ∀ x : D.domain, ∃ w ∈ X n, (w : V) = p n x ∧ D.trace w = r n (D.trace x) := by
      intro x
      obtain ⟨v, hv1, -, hv3⟩ := hcomm n x
      have hm : p n x ∈ LinearMap.range (p n).toLinearMap := ⟨x, rfl⟩
      rw [hrange n] at hm
      obtain ⟨w, hw, hw'⟩ := Submodule.mem_map.1 hm
      have hvw : v = w := Subtype.ext (by rw [hv1]; exact hw'.symm)
      exact ⟨v, hvw ▸ hw, hv1, hv3⟩
    have : FiniteDimensional ℂ (X n) := hfin n
    let L : X n →L[ℂ] B := LinearMap.toContinuousLinearMap (D.trace.comp (X n).subtype)
    obtain ⟨w0, hw0X, hw0, hw0t⟩ := memX u0
    by_contra hne
    have hδ : 0 < ‖r n b‖ := norm_pos_iff.2 hne
    set K := ‖L‖ with hK
    set P := ‖p n‖ with hP
    have hK0 : 0 ≤ K := by rw [hK]; positivity
    have hP0 : 0 ≤ P := by rw [hP]; positivity
    set η := ‖r n b‖ / ((K + 1) * (P + 1)) with hη
    have hη0 : 0 < η := div_pos hδ (by positivity)
    obtain ⟨x, hxk, ⟨k, hk, rfl⟩⟩ := Metric.dense_iff.1 D.denseZeroTrace (u0 : V) η hη0
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hxk
    have hk0 : D.trace k = 0 := hk
    obtain ⟨wk, hwkX, hwk, hwkt⟩ := memX k
    rw [hk0, map_zero] at hwkt
    let z : X n := ⟨w0 - wk, (X n).sub_mem hw0X hwkX⟩
    have hLz : L z = r n b := by
      show D.trace (w0 - wk) = r n b
      rw [map_sub, hw0t, hwkt, sub_zero]
    have hz : ‖z‖ = ‖p n ((u0 : V) - (k : V))‖ := by
      show ‖((w0 - wk : D.domain) : V)‖ = _
      rw [Submodule.coe_sub, hw0, hwk, map_sub]
    have h1 : ‖r n b‖ ≤ K * ‖z‖ := by rw [← hLz]; exact L.le_opNorm z
    have h2 : ‖p n ((u0 : V) - (k : V))‖ ≤ P * ‖(u0 : V) - (k : V)‖ := (p n).le_opNorm _
    have h3 : K * ‖z‖ ≤ K * (P * η) := by
      rw [hz]
      apply mul_le_mul_of_nonneg_left _ hK0
      calc ‖p n ((u0 : V) - (k : V))‖ ≤ P * ‖(u0 : V) - (k : V)‖ := h2
        _ ≤ P * η := mul_le_mul_of_nonneg_left hxk.le hP0
    have h4 : K * (P * η) < ‖r n b‖ := by
      rw [hη]
      have hpos : 0 < (K + 1) * (P + 1) := by positivity
      rw [← mul_assoc, mul_div_assoc', div_lt_iff₀ hpos]
      nlinarith
    linarith
  have hb0 : 0 < ‖b‖ := norm_pos_iff.2 hu0
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set ε := ‖b‖ / (2 * (C + 1)) with hε
  have hε0 : 0 < ε := div_pos hb0 (by positivity)
  obtain ⟨n, y, hyZ, hy⟩ := (hZ b ε hε0).exists
  obtain ⟨w, hw⟩ := (hYZ n).2 hyZ
  have hry : r n y = y := by
    rw [← hw]; exact (hproj n).2.2 w
  have hy2 : ‖y‖ ≤ C * ε := by
    have : y = r n (y - b) := by rw [map_sub, hry, key n, sub_zero]
    rw [this]
    calc ‖r n (y - b)‖ ≤ ‖r n‖ * ‖y - b‖ := (r n).le_opNorm _
      _ ≤ C * ε := by
        apply mul_le_mul (hC n) _ (norm_nonneg _) hC0
        rw [norm_sub_rev]; exact hy.le
  have htri : ‖b‖ ≤ ‖b - y‖ + ‖y‖ := by
    have := norm_add_le (b - y) y
    rwa [sub_add_cancel] at this
  have : ‖b‖ < ‖b‖ := by
    calc ‖b‖ ≤ ‖b - y‖ + ‖y‖ := htri
      _ < ε + C * ε := by linarith
      _ = ‖b‖ / 2 := by rw [hε]; field_simp; ring
      _ < ‖b‖ := by linarith
  exact lt_irrefl _ this
