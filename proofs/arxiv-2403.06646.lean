import OMAStatements.S_arxiv_2403_06646
import Mathlib

open Filter Topology

namespace OMA.Aux240306646

lemma nu_inv_tendsto : Tendsto (fun k : ℕ => (((k : ℝ) + 2)⁻¹)) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)

lemma alg (c X Y a b : ℝ) (hc : c ≠ 0) : (c * X * a) / (c * Y * b) = (X / Y) * (a / b) := by
  rw [mul_assoc, mul_assoc, mul_div_mul_left _ _ hc, mul_div_mul_comm]

lemma den_tendsto (D : ℝ) :
    Tendsto (fun k : ℕ => Real.log D / 2 + ((k : ℝ) + 2)⁻¹) atTop (𝓝 (Real.log D / 2)) := by
  have h := (tendsto_const_nhds (x := Real.log D / 2)).add nu_inv_tendsto
  rwa [add_zero] at h

lemma den_neg (D : ℝ) (h0 : 0 < D) (h1 : D < 1) :
    ∀ᶠ k : ℕ in atTop, Real.log D / 2 + ((k : ℝ) + 2)⁻¹ < 0 := by
  have hl := Real.log_neg h0 h1
  have hlog : Real.log D / 2 < 0 := by linarith
  exact (den_tendsto D).eventually (gt_mem_nhds hlog)

lemma int_ratio (d D : ℝ) (hd : 0 ≤ d) (hD0 : 0 < D) (hD1 : D < 1) (hdD : d < D) :
    Tendsto (fun k : ℕ =>
      (4 * ((k : ℝ) + 2) ^ 2 * d ^ (k + 1) * (Real.log d / 2 + ((k : ℝ) + 2)⁻¹)) /
      (4 * ((k : ℝ) + 2) ^ 2 * D ^ (k + 1) * (Real.log D / 2 + ((k : ℝ) + 2)⁻¹)))
      atTop (𝓝 0) := by
  have hρ0 : 0 ≤ d / D := div_nonneg hd hD0.le
  have hρ1 : d / D < 1 := (div_lt_one hD0).mpr hdD
  have hp : Tendsto (fun k : ℕ => (d / D) ^ (k + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp (tendsto_add_atTop_nat 1)
  have hl := Real.log_neg hD0 hD1
  have hlog : Real.log D / 2 ≠ 0 := by
    intro h
    linarith
  have hq : Tendsto (fun k : ℕ => (Real.log d / 2 + ((k : ℝ) + 2)⁻¹) /
      (Real.log D / 2 + ((k : ℝ) + 2)⁻¹)) atTop (𝓝 (Real.log d / 2 / (Real.log D / 2))) :=
    (den_tendsto d).div (den_tendsto D) hlog
  have h := hp.mul hq
  rw [zero_mul] at h
  refine h.congr fun k => ?_
  have hc : (4 * ((k : ℝ) + 2) ^ 2) ≠ 0 := by positivity
  rw [alg _ _ _ _ _ hc, div_pow]

lemma bd_ratio (d D : ℝ) (hd : 0 ≤ d) (hD0 : 0 < D) (hD1 : D < 1) (hdD : d < D) :
    Tendsto (fun k : ℕ =>
      (d ^ (k + 2) * (Real.log d / 2)) / (D ^ (k + 2) * (Real.log D / 2))) atTop (𝓝 0) := by
  have hρ0 : 0 ≤ d / D := div_nonneg hd hD0.le
  have hρ1 : d / D < 1 := (div_lt_one hD0).mpr hdD
  have hp : Tendsto (fun k : ℕ => (d / D) ^ (k + 2)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp (tendsto_add_atTop_nat 2)
  have h := hp.mul_const ((Real.log d / 2) / (Real.log D / 2))
  rw [zero_mul] at h
  refine h.congr fun k => ?_
  rw [mul_div_mul_comm, div_pow]

end OMA.Aux240306646

open OMA.S_arxiv_2403_06646 OMA.Aux240306646 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2403_06646.main := by
  intro N interior centers f h0 h1 h2
  have hd0 : ∀ i j, 0 ≤ distanceSquared (centers i) (centers j) := by
    intro i j
    unfold distanceSquared
    positivity
  have hint : ∀ (k : ℕ) (i j : Fin N), interior i = true → kansa interior centers k i j =
      4 * ((k : ℝ) + 2) ^ 2 * (distanceSquared (centers i) (centers j)) ^ (k + 1) *
        (Real.log (distanceSquared (centers i) (centers j)) / 2 + ((k : ℝ) + 2)⁻¹) := by
    intro k i j hi
    show (if interior i = true then _ else _) = _
    rw [if_pos hi]
  have hbd : ∀ (k : ℕ) (i j : Fin N), interior i = false → kansa interior centers k i j =
      (distanceSquared (centers i) (centers j)) ^ (k + 2) *
        (Real.log (distanceSquared (centers i) (centers j)) / 2) := by
    intro k i j hi
    have hi' : ¬ (interior i = true) := by
      rw [hi]
      exact Bool.false_ne_true
    show (if interior i = true then _ else _) = _
    rw [if_neg hi']
  have hs : ∀ i, ∀ᶠ k : ℕ in atTop, kansa interior centers k i (f i) ≠ 0 := by
    intro i
    cases hi : interior i with
    | true =>
      filter_upwards [den_neg _ (h0 i) (h1 i)] with k hk
      rw [hint k i (f i) hi]
      exact mul_ne_zero (mul_ne_zero (by positivity) (pow_pos (h0 i) _).ne') hk.ne
    | false =>
      filter_upwards with k
      rw [hbd k i (f i) hi]
      have hl := Real.log_neg (h0 i) (h1 i)
      have hlog : Real.log (distanceSquared (centers i) (centers (f i))) / 2 ≠ 0 := by
        intro h
        linarith
      exact mul_ne_zero (pow_pos (h0 i) _).ne' hlog
  have e1 : ∀ i j, j = f i → (Equiv.Perm.permMatrix ℝ f) i j = 1 := by
    intro i j h
    subst h
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  have e0 : ∀ i j, j ≠ f i → (Equiv.Perm.permMatrix ℝ f) i j = 0 := by
    intro i j h
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Ne.symm h]
  have hlim : ∀ i j, Tendsto (fun k : ℕ =>
      kansa interior centers k i j / kansa interior centers k i (f i)) atTop
      (𝓝 ((Equiv.Perm.permMatrix ℝ f) i j)) := by
    intro i j
    by_cases hj : j = f i
    · rw [e1 i j hj, hj]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hs i] with k hk
      rw [div_self hk]
    · rw [e0 i j hj]
      have hdD := h2 i j hj
      cases hi : interior i with
      | true =>
        refine (int_ratio _ _ (hd0 i j) (h0 i) (h1 i) hdD).congr fun k => ?_
        rw [hint k i j hi, hint k i (f i) hi]
      | false =>
        refine (bd_ratio _ _ (hd0 i j) (h0 i) (h1 i) hdD).congr fun k => ?_
        rw [hbd k i j hi, hbd k i (f i) hi]
  have hN : Tendsto (fun k : ℕ => (Matrix.of fun i j =>
      kansa interior centers k i j / kansa interior centers k i (f i) :
        Matrix (Fin N) (Fin N) ℝ)) atTop (𝓝 (Equiv.Perm.permMatrix ℝ f)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hlim i j
  have hdet : Tendsto (fun k : ℕ => (Matrix.of fun i j =>
      kansa interior centers k i j / kansa interior centers k i (f i) :
        Matrix (Fin N) (Fin N) ℝ).det) atTop (𝓝 ((Equiv.Perm.permMatrix ℝ f).det)) :=
    ((continuous_id.matrix_det).tendsto _).comp hN
  have hPdet : (Equiv.Perm.permMatrix ℝ f).det ≠ 0 := by
    rw [Matrix.det_permutation]
    exact Int.cast_ne_zero.mpr (Units.ne_zero _)
  have hev := hdet.eventually_ne hPdet
  have hsall : ∀ᶠ k : ℕ in atTop, ∀ i, kansa interior centers k i (f i) ≠ 0 :=
    eventually_all.mpr hs
  filter_upwards [hev, hsall] with k hk hsk
  have hdetM : (kansa interior centers k).det
      = (∏ i, kansa interior centers k i (f i)) * (Matrix.of fun i j =>
        kansa interior centers k i j / kansa interior centers k i (f i) :
          Matrix (Fin N) (Fin N) ℝ).det := by
    rw [← Matrix.det_mul_column (fun i => kansa interior centers k i (f i))]
    congr 1
    ext i j
    have hsi := hsk i
    simp only [Matrix.of_apply]
    field_simp
  rw [hdetM]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hsk i) hk
