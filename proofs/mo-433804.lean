import OMAStatements.S_mo_433804

open Matrix

private def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

private lemma dot3_eq (u v : Fin 3 → ℝ) :
    dotProduct u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dotProduct, Fin.sum_univ_three]

private lemma cross3_dot_left (u v : Fin 3 → ℝ) : dotProduct u (cross3 u v) = 0 := by
  simp only [dot3_eq, cross3]
  ring

private lemma cross3_dot_right (u v : Fin 3 → ℝ) : dotProduct v (cross3 u v) = 0 := by
  simp only [dot3_eq, cross3]
  ring

private lemma cross3_dot_self (u v : Fin 3 → ℝ) :
    dotProduct (cross3 u v) (cross3 u v) =
      dotProduct u u * dotProduct v v - (dotProduct u v) ^ 2 := by
  simp only [dot3_eq, cross3]
  ring

private lemma dot_add_right (u v w : Fin 3 → ℝ) :
    dotProduct u (v + w) = dotProduct u v + dotProduct u w := by
  simp only [dot3_eq, Pi.add_apply]; ring

private lemma dot_sub_right (u v w : Fin 3 → ℝ) :
    dotProduct u (v - w) = dotProduct u v - dotProduct u w := by
  simp only [dot3_eq, Pi.sub_apply]; ring

private lemma dot_smul_right (c : ℝ) (u v : Fin 3 → ℝ) :
    dotProduct u (c • v) = c * dotProduct u v := by
  simp only [dot3_eq, Pi.smul_apply, smul_eq_mul]; ring

private lemma dot_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    dotProduct (c • u) v = c * dotProduct u v := by
  simp only [dot3_eq, Pi.smul_apply, smul_eq_mul]; ring

private lemma dot_comm3 (u v : Fin 3 → ℝ) : dotProduct u v = dotProduct v u := by
  simp only [dot3_eq]; ring

private lemma dot_lincomb (a₁ a₂ b₁ b₂ : ℝ) (e₁ e₂ : Fin 3 → ℝ)
    (he1 : dotProduct e₁ e₁ = 1) (he2 : dotProduct e₂ e₂ = 1) (h12 : dotProduct e₁ e₂ = 0) :
    dotProduct (a₁ • e₁ + a₂ • e₂) (b₁ • e₁ + b₂ • e₂) = a₁ * b₁ + a₂ * b₂ := by
  rw [dot_add_right, dot_smul_right, dot_smul_right, dot_comm3 (a₁ • e₁ + a₂ • e₂) e₁,
      dot_comm3 (a₁ • e₁ + a₂ • e₂) e₂, dot_add_right, dot_add_right, dot_smul_right,
      dot_smul_right, dot_smul_right, dot_smul_right, he1, he2, h12, dot_comm3 e₂ e₁, h12]
  ring

private lemma stitched_ivt (F : ℝ → ℝ → ℝ) (t0 d c1 c2 : ℝ)
    (ht0_lt : t0 < Real.pi / 2)
    (hcont1 : ContinuousOn (fun t => F t 1) (Set.Icc t0 (Real.pi - t0)))
    (hcontm : ContinuousOn (fun t => F t (-1)) (Set.Icc t0 (Real.pi - t0)))
    (hF_agree_pt0 : F (Real.pi - t0) 1 = F (Real.pi - t0) (-1))
    (hcoeff_nn : 0 ≤ c1) (hcoeff_np : c2 ≤ 0)
    (hF_ends : F t0 1 + F (Real.pi - t0) 1 = c1 * d)
    (hF_mid : F (Real.pi / 2) 1 + F (Real.pi / 2) (-1) = c2 * d) :
    ∃ t ∈ Set.Icc t0 (Real.pi - t0), F t 1 = 0 ∨ F t (-1) = 0 := by
  let τ : ℝ → ℝ := fun s =>
    if s ≤ 1 then t0 + s * (Real.pi - 2 * t0)
    else (Real.pi - t0) - (s - 1) * (Real.pi - 2 * t0)
  let G : ℝ → ℝ := fun s => if s ≤ 1 then F (τ s) 1 else F (τ s) (-1)
  have hτ_mem : ∀ s ∈ Set.Icc (0 : ℝ) 2, τ s ∈ Set.Icc t0 (Real.pi - t0) := by
    intro s ⟨hs0, hs2⟩
    dsimp only [τ]
    split_ifs with h
    · exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith⟩
  have hG_cont : ContinuousOn G (Set.Icc 0 2) := by
    have h1 : ContinuousOn G (Set.Icc 0 1) := by
      have h1' : ContinuousOn (fun s => F (t0 + s * (Real.pi - 2 * t0)) 1) (Set.Icc 0 1) :=
        hcont1.comp (by fun_prop) (fun s ⟨hs0, hs1⟩ => ⟨by nlinarith, by nlinarith⟩)
      refine h1'.congr fun s hs => ?_
      dsimp only [G, τ]; simp [hs.2]
    have h2 : ContinuousOn G (Set.Icc 1 2) := by
      have h2' : ContinuousOn (fun s => F ((Real.pi - t0) - (s - 1) * (Real.pi - 2 * t0)) (-1))
          (Set.Icc 1 2) :=
        hcontm.comp (by fun_prop) (fun s ⟨hs1, hs2⟩ => ⟨by nlinarith, by nlinarith⟩)
      refine h2'.congr fun s hs => ?_
      dsimp only [G, τ]
      by_cases hs1 : s = 1
      · subst hs1
        simp only [le_refl, ↓reduceIte, sub_self, zero_mul, sub_zero, one_mul]
        rw [show t0 + (Real.pi - 2 * t0) = Real.pi - t0 by ring]
        exact hF_agree_pt0
      · have hgt : ¬ s ≤ 1 := fun h => hs1 (le_antisymm h hs.1)
        simp [hgt]
    have hunion : Set.Icc (0 : ℝ) 2 = Set.Icc 0 1 ∪ Set.Icc 1 2 := by
      ext s; simp only [Set.mem_Icc, Set.mem_union]
      constructor
      · intro ⟨h0, h2⟩; rcases le_total s 1 with h | h <;> [left; right] <;>
          exact ⟨by linarith, by linarith⟩
      · rintro (⟨h0, h1⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    rw [hunion]
    exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  have hG0 : G 0 = F t0 1 := by simp [G, τ]
  have hG1 : G 1 = F (Real.pi - t0) 1 := by
    simp [G, τ, show t0 + (Real.pi - 2 * t0) = Real.pi - t0 by ring]
  have hGhalf : G (1 / 2) = F (Real.pi / 2) 1 := by
    have : (1 / 2 : ℝ) ≤ 1 := by norm_num
    simp only [G, τ, this, ↓reduceIte]; congr 1; ring
  have hG3half : G (3 / 2) = F (Real.pi / 2) (-1) := by
    have : ¬ (3 / 2 : ℝ) ≤ 1 := by norm_num
    simp only [G, τ, this, ↓reduceIte]; congr 1; ring
  have hex_ge : ∃ s₁ ∈ Set.Icc (0 : ℝ) 2, 0 ≤ G s₁ := by
    rcases le_total 0 d with hd | hd
    · have hsum : 0 ≤ G 0 + G 1 := by
        rw [hG0, hG1, hF_ends]; exact mul_nonneg hcoeff_nn hd
      rcases le_total 0 (G 0) with h | h
      · exact ⟨0, by norm_num, h⟩
      · exact ⟨1, by norm_num, by linarith⟩
    · have hsum : 0 ≤ G (1 / 2) + G (3 / 2) := by
        rw [hGhalf, hG3half, hF_mid]; exact mul_nonneg_of_nonpos_of_nonpos hcoeff_np hd
      rcases le_total 0 (G (1 / 2)) with h | h
      · exact ⟨1 / 2, by norm_num, h⟩
      · exact ⟨3 / 2, by norm_num, by linarith⟩
  have hex_le : ∃ s₂ ∈ Set.Icc (0 : ℝ) 2, G s₂ ≤ 0 := by
    rcases le_total 0 d with hd | hd
    · have hsum : G (1 / 2) + G (3 / 2) ≤ 0 := by
        rw [hGhalf, hG3half, hF_mid]; exact mul_nonpos_of_nonpos_of_nonneg hcoeff_np hd
      rcases le_total (G (1 / 2)) 0 with h | h
      · exact ⟨1 / 2, by norm_num, h⟩
      · exact ⟨3 / 2, by norm_num, by linarith⟩
    · have hsum : G 0 + G 1 ≤ 0 := by
        rw [hG0, hG1, hF_ends]; exact mul_nonpos_of_nonneg_of_nonpos hcoeff_nn hd
      rcases le_total (G 0) 0 with h | h
      · exact ⟨0, by norm_num, h⟩
      · exact ⟨1, by norm_num, by linarith⟩
  obtain ⟨s₁, hs₁, hGs₁⟩ := hex_ge
  obtain ⟨s₂, hs₂, hGs₂⟩ := hex_le
  have hzero : ∃ s ∈ Set.Icc (0 : ℝ) 2, G s = 0 := by
    rcases le_total s₁ s₂ with hle | hge
    · have hsub : Set.Icc s₁ s₂ ⊆ Set.Icc 0 2 := fun x hx =>
        ⟨le_trans hs₁.1 hx.1, le_trans hx.2 hs₂.2⟩
      obtain ⟨s, hs, hGs⟩ := intermediate_value_Icc' hle (hG_cont.mono hsub) ⟨hGs₂, hGs₁⟩
      exact ⟨s, hsub hs, hGs⟩
    · have hsub : Set.Icc s₂ s₁ ⊆ Set.Icc 0 2 := fun x hx =>
        ⟨le_trans hs₂.1 hx.1, le_trans hx.2 hs₁.2⟩
      obtain ⟨s, hs, hGs⟩ := intermediate_value_Icc hge (hG_cont.mono hsub) ⟨hGs₂, hGs₁⟩
      exact ⟨s, hsub hs, hGs⟩
  obtain ⟨s, hs, hGs⟩ := hzero
  refine ⟨τ s, hτ_mem s hs, ?_⟩
  dsimp only [G] at hGs
  split_ifs at hGs with hle1
  · exact Or.inl hGs
  · exact Or.inr hGs

private lemma exists_frame (r g : Fin 3 → ℝ)
    (hr : dotProduct r r = 1) (hg : dotProduct g g = 1)
    (hrg : |dotProduct r g| < 1) :
    ∃ (e1 e2 : Fin 3 → ℝ) (lam : ℝ),
      0 < lam ∧ lam ^ 2 = 1 - dotProduct r g ^ 2 ∧
      dotProduct e1 e1 = 1 ∧ dotProduct e2 e2 = 1 ∧
      dotProduct r e1 = 0 ∧ dotProduct r e2 = 0 ∧ dotProduct e1 e2 = 0 ∧
      dotProduct g e1 = lam ∧ dotProduct g e2 = 0 := by
  let μ : ℝ := dotProduct r g
  have hμ2 : μ ^ 2 < 1 := by
    have := abs_lt.mp hrg
    nlinarith
  let gproj : Fin 3 → ℝ := g - μ • r
  have hgproj_sq : dotProduct gproj gproj = 1 - μ ^ 2 := by
    dsimp only [gproj]
    rw [dot_sub_right, dot_comm3 (g - μ • r) g, dot_sub_right, dot_smul_right,
        dot_smul_right, dot_comm3 (g - μ • r) r, dot_sub_right, dot_smul_right,
        hg, hr, dot_comm3 g r]
    dsimp only [μ]; ring
  let lam : ℝ := Real.sqrt (1 - μ ^ 2)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by linarith)
  have hlam_sq : lam ^ 2 = 1 - μ ^ 2 := Real.sq_sqrt (by linarith)
  let e1 : Fin 3 → ℝ := (1 / lam) • gproj
  let e2 : Fin 3 → ℝ := cross3 r e1
  have he1_sq : dotProduct e1 e1 = 1 := by
    dsimp only [e1]
    rw [dot_smul_left, dot_smul_right, hgproj_sq, ← hlam_sq]
    field_simp [hlam_pos.ne']
  have hre1 : dotProduct r e1 = 0 := by
    dsimp only [e1, gproj]
    rw [dot_smul_right, dot_sub_right, dot_smul_right, hr]
    dsimp only [μ]; ring
  have hge1 : dotProduct g e1 = lam := by
    dsimp only [e1, gproj]
    rw [dot_smul_right, dot_sub_right, dot_smul_right, hg, dot_comm3 g r]
    change 1 / lam * (1 - μ * μ) = lam
    rw [show 1 - μ * μ = lam ^ 2 by linarith [hlam_sq]]
    field_simp [hlam_pos.ne']
  have he2_sq : dotProduct e2 e2 = 1 := by
    dsimp only [e2]
    rw [cross3_dot_self, hr, he1_sq, hre1]
    ring
  have hre2 : dotProduct r e2 = 0 := cross3_dot_left r e1
  have he12 : dotProduct e1 e2 = 0 := cross3_dot_right r e1
  have hge2 : dotProduct g e2 = 0 := by
    have hg_eq : g = lam • e1 + μ • r := by
      dsimp only [e1, gproj]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp [hlam_pos.ne']
      ring
    rw [hg_eq, dot_comm3 (lam • e1 + μ • r) e2, dot_add_right, dot_smul_right lam e2 e1,
        dot_smul_right μ e2 r, dot_comm3 e2 e1, he12, dot_comm3 e2 r, hre2]
    ring
  exact ⟨e1, e2, lam, hlam_pos, hlam_sq, he1_sq, he2_sq, hre1, hre2, he12, hge1, hge2⟩

private lemma solve_of_lt_pi_div_two (r g bl : Fin 3 → ℝ)
    (hr : dotProduct r r = 1) (hg : dotProduct g g = 1)
    (hrg : |dotProduct r g| < 1)
    (a b : ℝ) (ha0 : 0 < a) (ha_lt : a < Real.pi / 2)
    (hab : a < b) (hb_pi : b < Real.pi)
    (hba : b - a ≤ Real.pi / 2) (hpb : Real.pi - b ≤ Real.pi / 2) :
    ∃ u w : Fin 3 → ℝ, dotProduct u u = 1 ∧ dotProduct w w = 1 ∧ dotProduct u w = 0 ∧
      dotProduct r u = 0 ∧ dotProduct g (Real.cos a • u + Real.sin a • w) = 0 ∧
      dotProduct bl (Real.cos b • u + Real.sin b • w) = 0 := by
  have hsa : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith [Real.pi_pos])
  have hca : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ha_lt⟩
  have hcb_le : Real.cos b ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have hcba_nn : 0 ≤ Real.cos (b - a) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hba⟩
  let μ : ℝ := dotProduct r g
  obtain ⟨e1, e2, lam, hlam_pos, hlam_sq, he1_sq, he2_sq, hre1, hre2, he12, hge1, hge2⟩ :=
    exists_frame r g hr hg hrg
  -- Parameterized orthonormal pair (u t, w t s) for s ∈ {1, -1}
  let u : ℝ → Fin 3 → ℝ := fun t => Real.cos t • e1 + Real.sin t • e2
  let ep : ℝ → Fin 3 → ℝ := fun t => (-Real.sin t) • e1 + Real.cos t • e2
  let vx : ℝ → ℝ := fun t => -lam * Real.sin t
  let v2 : ℝ → ℝ := fun t => vx t ^ 2 + μ ^ 2
  let cc : ℝ → ℝ := fun t => -lam * (Real.cos a / Real.sin a) * Real.cos t
  let disc : ℝ → ℝ := fun t => v2 t - cc t ^ 2
  let xfun : ℝ → ℝ → ℝ := fun t s => (cc t * vx t + s * Real.sqrt (disc t) * (-μ)) / v2 t
  let yfun : ℝ → ℝ → ℝ := fun t s => (cc t * μ + s * Real.sqrt (disc t) * vx t) / v2 t
  let w : ℝ → ℝ → Fin 3 → ℝ := fun t s => xfun t s • ep t + yfun t s • r
  let F : ℝ → ℝ → ℝ := fun t s => dotProduct bl (Real.cos b • u t + Real.sin b • w t s)
  have hv2_eq : ∀ t, v2 t = 1 - lam ^ 2 * Real.cos t ^ 2 := fun t => by
    dsimp only [v2, vx]
    have hsc := Real.sin_sq_add_cos_sq t
    nlinarith [hlam_sq]
  have hdisc_eq : ∀ t, disc t = (Real.sin a ^ 2 - lam ^ 2 * Real.cos t ^ 2) / Real.sin a ^ 2 :=
    fun t => by
      dsimp only [disc, cc]
      rw [hv2_eq t]
      have hsc := Real.sin_sq_add_cos_sq a
      field_simp [hsa.ne']
      linear_combination -lam ^ 2 * Real.cos t ^ 2 * hsc
  have hvalid : ∀ t s : ℝ, s ^ 2 = 1 → |lam * Real.cos t| ≤ Real.sin a →
      dotProduct (u t) (u t) = 1 ∧ dotProduct (w t s) (w t s) = 1 ∧
      dotProduct (u t) (w t s) = 0 ∧ dotProduct r (u t) = 0 ∧
      dotProduct g (Real.cos a • u t + Real.sin a • w t s) = 0 := by
    intro t s hs hdom
    have hlc2 : lam ^ 2 * Real.cos t ^ 2 ≤ Real.sin a ^ 2 := by
      have h1 : (lam * Real.cos t) ^ 2 ≤ Real.sin a ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (lam * Real.cos t)]) hdom
      linarith
    have hv2_pos : 0 < v2 t := by
      rw [hv2_eq t]
      have hsc := Real.sin_sq_add_cos_sq a
      nlinarith [sq_pos_of_pos hca]
    have hdisc_nn : 0 ≤ disc t := by
      rw [hdisc_eq t]
      exact div_nonneg (by linarith) (sq_nonneg _)
    have hxy_sq : xfun t s ^ 2 + yfun t s ^ 2 = 1 := by
      dsimp only [xfun, yfun]
      have hsq : Real.sqrt (disc t) ^ 2 = disc t := Real.sq_sqrt hdisc_nn
      have hv2_def : vx t ^ 2 + μ ^ 2 = v2 t := rfl
      have hdisc_def : disc t = v2 t - cc t ^ 2 := rfl
      field_simp [hv2_pos.ne']
      have h1 : (cc t * vx t + -(s * Real.sqrt (disc t) * μ)) ^ 2 +
          (cc t * μ + vx t * s * Real.sqrt (disc t)) ^ 2 =
          (cc t ^ 2 + s ^ 2 * Real.sqrt (disc t) ^ 2) * (vx t ^ 2 + μ ^ 2) := by ring
      rw [h1, hs, one_mul, hsq, hdisc_def, hv2_def]
      ring
    have hxy_dot : vx t * xfun t s + μ * yfun t s = cc t := by
      dsimp only [xfun, yfun]
      have hv2_def : vx t ^ 2 + μ ^ 2 = v2 t := rfl
      field_simp [hv2_pos.ne']
      linear_combination cc t * hv2_def
    have hu_sq : dotProduct (u t) (u t) = 1 := by
      dsimp only [u]
      rw [dot_lincomb _ _ _ _ e1 e2 he1_sq he2_sq he12]
      have := Real.sin_sq_add_cos_sq t; linarith
    have hep_sq : dotProduct (ep t) (ep t) = 1 := by
      dsimp only [ep]
      rw [dot_lincomb _ _ _ _ e1 e2 he1_sq he2_sq he12]
      have := Real.sin_sq_add_cos_sq t; linarith
    have huep : dotProduct (u t) (ep t) = 0 := by
      dsimp only [u, ep]
      rw [dot_lincomb _ _ _ _ e1 e2 he1_sq he2_sq he12]
      ring
    have hru : dotProduct r (u t) = 0 := by
      dsimp only [u]
      rw [dot_add_right, dot_smul_right, dot_smul_right, hre1, hre2]; ring
    have hrep : dotProduct r (ep t) = 0 := by
      dsimp only [ep]
      rw [dot_add_right, dot_smul_right, dot_smul_right, hre1, hre2]; ring
    have hw_sq : dotProduct (w t s) (w t s) = 1 := by
      dsimp only [w]
      rw [dot_lincomb _ _ _ _ (ep t) r hep_sq hr (by rw [dot_comm3, hrep])]
      linear_combination hxy_sq
    have huw : dotProduct (u t) (w t s) = 0 := by
      dsimp only [w]
      rw [dot_add_right, dot_smul_right, dot_smul_right, huep, dot_comm3 (u t) r, hru]; ring
    have hgu : dotProduct g (u t) = lam * Real.cos t := by
      dsimp only [u]
      rw [dot_add_right, dot_smul_right, dot_smul_right, hge1, hge2]; ring
    have hgep : dotProduct g (ep t) = vx t := by
      dsimp only [ep, vx]
      rw [dot_add_right, dot_smul_right, dot_smul_right, hge1, hge2]; ring
    have hgw : dotProduct g (w t s) = cc t := by
      dsimp only [w]
      rw [dot_add_right, dot_smul_right, dot_smul_right, hgep, dot_comm3 g r]
      change xfun t s * vx t + yfun t s * μ = cc t
      linarith
    have hga : dotProduct g (Real.cos a • u t + Real.sin a • w t s) = 0 := by
      rw [dot_add_right, dot_smul_right, dot_smul_right, hgu, hgw]
      dsimp only [cc]
      field_simp [hsa.ne']
      ring
    exact ⟨hu_sq, hw_sq, huw, hru, hga⟩
  have hF_cont : ∀ s : ℝ, ∀ S : Set ℝ, (∀ t ∈ S, |lam * Real.cos t| ≤ Real.sin a) →
      ContinuousOn (fun t => F t s) S := by
    intro s S hS
    have hv2_ne : ∀ t ∈ S, v2 t ≠ 0 := fun t ht => by
      have h1 : (lam * Real.cos t) ^ 2 ≤ Real.sin a ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (lam * Real.cos t)]) (hS t ht)
      rw [hv2_eq t]
      have hsc := Real.sin_sq_add_cos_sq a
      have : 0 < 1 - lam ^ 2 * Real.cos t ^ 2 := by nlinarith [sq_pos_of_pos hca]
      exact this.ne'
    have hcont_x : ContinuousOn (fun t => xfun t s) S := by
      dsimp only [xfun, cc, vx, disc, v2]
      refine ContinuousOn.div ?_ ?_ hv2_ne
      · fun_prop
      · fun_prop
    have hcont_y : ContinuousOn (fun t => yfun t s) S := by
      dsimp only [yfun, cc, vx, disc, v2]
      refine ContinuousOn.div ?_ ?_ hv2_ne
      · fun_prop
      · fun_prop
    have hF_expand : ∀ t, F t s =
        Real.cos b * (Real.cos t * dotProduct bl e1 + Real.sin t * dotProduct bl e2) +
        Real.sin b * (xfun t s * (-Real.sin t * dotProduct bl e1 + Real.cos t * dotProduct bl e2) +
          yfun t s * dotProduct bl r) := fun t => by
      dsimp only [F, u, w, ep]
      rw [dot_add_right, dot_smul_right, dot_smul_right, dot_add_right, dot_smul_right,
          dot_smul_right, dot_add_right, dot_smul_right, dot_smul_right, dot_add_right,
          dot_smul_right, dot_smul_right]
    refine ContinuousOn.congr ?_ (fun t _ => hF_expand t)
    refine ContinuousOn.add ?_ ?_
    · fun_prop
    · refine ContinuousOn.mul continuousOn_const ?_
      refine ContinuousOn.add ?_ ?_
      · exact hcont_x.mul (by fun_prop)
      · exact hcont_y.mul continuousOn_const
  by_cases hcase : lam < Real.sin a
  · -- Case 1: lam < sin a, use IVT on [0, π] with s = 1
    have hdom_all : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi, |lam * Real.cos t| ≤ Real.sin a := fun t _ => by
      rw [abs_mul, abs_of_pos hlam_pos]
      have := Real.abs_cos_le_one t
      nlinarith
    have hanti : F Real.pi 1 = -F 0 1 := by
      have hu_pi : u Real.pi = -u 0 := by
        dsimp only [u]; rw [Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero]
        ext i; simp
      have hep_pi : ep Real.pi = -ep 0 := by
        dsimp only [ep]; rw [Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero]
        ext i; simp
      have hvx0 : vx 0 = 0 := by simp [vx]
      have hvxpi : vx Real.pi = 0 := by simp [vx]
      have hv2_eq0 : v2 Real.pi = v2 0 := by simp [v2, hvx0, hvxpi]
      have hcc_eq0 : cc Real.pi = -cc 0 := by simp [cc]
      have hdisc_eq0 : disc Real.pi = disc 0 := by simp [disc, hv2_eq0, hcc_eq0]
      have hx_eq0 : xfun Real.pi 1 = xfun 0 1 := by
        simp [xfun, hvx0, hvxpi, hv2_eq0, hdisc_eq0]
      have hy_eq0 : yfun Real.pi 1 = -yfun 0 1 := by
        simp [yfun, hvx0, hvxpi, hv2_eq0, hcc_eq0, neg_div]
      have hw_pi : w Real.pi 1 = -w 0 1 := by
        dsimp only [w]
        rw [hx_eq0, hy_eq0, hep_pi]
        ext i; simp; ring
      dsimp only [F]
      rw [hu_pi, hw_pi]
      have hcomb : Real.cos b • -u 0 + Real.sin b • -w 0 1 =
          -(Real.cos b • u 0 + Real.sin b • w 0 1) := by ext i; simp; ring
      rw [hcomb]
      simp only [dot3_eq, Pi.neg_apply]; ring
    have hcont : ContinuousOn (fun t => F t 1) (Set.Icc 0 Real.pi) :=
      hF_cont 1 (Set.Icc 0 Real.pi) hdom_all
    have hex : ∃ t ∈ Set.Icc (0 : ℝ) Real.pi, F t 1 = 0 := by
      rcases le_total (F 0 1) (F Real.pi 1) with hle | hge
      · exact intermediate_value_Icc Real.pi_pos.le hcont
          ⟨by linarith [hanti], by linarith [hanti]⟩
      · exact intermediate_value_Icc' Real.pi_pos.le hcont
          ⟨by linarith [hanti], by linarith [hanti]⟩
    obtain ⟨t, ht, hFt⟩ := hex
    obtain ⟨hu, hw, huw, hru, hga⟩ := hvalid t 1 (by norm_num) (hdom_all t ht)
    exact ⟨u t, w t 1, hu, hw, huw, hru, hga, hFt⟩
  · -- Case 2: sin a ≤ lam, use IVT on the closed loop t ∈ [t0, π - t0] with both branches
    push Not at hcase
    let t0 : ℝ := Real.arccos (Real.sin a / lam)
    have hratio_pos : 0 < Real.sin a / lam := div_pos hsa hlam_pos
    have hratio_le1 : Real.sin a / lam ≤ 1 := (div_le_one hlam_pos).mpr hcase
    have hcos_t0 : Real.cos t0 = Real.sin a / lam :=
      Real.cos_arccos (by linarith) hratio_le1
    have ht0_nn : 0 ≤ t0 := Real.arccos_nonneg _
    have ht0_lt : t0 < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hratio_pos
    have hsin_t0_nn : 0 ≤ Real.sin t0 :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht0_nn (by linarith)
    have hdom_loop : ∀ t ∈ Set.Icc t0 (Real.pi - t0), |lam * Real.cos t| ≤ Real.sin a := by
      intro t ⟨ht1, ht2⟩
      rw [abs_mul, abs_of_pos hlam_pos]
      have hanti := Real.strictAntiOn_cos.antitoneOn
      have hle1 : Real.cos t ≤ Real.cos t0 :=
        hanti ⟨ht0_nn, by linarith⟩ ⟨by linarith, by linarith⟩ ht1
      have hge1 : Real.cos (Real.pi - t0) ≤ Real.cos t :=
        hanti ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ht2
      rw [Real.cos_pi_sub, hcos_t0] at hge1
      rw [hcos_t0] at hle1
      have habs : |Real.cos t| ≤ Real.sin a / lam := abs_le.mpr ⟨hge1, hle1⟩
      calc lam * |Real.cos t| ≤ lam * (Real.sin a / lam) :=
            mul_le_mul_of_nonneg_left habs hlam_pos.le
        _ = Real.sin a := mul_div_cancel₀ _ hlam_pos.ne'
    -- Compute F(t0, 1) + F(π - t0, 1) and F(π/2, 1) + F(π/2, -1)
    have hdisc_t0 : disc t0 = 0 := by
      rw [hdisc_eq t0, hcos_t0]
      field_simp [hlam_pos.ne', hsa.ne']
      ring
    have hdisc_pt0 : disc (Real.pi - t0) = 0 := by
      rw [hdisc_eq (Real.pi - t0), Real.cos_pi_sub, hcos_t0]
      field_simp [hlam_pos.ne', hsa.ne']
      ring
    have hv2_t0 : v2 t0 = Real.cos a ^ 2 := by
      rw [hv2_eq t0, hcos_t0]
      have hsc := Real.sin_sq_add_cos_sq a
      field_simp [hlam_pos.ne']
      linear_combination -hsc
    have hv2_pt0 : v2 (Real.pi - t0) = Real.cos a ^ 2 := by
      rw [hv2_eq (Real.pi - t0), Real.cos_pi_sub, hcos_t0]
      have hsc := Real.sin_sq_add_cos_sq a
      field_simp [hlam_pos.ne']
      linear_combination -hsc
    have hcc_t0 : cc t0 = -Real.cos a := by
      dsimp only [cc]; rw [hcos_t0]; field_simp [hlam_pos.ne', hsa.ne']
    have hcc_pt0 : cc (Real.pi - t0) = Real.cos a := by
      dsimp only [cc]; rw [Real.cos_pi_sub, hcos_t0]; field_simp [hlam_pos.ne', hsa.ne']
    have hF_ends : F t0 1 + F (Real.pi - t0) 1 =
        (2 * Real.sin t0 * Real.cos (b - a) / Real.cos a) * dotProduct bl e2 := by
      have hx1 : xfun t0 1 = lam * Real.sin t0 / Real.cos a := by
        dsimp only [xfun, vx]; rw [hdisc_t0, Real.sqrt_zero, hcc_t0, hv2_t0]
        field_simp [hca.ne']; ring
      have hx2 : xfun (Real.pi - t0) 1 = -(lam * Real.sin t0 / Real.cos a) := by
        dsimp only [xfun, vx]; rw [hdisc_pt0, Real.sqrt_zero, hcc_pt0, hv2_pt0, Real.sin_pi_sub]
        field_simp [hca.ne']; ring
      have hy1 : yfun t0 1 = -μ / Real.cos a := by
        dsimp only [yfun]; rw [hdisc_t0, Real.sqrt_zero, hcc_t0, hv2_t0]
        field_simp [hca.ne']; ring
      have hy2 : yfun (Real.pi - t0) 1 = μ / Real.cos a := by
        dsimp only [yfun]; rw [hdisc_pt0, Real.sqrt_zero, hcc_pt0, hv2_pt0]
        field_simp [hca.ne']; ring
      have hu_sum : u t0 + u (Real.pi - t0) = (2 * Real.sin t0) • e2 := by
        dsimp only [u]; rw [Real.cos_pi_sub, Real.sin_pi_sub]
        ext i; simp; ring
      have hw_sum : w t0 1 + w (Real.pi - t0) 1 =
          (2 * Real.sin t0 * Real.sin a / Real.cos a) • e2 := by
        dsimp only [w, ep]
        rw [hx1, hx2, hy1, hy2, Real.sin_pi_sub, Real.cos_pi_sub]
        have hlc : lam * Real.cos t0 = Real.sin a := by rw [hcos_t0]; field_simp [hlam_pos.ne']
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc lam * Real.sin t0 / Real.cos a * (-Real.sin t0 * e1 i + Real.cos t0 * e2 i) +
              -μ / Real.cos a * r i +
              (-(lam * Real.sin t0 / Real.cos a) * (-Real.sin t0 * e1 i + -Real.cos t0 * e2 i) +
              μ / Real.cos a * r i)
            = 2 * Real.sin t0 * (lam * Real.cos t0) / Real.cos a * e2 i := by ring
          _ = 2 * Real.sin t0 * Real.sin a / Real.cos a * e2 i := by rw [hlc]
      dsimp only [F]
      rw [← dot_add_right]
      have hcomb : (Real.cos b • u t0 + Real.sin b • w t0 1) +
          (Real.cos b • u (Real.pi - t0) + Real.sin b • w (Real.pi - t0) 1) =
          Real.cos b • (u t0 + u (Real.pi - t0)) + Real.sin b • (w t0 1 + w (Real.pi - t0) 1) := by
        ext i; simp; ring
      have htrig : Real.cos b * (2 * Real.sin t0) +
          Real.sin b * (2 * Real.sin t0 * Real.sin a / Real.cos a) =
          2 * Real.sin t0 * Real.cos (b - a) / Real.cos a := by
        rw [Real.cos_sub]
        field_simp [hca.ne']
      rw [hcomb, hu_sum, hw_sum, dot_add_right, dot_smul_right, dot_smul_right,
          dot_smul_right, dot_smul_right]
      linear_combination dotProduct bl e2 * htrig
    have hF_mid : F (Real.pi / 2) 1 + F (Real.pi / 2) (-1) =
        (2 * Real.cos b) * dotProduct bl e2 := by
      have hcc_mid : cc (Real.pi / 2) = 0 := by
        dsimp only [cc]; rw [Real.cos_pi_div_two]; ring
      have hx_opp : xfun (Real.pi / 2) (-1) = -xfun (Real.pi / 2) 1 := by
        dsimp only [xfun]; rw [hcc_mid]; ring
      have hy_opp : yfun (Real.pi / 2) (-1) = -yfun (Real.pi / 2) 1 := by
        dsimp only [yfun]; rw [hcc_mid]; ring
      have hw_sum : w (Real.pi / 2) 1 + w (Real.pi / 2) (-1) = 0 := by
        dsimp only [w]; rw [hx_opp, hy_opp]; ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]; ring
      have hu_mid : u (Real.pi / 2) = e2 := by
        dsimp only [u]; rw [Real.cos_pi_div_two, Real.sin_pi_div_two]; ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      dsimp only [F]
      rw [← dot_add_right]
      have hcomb : (Real.cos b • u (Real.pi / 2) + Real.sin b • w (Real.pi / 2) 1) +
          (Real.cos b • u (Real.pi / 2) + Real.sin b • w (Real.pi / 2) (-1)) =
          (2 * Real.cos b) • e2 := by
        ext i
        have hwi := congr_fun hw_sum i
        have hui := congr_fun hu_mid i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hwi hui ⊢
        rw [hui]
        linear_combination Real.sin b * hwi
      rw [hcomb, dot_smul_right]
    have hF_agree_pt0 : F (Real.pi - t0) 1 = F (Real.pi - t0) (-1) := by
      have hx : xfun (Real.pi - t0) 1 = xfun (Real.pi - t0) (-1) := by
        dsimp only [xfun]; rw [hdisc_pt0, Real.sqrt_zero]; ring
      have hy : yfun (Real.pi - t0) 1 = yfun (Real.pi - t0) (-1) := by
        dsimp only [yfun]; rw [hdisc_pt0, Real.sqrt_zero]; ring
      dsimp only [F, w]; rw [hx, hy]
    have hcoeff_nn : 0 ≤ 2 * Real.sin t0 * Real.cos (b - a) / Real.cos a := by positivity
    have hcoeff_np : 2 * Real.cos b ≤ 0 := by linarith
    obtain ⟨t, ht, hFt | hFt⟩ := stitched_ivt F t0 (dotProduct bl e2)
        (2 * Real.sin t0 * Real.cos (b - a) / Real.cos a) (2 * Real.cos b)
        ht0_lt (hF_cont 1 (Set.Icc t0 (Real.pi - t0)) hdom_loop)
        (hF_cont (-1) (Set.Icc t0 (Real.pi - t0)) hdom_loop)
        hF_agree_pt0 hcoeff_nn hcoeff_np hF_ends hF_mid
    · obtain ⟨hu, hw, huw, hru, hga⟩ := hvalid t 1 (by norm_num) (hdom_loop t ht)
      exact ⟨u t, w t 1, hu, hw, huw, hru, hga, hFt⟩
    · obtain ⟨hu, hw, huw, hru, hga⟩ := hvalid t (-1) (by norm_num) (hdom_loop t ht)
      exact ⟨u t, w t (-1), hu, hw, huw, hru, hga, hFt⟩

theorem OMA.solution : type_of% @OMA.S_mo_433804.main := by
  intro red green blue hr hg hb hrg hgb hbr a b ha0 hab hb_pi ha_le hba hpb
  by_cases ha_lt : a < Real.pi / 2
  · exact solve_of_lt_pi_div_two red green blue hr hg hrg a b ha0 ha_lt hab hb_pi hba hpb
  · have ha_eq : a = Real.pi / 2 := by linarith
    have ha'_lt : Real.pi - b < Real.pi / 2 := by linarith
    have ha'_pos : 0 < Real.pi - b := by linarith
    have hb'_gt : Real.pi - b < Real.pi - b + a := by linarith
    have hb'_lt : Real.pi - b + a < Real.pi := by linarith
    have hba' : (Real.pi - b + a) - (Real.pi - b) ≤ Real.pi / 2 := by linarith
    have hpb' : Real.pi - (Real.pi - b + a) ≤ Real.pi / 2 := by linarith
    obtain ⟨u', w', hu', hw', huw', hbu', hru', hgu'⟩ :=
      solve_of_lt_pi_div_two blue red green hb hr hbr (Real.pi - b) (Real.pi - b + a)
        ha'_pos ha'_lt hb'_gt hb'_lt hba' hpb'
    let u : Fin 3 → ℝ := Real.cos (Real.pi - b) • u' + Real.sin (Real.pi - b) • w'
    let w : Fin 3 → ℝ := (-Real.sin (Real.pi - b)) • u' + Real.cos (Real.pi - b) • w'
    refine ⟨u, w, ?_, ?_, ?_, hru', ?_, ?_⟩
    · dsimp only [u]; rw [dot_lincomb _ _ _ _ u' w' hu' hw' huw']
      have := Real.sin_sq_add_cos_sq (Real.pi - b); linarith
    · dsimp only [w]; rw [dot_lincomb _ _ _ _ u' w' hu' hw' huw']
      have := Real.sin_sq_add_cos_sq (Real.pi - b); linarith
    · dsimp only [u, w]; rw [dot_lincomb _ _ _ _ u' w' hu' hw' huw']; ring
    · have hcomb : Real.cos a • u + Real.sin a • w =
          Real.cos (Real.pi - b + a) • u' + Real.sin (Real.pi - b + a) • w' := by
        dsimp only [u, w]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Real.cos_add, Real.sin_add]
        ring
      rw [hcomb]; exact hgu'
    · have hcomb : Real.cos b • u + Real.sin b • w = -u' := by
        dsimp only [u, w]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        rw [Real.cos_pi_sub, Real.sin_pi_sub]
        have hsc := Real.sin_sq_add_cos_sq b
        linear_combination -u' i * hsc
      rw [hcomb]
      simp only [dot3_eq, Pi.neg_apply] at hbu' ⊢
      linarith
