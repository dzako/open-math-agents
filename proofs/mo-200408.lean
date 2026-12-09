import OMAStatements.S_mo_200408
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #187411 by xor2k.

/-!
For a circle, the polynomial mean value identity gives the quadrature rule at its centre.
For unequal axes, polynomial traces on the ellipse turn a quadrature rule into a finite sum of
exponentials. The Fourier recurrence for arc length forces the coefficient at the smallest scaled
base of that sum to vanish.
-/

namespace OMA.P_mo_200408

open Complex OMA.S_mo_200408
open scoped Interval

private noncomputable def phase (t : ℝ) : ℂ := exp ((t : ℂ) * I)

private lemma phase_ne (t : ℝ) : phase t ≠ 0 := exp_ne_zero _

private lemma phase_neg (t : ℝ) : phase (-t) = (phase t)⁻¹ := by
  simp [phase, exp_neg]

private lemma phase_period (t : ℝ) : phase (2 * Real.pi - t) = (phase t)⁻¹ := by
  unfold phase
  push_cast
  rw [sub_mul, exp_sub, exp_two_pi_mul_I, one_div]

private lemma phase_deriv (t : ℝ) : HasDerivAt phase (I * phase t) t := by
  have h : HasDerivAt (fun s : ℝ => (s : ℂ) * I) I t := by
    simpa using (hasDerivAt_id t).ofReal_comp.mul_const I
  change HasDerivAt (fun s : ℝ => exp ((s : ℂ) * I)) (I * exp ((t : ℂ) * I)) t
  simpa only [mul_comm (exp _) I] using h.cexp

private noncomputable def speedSq (a b t : ℝ) : ℝ :=
  (a * Real.sin t) ^ 2 + (b * Real.cos t) ^ 2

private noncomputable def speed (a b t : ℝ) : ℝ := Real.sqrt (speedSq a b t)

private lemma speedSq_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    0 < speedSq a b t := by
  unfold speedSq
  by_cases hs : Real.sin t = 0
  · have hc : Real.cos t ≠ 0 := by
      intro h
      simpa [hs, h] using Real.sin_sq_add_cos_sq t
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero hb.ne' hc))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero ha.ne' hs)) (sq_nonneg _)

private lemma path_speed (z₀ u : ℂ) (a b t : ℝ) (hu : ‖u‖ = 1) :
    ‖deriv (ellipsePath z₀ u a b) t‖ = speed a b t := by
  have hd := (((((Real.hasDerivAt_cos t).const_mul a).ofReal_comp).add
    (((Real.hasDerivAt_sin t).const_mul b).ofReal_comp.mul_const I)).const_mul u).const_add z₀
  change HasDerivAt (ellipsePath z₀ u a b)
    (u * (↑(a * -Real.sin t) + ↑(b * Real.cos t) * I)) t at hd
  rw [hd.deriv, norm_mul, hu, one_mul, norm_def]
  congr 1
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im,
    I_re, I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero, speedSq]
  ring

private lemma speed_reflect (a b t : ℝ) : speed a b (2 * Real.pi - t) = speed a b t := by
  simp [speed, speedSq, Real.sin_sub, Real.cos_sub]

private lemma phase_trig (t : ℝ) : phase t = (Real.cos t : ℂ) + (Real.sin t : ℂ) * I := by
  simp only [phase, exp_mul_I, ofReal_cos, ofReal_sin]

private lemma path_phase (z₀ u : ℂ) (a b t : ℝ) :
    ellipsePath z₀ u a b t =
      z₀ + u * (((a + b : ℝ) : ℂ) / 2 * phase t +
        ((a - b : ℝ) : ℂ) / 2 * (phase t)⁻¹) := by
  rw [← phase_neg, phase_trig, phase_trig]
  simp only [Real.cos_neg, Real.sin_neg, ofReal_neg]
  unfold ellipsePath
  push_cast
  ring

private lemma speedSq_phase (a b t : ℝ) (h : a + b ≠ 0) :
    (speedSq a b t : ℂ) =
      (((a + b : ℝ) : ℂ) / 2) ^ 2 *
        (1 + (((a - b) / (a + b) : ℝ) : ℂ) ^ 2 -
          (((a - b) / (a + b) : ℝ) : ℂ) * (phase t ^ 2 + ((phase t)⁻¹) ^ 2)) := by
  have hpair : phase t ^ 2 + ((phase t)⁻¹) ^ 2 =
      2 * ((Real.cos t : ℂ) ^ 2 - (Real.sin t : ℂ) ^ 2) := by
    rw [← phase_neg, phase_trig, phase_trig]
    simp only [Real.cos_neg, Real.sin_neg, ofReal_neg]
    linear_combination 2 * (Real.sin t : ℂ) ^ 2 * I_sq
  rw [hpair]
  have hsum : (a : ℂ) + b ≠ 0 := by exact_mod_cast h
  have htrig : (Real.sin t : ℂ) ^ 2 + (Real.cos t : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq t
  simp only [speedSq, ofReal_add, ofReal_sub, ofReal_div, ofReal_pow, ofReal_mul]
  have he :
      (((a : ℂ) + b) / 2) ^ 2 *
        (1 + (((a : ℂ) - b) / ((a : ℂ) + b)) ^ 2 -
          (((a : ℂ) - b) / ((a : ℂ) + b)) * (2 * ((Real.cos t : ℂ) ^ 2 - (Real.sin t : ℂ) ^ 2))) =
      ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) / 2 -
        ((a : ℂ) ^ 2 - (b : ℂ) ^ 2) / 2 * ((Real.cos t : ℂ) ^ 2 - (Real.sin t : ℂ) ^ 2) := by
    field_simp
    ring
  rw [he]
  linear_combination ((a : ℂ) ^ 2 + (b : ℂ) ^ 2) / 2 * htrig

private noncomputable def moment (a b : ℝ) (n : ℕ) : ℂ :=
  ∫ t in (0 : ℝ)..(2 * Real.pi), (speed a b t : ℂ) * phase t ^ (2 * n)

private lemma speed_cont (a b : ℝ) : Continuous (speed a b) := by
  unfold speed speedSq
  fun_prop

private lemma phase_cont : Continuous phase :=
  continuous_iff_continuousAt.mpr fun t => (phase_deriv t).continuousAt

private lemma moment_reflect (a b : ℝ) (n : ℕ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), (speed a b t : ℂ) * ((phase t)⁻¹) ^ (2 * n)) =
      moment a b n := by
  unfold moment
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 2 * Real.pi)
    (fun t => (speed a b t : ℂ) * phase t ^ (2 * n)) (2 * Real.pi)
  simpa only [speed_reflect, phase_period, sub_self, sub_zero] using h

private lemma moment_zero_ne {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : moment a b 0 ≠ 0 := by
  have hp : (0 : ℝ) < ∫ t in (0 : ℝ)..(2 * Real.pi), speed a b t := by
    have hp' : 0 < 2 * Real.pi := by positivity
    apply intervalIntegral.integral_pos hp' (speed_cont a b).continuousOn
    · exact fun t _ => (Real.sqrt_pos.2 (speedSq_pos ha hb t)).le
    · exact ⟨0, ⟨le_rfl, hp'.le⟩, Real.sqrt_pos.2 (speedSq_pos ha hb 0)⟩
  unfold moment
  simp only [Nat.mul_zero, pow_zero, mul_one, intervalIntegral.integral_ofReal]
  exact ofReal_ne_zero.mpr hp.ne'


private lemma phase_pow_deriv (k : ℕ) (t : ℝ) :
    HasDerivAt (fun s => phase s ^ k) ((k : ℂ) * I * phase t ^ k) t := by
  have he : (k : ℂ) * I * phase t ^ k = (k : ℂ) * phase t ^ (k - 1) * (I * phase t) := by
    cases k with
    | zero => simp
    | succ k =>
        rw [Nat.succ_sub_one, pow_succ]
        ring
  rw [he]
  exact (phase_deriv t).pow k

private lemma phase_inv_sq_deriv (t : ℝ) :
    HasDerivAt (fun s => ((phase s)⁻¹) ^ 2) (-2 * I * ((phase t)⁻¹) ^ 2) t := by
  have hd := ((phase_deriv t).inv (phase_ne t)).pow 2
  have he : -2 * I * ((phase t)⁻¹) ^ 2 =
      (2 : ℂ) * ((phase t)⁻¹) ^ 1 * (-(I * phase t) / phase t ^ 2) := by
    field_simp [phase_ne t]
  rw [he]
  exact hd

/-- Integrating the derivative of the cube of the speed times a Fourier mode gives a
three - term recurrence for the even Fourier coefficients. -/
private lemma moment_recurrence {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    let q : ℂ := (((a - b) / (a + b) : ℝ) : ℂ)
    q * (2 * (n : ℂ) + 5) * moment a b (n + 2) - 2 * (n + 1) * (1 + q ^ 2) * moment a b (n + 1) +
      q * (2 * (n : ℂ) - 1) * moment a b n = 0 := by
  let q : ℂ := (((a - b) / (a + b) : ℝ) : ℂ)
  let H : ℂ := (((a + b : ℝ) : ℂ) / 2) ^ 2
  let g (t : ℝ) : ℂ := speed a b t
  let w := phase
  let E (m : ℕ) (t : ℝ) := g t * w t ^ (2 * m)
  let L (t : ℝ) :=
    q * (2 * (n : ℂ) + 5) * E (n + 2) t - 2 * (n + 1) * (1 + q ^ 2) * E (n + 1) t +
      q * (2 * (n : ℂ) - 1) * E n t
  change q * (2 * (n : ℂ) + 5) * moment a b (n + 2) - 2 * (n + 1) * (1 + q ^ 2) * moment a b (n + 1) +
      q * (2 * (n : ℂ) - 1) * moment a b n = 0
  have H0 : H ≠ 0 := pow_ne_zero _ (div_ne_zero (by exact_mod_cast (add_pos ha hb).ne') (by norm_num))
  have gSq (t : ℝ) : g t ^ 2 = H * (1 + q ^ 2 - q * (w t ^ 2 + ((w t)⁻¹) ^ 2)) := by
    have e := Real.sq_sqrt (speedSq_pos ha hb t).le
    have ec : g t ^ 2 = (speedSq a b t : ℂ) := by
      simpa only [g, speed, ofReal_pow] using congrArg (fun x : ℝ => (x : ℂ)) e
    exact ec.trans (speedSq_phase a b t (add_pos ha hb).ne')
  have gdiff (t : ℝ) : ∃ d : ℂ, HasDerivAt g d t := by
    have h := ((((Real.hasDerivAt_sin t).const_mul a).pow 2).add
      (((Real.hasDerivAt_cos t).const_mul b).pow 2)).sqrt (speedSq_pos ha hb t).ne'
    exact ⟨_, h.ofReal_comp⟩
  have hdiff (t : ℝ) :
      HasDerivAt (fun t => g t ^ 3 * w t ^ (2 * (n + 1))) (-(H * I) * L t) t := by
    obtain ⟨d, hd⟩ := gdiff t
    have hp := (phase_pow_deriv 2 t).add (phase_inv_sq_deriv t)
    have hsq := ((hp.const_mul q).const_sub (1 + q ^ 2)).const_mul H
    have hsq' : HasDerivAt (fun s => g s ^ 2)
        (H * -(q * ((2 : ℂ) * I * w t ^ 2 + -2 * I * ((w t)⁻¹) ^ 2))) t := by
      rw [show (fun s => g s ^ 2) =
        (fun s => H * (1 + q ^ 2 - q * (w s ^ 2 + ((w s)⁻¹) ^ 2))) from funext gSq]
      exact hsq
    have hgd := (hd.pow 2).deriv.symm.trans hsq'.deriv
    norm_num only [Nat.reduceSubDiff, pow_one, Nat.cast_ofNat] at hgd
    have hprod := (hd.pow 3).mul (phase_pow_deriv (2 * (n + 1)) t)
    have hprod' : HasDerivAt (fun t => g t ^ 3 * w t ^ (2 * (n + 1)))
        (3 * g t ^ 2 * d * w t ^ (2 * (n + 1)) +
          g t ^ 3 * ((2 : ℂ) * ((n : ℂ) + 1) * I * w t ^ (2 * (n + 1)))) t := by
      norm_num only [Nat.reduceSubDiff, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hprod
      exact hprod
    suffices he : -(H * I) * L t = 3 * g t ^ 2 * d * w t ^ (2 * (n + 1)) +
        g t ^ 3 * ((2 : ℂ) * ((n : ℂ) + 1) * I * w t ^ (2 * (n + 1))) by
      rw [he]
      exact hprod'
    have hn1 : 2 * (n + 1) = 2 * n + 2 := by omega
    have hn2 : 2 * (n + 2) = 2 * (n + 1) + 2 := by omega
    have hi : ((w t)⁻¹) ^ 2 * w t ^ (2 * (n + 1)) = w t ^ (2 * n) := by
      rw [hn1, pow_add, mul_left_comm, ← mul_pow, inv_mul_cancel₀ (phase_ne t), one_pow, mul_one]
    have hj : w t ^ (2 * (n + 1)) * w t ^ 2 = w t ^ (2 * (n + 2)) := by rw [← pow_add, hn2]
    have h3 : 3 * g t ^ 2 * d =
        (3 / 2) * g t * (H * -(q * ((2 : ℂ) * I * w t ^ 2 + -2 * I * ((w t)⁻¹) ^ 2))) := by
      linear_combination (3 / 2) * g t * hgd
    have hg3 : g t ^ 3 = g t * (H * (1 + q ^ 2 - q * (w t ^ 2 + ((w t)⁻¹) ^ 2))) := by
      linear_combination g t * gSq t
    rw [h3, hg3]
    dsimp only [L, E]
    linear_combination
      H * I * q * (2 * (n : ℂ) + 5) * g t * hj +
      H * I * q * (2 * (n : ℂ) - 1) * g t * hi
  have hcont (m : ℕ) : Continuous (E m) :=
    (continuous_ofReal.comp (speed_cont a b)).mul (phase_cont.pow _)
  have hc : Continuous L := by
    dsimp only [L]
    fun_prop (disch := exact hcont _)
  have hend : g (2 * Real.pi) ^ 3 * w (2 * Real.pi) ^ (2 * (n + 1)) =
      g 0 ^ 3 * w 0 ^ (2 * (n + 1)) := by
    have hspeed := speed_reflect a b 0
    simp only [sub_zero] at hspeed
    have hw : w (2 * Real.pi) = w 0 := by
      simp only [w, phase, ofReal_mul, ofReal_ofNat, exp_two_pi_mul_I, ofReal_zero, zero_mul,
        exp_zero]
    simp only [g, hspeed, hw]
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hdiff t)
    ((continuous_const.mul hc).intervalIntegrable 0 (2 * Real.pi))
  rw [hend, sub_self, intervalIntegral.integral_const_mul] at hi
  have hz := (mul_eq_zero.mp hi).resolve_left (neg_ne_zero.mpr (mul_ne_zero H0 I_ne_zero))
  have hInt (c : ℂ) (m : ℕ) : IntervalIntegrable (fun t => c * E m t)
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (continuous_const.mul (hcont m)).intervalIntegrable ..
  dsimp only [L] at hz
  rw [intervalIntegral.integral_add (by exact (hInt _ _).sub (hInt _ _)) (hInt _ _),
    intervalIntegral.integral_sub (hInt _ _) (hInt _ _)] at hz
  simpa only [intervalIntegral.integral_const_mul, E, g, w, moment] using hz

/-- Exponentials with distinct nonzero bases are independent even with affine coefficients
in the index. The squared difference operator at a base annihilates its affine term. -/
private lemma exp_linear_independent (s : Finset ℂ) (hs : 0 ∉ s) (A B : ℂ → ℂ)
    (h : ∀ n : ℕ, ∑ x ∈ s, (A x * n + B x) * x ^ n = 0) :
    ∀ x ∈ s, A x = 0 ∧ B x = 0 := by
  classical
  induction s using Finset.induction_on generalizing A B with
  | empty => simp
  | @insert z s hz ih =>
      have hz0 : z ≠ 0 := by
        intro e
        exact hs (e ▸ Finset.mem_insert_self _ _)
      have hd (n : ℕ) :
          ∑ x ∈ insert z s,
            ((x - z) ^ 2 * A x * n + ((x - z) ^ 2 * B x + 2 * x * (x - z) * A x)) * x ^ n = 0 := by
        have e :
            (∑ x ∈ insert z s,
              ((x - z) ^ 2 * A x * n + ((x - z) ^ 2 * B x + 2 * x * (x - z) * A x)) * x ^ n) =
              (∑ x ∈ insert z s, (A x * (↑(n + 2) : ℂ) + B x) * x ^ (n + 2)) -
                (2 * z) * (∑ x ∈ insert z s, (A x * (↑(n + 1) : ℂ) + B x) * x ^ (n + 1)) +
                z ^ 2 * (∑ x ∈ insert z s, (A x * n + B x) * x ^ n) := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro x _
          push_cast
          rw [pow_add, pow_add, pow_one]
          ring
        rw [e, h, h, h]
        ring
      have htail := ih (fun h0 => hs (Finset.mem_insert_of_mem h0)) _ _ (fun n => by
        simpa [Finset.sum_insert hz] using hd n)
      have hv (x : ℂ) (hx : x ∈ s) : A x = 0 ∧ B x = 0 := by
        obtain ⟨hA, hB⟩ := htail x hx
        have hn : (x - z) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr fun e => hz (e ▸ hx))
        have ha := (mul_eq_zero.mp hA).resolve_left hn
        rw [ha, mul_zero, add_zero] at hB
        exact ⟨ha, (mul_eq_zero.mp hB).resolve_left hn⟩
      have hhead (n : ℕ) : (A z * n + B z) * z ^ n = 0 := by
        have ht : ∑ x ∈ s, (A x * n + B x) * x ^ n = 0 :=
          Finset.sum_eq_zero (fun x hx => by simp [(hv x hx).1, (hv x hx).2])
        simpa only [Finset.sum_insert hz, ht, add_zero] using h n
      have hb : B z = 0 := by simpa using hhead 0
      have ha : A z = 0 := by
        have e : A z * z = 0 := by simpa [hb] using hhead 1
        exact (mul_eq_zero.mp e).resolve_right hz0
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨ha, hb⟩
      · exact hv x hx

private lemma sum_scaled {s T : Finset ℂ} {d : ℂ} (hd : d ≠ 0)
    (hsub : ∀ x ∈ s, d * x ∈ T) (f : ℂ → ℂ) :
    ∑ y ∈ T, (if y / d ∈ s then f (y / d) else 0) = ∑ x ∈ s, f x := by
  classical
  have he (y : ℂ) : y ∈ s.image (fun x => d * x) ↔ y / d ∈ s := by
    constructor
    · rintro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      simpa [mul_comm d x, hd] using hx
    · intro hy
      exact Finset.mem_image.mpr ⟨y / d, hy, by rw [mul_comm, div_mul_cancel₀ _ hd]⟩
  rw [← Finset.sum_subset (fun y hy => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hsub x hx) (fun y _ hy => if_neg (mt (he y).mpr hy))]
  rw [Finset.sum_image (fun x _ y _ h => mul_left_cancel₀ hd h)]
  apply Finset.sum_congr rfl
  intro x hx
  rw [mul_comm d x, mul_div_cancel_right₀ _ hd, if_pos hx]

private def recA (q d e f x : ℂ) :=
  2 * q * x ^ 2 * d - 2 * (1 + q ^ 2) * x * e + 2 * q * f

private def recB (q d e f x : ℂ) :=
  5 * q * x ^ 2 * d - 2 * (1 + q ^ 2) * x * e - q * f

/-- Clearing the three factors of the form `1 + Q ^ n` produces bases in three sets scaled
by `1`, `Q`, and `Q ^ 2`. The smallest base in modulus occurs only in the third set. -/
private lemma recurrence_obstruction (q : ℝ) (hq : q ≠ 0) (habs : |q| < 1)
    (F : ℕ → ℂ) (hF : F 0 ≠ 0)
    (hrec : ∀ n : ℕ,
      (q : ℂ) * (2 * (n : ℂ) + 5) * F (n + 2) - 2 * (n + 1) * (1 + (q : ℂ) ^ 2) * F (n + 1) +
        (q : ℂ) * (2 * (n : ℂ) - 1) * F n = 0)
    (s : Finset ℂ) (c : ℂ → ℂ) (hs : ∀ x ∈ s, x ≠ 0 ∧ c x ≠ 0)
    (hm : ∀ n : ℕ, (1 + ((q : ℂ) ^ 2) ^ n) * F n = ∑ x ∈ s, c x * x ^ n) : False := by
  classical
  let Q : ℂ := (q : ℂ) ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq)
  have hQnorm : ‖Q‖ < 1 := by
    rw [show Q = (q : ℂ) ^ 2 from rfl, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact pow_lt_one₀ (abs_nonneg _) habs (by decide)
  have hsne : s.Nonempty := by
    by_contra! h
    have e := hm 0
    rw [h, Finset.sum_empty, pow_zero] at e
    exact hF ((mul_eq_zero.mp e).resolve_left (by norm_num))
  obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image s (fun x : ℂ => ‖x‖) hsne
  let T := s ∪ (s.image fun x => Q * x) ∪ (s.image fun x => Q ^ 2 * x)
  have hmem0 (x : ℂ) (hx : x ∈ s) : 1 * x ∈ T := by simp [T, hx]
  have hmem1 (x : ℂ) (hx : x ∈ s) : Q * x ∈ T := by
    simp [T, Finset.mem_image_of_mem _ hx]
  have hmem2 (x : ℂ) (hx : x ∈ s) : Q ^ 2 * x ∈ T := by
    simp [T, Finset.mem_image_of_mem _ hx]
  have hT : 0 ∉ T := by
    simp only [T, Finset.mem_union, Finset.mem_image, not_or, not_exists,
      not_and, mul_eq_zero]
    exact ⟨⟨fun h => (hs _ h).1 rfl, fun x hx => ⟨hQ0, (hs x hx).1⟩⟩,
      fun x hx => ⟨pow_ne_zero _ hQ0, (hs x hx).1⟩⟩
  let A (y : ℂ) :=
    (if y / 1 ∈ s then c (y / 1) * recA q 1 1 1 (y / 1) else 0) +
    (if y / Q ∈ s then c (y / Q) * recA q (1 + Q) (1 + Q ^ 2) (Q + Q ^ 2) (y / Q) else 0) +
    (if y / Q ^ 2 ∈ s then c (y / Q ^ 2) * recA q Q (Q ^ 2) (Q ^ 3) (y / Q ^ 2) else 0)
  let B (y : ℂ) :=
    (if y / 1 ∈ s then c (y / 1) * recB q 1 1 1 (y / 1) else 0) +
    (if y / Q ∈ s then c (y / Q) * recB q (1 + Q) (1 + Q ^ 2) (Q + Q ^ 2) (y / Q) else 0) +
    (if y / Q ^ 2 ∈ s then c (y / Q ^ 2) * recB q Q (Q ^ 2) (Q ^ 3) (y / Q ^ 2) else 0)
  have hsum (n : ℕ) : ∑ y ∈ T, (A y * n + B y) * y ^ n = 0 := by
    let part (d e f k y : ℂ) :=
      ((if y / k ∈ s then c (y / k) * recA q d e f (y / k) else 0) * n +
        (if y / k ∈ s then c (y / k) * recB q d e f (y / k) else 0)) * y ^ n
    have hscale (d e f k : ℂ) (hk : k ≠ 0) (ht : ∀ x ∈ s, k * x ∈ T) :
        (∑ y ∈ T, part d e f k y) =
          ∑ x ∈ s, c x * (recA q d e f x * n + recB q d e f x) * (k * x) ^ n := by
      rw [← sum_scaled hk ht (fun x => c x * (recA q d e f x * n + recB q d e f x) * (k * x) ^ n)]
      apply Finset.sum_congr rfl
      intro y _
      have hky : k * (y / k) = y := by rw [mul_comm, div_mul_cancel₀ _ hk]
      by_cases hy : y / k ∈ s
      · simp only [part, hy, if_true, hky]
        ring
      · simp [part, hy]
    have e :
        (∑ y ∈ T, (A y * n + B y) * y ^ n) =
          (∑ y ∈ T, part 1 1 1 1 y) +
          (∑ y ∈ T, part (1 + Q) (1 + Q ^ 2) (Q + Q ^ 2) Q y) +
          (∑ y ∈ T, part Q (Q ^ 2) (Q ^ 3) (Q ^ 2) y) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      dsimp only [A, B, part]
      ring
    rw [e, hscale _ _ _ _ one_ne_zero hmem0, hscale _ _ _ _ hQ0 hmem1,
      hscale _ _ _ _ (pow_ne_zero _ hQ0) hmem2]
    have hclear :
        (q : ℂ) * (2 * (n : ℂ) + 5) * (∑ x ∈ s, c x * x ^ (n + 2)) * (1 + Q ^ n) * (1 + Q ^ (n + 1)) -
        2 * (n + 1) * (1 + (q : ℂ) ^ 2) * (∑ x ∈ s, c x * x ^ (n + 1)) * (1 + Q ^ n) * (1 + Q ^ (n + 2)) +
        (q : ℂ) * (2 * (n : ℂ) - 1) * (∑ x ∈ s, c x * x ^ n) *
          (1 + Q ^ (n + 1)) * (1 + Q ^ (n + 2)) = 0 := by
      rw [← hm, ← hm, ← hm]
      linear_combination ((1 + Q ^ n) * (1 + Q ^ (n + 1)) * (1 + Q ^ (n + 2))) * hrec n
    convert hclear using 1
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    have hp : (Q ^ 2) ^ n = (Q ^ n) ^ 2 := calc
      (Q ^ 2) ^ n = Q ^ (2 * n) := (pow_mul Q 2 n).symm
      _ = Q ^ (n * 2) := by rw [Nat.mul_comm]
      _ = (Q ^ n) ^ 2 := pow_mul Q n 2
    simp only [recA, recB, mul_pow, hp, pow_add _ n, pow_one]
    ring

  have hr0 := (hs r hr).1
  have hrn : 0 < ‖r‖ := norm_pos_iff.mpr hr0
  let y := Q ^ 2 * r
  have hnot0 : y / 1 ∉ s := by
    intro hy
    have hh := hmin _ hy
    rw [div_one, show y = Q ^ 2 * r from rfl, norm_mul, norm_pow] at hh
    have hp : ‖Q‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hQnorm (by decide)
    nlinarith
  have hnot1 : y / Q ∉ s := by
    have e : y / Q = Q * r := by dsimp [y]; field_simp
    intro hy
    have hh := hmin _ hy
    rw [e, norm_mul] at hh
    nlinarith
  have hdiv : y / Q ^ 2 = r := by
    dsimp [y]
    exact mul_div_cancel_left₀ _ (pow_ne_zero _ hQ0)
  obtain ⟨hA, hB⟩ := exp_linear_independent T hT A B hsum y (hmem2 r hr)
  have hA' : recA q Q (Q ^ 2) (Q ^ 3) r = 0 := by
    have : c r * recA q Q (Q ^ 2) (Q ^ 3) r = 0 := by
      simpa only [A, if_neg hnot0, if_neg hnot1, hdiv, if_pos hr, zero_add] using hA
    exact (mul_eq_zero.mp this).resolve_left (hs r hr).2
  have hB' : recB q Q (Q ^ 2) (Q ^ 3) r = 0 := by
    have : c r * recB q Q (Q ^ 2) (Q ^ 3) r = 0 := by
      simpa only [B, if_neg hnot0, if_neg hnot1, hdiv, if_pos hr, zero_add] using hB
    exact (mul_eq_zero.mp this).resolve_left (hs r hr).2
  have hcq : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  have hrSq : r ^ 2 - Q ^ 2 = 0 := by
    have he : (3 * (q : ℂ) * Q) * (r ^ 2 - Q ^ 2) = 0 := by
      unfold recA at hA'
      unfold recB at hB'
      linear_combination hB' - hA'
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) hcq) hQ0)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hrSq) with e | e
  · rw [e] at hA'
    have h : (q : ℂ) - 1 ≠ 0 := by
      have : q ≠ 1 := by intro e; rw [e, abs_one] at habs; exact lt_irrefl _ habs
      exact sub_ne_zero.mpr (by exact_mod_cast this)
    have hprod : -(2 * Q ^ 3) * ((q : ℂ) - 1) ^ 2 = 0 := by
      unfold recA at hA'
      dsimp [Q] at hA' ⊢
      linear_combination hA'
    exact (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hQ0)))
      (pow_ne_zero _ h)) hprod
  · rw [e] at hA'
    have h : (q : ℂ) + 1 ≠ 0 := by
      have : q ≠ -1 := by intro e; rw [e, abs_neg, abs_one] at habs; exact lt_irrefl _ habs
      exact_mod_cast (show q + 1 ≠ 0 from fun e => this (by linarith))
    have hprod : (2 * Q ^ 3) * ((q : ℂ) + 1) ^ 2 = 0 := by
      unfold recA at hA'
      dsimp [Q] at hA' ⊢
      linear_combination hA'
    exact (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hQ0)) (pow_ne_zero _ h)) hprod


open Polynomial

/-- The power sum `x ^ n + y ^ n` as a polynomial in `x + y` for fixed `x * y = Q`. -/
private noncomputable def tracePoly (Q : ℂ) : ℕ → Polynomial ℂ
  | 0 => C 2
  | 1 => X
  | n + 2 => X * tracePoly Q (n + 1) - C Q * tracePoly Q n

private lemma eval_tracePoly (x y : ℂ) (n : ℕ) :
    (tracePoly (x * y) n).eval (x + y) = x ^ n + y ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [tracePoly]
  | one => simp [tracePoly]
  | more n hn hn' =>
      rw [tracePoly, eval_sub, eval_mul, eval_mul, eval_X, eval_C, hn, hn']
      rw [pow_succ x (n + 1), pow_succ y (n + 1), pow_succ x n, pow_succ y n]
      ring

private lemma quadratic_pair (v Q : ℂ) : ∃ x y : ℂ, x + y = v ∧ x * y = Q := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (v ^ 2 - 4 * Q) (n := 2) (by decide)
  refine ⟨(v + d) / 2, (v - d) / 2, by ring, ?_⟩
  linear_combination -hd / 4

private lemma combine_exponentials {ι : Type*} [Fintype ι] (r c : ι → ℂ)
    (hr : ∀ i, r i ≠ 0) :
    ∃ (s : Finset ℂ) (d : ℂ → ℂ), (∀ x ∈ s, x ≠ 0 ∧ d x ≠ 0) ∧
      ∀ n : ℕ, ∑ i, c i * (r i) ^ n = ∑ x ∈ s, d x * x ^ n := by
  classical
  let T := Finset.univ.image r
  let d (x : ℂ) := ∑ i ∈ Finset.univ with r i = x, c i
  let s := T.filter (fun x => d x ≠ 0)
  refine ⟨s, d, ?_, ?_⟩
  · intro x hx
    obtain ⟨hxT, hdx⟩ := Finset.mem_filter.mp hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxT
    exact ⟨hr i, hdx⟩
  · intro n
    calc
      (∑ i, c i * (r i) ^ n) = ∑ x ∈ T, d x * x ^ n := by
        rw [← Finset.sum_fiberwise_of_maps_to (t := T)
          (fun i _ => Finset.mem_image_of_mem r (Finset.mem_univ i))]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i hi
        rw [(Finset.mem_filter.mp hi).2]
      _ = ∑ x ∈ s, d x * x ^ n := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro x hxt hxs
        have hdx : d x = 0 := by
          by_contra hn
          exact hxs (Finset.mem_filter.mpr ⟨hxt, hn⟩)
        rw [hdx, zero_mul]

private lemma normalized_path (z₀ u : ℂ) (a b t : ℝ) (hu : u ≠ 0) (hab : a + b ≠ 0) :
    (u * (((a + b : ℝ) : ℂ) / 2))⁻¹ * (ellipsePath z₀ u a b t - z₀) =
      phase t + (((a - b) / (a + b) : ℝ) : ℂ) * (phase t)⁻¹ := by
  rw [path_phase]
  have hsum : ((a + b : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hab
  rw [add_sub_cancel_left, ofReal_div]
  field_simp

private lemma moment_exponentials (z₀ u : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : ‖u‖ = 1) (hne : a ≠ b) (h : IsArcLengthQuadratureDomain z₀ u a b) :
    let q : ℂ := (((a - b) / (a + b) : ℝ) : ℂ)
    ∃ (s : Finset ℂ) (c : ℂ → ℂ), (∀ x ∈ s, x ≠ 0 ∧ c x ≠ 0) ∧
      ∀ n : ℕ, (1 + (q ^ 2) ^ n) * moment a b n = ∑ x ∈ s, c x * x ^ n := by
  let q : ℂ := (((a - b) / (a + b) : ℝ) : ℂ)
  have hsum := (add_pos ha hb).ne'
  have hq : q ≠ 0 := by
    exact ofReal_ne_zero.mpr (div_ne_zero (sub_ne_zero.mpr hne) hsum)
  have hu0 : u ≠ 0 := by
    intro e
    simp [e] at hu
  let affine : Polynomial ℂ := C ((u * (((a + b : ℝ) : ℂ) / 2))⁻¹) * (X - C z₀)
  let v : Polynomial ℂ := affine ^ 2 - C (2 * q)
  have hv (t : ℝ) : v.eval (ellipsePath z₀ u a b t) =
      phase t ^ 2 + (q * (phase t)⁻¹) ^ 2 := by
    simp only [v, affine, eval_sub, eval_pow, eval_C, eval_mul, eval_X, normalized_path _ _ _ _ _ hu0 hsum]
    have he := mul_inv_cancel₀ (phase_ne t)
    linear_combination 2 * q * he
  have hprod (t : ℝ) : phase t ^ 2 * (q * (phase t)⁻¹) ^ 2 = q ^ 2 := by
    have e : phase t * (q * (phase t)⁻¹) = q := by
      rw [mul_left_comm, mul_inv_cancel₀ (phase_ne t), mul_one]
    rw [← mul_pow, e]
  have htrace (n : ℕ) (t : ℝ) :
      ((tracePoly (q ^ 2) n).comp v).eval (ellipsePath z₀ u a b t) =
        phase t ^ (2 * n) + (q ^ 2) ^ n * ((phase t)⁻¹) ^ (2 * n) := by
    rw [eval_comp, hv, ← hprod t, eval_tracePoly, hprod t]
    simp only [mul_pow, pow_mul]
  have hint (n : ℕ) :
      arcLengthIntegral z₀ u a b (fun w => ((tracePoly (q ^ 2) n).comp v).eval w) =
        (1 + (q ^ 2) ^ n) * moment a b n := by
    have hcont : Continuous (fun t => (speed a b t : ℂ)) :=
      continuous_ofReal.comp (speed_cont a b)
    have hpos : Continuous (fun t => phase t ^ (2 * n) * (speed a b t : ℂ)) :=
      (phase_cont.pow _).mul hcont
    have hneg : Continuous (fun t => ((q ^ 2) ^ n * ((phase t)⁻¹) ^ (2 * n)) * (speed a b t : ℂ)) :=
      (continuous_const.mul ((phase_cont.inv₀ phase_ne).pow _)).mul hcont
    unfold arcLengthIntegral
    simp_rw [htrace, path_speed _ _ _ _ _ hu, add_mul]
    rw [intervalIntegral.integral_add (hpos.intervalIntegrable ..) (hneg.intervalIntegrable ..)]
    have e (t : ℝ) : (q ^ 2) ^ n * ((phase t)⁻¹) ^ (2 * n) * (speed a b t : ℂ) =
        (q ^ 2) ^ n * ((speed a b t : ℂ) * ((phase t)⁻¹) ^ (2 * n)) := by ring
    simp_rw [e, intervalIntegral.integral_const_mul, moment_reflect]
    rw [one_mul]
    congr 1
    unfold moment
    exact intervalIntegral.integral_congr fun t _ => mul_comm _ _
  obtain ⟨N, z, c, _, _, hquad⟩ := h
  choose x y hxy hmul using fun i : Fin N => quadratic_pair (v.eval (z i)) (q ^ 2)
  have hx (i : Fin N) : x i ≠ 0 := by
    intro e
    exact (pow_ne_zero 2 hq) (by simpa [e] using (hmul i).symm)
  have hy (i : Fin N) : y i ≠ 0 := by
    intro e
    exact (pow_ne_zero 2 hq) (by simpa [e] using (hmul i).symm)
  let r : Fin N ⊕ Fin N → ℂ := Sum.elim x y
  let d : Fin N ⊕ Fin N → ℂ := Sum.elim c c
  obtain ⟨s, f, hf, he⟩ := combine_exponentials r d (by rintro (i | i); exact hx i; exact hy i)
  refine ⟨s, f, hf, fun n => ?_⟩
  rw [← he n, ← hint, hquad, Fintype.sum_sum_type]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_comp, ← hxy i, ← hmul i, eval_tracePoly]
  simp only [r, d, Sum.elim_inl, Sum.elim_inr, mul_add]

private lemma noncircle (z₀ u : ℂ) (a b : ℝ) (hu : ‖u‖ = 1) (ha : 0 < a) (hb : 0 < b)
    (h : IsArcLengthQuadratureDomain z₀ u a b) : a = b := by
  by_contra hne
  let q : ℝ := (a - b) / (a + b)
  have hsum := add_pos ha hb
  have hq : q ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) hsum.ne'
  have hq1 : |q| < 1 := by
    apply abs_lt.mpr
    exact ⟨(lt_div_iff₀ hsum).mpr (by linarith), (div_lt_iff₀ hsum).mpr (by linarith)⟩
  obtain ⟨s, c, hs, hm⟩ := moment_exponentials z₀ u ha hb hu hne h
  exact recurrence_obstruction q hq hq1 (moment a b) (moment_zero_ne ha hb)
    (moment_recurrence ha hb) s c hs hm
private lemma path_circle (z₀ u : ℂ) (a t : ℝ) :
    ellipsePath z₀ u a a t = z₀ + (u * a) * exp (t * I) := by
  unfold ellipsePath
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  push_cast
  ring

private lemma deriv_circle (z₀ u : ℂ) (a t : ℝ) :
    deriv (ellipsePath z₀ u a a) t = (u * a) * (I * exp (t * I)) := by
  have hf : ellipsePath z₀ u a a = fun s : ℝ => z₀ + (u * a) * exp (s * I) :=
    funext fun s => path_circle z₀ u a s
  rw [hf]
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * I) I t := by
    simpa using (hasDerivAt_id (t : ℝ)).ofReal_comp.mul_const I
  have h2 := (h1.cexp.const_mul (u * a)).const_add z₀
  rw [h2.deriv]
  ring

private lemma norm_deriv_circle (z₀ u : ℂ) (a t : ℝ) (hu : ‖u‖ = 1) (ha : 0 < a) :
    ‖deriv (ellipsePath z₀ u a a) t‖ = a := by
  rw [deriv_circle, norm_mul, norm_mul, norm_mul, hu, norm_I, norm_exp_ofReal_mul_I,
    Complex.norm_real, Real.norm_of_nonneg ha.le]
  ring

private lemma integral_exp_nat (k : ℕ) :
    ∫ t in (0 : ℝ)..2 * Real.pi, exp (t * I) ^ k = if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  split_ifs with hk
  · subst hk
    simp
  · have hc : (k : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) I_ne_zero
    have e : ∀ t : ℝ, exp (t * I) ^ k = exp ((k : ℂ) * I * t) := by
      intro t
      rw [← exp_nat_mul]
      ring_nf
    simp_rw [e]
    rw [integral_exp_mul_complex hc]
    have h1 : exp ((k : ℂ) * I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [← exp_nat_mul_two_pi_mul_I k]
      push_cast
      ring_nf
    push_cast at h1
    simp [h1]

private lemma circle (z₀ u : ℂ) (a : ℝ) (hu : ‖u‖ = 1) (ha : 0 < a) :
    IsArcLengthQuadratureDomain z₀ u a a := by
  refine ⟨1, fun _ => z₀, fun _ => (2 * Real.pi * a : ℂ), fun _ => ⟨0, 0, by simp, by simp⟩,
    fun _ => ?_, fun p => ?_⟩
  · show (2 * (Real.pi : ℂ) * (a : ℂ)) ≠ 0
    have : (0 : ℝ) < 2 * Real.pi * a := by positivity
    exact_mod_cast this.ne'
  simp only [Finset.univ_unique, Finset.sum_singleton]
  unfold arcLengthIntegral
  simp_rw [norm_deriv_circle z₀ u a _ hu ha, path_circle]
  set q := p.comp (Polynomial.X + Polynomial.C z₀)
  have hq : ∀ w : ℂ, p.eval (z₀ + w) = ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i * w ^ i := by
    intro w
    rw [← Polynomial.eval_eq_sum_range]
    simp [q, add_comm]
  simp_rw [hq, mul_pow, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum]
  · have : ∀ i ∈ Finset.range (q.natDegree + 1),
        (∫ t in (0 : ℝ)..2 * Real.pi, q.coeff i * (u ^ i * (a : ℂ) ^ i * exp (t * I) ^ i) * (a : ℂ)) =
          q.coeff i * (u ^ i * (a : ℂ) ^ i) * a * (if i = 0 then (2 * Real.pi : ℂ) else 0) := by
      intro i _
      rw [← integral_exp_nat i, ← intervalIntegral.integral_const_mul]
      congr 1
      funext t
      ring
    rw [Finset.sum_congr rfl this]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, if_true,
      pow_zero, mul_one]
    have : q.coeff 0 = p.eval z₀ := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp [q]
    rw [this]
    ring
  · intro i _
    apply Continuous.intervalIntegrable
    fun_prop

end OMA.P_mo_200408

open OMA.P_mo_200408 in
theorem OMA.solution : type_of% @OMA.S_mo_200408.main := by
  intro z₀ u a b hu ha hb
  constructor
  · exact noncircle z₀ u a b hu ha hb
  · rintro rfl
    exact circle z₀ u a hu ha
