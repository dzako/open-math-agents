import OMAStatements.S_mo_474241
import Mathlib

theorem xlogBound (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 < y) (hz : 0 < z) :
    x * Real.log (y / z) + x - y ≤ x * Real.log (x / z) := by
  rcases hx.lt_or_eq with hx | rfl
  · have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
    have e : Real.log (x / z) = Real.log (x / y) + Real.log (y / z) := by
      rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
    rw [e]
    have : x * (1 - (x / y)⁻¹) = x - y := by field_simp
    nlinarith
  · simp; linarith

theorem hellUp (A B r : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (h : A ^ 2 / 2 + B ^ 2 = 7/8)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1/2) : A * Real.sqrt r + B * Real.sqrt (1 - 2 * r) ≤ Real.sqrt (7/8) := by
  have hx : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0
  have hy : Real.sqrt (1 - 2 * r) ^ 2 = 1 - 2 * r := Real.sq_sqrt (by linarith)
  have hxn := Real.sqrt_nonneg r
  have hyn := Real.sqrt_nonneg (1 - 2 * r)
  have hsq : (A * Real.sqrt r + B * Real.sqrt (1 - 2 * r)) ^ 2 ≤ 7/8 := by
    have e : (A ^ 2 / 2 + B ^ 2) * (2 * Real.sqrt r ^ 2 + Real.sqrt (1 - 2 * r) ^ 2)
      - (A * Real.sqrt r + B * Real.sqrt (1 - 2 * r)) ^ 2
      = (A * Real.sqrt (1 - 2 * r) - 2 * B * Real.sqrt r) ^ 2 / 2 := by ring
    rw [h, hx, hy] at e
    nlinarith only [e, sq_nonneg (A * Real.sqrt (1 - 2 * r) - 2 * B * Real.sqrt r)]
  rw [← Real.sqrt_sq (by positivity : 0 ≤ A * Real.sqrt r + B * Real.sqrt (1 - 2 * r))]
  exact Real.sqrt_le_sqrt hsq

theorem hellAt (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (h : A ^ 2 / 2 + B ^ 2 = 7/8) (hA1 : A ≤ 1) :
    ∃ r ∈ Set.Icc (0:ℝ) (1/2), A * Real.sqrt r + B * Real.sqrt (1 - 2 * r) = Real.sqrt (7/8) := by
  set r := 2 * A ^ 2 / 7 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1/2 := by rw [hr]; nlinarith
  refine ⟨r, ⟨hr0, hr1⟩, ?_⟩
  have hx : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr0
  have hy : Real.sqrt (1 - 2 * r) ^ 2 = 1 - 2 * r := Real.sq_sqrt (by linarith)
  have hxn := Real.sqrt_nonneg r
  have hyn := Real.sqrt_nonneg (1 - 2 * r)
  have heq : A * Real.sqrt (1 - 2 * r) = 2 * B * Real.sqrt r := by
    have : (A * Real.sqrt (1 - 2 * r)) ^ 2 = (2 * B * Real.sqrt r) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, hx, hy, hr]
      have hB2 : B ^ 2 = 7/8 - A ^ 2 / 2 := by linarith
      rw [hB2]; ring
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp this
  have hsq : (A * Real.sqrt r + B * Real.sqrt (1 - 2 * r)) ^ 2 = 7/8 := by
    have e : (A ^ 2 / 2 + B ^ 2) * (2 * Real.sqrt r ^ 2 + Real.sqrt (1 - 2 * r) ^ 2)
      - (A * Real.sqrt r + B * Real.sqrt (1 - 2 * r)) ^ 2
      = (A * Real.sqrt (1 - 2 * r) - 2 * B * Real.sqrt r) ^ 2 / 2 := by ring
    rw [h, hx, hy, heq, sub_self] at e
    linarith
  rw [← hsq, Real.sqrt_sq (by positivity)]

theorem OMA.solution : type_of% @OMA.S_mo_474241.main := by
  intro L
  set t : ℝ := min (1/4) (Real.exp L / 4) with ht
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t ≤ 1/4 := min_le_left _ _
  have ht2 : t ≤ Real.exp L / 4 := min_le_right _ _
  set s : ℝ := t + 1/2 with hs
  set u : ℝ := s ^ 2
  set v : ℝ := t ^ 2
  set w : ℝ := 3/4 - t - 2 * t ^ 2 with hw
  set m : ℝ := 4 * s * t / 3 with hm
  have hs0 : 0 < s := by positivity
  have hu : 0 < u := by positivity
  have hv : 0 < v := by positivity
  have hw0 : 0 < w := by nlinarith
  have hm0 : 0 < m := by positivity
  have hm1 : m ≤ 1/4 := by rw [hm, hs]; nlinarith
  have hsum : u + v + w = 1 := by simp only [u, v, w, s]; ring
  have hsu : Real.sqrt u = s := Real.sqrt_sq hs0.le
  have hsv : Real.sqrt v = t := Real.sqrt_sq ht0.le
  -- log identities
  set ℓ := Real.log (4/3) with hℓ
  have hmu : Real.log (m / u) + Real.log (m / v) = 2 * ℓ := by
    rw [← Real.log_mul (by positivity) (by positivity), hℓ, ← Real.log_rpow (by norm_num)]
    congr 1; simp only [m, u, v]; field_simp; norm_num
  have h12m : 0 < 1 - 2 * m := by linarith
  have hmw : Real.log ((1 - 2 * m) / w) = ℓ := by
    rw [hℓ]; congr 1; rw [div_eq_iff hw0.ne']; simp only [m, w, s]; ring
  have klm : OMA.S_mo_474241.kl u v w m = ℓ := by
    unfold OMA.S_mo_474241.kl
    have : m * Real.log (m / u) + m * Real.log (m / v) = 2 * m * ℓ := by rw [← mul_add, hmu]; ring
    rw [this, hmw]; ring
  refine ⟨u, v, w, m, hu, hv, hw0, hsum, ⟨hm0.le, by linarith⟩, ?_, ?_, ?_⟩
  · rintro r ⟨hr0, hr1⟩
    rw [klm]
    unfold OMA.S_mo_474241.kl
    have b1 := xlogBound r m u hr0 hm0 hu
    have b2 := xlogBound r m v hr0 hm0 hv
    have b3 := xlogBound (1 - 2 * r) (1 - 2 * m) w (by linarith) h12m hw0
    rw [hmw] at b3
    have : r * Real.log (m / u) + r * Real.log (m / v) = 2 * r * ℓ := by rw [← mul_add, hmu]; ring
    nlinarith
  · have hAB : (s + t) ^ 2 / 2 + Real.sqrt w ^ 2 = 7/8 := by
      rw [Real.sq_sqrt hw0.le]; simp only [w, s]; ring
    have hBn : 0 ≤ Real.sqrt w := Real.sqrt_nonneg _
    constructor
    · obtain ⟨r, hr, hr'⟩ := hellAt (s + t) (Real.sqrt w) (by positivity) hBn hAB (by linarith)
      refine ⟨r, hr, ?_⟩
      unfold OMA.S_mo_474241.hell
      rw [hsu, hsv, ← hr']
    · rintro y ⟨r, ⟨hr0, hr1⟩, rfl⟩
      unfold OMA.S_mo_474241.hell
      rw [hsu, hsv]
      have := hellUp (s + t) (Real.sqrt w) r (by positivity) hBn hAB hr0 hr1
      linarith
  · rw [Real.log_lt_iff_lt_exp (by positivity)]
    have : m / u = 4 * t / (3 * s) := by simp only [m, u]; field_simp
    rw [this, div_lt_iff₀ (by positivity)]
    have := Real.exp_pos L
    nlinarith
