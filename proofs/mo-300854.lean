import OMAStatements.S_mo_300854

namespace OMA.S_mo_300854
open Filter MeasureTheory
open scoped Topology

private theorem quadratic_separation (p q : ℤ) (hq : q ≠ 0) :
    1 ≤ |Real.sqrt 2 * (q : ℝ) - p| * (4 * |(q : ℝ)| + 1) := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have hirr := (irrational_iff_ne_rational _).mp irrational_sqrt_two
  have hp : Real.sqrt 2 * (q : ℝ) ≠ p := fun h =>
    hirr p q hq ((eq_div_iff hqR).mpr h)
  have hneg : Real.sqrt 2 * (q : ℝ) ≠ -p := by
    intro h
    apply hirr (-p) q hq
    apply (eq_div_iff hqR).mpr
    simpa using h
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hprod : (Real.sqrt 2 * (q : ℝ) - p) * (Real.sqrt 2 * (q : ℝ) + p) =
      ((2 * q ^ 2 - p ^ 2 : ℤ) : ℝ) := by
    push_cast
    linear_combination (q : ℝ)^2 * hsq
  have hz : (2 * q ^ 2 - p ^ 2 : ℤ) ≠ 0 := by
    intro he
    rw [he, Int.cast_zero, mul_eq_zero] at hprod
    rcases hprod with h | h
    · exact hp (sub_eq_zero.mp h)
    · exact hneg (by linarith)
  have hz1 : (1 : ℤ) ≤ |2 * q ^ 2 - p ^ 2| := by
    have := abs_pos.mpr hz
    omega
  have hlow : 1 ≤ |Real.sqrt 2 * (q : ℝ) - p| * |Real.sqrt 2 * (q : ℝ) + p| := by
    rw [← abs_mul, hprod]
    exact_mod_cast hz1
  by_cases h : 1 ≤ |Real.sqrt 2 * (q : ℝ) - p|
  · exact h.trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg (q : ℝ)]))
  have hb : |Real.sqrt 2 * (q : ℝ) + p| ≤
      |2 * Real.sqrt 2 * (q : ℝ)| + |Real.sqrt 2 * (q : ℝ) - p| := by
    calc
      _ = |2 * Real.sqrt 2 * (q : ℝ) - (Real.sqrt 2 * (q : ℝ) - p)| := by congr 1; ring
      _ ≤ _ := abs_sub _ _
  have hs2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sqrt_nonneg 2]
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.sqrt 2)] at hb
  exact hlow.trans (mul_le_mul_of_nonneg_left
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hs2) (abs_nonneg (q : ℝ))]) (abs_nonneg _))

private noncomputable def phase (k : ℕ) : ℝ := Real.sqrt 2 * ((k : ℝ) + 1/4) - 1/4

private noncomputable def signedPhase (k : ℕ) : ℝ := phase k - (round (phase k) : ℤ)

private theorem phase_from_zero (k : ℕ) :
    1 ≤ |signedPhase k| * (64 * (k : ℝ) + 20) := by
  have hq : (4 * (k : ℤ) + 1) ≠ 0 := by omega
  have h := quadratic_separation (4 * round (phase k) + 1) (4 * k + 1) hq
  push_cast at h
  rw [abs_of_nonneg (by positivity : 0 ≤ 4 * (k : ℝ) + 1)] at h
  have he : Real.sqrt 2 * (4 * (k : ℝ) + 1) - (4 * (round (phase k) : ℝ) + 1) =
      4 * signedPhase k := by unfold signedPhase phase; ring
  rw [he, abs_mul] at h
  norm_num at h
  linarith only [h]

private theorem phase_difference {k l : ℕ} (hkl : k ≠ l) :
    1 ≤ |signedPhase k - signedPhase l| * (4 * |(k : ℝ) - l| + 1) := by
  have hq : (k : ℤ) - l ≠ 0 := by omega
  have h := quadratic_separation (round (phase k) - round (phase l)) ((k : ℤ) - l) hq
  push_cast at h
  convert h using 3
  unfold signedPhase phase
  ring

private theorem sqrt_recip_sum (K : ℕ) :
    (∑ j ∈ Finset.range (K + 1), (Real.sqrt (j : ℝ))⁻¹) ≤ 2 * Real.sqrt K := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, Real.sqrt_zero, inv_zero, add_zero]
  calc
    _ ≤ ∑ j ∈ Finset.range K, 2 * (Real.sqrt ((j + 1 : ℕ) : ℝ) - Real.sqrt j) := by
      apply Finset.sum_le_sum
      intro j _
      have hp : 0 < Real.sqrt ((j + 1 : ℕ) : ℝ) := by positivity
      rw [inv_le_iff_one_le_mul₀ hp]
      have hs := Real.sq_sqrt (show (0 : ℝ) ≤ j by positivity)
      have ht := Real.sq_sqrt (show (0 : ℝ) ≤ (j + 1 : ℕ) by positivity)
      push_cast at ht ⊢
      nlinarith [sq_nonneg (Real.sqrt (j + 1 : ℝ) - Real.sqrt j)]
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_range_sub (fun j : ℕ => Real.sqrt j)]
      simp

private noncomputable def bucket (N k : ℕ) : Bool × ℕ :=
  (decide (0 ≤ signedPhase k), ⌊(256 * N : ℝ) * |signedPhase k|⌋₊)

private theorem bucket_injective (N : ℕ) :
    Set.InjOn (bucket N) (↑(Finset.range N) : Set ℕ) := by
  intro k hk l hl h
  simp only [Finset.coe_range, Set.mem_Iio] at hk hl
  by_contra hne
  have hdiff := phase_difference hne
  have hden : 4 * |(k : ℝ) - l| + 1 ≤ 256 * (N : ℝ) := by
    have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have hl' : (l : ℝ) + 1 ≤ N := by exact_mod_cast hl
    rcases le_total (0 : ℝ) ((k : ℝ) - l) with hh | hh
    · rw [abs_of_nonneg hh]; linarith [Nat.cast_nonneg (α := ℝ) l]
    · rw [abs_of_nonpos hh]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hbig : 1 ≤ (256 * (N : ℝ)) * |signedPhase k - signedPhase l| := by
    calc
      1 ≤ _ := hdiff
      _ ≤ _ := by rw [mul_comm (256 * (N : ℝ))]; gcongr
  obtain ⟨hs, hj⟩ := Prod.mk.inj h
  have hj' : ⌊(256 * N : ℝ) * |signedPhase k|⌋₊ =
      ⌊(256 * N : ℝ) * |signedPhase l|⌋₊ := hj
  have small (i j : ℕ) (he : ⌊(256 * N : ℝ) * |signedPhase i|⌋₊ =
      ⌊(256 * N : ℝ) * |signedPhase j|⌋₊) :
      (256 * N : ℝ) * |signedPhase i| - (256 * N : ℝ) * |signedPhase j| < 1 := by
    have hh := Nat.lt_floor_add_one ((256 * N : ℝ) * |signedPhase i|)
    rw [he] at hh
    linarith [Nat.floor_le (by positivity : 0 ≤ (256 * N : ℝ) * |signedPhase j|)]
  have ha := small k l hj'
  have hb := small l k hj'.symm
  have same : (0 ≤ signedPhase k) ↔ (0 ≤ signedPhase l) := by simpa using hs
  rw [← abs_of_nonneg (by positivity : (0 : ℝ) ≤ 256 * N), ← abs_mul] at hbig
  by_cases hpos : 0 ≤ signedPhase k
  · rw [abs_of_nonneg hpos, abs_of_nonneg (same.mp hpos)] at ha hb
    have hcontra : |256 * (N : ℝ) * (signedPhase k - signedPhase l)| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    linarith
  · have hneg : signedPhase l ≤ 0 := le_of_not_ge (hpos ∘ same.mpr)
    rw [abs_of_nonpos (le_of_not_ge hpos), abs_of_nonpos hneg] at ha hb
    have hcontra : |256 * (N : ℝ) * (signedPhase k - signedPhase l)| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    linarith

private theorem close_passage_weight (N : ℕ) :
    (∑ k ∈ Finset.range N, (Real.sqrt |signedPhase k|)⁻¹) ≤ 1024 * (N : ℝ) := by
  classical
  let K := 256 * N
  let W (b : Bool × ℕ) : ℝ := Real.sqrt K * (Real.sqrt b.2)⁻¹
  let bins := (Finset.univ : Finset Bool) ×ˢ Finset.range (K+1)
  have hsub : (Finset.range N).image (bucket N) ⊆ bins := by
    intro b hb
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_univ _, Finset.mem_range.mpr ?_⟩
    have hc : (↑(bucket N k).2 : ℝ) ≤ (K : ℝ) := by
      calc
        _ ≤ (256 * N : ℝ) * |signedPhase k| := Nat.floor_le (by positivity)
        _ ≤ _ := by
          have h := abs_sub_round (phase k)
          change |signedPhase k| ≤ 1 / 2 at h
          dsimp [K]
          push_cast
          nlinarith [mul_nonneg (show (0 : ℝ) ≤ N by positivity) (sub_nonneg.mpr h)]
    exact Nat.lt_succ_of_le (by exact_mod_cast hc)
  calc
    _ ≤ ∑ k ∈ Finset.range N, W (bucket N k) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hk
      have hz := phase_from_zero k
      have hd : 0 < |signedPhase k| := by
        by_contra! h
        rw [le_antisymm h (abs_nonneg _), zero_mul] at hz
        norm_num at hz
      have hfloor : 1 ≤ (bucket N k).2 := by
        apply Nat.le_floor
        norm_num
        nlinarith [mul_nonneg (le_of_lt hd) (show 0 ≤ 256 * (N : ℝ) - (64 * k + 20) by linarith)]
      have hpos : 0 < Real.sqrt ((bucket N k).2 : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hp := Real.sqrt_pos.mpr hd
      dsimp only [W]
      rw [← div_eq_mul_inv, le_div_iff₀ hpos, inv_mul_eq_div, div_le_iff₀ hp]
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ K)]
      apply Real.sqrt_le_sqrt
      simpa [K, bucket] using (Nat.floor_le (by positivity : 0 ≤ (256 * N : ℝ) * |signedPhase k|))
    _ = ∑ b ∈ (Finset.range N).image (bucket N), W b := (Finset.sum_image (bucket_injective N)).symm
    _ ≤ ∑ b ∈ bins, W b := Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; dsimp [W]; positivity)
    _ = 2 * (Real.sqrt K * ∑ j ∈ Finset.range (K+1), (Real.sqrt (j : ℝ))⁻¹) := by
      simp [bins, Finset.sum_product, W, ← Finset.mul_sum, two_mul, mul_add]
    _ ≤ 2 * (Real.sqrt K * (2 * Real.sqrt K)) := by gcongr; exact sqrt_recip_sum K
    _ = _ := by
      have h := Real.sq_sqrt (show (0 : ℝ) ≤ K by positivity)
      dsimp [K] at *
      push_cast at *
      nlinarith

private noncomputable def radius (x : ℝ) : ℝ := |x - 1/4 - round (x - 1/4)|

private theorem sin_loss (x : ℝ) :
    8 * (radius x)^2 ≤ 1 - Real.sin (2 * Real.pi * x) := by
  let z := x - 1/4 - (round (x-1/4) : ℝ)
  have hz : |z| ≤ 1 / 2 := abs_sub_round _
  have hpi := Real.pi_pos
  have ht : |2 * Real.pi * z| ≤ Real.pi := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    nlinarith [mul_nonneg hpi.le (sub_nonneg.mpr hz)]
  have hc := Real.cos_le_one_sub_mul_cos_sq ht
  have he : Real.sin (2 * Real.pi * x) = Real.cos (2 * Real.pi * z) := by
    have hh := Real.cos_sub_int_mul_two_pi (2 * Real.pi * (x - 1/4)) (round (x - 1/4))
    rw [show 2 * Real.pi * z =
      2 * Real.pi * (x-1/4) - (round (x-1/4) : ℝ) * (2 * Real.pi) by dsimp [z]; ring, hh]
    rw [show 2 * Real.pi * x = (2 * Real.pi * (x-1/4)) + Real.pi/2 by ring,
      Real.sin_add_pi_div_two]
  change 8 * |z| ^ 2 ≤ _
  rw [sq_abs, he]
  have heq : 2 / Real.pi^2 * (2 * Real.pi * z)^2 = 8*z^2 := by
    field_simp; ring
  linarith only [hc, heq]

private theorem radius_unit {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |x - 1/4| ≤ 3 * radius x := by
  have h := abs_sub_round (x-1/4)
  obtain ⟨hl, hu⟩ := abs_le.mp h
  have hlow : (-1 : ℝ) < (round (x-1/4) : ℝ) := by linarith [hx.1]
  have hhi : (round (x-1/4) : ℝ) < 2 := by linarith [hx.2]
  have hi : (-1 : ℤ) < round (x-1/4) := by exact_mod_cast hlow
  have hj : round (x-1/4) < 2 := by exact_mod_cast hhi
  rcases (show round (x-1/4) = 0 ∨ round (x-1/4) = 1 by omega) with hh | hh
  · simp only [radius, hh, Int.cast_zero, sub_zero]; linarith [abs_nonneg (x-1/4)]
  · simp only [radius, hh, Int.cast_one]
    rw [abs_of_nonpos (by linarith [hx.2] : x-1/4-1 ≤ 0)]
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2]

private theorem passage_triangle (k : ℕ) (s : ℝ) :
    |signedPhase k| ≤ radius (Real.sqrt 2 * (k + s)) + Real.sqrt 2 * |s - 1/4| := by
  let y := Real.sqrt 2 * ((k : ℝ) + s)
  have hmin := round_le (phase k) (round (y-1/4))
  change |signedPhase k| ≤ _ at hmin
  calc
    _ ≤ _ := hmin
    _ = |(y - 1/4 - (round (y-1/4) : ℝ)) - Real.sqrt 2 * (s-1/4)| := by
      congr 1; dsimp [phase, y]; ring
    _ ≤ _ := by
      have h := abs_sub (y - 1/4 - (round (y-1/4) : ℝ)) (Real.sqrt 2 * (s-1/4))
      rwa [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)] at h

private noncomputable def loss (x y : ℝ) : ℝ :=
  2 - Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y)

private theorem loss_nonneg (x y : ℝ) : 0 ≤ loss x y := by
  dsimp [loss]; linarith [Real.sin_le_one (2*Real.pi*x), Real.sin_le_one (2*Real.pi*y)]

private theorem orbit_loss (k : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    |s-1/4| * |signedPhase k| ≤ 4 * loss s (Real.sqrt 2 * (k+s)) := by
  let y := Real.sqrt 2 * ((k : ℝ) + s)
  have h := passage_triangle k s
  have hrad := radius_unit hs
  have h1 := sin_loss s
  have h2 := sin_loss y
  have hs2 : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsum : |signedPhase k| ≤ radius y + 2 * |s-1/4| :=
    h.trans (add_le_add (le_refl (radius y)) (mul_le_mul_of_nonneg_right hs2 (abs_nonneg _)))
  have hprod := mul_le_mul_of_nonneg_left hsum (abs_nonneg (s-1/4))
  have hx2 := pow_le_pow_left₀ (abs_nonneg (s-1/4)) hrad 2
  change _ ≤ 4 * loss s y
  dsimp [loss]
  nlinarith [sq_nonneg (|s-1/4| - radius y)]

private theorem space_loss {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |s-1/4| * |t-1/4| ≤ loss s t := by
  have h1 := sin_loss s
  have h2 := sin_loss t
  have hs' := pow_le_pow_left₀ (abs_nonneg (s-1/4)) (radius_unit hs) 2
  have ht' := pow_le_pow_left₀ (abs_nonneg (t-1/4)) (radius_unit ht) 2
  dsimp [loss]
  nlinarith [sq_nonneg (|s-1/4| - |t-1/4|)]

private noncomputable def clipped (h x y : ℝ) : ℝ :=
  (Real.sqrt (max (loss x y) (h ^ 8)))⁻¹

private noncomputable def weight (r s : ℝ) : ℝ := |s-1/4| ^ (-r)

private theorem weight_int {r : ℝ} (hr : r < 1) :
    IntervalIntegrable (weight r) volume 0 1 := by
  have hi (a b : ℝ) : IntervalIntegrable (fun x : ℝ => x ^ (-r)) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hleft : IntervalIntegrable (fun x : ℝ => (1/4-x) ^ (-r)) volume 0 (1/4) := by
    convert (hi (1/4) 0).comp_sub_left (1/4) using 1 <;> norm_num
  have hright : IntervalIntegrable (fun x : ℝ => (x-1/4) ^ (-r)) volume (1/4) 1 := by
    convert (hi 0 (3/4)).comp_sub_right (1/4) using 1 <;> norm_num
  refine (hleft.congr_uIoo (g := weight r) ?_).trans (hright.congr_uIoo ?_)
  · intro x hx
    rw [Set.uIoo_of_le (by norm_num)] at hx
    dsimp [weight]
    rw [abs_of_nonpos (by linarith [hx.2] : x-1/4 ≤ 0)]
    ring_nf
  · intro x hx
    rw [Set.uIoo_of_le (by norm_num)] at hx
    dsimp [weight]
    rw [abs_of_nonneg (by linarith [hx.1] : 0 ≤ x-1/4)]

private theorem clipping_bound {D u v h : ℝ} (hu : 0 < u) (hv : 0 < v) (hh : 0 < h)
    (hprod : u*v ≤ 4*D) (hwidth : u^2 ≤ 2*D) :
    |(Real.sqrt D)⁻¹ - (Real.sqrt (max D (h^8)))⁻¹| ≤
      4 * h * u ^ (-(3/4 : ℝ)) * (Real.sqrt v)⁻¹ := by
  have hD : 0 < D := by nlinarith [mul_pos hu hv]
  by_cases hc : h^8 ≤ D
  · rw [max_eq_left hc, sub_self, abs_zero]; positivity
  rw [max_eq_right (le_of_not_ge hc), abs_of_nonneg]
  swap
  · apply sub_nonneg.mpr
    apply inv_anti₀ (Real.sqrt_pos.mpr hD)
    exact Real.sqrt_le_sqrt (le_of_not_ge hc)
  have hroot := Real.sqrt_le_sqrt hprod
  rw [Real.sqrt_mul hu.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)] at hroot
  norm_num at hroot
  have hbound : (Real.sqrt D)⁻¹ ≤ (2 * (Real.sqrt u)⁻¹) * (Real.sqrt v)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (Real.sqrt_pos.mpr hv), ← div_eq_mul_inv,
      le_div_iff₀ (Real.sqrt_pos.mpr hu)]
    rw [inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ (Real.sqrt_pos.mpr hD)]
    linarith
  have hw : u ≤ (2*h)^4 := by
    have : u ≤ 2*h^4 := by
      by_contra! he
      nlinarith [sq_nonneg (h^4), mul_pos (sub_pos.mpr he)
        (show 0 < u + 2*h^4 by positivity)]
    nlinarith [show 0 ≤ h^4 by positivity]
  have hquarter : u ^ (1/4 : ℝ) ≤ 2*h := by
    have hle := Real.rpow_le_rpow hu.le hw (by norm_num : (0 : ℝ) ≤ 1/4)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ 2*h)] at hle
    norm_num at hle ⊢
    exact hle
  have hid : (Real.sqrt u)⁻¹ = u^(1/4 : ℝ) * u^(-(3/4 : ℝ)) := by
    rw [← Real.rpow_add hu, Real.sqrt_eq_rpow, ← Real.rpow_neg hu.le]
    congr 1
    norm_num
  calc
    _ ≤ (Real.sqrt D)⁻¹ := sub_le_self _ (by positivity)
    _ ≤ _ := hbound
    _ = 2 * u^(1/4 : ℝ) * u^(-(3/4 : ℝ)) * (Real.sqrt v)⁻¹ := by rw [hid]; ring
    _ ≤ _ := by
      have hn := Real.rpow_nonneg hu.le (-(3/4 : ℝ))
      have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hquarter
        (by norm_num : (0 : ℝ) ≤ 2)) hn
      nlinarith [mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (Real.sqrt v)⁻¹)]

private theorem width_loss {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) :
    |s-1/4|^2 ≤ 2 * loss s y := by
  have h := pow_le_pow_left₀ (abs_nonneg (s-1/4)) (radius_unit hs) 2
  dsimp [loss]
  nlinarith [sin_loss s, Real.sin_le_one (2*Real.pi*y), sq_nonneg (radius s)]

private theorem orbit_clipping {h s : ℝ} (hh : 0 < h) (k : ℕ)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (hsc : s ≠ 1/4) :
    |kernel s (Real.sqrt 2*(k+s)) - clipped h s (Real.sqrt 2*(k+s))| ≤
      4*h* weight (3/4) s * (Real.sqrt |signedPhase k|)⁻¹ := by
  have hd : 0 < |signedPhase k| := by
    have hz := phase_from_zero k
    rcases (abs_nonneg (signedPhase k)).eq_or_lt with he | he
    · rw [← he, zero_mul] at hz; norm_num at hz
    · exact he
  exact clipping_bound (abs_pos.mpr (sub_ne_zero.mpr hsc)) hd hh
    (orbit_loss k hs) (width_loss hs _)

private theorem space_clipping {h s t : ℝ} (hh : 0 < h) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hsc : s ≠ 1/4) (htc : t ≠ 1/4) :
    |kernel s t - clipped h s t| ≤ 4*h*weight (3/4) s * weight (1/2) t := by
  have h := space_loss hs ht
  have h' := clipping_bound (abs_pos.mpr (sub_ne_zero.mpr hsc))
    (abs_pos.mpr (sub_ne_zero.mpr htc)) hh
    (show |s-1/4| * |t-1/4| ≤ 4*loss s t by linarith [loss_nonneg s t]) (width_loss hs t)
  simpa only [weight, kernel, clipped, loss, Real.rpow_neg (abs_nonneg _), ← Real.sqrt_eq_rpow] using h'

private theorem unit_compare {f g w : ℝ → ℝ} (fm : Measurable f) (gm : Measurable g)
    (hg : IntervalIntegrable g volume 0 1) (hw : IntervalIntegrable w volume 0 1)
    (hb : ∀ s ∈ Set.Icc (0 : ℝ) 1, s ≠ 1/4 → |f s - g s| ≤ w s) :
    IntervalIntegrable f volume 0 1 ∧
      |(∫ s in (0 : ℝ)..1, f s) - ∫ s in (0 : ℝ)..1, g s| ≤ ∫ s in (0 : ℝ)..1, w s := by
  have hae : (fun x => |f x - g x|) ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] w := by
    apply (ae_restrict_iff' measurableSet_Icc).2
    filter_upwards [show ∀ᵐ s : ℝ, s ≠ 1/4 from volume.ae_ne _] with s hs hmem
    exact hb s hmem hs
  have hae' := hae.filter_mono (ae_mono (Measure.restrict_mono Set.Ioc_subset_Icc_self (le_refl volume)))
  have hd : IntervalIntegrable (fun s => f s - g s) volume 0 1 := by
    apply hw.mono_fun' ((fm.sub gm).aestronglyMeasurable)
    rw [Set.uIoc_of_le (by norm_num : (0:ℝ) ≤ 1)]
    filter_upwards [hae'] with x hx
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using hx
  have hf : IntervalIntegrable f volume 0 1 := by
    simpa only [Pi.add_apply, sub_add_cancel] using hd.add hg
  refine ⟨hf, ?_⟩
  rw [← intervalIntegral.integral_sub hf hg]
  exact (intervalIntegral.abs_integral_le_integral_abs (by norm_num)).trans
    (intervalIntegral.integral_mono_ae_restrict (by norm_num) hd.abs hw hae)

private theorem clip_cont {h : ℝ} (hh : 0 < h) :
    Continuous (fun z : ℝ × ℝ => clipped h z.1 z.2) := by
  unfold clipped
  apply Continuous.inv₀
  · unfold loss; fun_prop
  · intro p
    apply (Real.sqrt_pos.mpr ?_).ne'
    exact lt_of_lt_of_le (by positivity : 0 < h^8) (le_max_right _ _)

private theorem kernel_meas : Measurable (fun z : ℝ × ℝ => kernel z.1 z.2) := by
  unfold kernel; fun_prop

private noncomputable def weightMass (r : ℝ) := ∫ s in (0:ℝ)..1, weight r s

private theorem weightMass_nonneg (r : ℝ) : 0 ≤ weightMass r := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro s _; exact Real.rpow_nonneg (abs_nonneg _) _

private theorem segment_error {h : ℝ} (hh : 0 < h) (k : ℕ) :
    IntervalIntegrable (fun s : ℝ => kernel s (Real.sqrt 2*(k+s))) volume 0 1 ∧
    |(∫ s in (0:ℝ)..1, kernel s (Real.sqrt 2*(k+s))) -
      (∫ s in (0:ℝ)..1, clipped h s (Real.sqrt 2*(k+s)))| ≤
        4*h*weightMass (3/4) * (Real.sqrt |signedPhase k|)⁻¹ := by
  have hc : Continuous (fun s : ℝ => clipped h s (Real.sqrt 2*(k+s))) :=
    by
    have hg : Continuous (fun s : ℝ => (s, Real.sqrt 2*((k:ℝ)+s))) := by fun_prop
    simpa only [Function.comp_def] using (clip_cont hh).comp hg
  have hm : Measurable (fun s : ℝ => kernel s (Real.sqrt 2*(k+s))) :=
    by
    have hg : Measurable (fun s : ℝ => (s, Real.sqrt 2*((k:ℝ)+s))) := by fun_prop
    simpa only [Function.comp_def] using kernel_meas.comp hg
  have hw := ((weight_int (r := 3/4) (by norm_num)).const_mul (4*h)).mul_const
    ((Real.sqrt |signedPhase k|)⁻¹)
  have he := unit_compare hm hc.measurable (hc.intervalIntegrable _ _) hw (fun _ hs hne => orbit_clipping hh k hs hne)
  simpa only [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, weightMass] using he

private theorem unit_meas {f : ℝ × ℝ → ℝ} (hm : Measurable f) :
    Measurable (fun s => ∫ t in (0:ℝ)..1, f (s,t)) := by
  simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem clip_bound {h : ℝ} (hh : 0 < h) {s t : ℝ} : |clipped h s t| ≤ (h^4)⁻¹ := by
    dsimp [clipped]
    rw [abs_of_nonneg (by positivity)]
    apply inv_anti₀ (by positivity)
    rw [← Real.sqrt_sq (by positivity : 0 ≤ h^4)]
    apply Real.sqrt_le_sqrt
    exact (le_of_eq (by ring)).trans (le_max_right _ _)

private theorem clip_space_int {h : ℝ} (hh : 0 < h) : IntervalIntegrable (fun s => ∫ t in (0:ℝ)..1, clipped h s t) volume 0 1 := by
    have hc := clip_cont hh
    have hi (s : ℝ) : Continuous (clipped h s) := by
      have hg : Continuous (fun t : ℝ => (s,t)) := by fun_prop
      simpa only [Function.comp_def] using hc.comp hg
    apply (intervalIntegrable_const (c := (h^4)⁻¹)).mono_fun' (unit_meas hc.measurable).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro s
    change ‖∫ t in (0:ℝ)..1, clipped h s t‖ ≤ (h^4)⁻¹
    rw [Real.norm_eq_abs]
    calc
      _ ≤ ∫ t in (0:ℝ)..1, |clipped h s t| := intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ _ in (0:ℝ)..1, (h^4)⁻¹ := intervalIntegral.integral_mono_on (by norm_num)
        ((hi s).abs.intervalIntegrable _ _) intervalIntegrable_const (fun _ _ => clip_bound hh)
      _ = _ := by simp

private theorem space_error {h : ℝ} (hh : 0 < h) :
    |spaceAverage - (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, clipped h s t)| ≤
      4*h*weightMass (1/2)*weightMass (3/4) := by
  have hc := clip_cont hh
  have hi (s : ℝ) : Continuous (clipped h s) :=
    by
    have hg : Continuous (fun t : ℝ => (s,t)) := by fun_prop
    simpa only [Function.comp_def] using hc.comp hg
  have hinner {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (hne : s ≠ 1/4) :
      |(∫ t in (0:ℝ)..1, kernel s t) - ∫ t in (0:ℝ)..1, clipped h s t| ≤
        4*h*weightMass (1/2) * weight (3/4) s := by
    have hm : Measurable (kernel s) := by
      have hg : Measurable (fun t : ℝ => (s,t)) := by fun_prop
      simpa only [Function.comp_def] using kernel_meas.comp hg
    have hg := ((hi s).intervalIntegrable (μ := volume) 0 1)
    have hw := (weight_int (r := 1/2) (by norm_num)).const_mul (4*h*weight (3/4) s)
    have hb := (unit_compare hm (hi s).measurable hg hw
      (fun t ht htc => space_clipping hh hs ht hne htc)).2
    rw [intervalIntegral.integral_const_mul] at hb
    dsimp only [weightMass]
    linarith
  have hci := clip_space_int hh
  have hw := (weight_int (r := 3/4) (by norm_num)).const_mul (4*h*weightMass (1/2))
  have he := (unit_compare (unit_meas kernel_meas) (unit_meas hc.measurable)
    hci hw (fun _ hs hne => hinner hs hne)).2
  simpa only [intervalIntegral.integral_const_mul, spaceAverage, weightMass] using he

private theorem rational_grid (M : ℕ) (hM : 0 < M) :
    ∃ p q : ℕ, 0 < q ∧ p.Coprime q ∧ q ≤ M ∧ M ≤ 4*q ∧
      |Real.sqrt 2 * q - p| ≤ 1/(M+1 : ℝ) := by
  obtain ⟨r, hr, hrM⟩ := Real.exists_rat_abs_sub_le_and_den_le (Real.sqrt 2) hM
  have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hm : (0 : ℝ) < M + 1 := by positivity
  rw [Rat.cast_def] at hr
  have he : |Real.sqrt 2 * r.den - r.num| ≤ 1/(M+1 : ℝ) := by
    calc
      _ = |Real.sqrt 2 - r.num / (r.den : ℝ)| * (r.den : ℝ) := by
        rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd]
        congr 1
        field_simp
      _ ≤ _ := by
        apply (mul_le_mul_of_nonneg_right hr hd.le).trans
        exact le_of_eq (by field_simp)
  have hsep := quadratic_separation r.num r.den (by exact_mod_cast r.pos.ne')
  push_cast at hsep
  rw [abs_of_pos hd] at hsep
  have hbig := hsep.trans (mul_le_mul_of_nonneg_right he (by positivity))
  rw [one_div, inv_mul_eq_div, le_div_iff₀ hm] at hbig
  have hM4 : M ≤ 4 * r.den := by
    exact_mod_cast (show (M:ℝ) ≤ 4 * r.den by linarith)
  have hinv : 1/(M+1 : ℝ) ≤ 1 := (div_le_iff₀ hm).mpr (by linarith [Nat.cast_nonneg (α := ℝ) M])
  have hroot : 1 ≤ Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hd1 : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hn : 0 ≤ r.num := by
    have := (abs_le.mp (he.trans hinv)).2
    exact_mod_cast (show (0:ℝ) ≤ r.num by nlinarith [mul_le_mul hroot hd1 zero_le_one (Real.sqrt_nonneg 2)])
  refine ⟨r.num.natAbs, r.den, r.pos, r.reduced, hrM, hM4, ?_⟩
  have hc : (r.num.natAbs : ℝ) = r.num := by
    have hi : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg hn
    simpa only [Int.cast_natCast] using congrArg (fun n : ℤ => (n:ℝ)) hi
  rwa [hc]

private theorem sum_deviation {a b : ℕ → ℝ} {n : ℕ} {c : ℝ}
    (h : ∀ k < n, |a k - b k| ≤ c) :
    |(∑ k ∈ Finset.range n, a k) - ∑ k ∈ Finset.range n, b k| ≤ (n:ℝ)*c := by
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by
    calc
      _ ≤ ∑ _ ∈ Finset.range n, c := Finset.sum_le_sum (fun k hk => h k (Finset.mem_range.mp hk))
      _ = _ := by simp)

private theorem grid_permutation {p q : ℕ} (hq : 0 < q) (hpq : p.Coprime q)
    {H : ℝ → ℝ} (hp : Function.Periodic H 1) (a : ℝ) :
    (∑ k ∈ Finset.range q, H (a + (p:ℝ)*k/q)) = ∑ j ∈ Finset.range q, H (a + j/q) := by
  let g (k : ℕ) := (p*k)%q
  have hin : Set.InjOn g (↑(Finset.range q) : Set ℕ) := by
    intro i hi j hj he
    have h' : p*i ≡ p*j [MOD q] := he
    have heq := h'.cancel_left_of_coprime hpq.symm
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (Finset.mem_range.mp hi),
      Nat.mod_eq_of_lt (Finset.mem_range.mp hj)] using heq
  have hm : (Finset.range q).image g = Finset.range q := by
    apply Finset.eq_of_subset_of_card_le
    · intro b hb
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_range.mpr (Nat.mod_lt _ hq)
    · rw [Finset.card_image_of_injOn hin]
  calc
    _ = ∑ k ∈ Finset.range q, H (a + (g k : ℝ)/q) := by
      apply Finset.sum_congr rfl
      intro k _
      have hd : (((p*k)%q : ℕ) : ℝ) + (q:ℝ) * ((p*k/q : ℕ) : ℝ) = (p:ℝ)*k := by
        exact_mod_cast Nat.mod_add_div (p*k) q
      have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
      rw [show a + (p:ℝ)*k/q = (a + (g k:ℝ)/q) + ((p*k/q : ℕ):ℝ)*1 by
        dsimp [g]; field_simp; nlinarith]
      exact hp.nat_mul (p*k/q) _
    _ = ∑ j ∈ (Finset.range q).image g, H (a + j/q) := (Finset.sum_image (f := fun j : ℕ => H (a+(j:ℝ)/q)) hin).symm
    _ = _ := by rw [hm]

private theorem quadrature {H : ℝ → ℝ} (hc : Continuous H) (hp : Function.Periodic H 1)
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, |H x - H y| ≤ L*|x-y|)
    (a : ℝ) (q : ℕ) (hq : 0 < q) :
    |(∑ j ∈ Finset.range q, H (a + j/q)) - q * (∫ t in (0:ℝ)..1, H t)| ≤ L := by
  let t (i : ℕ) : ℝ := a + i/q
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hstep (j : ℕ) : t (j+1) - t j = 1 / q := by dsimp [t]; push_cast; ring
  have hord (j : ℕ) : t j ≤ t (j+1) := by linarith [hstep j, one_div_pos.mpr hq']
  have hcell (j : ℕ) : |H (t j) - (q:ℝ)*(∫ x in t j..t (j+1), H x)| ≤ L/q := by
    have hdiff : |∫ x in t j..t (j+1), H (t j) - H x| ≤ (1/q)*(L/q) := by
      calc
        _ ≤ _ := intervalIntegral.abs_integral_le_integral_abs (hord j)
        _ ≤ ∫ _ in t j..t (j+1), (L/q) := by
          apply intervalIntegral.integral_mono_on (hord j)
            ((continuous_const.sub hc).abs.intervalIntegrable _ _) intervalIntegrable_const
          intro x hx
          have h := hlip (t j) x
          rw [abs_of_nonpos (sub_nonpos.mpr hx.1)] at h
          rw [div_eq_mul_one_div L]
          exact h.trans (mul_le_mul_of_nonneg_left (by linarith [hx.2, hstep j]) hL)
        _ = _ := by simp [intervalIntegral.integral_const, hstep, smul_eq_mul]; ring
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_eq_mul, hstep] at hdiff
    have hmul := mul_le_mul_of_nonneg_left hdiff hq'.le
    rw [← abs_of_pos hq', ← abs_mul, abs_of_pos hq'] at hmul
    have hEq : (q:ℝ) * (1/q * H (t j) - ∫ x in t j..t (j+1), H x) = H (t j) - (q:ℝ)*(∫ x in t j..t (j+1), H x) := by field_simp
    rw [hEq] at hmul
    exact hmul.trans_eq (by field_simp)
  have hs := sum_deviation (n := q) (fun j _ => hcell j)
  rw [← Finset.mul_sum, intervalIntegral.sum_integral_adjacent_intervals
    (fun k _ => hc.intervalIntegrable (t k) (t (k+1)))] at hs
  have hI : (∫ x in t 0..t q, H x) = ∫ x in (0:ℝ)..1, H x := by
    simpa [t, hq'.ne'] using hp.intervalIntegral_add_eq a 0
  rw [hI] at hs
  convert hs using 1
  field_simp

private theorem rotation_block {H : ℝ → ℝ} (hc : Continuous H) (hp : Function.Periodic H 1)
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, |H x - H y| ≤ L*|x-y|)
    {p q M : ℕ} (hq : 0 < q) (hpq : p.Coprime q) (hqM : q ≤ M)
    (he : |Real.sqrt 2 * q - p| ≤ 1/(M+1 : ℝ)) (a : ℝ) :
    |(∑ j ∈ Finset.range q, H (a + Real.sqrt 2*j)) - q * (∫ t in (0:ℝ)..1, H t)| ≤ 2*L := by
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hM' : (q:ℝ) ≤ M+1 := by linarith [show (q:ℝ) ≤ M by exact_mod_cast hqM]
  have herr := he.trans (one_div_le_one_div_of_le hq' hM')
  have hpnt (j : ℕ) (hj : j < q) :
      |H (a+Real.sqrt 2*j) - H (a+(p:ℝ)*j/q)| ≤ L*(1/q) := by
    apply (hlip _ _).trans
    apply mul_le_mul_of_nonneg_left _ hL
    rw [show a+Real.sqrt 2*j - (a+(p:ℝ)*j/q) = (Real.sqrt 2*q-p)*((j:ℝ)/q) by field_simp; ring]
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ j/q)]
    exact (mul_le_mul_of_nonneg_left ((div_le_one hq').mpr (by exact_mod_cast hj.le))
      (abs_nonneg _)).trans (by simpa using herr)
  have hs := sum_deviation hpnt
  rw [grid_permutation hq hpq hp] at hs
  have hb := quadrature hc hp hL hlip a q hq
  have hd := abs_sub_le (∑ j ∈ Finset.range q, H (a+Real.sqrt 2*j))
    (∑ j ∈ Finset.range q, H (a+(j:ℝ)/q)) ((q:ℝ)*(∫ t in (0:ℝ)..1, H t))
  calc
    _ ≤ _ := hd
    _ ≤ _ := add_le_add hs hb
    _ = _ := by field_simp; ring

private theorem clip_lipschitz {h : ℝ} (hh : 0 < h) (s x y : ℝ) :
    |clipped h s x - clipped h s y| ≤ (2 * Real.pi / h^12) * |x-y| := by
  let A := Real.sqrt (max (loss s x) (h^8))
  let B := Real.sqrt (max (loss s y) (h^8))
  have hr (z : ℝ) : h^4 ≤ Real.sqrt (max (loss s z) (h^8)) := by
    calc
      _ = Real.sqrt ((h^4)^2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ _ := Real.sqrt_le_sqrt ((le_of_eq (by ring)).trans (le_max_right _ _))
  have hA : 0 < A := lt_of_lt_of_le (by positivity : 0 < h^4) (hr x)
  have hB : 0 < B := lt_of_lt_of_le (by positivity : 0 < h^4) (hr y)
  have hab : h^12 ≤ A*B*(A+B) := by
    have hAB := mul_le_mul (hr x) (hr y) (by positivity) hA.le
    have hsum : h^4 ≤ A+B := by linarith [show h^4 ≤ A from hr x]
    have hprod := mul_le_mul hAB hsum (by positivity) (mul_nonneg hA.le hB.le)
    change h^12 ≤ Real.sqrt (max (loss s x) (h^8)) * Real.sqrt (max (loss s y) (h^8)) * (A+B)
    apply le_trans _ hprod
    exact le_of_eq (by ring)
  have hid : |A⁻¹-B⁻¹| *(A*B*(A+B)) = |A^2-B^2| := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ A*B*(A+B)), ← abs_mul, abs_sub_comm (A^2) (B^2)]
    congr 1; field_simp; ring
  have hAsq : A^2 = max (loss s x) (h^8) := Real.sq_sqrt (le_trans (by positivity) (le_max_right _ _))
  have hBsq : B^2 = max (loss s y) (h^8) := Real.sq_sqrt (le_trans (by positivity) (le_max_right _ _))
  have hsin := Real.abs_sin_sub_sin_le (2*Real.pi*y) (2*Real.pi*x)
  have hloss : |loss s x - loss s y| ≤ 2*Real.pi*|x-y| := by
    have he : loss s x - loss s y = Real.sin (2*Real.pi*y) - Real.sin (2*Real.pi*x) := by
      unfold loss; ring
    rw [he]
    apply hsin.trans_eq
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi), abs_sub_comm]
  have hsquare : |A^2-B^2| ≤ 2*Real.pi*|x-y| := by
    rw [hAsq, hBsq]
    exact (abs_max_sub_max_le_abs _ _ _).trans hloss
  have bound := (mul_le_mul_of_nonneg_left hab (abs_nonneg (A⁻¹-B⁻¹))).trans (hid.le.trans hsquare)
  change |A⁻¹-B⁻¹| ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < h^12)]
  exact bound

private theorem clip_periodic (h s : ℝ) : Function.Periodic (clipped h s) 1 := by
  intro y
  simp only [clipped, loss, mul_add, mul_one, Real.sin_add_two_pi]

private theorem clip_integral_block {h : ℝ} (hh : 0 < h) {p q M : ℕ}
    (hq : 0 < q) (hpq : p.Coprime q) (hqM : q ≤ M)
    (he : |Real.sqrt 2 * q - p| ≤ 1/(M+1 : ℝ)) (k : ℕ) :
    |(∑ j ∈ Finset.range q, ∫ s in (0:ℝ)..1, clipped h s (Real.sqrt 2*((k+j:ℕ)+s))) -
      (q:ℝ) * (∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, clipped h s t)| ≤
        2 * (2*Real.pi/h^12) := by
  let F (j : ℕ) (s : ℝ) := clipped h s (Real.sqrt 2*((k+j:ℕ)+s))
  let G (s : ℝ) := (q:ℝ) * ∫ t in (0:ℝ)..1, clipped h s t
  have hf (j : ℕ) : Continuous (F j) := by
    have ht : Continuous (fun s : ℝ => (s, Real.sqrt 2*((k+j:ℕ)+s))) := by fun_prop
    simpa only [F, Function.comp_def] using (clip_cont hh).comp ht
  have hpoint (s : ℝ) : |(∑ j ∈ Finset.range q, F j s) - G s| ≤ 2*(2*Real.pi/h^12) := by
    have ht : Continuous (fun t:ℝ => (s,t)) := by fun_prop
    have hc : Continuous (clipped h s) := by
      simpa only [Function.comp_def] using (clip_cont hh).comp ht
    have hb := rotation_block hc (clip_periodic h s) (by positivity)
      (clip_lipschitz hh s) hq hpq hqM he (Real.sqrt 2*((k:ℝ)+s))
    have ha (j : ℕ) : Real.sqrt 2*((k+j:ℕ)+s) = Real.sqrt 2*((k:ℝ)+s) + Real.sqrt 2*j := by
      push_cast; ring
    simpa only [F, G, ha] using hb
  have hsum : IntervalIntegrable (fun s => ∑ j ∈ Finset.range q, F j s) volume 0 1 :=
    (continuous_finsetSum _ (fun j _ => hf j)).intervalIntegrable _ _
  have hg : IntervalIntegrable G volume 0 1 := (clip_space_int hh).const_mul q
  change |(∑ j ∈ Finset.range q, ∫ s in (0:ℝ)..1, F j s) - _| ≤ _
  rw [← intervalIntegral.integral_finsetSum (fun j _ => (hf j).intervalIntegrable _ _),
    ← intervalIntegral.integral_const_mul]
  change |(∫ s in (0:ℝ)..1, ∑ j ∈ Finset.range q, F j s) - (∫ s in (0:ℝ)..1, G s)| ≤ _
  rw [← intervalIntegral.integral_sub hsum hg]
  calc
    _ ≤ _ := intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ _ in (0:ℝ)..1, 2*(2*Real.pi/h^12) :=
      intervalIntegral.integral_mono_on (by norm_num) (hsum.sub hg).abs
        intervalIntegrable_const (fun s _ => hpoint s)
    _ = _ := by simp

private noncomputable def trajectory (x : ℝ) := kernel x (Real.sqrt 2*x)

private noncomputable def pathIntegral (T : ℝ) := ∫ x in (0:ℝ)..T, trajectory x

private noncomputable def passage (k : ℕ) := ∫ s in (0:ℝ)..1, kernel s (Real.sqrt 2*(k+s))

private noncomputable def clippedPassage (h : ℝ) (k : ℕ) :=
  ∫ s in (0:ℝ)..1, clipped h s (Real.sqrt 2*(k+s))

private noncomputable def clippedArea (h : ℝ) := ∫ s in (0:ℝ)..1, ∫ t in (0:ℝ)..1, clipped h s t

private theorem trajectory_shift (s : ℝ) (k : ℕ) :
    trajectory (s + k) = kernel s (Real.sqrt 2*(k+s)) := by
  have hsin : Real.sin (2*Real.pi*(s+k)) = Real.sin (2*Real.pi*s) := by
    rw [show 2*Real.pi*(s+k) = 2*Real.pi*s + k*(2*Real.pi) by ring, Real.sin_add_nat_mul_two_pi]
  unfold trajectory kernel
  rw [hsin, add_comm s (k:ℝ)]

private theorem trajectory_cell_int (k : ℕ) :
    IntervalIntegrable trajectory volume (k:ℝ) ((k+1:ℕ):ℝ) := by
  have h := (segment_error (h := 1) (by norm_num) k).1
  simp_rw [← trajectory_shift] at h
  simpa [add_comm] using (IntervalIntegrable.comp_add_right_iff (a := 0) (b := 1)
    (c := (k:ℝ)) (f := trajectory)).mp h

private theorem trajectory_int (N : ℕ) : IntervalIntegrable trajectory volume 0 N := by
  simpa only [Nat.cast_zero] using IntervalIntegrable.trans_iterate (a := fun k : ℕ => (k:ℝ))
    (n := N) (fun k _ => trajectory_cell_int k)

private theorem path_sum (N : ℕ) : pathIntegral N = ∑ k ∈ Finset.range N, passage k := by
  have he (k : ℕ) : passage k = ∫ x in (k:ℝ)..((k+1:ℕ):ℝ), trajectory x := by
    unfold passage
    simp_rw [← trajectory_shift]
    simp [intervalIntegral.integral_comp_add_right, add_comm]
  simp_rw [he]
  simpa only [Nat.cast_zero, pathIntegral] using (intervalIntegral.sum_integral_adjacent_intervals
    (a := fun k : ℕ => (k:ℝ)) (n := N) (fun k _ => trajectory_cell_int k)).symm

private theorem block_repeat (v : ℕ → ℝ) (q B : ℕ) (target err : ℝ)
    (hh : ∀ k : ℕ, |(∑ j ∈ Finset.range q, v (k+j)) - target| ≤ err) :
    |(∑ i ∈ Finset.range (B*q), v i) - B*target| ≤ B*err := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, Nat.cast_succ]
    have h := hh (B*q)
    calc
      _ = |((∑ i ∈ Finset.range (B*q), v i)-B*target) +
        ((∑ j ∈ Finset.range q, v (B*q+j))-target)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add ih h
      _ = _ := by ring

private noncomputable def errorConstant :=
  4096 * weightMass (3/4) + 4 * weightMass (1/2) * weightMass (3/4)

private theorem errorConstant_nonneg : 0 ≤ errorConstant := by
  unfold errorConstant
  have := weightMass_nonneg (1/2); have := weightMass_nonneg (3/4); positivity

private theorem block_time_error {h : ℝ} (hh : 0 < h) {p q M : ℕ} (hq : 0 < q)
    (hpq : p.Coprime q) (hqM : q ≤ M) (he : |Real.sqrt 2*q-p| ≤ 1/(M+1:ℝ)) (B : ℕ) :
    |pathIntegral (B*q:ℕ) - ((B*q:ℕ):ℝ)*spaceAverage| ≤
      ((B*q:ℕ):ℝ)*(errorConstant*h + 4*Real.pi/(q*h^12)) := by
  let N := B*q
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hsum : |(∑ k ∈ Finset.range N, passage k) - ∑ k ∈ Finset.range N, clippedPassage h k|
      ≤ 4096*h*weightMass (3/4)*N := by
    rw [← Finset.sum_sub_distrib]
    have hweight := close_passage_weight N
    calc
      _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.range N, 4*h*weightMass (3/4)*(Real.sqrt |signedPhase k|)⁻¹ :=
        Finset.sum_le_sum (fun k _ => (segment_error hh k).2)
      _ = 4*h*weightMass (3/4) * ∑ k ∈ Finset.range N, (Real.sqrt |signedPhase k|)⁻¹ :=
        (Finset.mul_sum ..).symm
      _ ≤ 4*h*weightMass (3/4)*(1024*N) := mul_le_mul_of_nonneg_left hweight
        (mul_nonneg (by positivity) (weightMass_nonneg _))
      _ = _ := by ring
  have hreg := block_repeat (clippedPassage h) q B ((q:ℝ)*clippedArea h)
    (2*(2*Real.pi/h^12)) (fun k => clip_integral_block hh hq hpq hqM he k)
  have hspace := space_error hh
  have harea : |(N:ℝ)*clippedArea h - (N:ℝ)*spaceAverage| ≤
      (N:ℝ)*(4*h*weightMass (1/2)*weightMass (3/4)) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ N), abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hspace (by positivity)
  rw [path_sum]
  change |(∑ k ∈ Finset.range N, passage k) - (N:ℝ)*spaceAverage| ≤ _
  have hreg' : |(∑ k ∈ Finset.range N, clippedPassage h k) - (N:ℝ)*clippedArea h| ≤
      (B:ℝ)*(2*(2*Real.pi/h^12)) := by simpa only [N, Nat.cast_mul, mul_assoc] using hreg
  calc
    _ ≤ |(∑ k ∈ Finset.range N, passage k) - ∑ k ∈ Finset.range N, clippedPassage h k| +
        |(∑ k ∈ Finset.range N, clippedPassage h k) - (N:ℝ)*spaceAverage| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add hsum (abs_sub_le _ ((N:ℝ)*clippedArea h) _)
    _ ≤ 4096*h*weightMass (3/4)*N + ((B:ℝ)*(2*(2*Real.pi/h^12)) + (N:ℝ)*(4*h*weightMass (1/2)*weightMass (3/4))) :=
      add_le_add (le_refl _) (add_le_add hreg' harea)
    _ = _ := by dsimp [N, errorConstant]; push_cast; field_simp; ring

private theorem path_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    pathIntegral a ≤ pathIntegral b := by
  obtain ⟨N, hN⟩ := exists_nat_ge b
  have hN' := ha.trans (hab.trans hN)
  have hi : IntervalIntegrable trajectory volume 0 b := (trajectory_int N).mono_set (by
    rw [Set.uIcc_of_le (ha.trans hab), Set.uIcc_of_le hN']
    exact Set.Icc_subset_Icc le_rfl hN)
  apply intervalIntegral.integral_mono_interval le_rfl ha hab _ hi
  exact Filter.Eventually.of_forall fun x => inv_nonneg.mpr (Real.sqrt_nonneg _)

private theorem space_nonneg : 0 ≤ spaceAverage := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro x _
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro y _
  exact inv_nonneg.mpr (Real.sqrt_nonneg _)

private noncomputable def comparisonConstant : ℝ := errorConstant + 32*Real.pi

private theorem comparisonConstant_pos : 0 < comparisonConstant := by
  unfold comparisonConstant; linarith [errorConstant_nonneg, Real.pi_pos]

private theorem all_times {T : ℝ} (hT : 1 ≤ T) :
    |timeAverage T - spaceAverage| ≤ (2*comparisonConstant+spaceAverage) / T^(1/26 : ℝ) := by
  let x := T^(1/26 : ℝ)
  have hT' : 0 < T := by linarith
  have hx1 : 1 ≤ x := Real.one_le_rpow hT (by norm_num)
  have hx : 0 < x := by linarith
  have hX : x^26 = T := by
    dsimp [x]; rw [← Real.rpow_mul_natCast hT'.le]; norm_num
  let M := ⌊x^13⌋₊
  have hm1 : 1 ≤ M := Nat.le_floor (by simpa using (one_le_pow₀ hx1 (n := 13)))
  have hmlo : (M:ℝ) ≤ x^13 := Nat.floor_le (by positivity)
  have hmhi : x^13 ≤ 2*(M:ℝ) := by
    have hm : (1:ℝ) ≤ M := by exact_mod_cast hm1
    linarith [show x^13 < (M:ℝ)+1 from Nat.lt_floor_add_one _]
  obtain ⟨p,q,hq,hpq,hqM,hM4,he⟩ := rational_grid M hm1
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hqlo : x^13 ≤ 8*(q:ℝ) := by linarith [show (M:ℝ) ≤ 4*q by exact_mod_cast hM4]
  have hqhi : (q:ℝ) ≤ x^13 := (show (q:ℝ) ≤ M by exact_mod_cast hqM).trans hmlo
  have hqshort : (q:ℝ) ≤ T / x := by
    rw [le_div_iff₀ hx, ← hX]
    calc
      _ ≤ x^13*x := mul_le_mul_of_nonneg_right hqhi hx.le
      _ = x^14 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx1 (by norm_num)
  have hqT : (q:ℝ) ≤ T := hqshort.trans ((div_le_self hT'.le hx1))
  let B := ⌊T/q⌋₊
  let a := ((B*q : ℕ) : ℝ)
  let b := (((B+1)*q : ℕ) : ℝ)
  have hal : a ≤ T := by
    have hl : (B:ℝ) ≤ T/q := Nat.floor_le (by positivity)
    simpa only [a, Nat.cast_mul] using (le_div_iff₀ hq').mp hl
  have hub : T ≤ b := by
    have hu : T/q < (B:ℝ)+1 := Nat.lt_floor_add_one _
    simpa only [b, Nat.cast_mul, Nat.cast_add, Nat.cast_one] using ((div_lt_iff₀ hq').mp hu).le
  have hgap : b = a + q := by dsimp [a,b]; push_cast; ring
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hr : (4*Real.pi)/((q:ℝ)*(x⁻¹)^12) ≤ (32*Real.pi)/x := by
    calc
      _ = (4*Real.pi/x) * (x^13 / q) := by field_simp
      _ ≤ (4*Real.pi/x)*8 :=
        mul_le_mul_of_nonneg_left ((div_le_iff₀ hq').mpr hqlo) (by positivity)
      _ = _ := by ring
  have hrate : errorConstant*x⁻¹ + 4*Real.pi/((q:ℝ)*(x⁻¹)^12) ≤ comparisonConstant/x := by
    calc
      _ ≤ _ := add_le_add (le_refl _) hr
      _ = _ := by unfold comparisonConstant; ring
  have hnear (c : ℝ) (hc : 0 ≤ c) (hcT : c ≤ 2*T) (hd : |c-T| ≤ q)
      (herr : |pathIntegral c - c*spaceAverage| ≤
        c*(errorConstant*x⁻¹ + 4*Real.pi/((q:ℝ)*(x⁻¹)^12))) :
      |pathIntegral c - T*spaceAverage| ≤ T*((2*comparisonConstant+spaceAverage)/x) := by
    have harea : |c*spaceAverage - T*spaceAverage| ≤ T/x*spaceAverage := by
      rw [← sub_mul, abs_mul, abs_of_nonneg space_nonneg]
      exact mul_le_mul_of_nonneg_right (hd.trans hqshort) space_nonneg
    calc
      _ ≤ _ := abs_sub_le _ (c*spaceAverage) _
      _ ≤ (2*T)*(comparisonConstant/x) + T/x*spaceAverage := add_le_add
        (herr.trans ((mul_le_mul_of_nonneg_left hrate hc).trans (mul_le_mul_of_nonneg_right hcT
          (div_nonneg comparisonConstant_pos.le hx.le)))) harea
      _ = _ := by ring
  have hla := hnear a ha0 (by linarith)
    (by rw [abs_of_nonpos (sub_nonpos.mpr hal)]; linarith)
    (block_time_error (inv_pos.mpr hx) hq hpq hqM he B)
  have hub' := hnear b (by linarith) (by linarith)
    (by rw [abs_of_nonneg (sub_nonneg.mpr hub)]; linarith)
    (block_time_error (inv_pos.mpr hx) hq hpq hqM he (B+1))
  have habs : |pathIntegral T - T*spaceAverage| ≤ T*((2*comparisonConstant+spaceAverage)/x) := by
    obtain ⟨hl,_⟩ := abs_le.mp hla
    obtain ⟨_,hu⟩ := abs_le.mp hub'
    exact abs_le.mpr ⟨by linarith [path_mono ha0 hal], by linarith [path_mono hT'.le hub]⟩
  change |pathIntegral T / T - spaceAverage| ≤ (2*comparisonConstant+spaceAverage)/x
  rw [show pathIntegral T / T - spaceAverage = (pathIntegral T - T*spaceAverage)/T by field_simp,
    abs_div, abs_of_pos hT', div_le_iff₀ hT']
  simpa only [mul_comm T] using habs

end OMA.S_mo_300854

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_300854.main := by
  let C := 2*OMA.S_mo_300854.comparisonConstant + OMA.S_mo_300854.spaceAverage
  have hC : 0 < C := by dsimp [C]; linarith [OMA.S_mo_300854.comparisonConstant_pos, OMA.S_mo_300854.space_nonneg]
  have err : ∀ᶠ T : ℝ in atTop, |OMA.S_mo_300854.timeAverage T - OMA.S_mo_300854.spaceAverage| ≤ C / T^(1/26 : ℝ) :=
    (eventually_ge_atTop (1:ℝ)).mono fun _ h => OMA.S_mo_300854.all_times h
  refine ⟨tendsto_iff_dist_tendsto_zero.mpr ?_, 1/26, ⟨by norm_num, by norm_num⟩, C, hC, err⟩
  have ht : Tendsto (fun T : ℝ => C / T^(1/26 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, div_eq_mul_inv, mul_zero] using tendsto_const_nhds (x := C) |>.mul
      ((tendsto_inv_atTop_zero).comp (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/26)))
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (by simpa only [Real.dist_eq] using err) ht
