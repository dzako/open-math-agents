import OMAReductions.R_oeis_a075788_R1_H3_R1

-- Step oeis-a075788.R1.H3.R1.H2: hypothesis H2 of reduction oeis-a075788.R1.H3.R1
-- Credit: @zepedroc
-- H2 := ∀ x y : ℕ, x ^ 2 ≠ y ^ 3 + 82

namespace Mordell82Cubic

-- The multiplication table for the basis 1, θ, θ²/3, where θ³ + 3θ = 18.
private structure C where
  a : ℤ
  b : ℤ
  c : ℤ
  deriving DecidableEq

private theorem C.ext {x y : C} (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp_all

private instance : Zero C := ⟨⟨0, 0, 0⟩⟩
private instance : One C := ⟨⟨1, 0, 0⟩⟩
private instance : Add C := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩
private instance : Neg C := ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩
private instance : Mul C := ⟨fun x y => ⟨x.a * y.a + 6 * (x.b * y.c + x.c * y.b),
  x.a * y.b + x.b * y.a - x.b * y.c - x.c * y.b + 2 * x.c * y.c,
  x.a * y.c + x.c * y.a + 3 * x.b * y.b - x.c * y.c⟩⟩

private instance : AddCommGroup C where
  sub x y := x + -y
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc x y z := by apply C.ext <;> change _ + _ + _ = _ + (_ + _) <;> ring
  zero_add x := by apply C.ext <;> change 0 + _ = _ <;> ring
  add_zero x := by apply C.ext <;> change _ + 0 = _ <;> ring
  neg_add_cancel x := by apply C.ext <;> change -_ + _ = 0 <;> ring
  add_comm x y := by apply C.ext <;> change _ + _ = _ + _ <;> ring

private instance : AddGroupWithOne C where
  natCast n := ⟨n, 0, 0⟩
  intCast n := ⟨n, 0, 0⟩

@[simp] private theorem a_add (x y : C) : (x + y).a = x.a + y.a := rfl
@[simp] private theorem b_add (x y : C) : (x + y).b = x.b + y.b := rfl
@[simp] private theorem c_add (x y : C) : (x + y).c = x.c + y.c := rfl
@[simp] private theorem a_zero : (0 : C).a = 0 := rfl
@[simp] private theorem b_zero : (0 : C).b = 0 := rfl
@[simp] private theorem c_zero : (0 : C).c = 0 := rfl
@[simp] private theorem a_one : (1 : C).a = 1 := rfl
@[simp] private theorem b_one : (1 : C).b = 0 := rfl
@[simp] private theorem c_one : (1 : C).c = 0 := rfl
@[simp] private theorem a_mul (x y : C) : (x * y).a =
  x.a * y.a + 6 * (x.b * y.c + x.c * y.b) := rfl
@[simp] private theorem b_mul (x y : C) : (x * y).b =
  x.a * y.b + x.b * y.a - x.b * y.c - x.c * y.b + 2 * x.c * y.c := rfl
@[simp] private theorem c_mul (x y : C) : (x * y).c =
  x.a * y.c + x.c * y.a + 3 * x.b * y.b - x.c * y.c := rfl
@[simp] private theorem a_int (n : ℤ) : (n : C).a = n := rfl
@[simp] private theorem b_int (n : ℤ) : (n : C).b = 0 := rfl
@[simp] private theorem c_int (n : ℤ) : (n : C).c = 0 := rfl

private instance : CommRing C where
  npow := npowRec
  left_distrib x y z := by apply C.ext <;> simp <;> ring
  right_distrib x y z := by apply C.ext <;> simp <;> ring
  zero_mul x := by apply C.ext <;> simp
  mul_zero x := by apply C.ext <;> simp
  mul_assoc x y z := by apply C.ext <;> simp <;> ring
  one_mul x := by apply C.ext <;> simp
  mul_one x := by apply C.ext <;> simp
  mul_comm x y := by apply C.ext <;> simp <;> ring

private def normC (x : C) : ℤ :=
  x.a ^ 3 - 2 * x.a ^ 2 * x.c + 3 * x.a * x.b ^ 2 - 18 * x.a * x.b * x.c +
    x.a * x.c ^ 2 + 18 * x.b ^ 3 + 6 * x.b * x.c ^ 2 + 12 * x.c ^ 3

private def normMap : C →* ℤ where
  toFun := normC
  map_one' := by decide
  map_mul' x y := by simp [normC]; ring

private def unitC : Cˣ := ⟨⟨9577, 2675, 3579⟩, ⟨-71, 7, 33⟩, by decide, by decide⟩

private theorem unitC_norm : normMap (unitC : C) = 1 := by decide

private theorem root_exists : ∃ t : ℝ, 2 < t ∧ t < 9 / 4 ∧ t ^ 3 + 3 * t = 18 := by
  let f (t : ℝ) := t ^ 3 + 3 * t
  have hc : ContinuousOn f (Set.Icc 2 (9 / 4)) := by
    fun_prop
  have hi : (18 : ℝ) ∈ Set.Icc (f 2) (f (9 / 4)) := by norm_num [f]
  obtain ⟨t, ⟨hl, hh⟩, ht⟩ := intermediate_value_Icc (by norm_num) hc hi
  refine ⟨t, lt_of_le_of_ne hl ?_, lt_of_le_of_ne hh ?_, ht⟩
  · intro h
    norm_num [← h, f] at ht
  · intro h
    norm_num [h, f] at ht

private noncomputable def realMap (t : ℝ) (ht : t ^ 3 + 3 * t = 18) : C →+* ℝ where
  toFun x := x.a + x.b * t + x.c * t ^ 2 / 3
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp; ring
  map_mul' x y := by
    simp only [a_mul, b_mul, c_mul, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat]
    linear_combination
      ((x.b : ℝ) * y.c / 3 + x.c * y.b / 3 + x.c * y.c * t / 9) * (Eq.symm ht)

private theorem norm_factor (t : ℝ) (ht : t ^ 3 + 3 * t = 18) (x : C) :
    (normC x : ℝ) = realMap t ht x *
      (((x.a : ℝ) - x.b * t / 2 - x.c * (t ^ 2 / 6 + 1)) ^ 2 +
        (3 + 3 * t ^ 2 / 4) * ((x.b : ℝ) - x.c * t / 3) ^ 2) := by
  simp only [normC, realMap, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
  push_cast
  ring_nf at ht ⊢
  linear_combination
    ((x.c : ℝ)^3 * (t^3 / 27 + t / 9 + 2/3) + (- x.a * x.c * x.b) +
      x.b^3 + x.b * x.c^2 / 3) * (-ht)


private theorem realMap_zpow (t : ℝ) (ht : t ^ 3 + 3 * t = 18) (u : Cˣ) (n : ℤ) :
    realMap t ht ((u ^ n : Cˣ) : C) = realMap t ht (u : C) ^ n := by
  change ((Units.map (realMap t ht).toMonoidHom (u ^ n) : ℝˣ) : ℝ) = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val]
  rfl

private theorem norm_zpow (u : Cˣ) (hu : normMap (u : C) = 1) (n : ℤ) :
    normMap ((u ^ n : Cˣ) : C) = 1 := by
  have hh : Units.map normMap u = 1 := Units.ext hu
  change ((Units.map normMap (u ^ n) : ℤˣ) : ℤ) = 1
  rw [map_zpow, hh, one_zpow]
  rfl

private def unitOfNorm (x : C) (hx : normMap x = 1) : Cˣ := by
  let y : C := ⟨(x.a - x.c) ^ 2 - 3 * x.b * (2 * x.c - x.b),
    x.c * (2 * x.c - x.b) - x.b * (x.a - x.c), 3 * x.b ^ 2 - x.c * (x.a - x.c)⟩
  have ha : x * y = 1 := by
    have hn : normC x = 1 := hx
    apply C.ext
    · simp [y, normC] at hn ⊢
      linear_combination hn
    · simp [y]; ring
    · simp [y]; ring
  exact ⟨x, y, ha, mul_comm x y ▸ ha⟩

private theorem small_norm_table (a : Fin 9) (b : Fin 4) (c : Fin 5)
    (h : normC ⟨a.val, b.val, c.val⟩ = 1) : a = 1 ∧ b = 0 ∧ c = 0 := by
  revert a b c
  decide

private theorem small_unit (t : ℝ) (ht : t ^ 3 + 3 * t = 18) (htl : 2 < t) (hth : t < 9 / 4)
    (x : C) (hn : normMap x = 1) (hl : 1 ≤ realMap t ht x)
    (hh : realMap t ht x ≤ 13) : x = 1 := by
  let h := realMap t ht x
  let v : ℝ := x.b - x.c * t / 3
  let w : ℝ := x.a - x.b * t / 2 - x.c * (t ^ 2 / 6 + 1)
  have ht2 : 4 < t ^ 2 := by nlinarith
  have ht3 : 0 ≤ t / 3 := by positivity
  have hpos : 0 < t ^ 2 + 1 := by positivity
  change 1 ≤ h at hl
  change h ≤ 13 at hh
  have hz : h * (w ^ 2 + (3 + 3 * t ^ 2 / 4) * v ^ 2) = 1 := by
    have hn' : normC x = 1 := hn
    simpa [hn', h, v, w] using (norm_factor t ht x).symm
  have hb : w ^ 2 + (3 + 3 * t ^ 2 / 4) * v ^ 2 ≤ 1 := by
    have hm := mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ w ^ 2 + (3 + 3 * t ^ 2 / 4) * v ^ 2 by positivity)
    nlinarith only [hz, hm]
  have hw : -1 ≤ w ∧ w ≤ 1 := by
    have ww : w ^ 2 ≤ 1 := by
      have hnon := mul_nonneg (show 0 ≤ 3 + 3 * t ^ 2 / 4 by positivity) (sq_nonneg v)
      linarith only [hb, hnon]
    constructor <;> nlinarith
  have hv : -1 / 2 ≤ v ∧ v ≤ 1 / 2 := by
    have hnon := mul_nonneg (show 0 ≤ (3 + 3 * t ^ 2 / 4) - 6 by linarith)
      (sq_nonneg v)
    have hvv : 6 * v ^ 2 ≤ 1 := by nlinarith only [hb, hnon, sq_nonneg w]
    constructor <;> nlinarith
  have htv : -9 / 8 ≤ t * v ∧ t * v ≤ 9 / 8 := by
    have htpos : 0 ≤ t := by linarith
    constructor
    · nlinarith only [mul_nonneg htpos (show 0 ≤ v + 1 / 2 by linarith [hv.1]), hth]
    · nlinarith only [mul_nonneg htpos (show 0 ≤ 1 / 2 - v by linarith [hv.2]), hth]
  have hc_id : (x.c : ℝ) * (t ^ 2 + 1) = h - w - 3 * t * v / 2 := by
    dsimp [h, realMap, v, w]
    ring
  have hc_bnd : -1 < (x.c : ℝ) ∧ (x.c : ℝ) ≤ 4 := by
    constructor
    · apply (mul_lt_mul_iff_of_pos_right hpos).mp
      rw [hc_id]
      linarith only [hl, hw.2, htv.2, ht2]
    · apply (mul_le_mul_iff_of_pos_right hpos).mp
      rw [hc_id]
      linarith only [hh, hw.1, htv.1, ht2]
  have ha_id : (x.a : ℝ) * (t ^ 2 + 1) =
      (1 + t ^ 2 / 3) * h + (2 * t ^ 2 / 3) * w - t * v := by
    dsimp [h, realMap, v, w]
    ring
  have ha_bnd : -1 < (x.a : ℝ) ∧ (x.a : ℝ) ≤ 8 := by
    have hp : 0 ≤ 1 + t ^ 2 / 3 := by positivity
    have hq : 0 ≤ 2 * t ^ 2 / 3 := by positivity
    constructor
    · apply (mul_lt_mul_iff_of_pos_right hpos).mp
      rw [ha_id]
      nlinarith only [mul_nonneg hp (sub_nonneg.mpr hl),
        mul_nonneg hq (show 0 ≤ w + 1 by linarith only [hw.1]), htv.2, ht2]
    · apply (mul_le_mul_iff_of_pos_right hpos).mp
      rw [ha_id]
      nlinarith only [mul_nonneg hp (sub_nonneg.mpr hh),
        mul_nonneg hq (sub_nonneg.mpr hw.2), htv.1, ht2]
  have hb_id : (x.b : ℝ) * (t ^ 2 + 1) =
      t / 3 * (h - w) + (1 + t ^ 2 / 2) * v := by
    dsimp [h, realMap, v, w]
    ring
  have hb_bnd : -1 < (x.b : ℝ) ∧ (x.b : ℝ) ≤ 3 := by
    have hp : 0 ≤ 1 + t ^ 2 / 2 := by positivity
    constructor
    · apply (mul_lt_mul_iff_of_pos_right hpos).mp
      rw [hb_id]
      nlinarith only [mul_nonneg ht3 (show 0 ≤ h - w by linarith only [hl, hw.2]),
        mul_nonneg hp (show 0 ≤ v + 1 / 2 by linarith only [hv.1]), ht2]
    · apply (mul_le_mul_iff_of_pos_right hpos).mp
      rw [hb_id]
      nlinarith only [mul_nonneg ht3 (show 0 ≤ 14 - (h - w) by linarith only [hh, hw.1]),
        mul_nonneg hp (sub_nonneg.mpr hv.2), hth, ht2]
  have ha_int : -1 < x.a ∧ x.a ≤ 8 := by exact_mod_cast ha_bnd
  have hb_int : -1 < x.b ∧ x.b ≤ 3 := by exact_mod_cast hb_bnd
  have hc_int : -1 < x.c ∧ x.c ≤ 4 := by exact_mod_cast hc_bnd
  let a : Fin 9 := ⟨x.a.toNat, by omega⟩
  let b : Fin 4 := ⟨x.b.toNat, by omega⟩
  let c : Fin 5 := ⟨x.c.toNat, by omega⟩
  have ha : (a.val : ℤ) = x.a := by dsimp [a]; omega
  have hb : (b.val : ℤ) = x.b := by dsimp [b]; omega
  have hc : (c.val : ℤ) = x.c := by dsimp [c]; omega
  have hX : (⟨a.val, b.val, c.val⟩ : C) = x := C.ext ha hb hc
  obtain ⟨ha', hb', hc'⟩ := small_norm_table a b c (by rw [hX]; exact hn)
  apply C.ext <;> simp only [a_one, b_one, c_one]
  · simpa [ha'] using ha.symm
  · simpa [hb'] using hb.symm
  · simpa [hc'] using hc.symm

private theorem unitC_not_square (x : C) : x ^ 2 ≠ (unitC : C) := by
  intro h
  have hb := congrArg C.b h
  simp only [pow_two, b_mul] at hb
  change _ = 2675 at hb
  ring_nf at hb
  omega

private theorem unitC_not_cube (x : C) : x ^ 3 ≠ (unitC : C) := by
  intro h
  have hm : (3 : ℤ) ∣ (x ^ 3).b + (x ^ 3).c := by
    refine ⟨-2 * x.a * x.b * x.c + 3 * x.a * x.b ^ 2 + x.a * x.c ^ 2 +
      x.a ^ 2 * x.b + x.a ^ 2 * x.c + 7 * x.b * x.c ^ 2 + 3 * x.b ^ 2 * x.c -
      x.b ^ 3 - x.c ^ 3, ?_⟩
    simp only [pow_succ, pow_zero, one_mul, a_mul, b_mul, c_mul]
    ring
  rw [h] at hm
  change (3 : ℤ) ∣ (6254 : ℤ) at hm
  norm_num at hm

-- A positive generator is the least unit above 1. The absence of units
-- in (1, 13] makes the real embedding discrete and bounds the index of unitC.
private theorem norm_one_unit_power (x : C) (hx : normMap x = 1) :
    ∃ n : ℤ, x = ((unitC ^ n : Cˣ) : C) := by
  obtain ⟨t, htl, hth, ht⟩ := root_exists
  let f := realMap t ht
  let u := f (unitC : C)
  have hu : 1 < u := by
    change 1 < 9577 + 2675 * t + 3579 * t ^ 2 / 3
    nlinarith [sq_nonneg t]
  have hub : u < 22500 := by
    change 9577 + 2675 * t + 3579 * t ^ 2 / 3 < 22500
    have hth₂ : t ^ 2 < 81 / 16 := by nlinarith
    linarith
  have pos (v : C) (hv : normMap v = 1) : 0 < f v := by
    have hv' : normC v = 1 := hv
    have he := norm_factor t ht v
    rw [hv', Int.cast_one] at he
    have hn : 0 ≤ ((v.a : ℝ) - v.b * t / 2 - v.c * (t ^ 2 / 6 + 1)) ^ 2 +
        (3 + 3 * t ^ 2 / 4) * ((v.b : ℝ) - v.c * t / 3) ^ 2 := by positivity
    by_contra! hle
    linarith only [he, mul_nonpos_of_nonpos_of_nonneg hle hn]
  have gap (v : C) (hv : normMap v = 1) (hf : 1 < f v) : 13 < f v := by
    by_contra! hh
    have he := small_unit t ht htl hth v hv hf.le hh
    simp [he] at hf
  let μ (v : Cˣ) := (⌊f (v : C)⌋).toNat
  classical
  have hex : ∃ n : ℕ, ∃ v : Cˣ, normMap (v : C) = 1 ∧ 1 < f (v : C) ∧ μ v = n :=
    ⟨_, unitC, unitC_norm, hu, rfl⟩
  obtain ⟨g, hgn, hg, hgμ⟩ := Nat.find_spec hex
  have min_val (v : Cˣ) (hvn : normMap (v : C) = 1) (hv : 1 < f (v : C)) :
      f (g : C) ≤ f (v : C) := by
    by_contra! hlt
    let q := g / v
    have hq : f (q : C) = f (g : C) / f (v : C) := by
      simp only [q, div_eq_mul_inv, Units.val_mul, map_mul, map_units_inv]
    have hqn : normMap (q : C) = 1 := by
      rw [show q = g * v ^ (-1 : ℤ) by simp [q, div_eq_mul_inv], Units.val_mul,
        map_mul, hgn, norm_zpow _ hvn, mul_one]
    have hqg : 13 < f (q : C) := gap _ hqn (by
      rwa [hq, one_lt_div (by linarith only [hv])])
    rw [hq, lt_div_iff₀ (by linarith only [hv])] at hqg
    have hμ : μ v < μ g := by
      have he := Int.floor_le (f (v : C))
      have hf := Int.lt_floor_add_one (f (g : C))
      have h' : (⌊f (v : C)⌋ : ℝ) < ⌊f (g : C)⌋ := by linarith only [he, hf, hv, hqg]
      have h'' : ⌊f (v : C)⌋ < ⌊f (g : C)⌋ := by exact_mod_cast h'
      have hn := Int.floor_nonneg.mpr (show 0 ≤ f (v : C) by linarith only [hv])
      dsimp [μ]
      omega
    exact (not_lt_of_ge (Nat.find_min' hex ⟨v, hvn, hv, rfl⟩)) (hgμ ▸ hμ)
  have generator (v : Cˣ) (hvn : normMap (v : C) = 1) : ∃ n : ℤ, v = g ^ n := by
    have hp : 0 < f (g : C) := pos _ hgn
    obtain ⟨n, hl, hh⟩ := exists_mem_Ico_zpow (pos _ hvn) hg
    let q := v / g ^ n
    have hq : f (q : C) = f (v : C) / f (g : C) ^ n := by
      simp only [q, div_eq_mul_inv, Units.val_mul, map_mul, map_units_inv, f, realMap_zpow]
    have hqn : normMap (q : C) = 1 := by
      rw [show q = v * g ^ (-n) by simp [q, div_eq_mul_inv], Units.val_mul,
        map_mul, hvn, norm_zpow _ hgn, mul_one]
    have hqlo : 1 ≤ f (q : C) := by
      rw [hq, le_div_iff₀ (zpow_pos hp _), one_mul]
      exact hl
    have hqhi : f (q : C) < f (g : C) := by
      rw [hq, div_lt_iff₀ (zpow_pos hp _)]
      rwa [zpow_add_one₀ hp.ne', mul_comm] at hh
    have hqe : f (q : C) = 1 := (not_lt.mp (fun h => (not_le_of_gt hqhi) (min_val q hqn h))).antisymm hqlo
    have hq1 : q = 1 := Units.ext (small_unit t ht htl hth _ hqn hqlo (by rw [hqe]; norm_num))
    exact ⟨n, div_eq_one.mp hq1⟩
  have hg13 : 13 < f (g : C) := gap _ hgn hg
  obtain ⟨n, hn⟩ := generator unitC unitC_norm
  have hval : u = f (g : C) ^ n := by
    conv_lhs => change f (unitC : C); rw [hn]
    exact realMap_zpow t ht g n
  have hn0 : 0 < n := by
    apply (zpow_lt_zpow_iff_right₀ hg).mp
    rwa [zpow_zero, ← hval]
  have hn4 : n < 4 := by
    apply (zpow_lt_zpow_iff_right₀ hg).mp
    rw [← hval]
    have h4 : (22500 : ℝ) < f (g : C) ^ (4 : ℤ) := by
      rw [zpow_ofNat]
      have hb := pow_lt_pow_left₀ hg13 (by norm_num : (0 : ℝ) ≤ 13) (by decide : 4 ≠ 0)
      norm_num at hb
      exact lt_trans (by norm_num) hb
    exact hub.trans h4
  have he : unitC = g := by
    interval_cases n
    · simpa using hn
    · exact (unitC_not_square (g : C) (by rw [hn, zpow_ofNat, Units.val_pow_eq_pow_val])).elim
    · exact (unitC_not_cube (g : C) (by rw [hn, zpow_ofNat, Units.val_pow_eq_pow_val])).elim
  obtain ⟨m, hm⟩ := generator (unitOfNorm x hx) hx
  exact ⟨m, by rw [he]; exact congrArg Units.val hm⟩


private theorem expand_cube (t : C) (n : ℕ) :
    ∃ w : C, (1 + t) ^ n = 1 + (n : C) * t + (n.choose 2 : C) * t ^ 2 + t ^ 3 * w := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨(1 + t) * w + (n.choose 2 : C), ?_⟩
      rw [pow_succ, hw, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_succ]
      push_cast
      ring

private theorem expand_square (t : C) (n : ℕ) :
    ∃ w : C, (1 + t) ^ n = 1 + (n : C) * t + t ^ 2 * w := by
  obtain ⟨w, hw⟩ := expand_cube t n
  exact ⟨(n.choose 2 : C) + t * w, by rw [hw]; ring⟩

private abbrev p : ℤ := 29

@[simp] private theorem c_scalar (m : ℤ) (x : C) : ((m : C) * x).c = m * x.c := by simp

-- Raising a principal unit to the 29th power raises its 29-adic order by one
-- and preserves the first nonzero coefficient modulo 29.
private theorem lift_power (k : ℕ) (v : C) :
    ∃ w : C, (1 + ((p ^ (k + 1) : ℤ) : C) * v) ^ 29 =
      1 + ((p ^ (k + 2) : ℤ) : C) * (v + (p : C) * w) := by
  obtain ⟨w, hw⟩ := expand_cube (((p ^ (k + 1) : ℤ) : C) * v) 29
  let d : C := ((p ^ k : ℤ) : C)
  refine ⟨14 * d * v ^ 2 + d ^ 2 * v ^ 3 * w, ?_⟩
  rw [hw]
  rw [show (29 : ℕ).choose 2 = 406 by decide]
  simp only [pow_succ p, Int.cast_mul, show (p : C) = 29 by rfl]
  change 1 + 29 * (d * 29 * v) + 406 * (d * 29 * v) ^ 2 + (d * 29 * v) ^ 3 * w =
    1 + d * 29 * 29 * (v + 29 * (14 * d * v ^ 2 + d ^ 2 * v ^ 3 * w))
  ring

private theorem lift_iter (e v : C) (h : e ^ 24 = 1 + (p : C) * v) (k : ℕ) :
    ∃ w : C, e ^ (24 * 29 ^ k) = 1 + ((p ^ (k + 1) : ℤ) : C) * (v + (p : C) * w) := by
  induction k with
  | zero => exact ⟨0, by simpa using h⟩
  | succ k ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨w, hw⟩ := lift_power k (v + (p : C) * z)
      refine ⟨z + w, ?_⟩
      rw [pow_succ 29, ← Nat.mul_assoc, pow_mul, hz, hw]
      ring

private theorem power_c_zero (e : C)
    (ht : ∀ i : Fin 24, (e ^ i.val).c % p = 0 → i.val = 0)
    (h : ∃ v : C, e ^ 24 = 1 + (p : C) * v ∧ v.c % p ≠ 0)
    (n : ℕ) (hn : (e ^ n).c = 0) : n = 0 := by
  obtain ⟨v, hV, hv⟩ := h
  have hmod : n % 24 = 0 := by
    obtain ⟨w, hw⟩ := expand_square ((p : C) * v) (n / 24)
    have hpow : e ^ n = e ^ (n % 24) * (e ^ 24) ^ (n / 24) := by
      conv_lhs => rw [← Nat.mod_add_div n 24, pow_add, pow_mul]
    rw [hV, hw] at hpow
    have hex : e ^ n = e ^ (n % 24) + (p : C) *
        (e ^ (n % 24) * ((n / 24 : ℕ) * v + (p : C) * v ^ 2 * w)) := by
      rw [hpow]
      push_cast
      ring
    have hc := congrArg C.c hex
    simp only [hn, c_add, c_scalar] at hc
    exact ht ⟨n % 24, Nat.mod_lt _ (by decide)⟩ (by
      change (e ^ (n % 24)).c % 29 = 0
      unfold p at hc
      omega)
  by_contra hne
  have hn' : 0 < n / 24 := by omega
  obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn'.ne' 29 (by decide)
  have he' : n = (24 * 29 ^ k) * m := by
    calc
      n = 24 * (n / 24) := by omega
      _ = _ := by rw [he, Nat.mul_assoc]
  obtain ⟨w, hw⟩ := lift_iter e v hV k
  let z := v + (p : C) * w
  let d : ℤ := p ^ (k + 1)
  have hdz : e ^ n = (1 + (d : C) * z) ^ m := by rw [he', pow_mul, hw]
  obtain ⟨q, hq⟩ := expand_square ((d : C) * z) m
  have hex : e ^ n = 1 + (d : C) * ((m : C) * v + (p : C) *
      ((m : C) * w + (((p ^ k : ℤ) : C)) * z ^ 2 * q)) := by
    rw [hdz, hq]
    simp only [d, pow_succ p, Int.cast_mul]
    dsimp [z]
    ring
  have hc := congrArg C.c hex
  simp only [hn, c_add, c_one, zero_add, c_scalar] at hc
  have d_ne : d ≠ 0 := pow_ne_zero _ (by decide)
  have heq := (mul_eq_zero.mp hc.symm).resolve_left d_ne
  have hmz : (p : ℤ) ∣ (m : ℤ) * v.c := by
    refine ⟨-(((m : C) * w + (((p ^ k : ℤ) : C)) * z ^ 2 * q)).c, ?_⟩
    change (((m : ℤ) : C) * v).c + _ = 0 at heq
    rw [c_scalar] at heq
    simp only [c_add]
    linarith only [heq]
  rcases (by decide : Prime (29 : ℤ)).dvd_mul.mp hmz with hm' | hv'
  · exact hm (Int.natCast_dvd_natCast.mp hm')
  · exact hv (Int.emod_eq_zero_of_dvd hv')

private def cmod (m : ℤ) (x : C) : C := ⟨x.a % m, x.b % m, x.c % m⟩

private theorem cmod_mul (m : ℤ) (x y : C) :
    cmod m (x * y) = cmod m (cmod m x * y) := by
  have ha := (Int.mod_modEq x.a m).symm
  have hb := (Int.mod_modEq x.b m).symm
  have hc := (Int.mod_modEq x.c m).symm
  exact C.ext
    ((ha.mul (Int.ModEq.refl _)).add ((Int.ModEq.refl _).mul
      ((hb.mul (Int.ModEq.refl _)).add (hc.mul (Int.ModEq.refl _))))).eq
    (((((ha.mul (Int.ModEq.refl _)).add (hb.mul (Int.ModEq.refl _))).sub
      (hb.mul (Int.ModEq.refl _))).sub (hc.mul (Int.ModEq.refl _))).add
        (((Int.ModEq.refl _).mul hc).mul (Int.ModEq.refl _))).eq
    ((((ha.mul (Int.ModEq.refl _)).add (hc.mul (Int.ModEq.refl _))).add
      (((Int.ModEq.refl _).mul hb).mul (Int.ModEq.refl _))).sub
        (hc.mul (Int.ModEq.refl _))).eq

private def forwardResidue : Fin 25 → C :=
  ![⟨1, 0, 0⟩, ⟨326, 152, 215⟩, ⟨564, 44, 113⟩, ⟨552, 81, 805⟩, ⟨151, 469, 240⟩,
    ⟨158, 443, 485⟩, ⟨592, 292, 509⟩, ⟨291, 665, 715⟩, ⟨168, 601, 281⟩, ⟨599, 483, 762⟩,
    ⟨329, 754, 500⟩, ⟨248, 218, 781⟩, ⟨383, 641, 575⟩, ⟨193, 754, 305⟩, ⟨96, 185, 356⟩,
    ⟨31, 376, 705⟩, ⟨233, 230, 712⟩, ⟨187, 695, 209⟩, ⟨155, 517, 192⟩, ⟨263, 604, 244⟩,
    ⟨13, 765, 787⟩, ⟨761, 394, 831⟩, ⟨418, 200, 723⟩, ⟨712, 790, 613⟩, ⟨436, 493, 232⟩]

private def backwardResidue : Fin 25 → C :=
  ![⟨1, 0, 0⟩, ⟨770, 7, 33⟩, ⟨244, 722, 259⟩, ⟨268, 771, 483⟩, ⟨13, 649, 33⟩,
    ⟨292, 140, 534⟩, ⟨822, 488, 772⟩, ⟨42, 550, 818⟩, ⟨668, 607, 190⟩, ⟨2, 695, 734⟩,
    ⟨96, 475, 559⟩, ⟨541, 232, 421⟩, ⟨818, 293, 807⟩, ⟨190, 160, 520⟩, ⟨503, 232, 123⟩,
    ⟨251, 106, 269⟩, ⟨168, 717, 194⟩, ⟨262, 288, 425⟩, ⟨766, 321, 770⟩, ⟨303, 588, 717⟩,
    ⟨557, 92, 762⟩, ⟨581, 603, 776⟩, ⟨564, 595, 751⟩, ⟨819, 674, 99⟩, ⟨407, 348, 609⟩]

private theorem table_correct (e : C) (T : Fin 25 → C)
    (h0 : T 0 = 1) (hs : ∀ i : Fin 24, T i.succ = cmod 841 (T i.castSucc * e))
    (i : Fin 25) : cmod 841 (e ^ i.val) = T i := by
  refine Fin.induction ?_ (fun j ih => ?_) i
  · rw [h0]
    change cmod 841 (e ^ 0) = 1
    rw [pow_zero]
    decide
  · rw [Fin.val_succ, pow_succ, hs, cmod_mul, ← Fin.val_castSucc j, ih]

-- The start of lifting is certified modulo 29² by two 25-entry tables.
private theorem lift_data (e : C) (T : Fin 25 → C)
    (hT : ∀ i : Fin 25, cmod 841 (e ^ i.val) = T i)
    (h0 : ∀ i : Fin 24, (T i.castSucc).c % 29 = 0 → i.val = 0)
    (ha : (T 24).a % 29 = 1) (hb : (T 24).b % 29 = 0)
    (hc : (T 24).c % 29 = 0) (hn : (T 24).c / 29 % 29 ≠ 0) :
    (∀ i : Fin 24, (e ^ i.val).c % p = 0 → i.val = 0) ∧
      (∃ v : C, e ^ 24 = 1 + (p : C) * v ∧ v.c % p ≠ 0) := by
  constructor
  · intro i hi
    have hh := congrArg C.c (hT i.castSucc)
    change (e ^ i.val).c % 841 = (T i.castSucc).c at hh
    exact h0 i (by unfold p at hi; omega)
  · let z := e ^ 24
    let v : C := ⟨(z.a - 1) / 29, z.b / 29, z.c / 29⟩
    have h₁ : z.a % 841 = (T 24).a := congrArg C.a (hT 24)
    have h₂ : z.b % 841 = (T 24).b := congrArg C.b (hT 24)
    have h₃ : z.c % 841 = (T 24).c := congrArg C.c (hT 24)
    refine ⟨v, ?_, ?_⟩
    · apply C.ext
      · simp only [a_add, a_one, a_mul, a_int, b_int, c_int, zero_mul,
          mul_zero, add_zero]
        change z.a = 1 + 29 * ((z.a - 1) / 29)
        omega
      · simp only [b_add, b_one, b_mul, a_int, b_int, c_int, zero_mul,
          mul_zero, zero_add, add_zero, sub_zero]
        change z.b = 29 * (z.b / 29)
        omega
      · simp only [c_add, c_one, c_scalar, zero_add]
        change z.c = 29 * (z.c / 29)
        omega
    · change z.c / 29 % 29 ≠ 0
      omega

private theorem forward_zero (n : ℕ) (hn : ((unitC : C) ^ n).c = 0) : n = 0 := by
  obtain ⟨h₁, h₂⟩ := lift_data (unitC : C) forwardResidue
    (table_correct (unitC : C) forwardResidue (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact power_c_zero _ h₁ h₂ n hn

private theorem backward_zero (n : ℕ) (hn : ((↑(unitC⁻¹) : C) ^ n).c = 0) : n = 0 := by
  obtain ⟨h₁, h₂⟩ := lift_data (↑(unitC⁻¹) : C) backwardResidue
    (table_correct (↑(unitC⁻¹) : C) backwardResidue (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact power_c_zero _ h₁ h₂ n hn

private theorem thue (a b : ℤ) (h : a ^ 3 + 3 * a * b ^ 2 - 18 * b ^ 3 = 1) :
    a = 1 ∧ b = 0 := by
  let x : C := ⟨a, -b, 0⟩
  have hx : normMap x = 1 := by
    change normC x = 1
    simp [normC, x]
    nlinarith only [h]
  obtain ⟨n, hn⟩ := norm_one_unit_power x hx
  have hc : ((unitC ^ n : Cˣ) : C).c = 0 := by rw [← hn]
  have h₀ : n = 0 := by
    cases n with
    | ofNat m =>
        change (↑(unitC ^ (m : ℤ)) : C).c = 0 at hc
        rw [zpow_natCast, Units.val_pow_eq_pow_val] at hc
        rw [forward_zero m hc]
        rfl
    | negSucc m =>
        rw [show Int.negSucc m = -((m + 1 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow,
          Units.val_pow_eq_pow_val] at hc
        have := backward_zero (m + 1) hc
        omega
  rw [h₀, zpow_zero, Units.val_one] at hn
  exact ⟨congrArg C.a hn, neg_eq_zero.mp (congrArg C.b hn)⟩

end Mordell82Cubic

namespace Mordell82

open Zsqrtd
open scoped Pointwise

private abbrev R := Zsqrtd 82
private theorem nonsquare (n : ℕ) : 82 ≠ n * n := by
  intro hn
  by_cases h : n ≤ 9
  · have := Nat.mul_le_mul h h
    omega
  · have hl : 10 ≤ n := by omega
    have := Nat.mul_le_mul hl hl
    omega

private abbrev s : R := Zsqrtd.sqrtd
private abbrev S (a : R) : Ideal R := Ideal.span {a}

private theorem norm_ne_zero {z : R} (hz : z ≠ 0) : z.norm ≠ 0 := by
  refine fun hn => hz ((Zsqrtd.norm_eq_zero (fun n h => ?_) z).mp hn)
  have he := congrArg Int.natAbs h
  simp only [Int.natAbs_mul] at he
  exact nonsquare n.natAbs he

private local instance : NoZeroDivisors R where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} h := by
    have hh := congrArg Zsqrtd.norm h
    rw [Zsqrtd.norm_mul, Zsqrtd.norm_zero, mul_eq_zero] at hh
    by_contra! hab
    exact hh.elim (norm_ne_zero hab.1) (norm_ne_zero hab.2)

private local instance : IsDomain R := NoZeroDivisors.to_isDomain _

-- Pigeonhole applied to the first eleven multiples of a residue.
private theorem close_multiple (a m : ℤ) (hm : 0 < m) :
    ∃ k q : ℤ, k ≠ 0 ∧ -10 ≤ k ∧ k ≤ 10 ∧
      -m < 10 * (k * a - m * q) ∧ 10 * (k * a - m * q) < m := by
  let r (i : Fin 11) := ((i.val : ℤ) * a) % m
  have rlo (i : Fin 11) : 0 ≤ r i := Int.emod_nonneg _ (by omega)
  have rhi (i : Fin 11) : r i < m := Int.emod_lt_of_pos _ hm
  let f (i : Fin 11) : Fin 10 := ⟨(10 * r i / m).toNat, by
    have h₀ : 0 ≤ 10 * r i / m :=
      Int.ediv_nonneg (by linarith [rlo i]) hm.le
    apply (Int.toNat_lt h₀).2
    exact (Int.ediv_lt_iff_lt_mul hm).2 (by push_cast; linarith [rhi i])⟩
  obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by decide)
  have he : 10 * r i / m = 10 * r j / m := by
    have hc := congrArg Fin.val hij
    change (10 * r i / m).toNat = (10 * r j / m).toNat at hc
    have hi := Int.ediv_nonneg (a := 10 * r i) (by linarith [rlo i]) hm.le
    have hj := Int.ediv_nonneg (a := 10 * r j) (by linarith [rlo j]) hm.le
    omega
  have hrem (i : Fin 11) : 10 * r i % m + m * (10 * r i / m) = 10 * r i :=
    Int.emod_add_mul_ediv _ _
  have limb : 10 * (r i - r j) = 10 * r i % m - 10 * r j % m := by
    have hi := hrem i
    rw [he] at hi
    linarith [hrem j]
  have hi := i.isLt
  have hj := j.isLt
  have hn : (i.val : ℤ) ≠ j.val := by exact_mod_cast fun h => hne (Fin.ext h)
  have hr : ((i.val : ℤ) - j.val) * a - m * ((i.val * a) / m - (j.val * a) / m) =
      r i - r j := by
    dsimp [r]
    linear_combination -(Int.emod_add_mul_ediv ((i.val : ℤ) * a) m) +
      (Int.emod_add_mul_ediv ((j.val : ℤ) * a) m)
  refine ⟨(i.val : ℤ) - j.val, (i.val * a) / m - (j.val * a) / m,
    by omega, by omega, by omega, ?_, ?_⟩
  all_goals
    rw [hr, limb]
    have h₁ := Int.emod_nonneg (10 * r i) (ne_of_gt hm)
    have h₂ := Int.emod_nonneg (10 * r j) (ne_of_gt hm)
    have h₃ := Int.emod_lt_of_pos (10 * r i) hm
    have h₄ := Int.emod_lt_of_pos (10 * r j) hm
    omega

private theorem close_division (a b : R) (hb : b ≠ 0) :
    ∃ k : ℤ, k ∣ 2520 ∧ ∃ q : R, (↑k * a - b * q).norm.natAbs < b.norm.natAbs := by
  let m := b.norm.natAbs
  have hm : 0 < m := Int.natAbs_pos.mpr (norm_ne_zero hb)
  let e := if 0 ≤ b.norm then a * star b else -(a * star b)
  obtain ⟨k, t, hk, hklo, hkhi, htlo, hthi⟩ :=
    close_multiple e.im m (by exact_mod_cast hm)
  let p := (k * e.re).bdiv m
  let q : R := ⟨p, t⟩
  refine ⟨k, ?_, q, ?_⟩
  · interval_cases k <;> first | exact (hk rfl).elim | norm_num
  let r := (k : R) * e - (m : R) * q
  have h₁ : -(m : ℤ) ≤ 2 * r.re ∧ 2 * r.re ≤ m := by
    have hlo := Int.le_bmod (x := k * e.re) hm
    have hhi := Int.bmod_le (x := k * e.re) hm
    rw [Int.bmod_eq_self_sub_mul_bdiv] at hlo hhi
    simp [r, q, p]
    omega
  have h₂ : -(m : ℤ) ≤ 10 * r.im ∧ 10 * r.im ≤ m := by
    simpa [r, q] using And.intro htlo.le hthi.le
  have hlo : -(m : ℤ) ^ 2 < r.norm := by
    rw [norm_def]
    have h := mul_nonneg (sub_nonneg.mpr h₂.2) (by linarith only [h₂.1] :
      0 ≤ (m : ℤ) + 10 * r.im)
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    nlinarith only [h, sq_nonneg r.re, sq_pos_of_pos hm']
  have hhi : r.norm < (m : ℤ) ^ 2 := by
    rw [norm_def]
    have h := mul_nonneg (sub_nonneg.mpr h₁.2) (by linarith only [h₁.1] :
      0 ≤ (m : ℤ) + 2 * r.re)
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    nlinarith only [h, sq_nonneg r.im, sq_pos_of_pos hm']
  have hr : r.norm.natAbs < m * m := by
    have hh := abs_lt.mpr ⟨hlo, hhi⟩
    rw [Int.abs_eq_natAbs, pow_two] at hh
    exact_mod_cast hh
  have hh : r.norm.natAbs = ((k : R) * a - b * q).norm.natAbs * m := by
    have hprod : (↑k * a - b * q) * star b =
        (k : R) * (a * star b) - (b.norm : R) * q := by
      rw [norm_eq_mul_conj]
      ring
    by_cases h : 0 ≤ b.norm
    · have hcast : (m : ℤ) = b.norm := by dsimp [m]; omega
      have heq : r = (↑k * a - b * q) * star b := by
        rw [hprod]
        simp [r, e, ← hcast]
      rw [heq, Zsqrtd.norm_mul, norm_conj, Int.natAbs_mul]
    · have hcast : b.norm = -(m : ℤ) := by dsimp [m]; omega
      have heq : r = -((↑k * a - b * q) * star b) := by
        rw [hprod, hcast, Int.cast_neg]
        simp [r, e, h]
        ring
      rw [heq, Zsqrtd.norm_neg, Zsqrtd.norm_mul, norm_conj, Int.natAbs_mul]
  rw [hh] at hr
  exact Nat.lt_of_mul_lt_mul_right hr

private theorem small_multiple (I : Ideal R) {a : R} (ha : a ∈ I) (ha0 : a ≠ 0) :
    ∃ b ∈ I, b ≠ 0 ∧ S (2520 : R) * I ≤ S b := by
  classical
  have hex : ∃ n : ℕ, ∃ z ∈ I, z ≠ 0 ∧ z.norm.natAbs = n := ⟨_, a, ha, ha0, rfl⟩
  obtain ⟨b, hb, hb0, hn⟩ := Nat.find_spec hex
  refine ⟨b, hb, hb0, Ideal.span_singleton_mul_le_iff.mpr ?_⟩
  intro z hz
  obtain ⟨k, ⟨j, hj⟩, q, hq⟩ := close_division z b hb0
  have hzero : (k : R) * z - b * q = 0 := by
    by_contra hne
    have hi : (k : R) * z - b * q ∈ I :=
      I.sub_mem (I.mul_mem_left _ hz) (I.mul_mem_right _ hb)
    have := Nat.find_min' hex ⟨_, hi, hne, rfl⟩
    omega
  apply Ideal.mem_span_singleton.mpr
  refine ⟨(j : R) * q, ?_⟩
  have hk : (2520 : R) = (k : R) * (j : R) := by exact_mod_cast hj
  rw [hk]
  linear_combination (j : R) * hzero


private theorem factor_principal {I : Ideal R} {a : R} (h : I ≤ S a) :
    ∃ J : Ideal R, I = S a * J := by
  refine ⟨I.colon (S a : Set R), (Ideal.eq_span_singleton_mul _ _).mpr ⟨?_, ?_⟩⟩
  · intro z hz
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.mp (h hz)
    refine ⟨w, Submodule.mem_colon.mpr ?_, hw.symm⟩
    intro t ht
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp ht
    change w * (a * u) ∈ I
    rw [show w * (a * u) = u * z by rw [hw]; ring]
    exact I.mul_mem_left _ hz
  · intro z hz
    exact mul_comm z a ▸ Submodule.mem_colon.mp hz a (Ideal.subset_span (by simp))

private theorem factor_fourth {I P : Ideal R} {a : R} (ha : a ≠ 0)
    (hp : P ^ 4 = S a) (h : I ≤ P) : ∃ J : Ideal R, I = P * J := by
  obtain ⟨J, hJ⟩ := factor_principal (a := a)
    (show P ^ 3 * I ≤ S a by
      calc
        P ^ 3 * I ≤ P ^ 3 * P := Ideal.mul_mono_right h
        _ = _ := by rwa [← pow_succ])
  refine ⟨J, (Ideal.span_singleton_mul_right_inj ha).mp ?_⟩
  calc
    S a * I = (P ^ 3 * I) * P := by rw [← hp]; ring
    _ = S a * (P * J) := by rw [hJ]; ring

private theorem fourth_of_product {L : List (Ideal R)} {J : Ideal R}
    (hL : ∀ P ∈ L, P.IsMaximal ∧ ∃ a : R, a ≠ 0 ∧ P ^ 4 = S a)
    (h : L.prod ≤ J) : ∃ a : R, a ≠ 0 ∧ J ^ 4 = S a := by
  induction L generalizing J with
  | nil =>
      have hJ : J = ⊤ := top_le_iff.mp (by simpa [Ideal.one_eq_top] using h)
      refine ⟨1, one_ne_zero, ?_⟩
      change J ^ 4 = Ideal.span {(1 : R)}
      rw [hJ, Ideal.span_singleton_one, ← Ideal.one_eq_top, one_pow]
  | cons P L ih =>
      have hTail : ∀ Q ∈ L, Q.IsMaximal ∧ ∃ a : R, a ≠ 0 ∧ Q ^ 4 = S a :=
        fun Q hQ => hL Q (List.mem_cons_of_mem _ hQ)
      obtain ⟨hP, a, ha, hp⟩ := hL P (by simp)
      change P * L.prod ≤ J at h
      by_cases hj : J ≤ P
      · obtain ⟨K, hK⟩ := factor_fourth ha hp hj
        have hprod : L.prod ≤ K := by
          apply (Ideal.span_singleton_mul_right_mono ha).mp
          change S a * L.prod ≤ S a * K
          rw [← hp]
          calc
            P ^ 4 * L.prod = P ^ 3 * (P * L.prod) := by ring
            _ ≤ P ^ 3 * J := Ideal.mul_mono_right h
            _ = P ^ 4 * K := by rw [hK]; ring
        obtain ⟨b, hb, hB⟩ := ih hTail hprod
        exact ⟨a * b, mul_ne_zero ha hb, by
          rw [hK, mul_pow, hp, hB, Ideal.span_singleton_mul_span_singleton]⟩
      · have ht : P ⊔ J = ⊤ := by
          by_contra ht
          exact hj (le_sup_right.trans (hP.eq_of_le ht le_sup_left).ge)
        apply ih hTail
        calc
          L.prod = (P ⊔ J) * L.prod := by rw [ht, ← Ideal.one_eq_top, one_mul]
          _ ≤ J := by
            rw [Ideal.sup_mul]
            exact sup_le h Ideal.mul_le_left

private theorem split_maximal (p : ℕ) [Fact p.Prime] (r : ℤ)
    (hr : (r : ZMod p) * (r : ZMod p) = (82 : ZMod p)) :
    (S (p : R) ⊔ S (s - (r : R))).IsMaximal := by
  let f : R →+* ZMod p := Zsqrtd.lift ⟨(r : ZMod p), by simpa using hr⟩
  have hf : RingHom.ker f = S (p : R) ⊔ S (s - (r : R)) := by
    apply _root_.le_antisymm
    · intro z hz
      have h : (z.re + z.im * r : ℤ) % p = 0 := by
        have hh : f z = 0 := hz
        apply Int.emod_eq_zero_of_dvd
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
        simpa [f, Zsqrtd.lift_apply_apply] using hh
      have h₁ : ((z.re + z.im * r : ℤ) : R) ∈ S (p : R) :=
        Ideal.mem_span_singleton.mpr (Zsqrtd.intCast_dvd_intCast _ _ |>.mpr
          (Int.dvd_of_emod_eq_zero h))
      have h₂ : (z.im : R) * (s - (r : R)) ∈ S (s - (r : R)) :=
        (S _).mul_mem_left _ (Ideal.subset_span (by simp))
      have he : z = ((z.re + z.im * r : ℤ) : R) + (z.im : R) * (s - (r : R)) := by
        ext <;> simp [s]
      rw [he]
      exact Ideal.add_mem _ (Ideal.mem_sup_left h₁) (Ideal.mem_sup_right h₂)
    · apply sup_le <;> apply (Ideal.span_singleton_le_iff_mem _).mpr
      · change f (p : R) = 0
        simp
      · change f (s - (r : R)) = 0
        simp [f, s, Zsqrtd.lift_apply_apply]
  rw [← hf]
  apply RingHom.ker_isMaximal_of_surjective f
  intro z
  obtain ⟨u, rfl⟩ := ZMod.intCast_surjective z
  exact ⟨(u : R), map_intCast f u⟩

private theorem inert_maximal (p : ℕ) (hp : p.Prime)
    (ht : ∀ a b : ZMod p, a * a - 82 * b * b = 0 → a = 0 ∧ b = 0) :
    (S (p : R)).IsMaximal := by
  apply Ideal.isMaximal_iff.mpr
  refine ⟨?_, ?_⟩
  · intro h
    have h₁ : (p : R) ∣ 1 := Ideal.mem_span_singleton.mp h
    have h₂ := (Zsqrtd.intCast_dvd (p : ℤ) (1 : R)).mp h₁
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp (show (p : ℤ) ∣ (1 : ℤ) from h₂.1))
  · intro J z hJ hz' hz
    have pn : ¬ (p : ℤ) ∣ z.norm := by
      intro h
      have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
      rw [norm_def] at hh
      push_cast at hh
      obtain ⟨ha, hb⟩ := ht _ _ hh
      exact hz' (Ideal.mem_span_singleton.mpr
        ((Zsqrtd.intCast_dvd _ _).mpr
          ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ha,
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hb⟩))
    have hc : IsCoprime (p : ℤ) z.norm :=
      ((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd).mpr pn
    have htop := (Ideal.sup_eq_top_iff_isCoprime (p : R) (z.norm : R)).mpr
      (hc.map (Int.castRingHom R))
    apply (show S (p : R) ⊔ S (z.norm : R) ≤ J from sup_le hJ ((Ideal.span_singleton_le_iff_mem _).mpr (by
      rw [norm_eq_mul_conj]
      exact J.mul_mem_right _ hz)))
    rw [htop]
    exact Submodule.mem_top

private abbrev P₂ : Ideal R := S 2 ⊔ S s
private abbrev Pplus : Ideal R := S 3 ⊔ S (s + 1)
private abbrev Pminus : Ideal R := S 3 ⊔ S (s - 1)

private theorem P₂_sq : P₂ ^ 2 = S 2 := by
  rw [pow_two]
  simp only [P₂, Ideal.sup_mul, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton]
  have hs : s * s = 82 := by rw [Zsqrtd.dmuld]; norm_num
  rw [hs]
  apply _root_.le_antisymm
  · apply sup_le <;> apply sup_le <;> apply (Ideal.span_singleton_le_iff_mem _).mpr <;>
      exact Ideal.mem_span_singleton.mpr (by first | exact dvd_mul_right _ _ | exact dvd_mul_left _ _ | exact ⟨41, by norm_num⟩)
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    have h₁ : (82 : R) ∈ (S ((2 : R) * 2) ⊔ S (2 * s)) ⊔ (S (s * 2) ⊔ S 82) :=
      Ideal.mem_sup_right (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
    have h₂ : ((2 : R) * 2) ∈ (S ((2 : R) * 2) ⊔ S (2 * s)) ⊔ (S (s * 2) ⊔ S 82) :=
      Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
    have hh := Ideal.sub_mem _ h₁ (Ideal.mul_mem_left _ (20 : R) h₂)
    rwa [show (82 : R) - 20 * (2 * 2) = 2 by norm_num] at hh

private theorem P_split : Pplus * Pminus = S 3 := by
  simp only [Pplus, Pminus, Ideal.sup_mul, Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton]
  have hs : (s + 1) * (s - 1) = 81 := by
    have h := Zsqrtd.dmuld (d := 82)
    linear_combination h
  rw [hs]
  apply _root_.le_antisymm
  · apply sup_le <;> apply sup_le <;> apply (Ideal.span_singleton_le_iff_mem _).mpr <;>
      exact Ideal.mem_span_singleton.mpr (by first | exact dvd_mul_right _ _ | exact dvd_mul_left _ _ | exact ⟨27, by norm_num⟩)
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    let J := (S ((3 : R) * 3) ⊔ S ((s + 1) * 3)) ⊔ (S (3 * (s - 1)) ⊔ S 81)
    have h₁ : (3 : R) * 3 ∈ J := Ideal.mem_sup_left (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
    have h₂ : (3 : R) * (s - 1) ∈ J := Ideal.mem_sup_right (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
    have h₃ : (s + 1) * (3 : R) ∈ J := Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span (by simp)))
    have hh := J.sub_mem h₁ (J.add_mem (J.neg_mem h₂) h₃)
    rwa [show (3 : R) * 3 - (-(3 * (s - 1)) + (s + 1) * 3) = 3 by ring] at hh

private theorem sup_pow_le (I J : Ideal R) (n : ℕ) : (I ⊔ J) ^ n ≤ I ^ n ⊔ J := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, pow_succ]
      apply (Ideal.mul_mono_left ih).trans
      rw [Ideal.sup_mul, Ideal.mul_sup]
      exact sup_le (sup_le le_sup_left (Ideal.mul_le_right.trans le_sup_right))
        (Ideal.mul_le_left.trans le_sup_right)

private theorem split_fourth (z : R) (r : ℤ) (hr : r = 1 ∨ r = -1)
    (hz : z ^ 2 = 2 * (r : R) * z + 81) : (S 3 ⊔ S z) ^ 4 = S z := by
  let P := S (3 : R) ⊔ S z
  have h81 : (81 : R) ∈ S z := Ideal.mem_span_singleton.mpr
    ⟨z - 2 * (r : R), by linear_combination -hz⟩
  have h81' : (81 : R) ∈ P ^ 4 := by
    have h := Ideal.pow_mem_pow (Ideal.mem_sup_left (Ideal.subset_span (by simp)) : (3 : R) ∈ P) 4
    rwa [show (3 : R) ^ 4 = 81 by norm_num] at h
  apply _root_.le_antisymm
  · have h := sup_pow_le (S (3 : R)) (S z) 4
    rw [Ideal.span_singleton_pow, show (3 : R) ^ 4 = 81 by norm_num] at h
    exact h.trans (sup_le ((Ideal.span_singleton_le_iff_mem _).mpr h81) le_rfl)
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    have hm : z ^ 4 ∈ P ^ 4 := Ideal.pow_mem_pow (Ideal.mem_sup_right (Ideal.subset_span (by simp))) 4
    have hh : z ^ 4 = 8 * (r : R) * z + 81 * (4 + 4 * (r : R) * z + 81) := by
      rcases hr with rfl | rfl <;> push_cast at hz ⊢
      · linear_combination (z ^ 2 + 2 * z + 85) * hz
      · linear_combination (z ^ 2 - 2 * z + 85) * hz
    have h8 : 8 * (r : R) * z ∈ P ^ 4 := by
      convert (P ^ 4).sub_mem hm ((P ^ 4).mul_mem_right (4 + 4 * (r : R) * z + 81) h81') using 1
      rw [hh]
      ring
    rcases hr with rfl | rfl <;> push_cast at h8
    · have h := (P ^ 4).sub_mem ((P ^ 4).mul_mem_left (71 : R) h8)
          ((P ^ 4).mul_mem_right (7 * z) h81')
      rwa [show (71 : R) * (8 * 1 * z) - 81 * (7 * z) = z by ring] at h
    · have h := (P ^ 4).sub_mem ((P ^ 4).mul_mem_left (-71 : R) h8)
          ((P ^ 4).mul_mem_right (7 * z) h81')
      rwa [show (-71 : R) * (8 * -1 * z) - 81 * (7 * z) = z by ring] at h

private theorem fourth_of_small {J : Ideal R} (hJ : (2520 : R) ∈ J) :
    ∃ a : R, a ≠ 0 ∧ J ^ 4 = S a := by
  let L : List (Ideal R) := List.replicate 6 P₂ ++ List.replicate 2 Pplus ++
    List.replicate 2 Pminus ++ [S 5, S 7]
  have hL : ∀ P ∈ L, P.IsMaximal ∧ ∃ a : R, a ≠ 0 ∧ P ^ 4 = S a := by
    intro P hP
    have hi : P = P₂ ∨ P = Pplus ∨ P = Pminus ∨ P = S 5 ∨ P = S 7 := by
      simpa [L, or_assoc] using hP
    have hs : s * s = 82 := by rw [Zsqrtd.dmuld]; norm_num
    rcases hi with rfl | rfl | rfl | rfl | rfl
    · refine ⟨?_, 4, by decide, ?_⟩
      · simpa using split_maximal 2 0 (by decide)
      · rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, P₂_sq, Ideal.span_singleton_pow]
        norm_num
    · refine ⟨?_, s + 1, by decide, ?_⟩
      · simpa [sub_neg_eq_add] using split_maximal 3 (-1) (by decide)
      · apply split_fourth _ 1 (Or.inl rfl)
        simp only [Int.cast_one]
        linear_combination hs
    · refine ⟨?_, s - 1, by decide, ?_⟩
      · simpa using split_maximal 3 1 (by decide)
      · apply split_fourth _ (-1) (Or.inr rfl)
        simp only [Int.cast_neg, Int.cast_one]
        linear_combination hs
    · exact ⟨inert_maximal 5 (by decide) (by decide), 5 ^ 4, by decide,
        Ideal.span_singleton_pow _ _⟩
    · exact ⟨inert_maximal 7 (by decide) (by decide), 7 ^ 4, by decide,
        Ideal.span_singleton_pow _ _⟩
  apply fourth_of_product hL
  have h : L.prod = S (2520 : R) := by
    have hprod : L.prod = (P₂ ^ 2) ^ 3 * ((Pplus * Pminus) ^ 2 * (S 5 * S 7)) := by
      simp only [L, List.prod_append, List.prod_replicate, List.prod_cons, List.prod_nil, mul_one]
      ring
    rw [hprod, P₂_sq, P_split, Ideal.span_singleton_pow, Ideal.span_singleton_pow]
    simp only [Ideal.span_singleton_mul_span_singleton]
    norm_num
  rw [h]
  exact (Ideal.span_singleton_le_iff_mem _).mpr hJ


-- An ideal with a nonzero principal cube is principal. The fourth powers of
-- the small prime ideals suffice because 3 and 4 are coprime.
private theorem principal_of_cube {I : Ideal R} {a : R} (ha : a ≠ 0) (hI : I ^ 3 = S a) :
    ∃ b : R, I = S b := by
  have hai : a ∈ I ^ 3 := by rw [hI]; exact Ideal.subset_span (by simp)
  have hh : I ^ 3 ≤ I := by
    simpa using (Ideal.pow_le_pow_right (I := I) (show 1 ≤ 3 by decide))
  have haI : a ∈ I := hh hai
  obtain ⟨d, hdI, hd, hsmall⟩ := small_multiple I haI ha
  have hdiv : S d * I ^ 2 ≤ S a := by
    rw [← hI, show I ^ 3 = I * I ^ 2 by ring]
    exact Ideal.mul_mono_left ((Ideal.span_singleton_le_iff_mem _).mpr hdI)
  obtain ⟨J, hJ⟩ := factor_principal hdiv
  have hIJ : I * J = S d := by
    apply (Ideal.span_singleton_mul_right_inj ha).mp
    change S a * (I * J) = S a * S d
    calc
      S a * (I * J) = (S a * J) * I := by ring
      _ = S d * (I ^ 3) := by rw [← hJ]; ring
      _ = S a * S d := by rw [hI, mul_comm]
  have h2520 : S (2520 : R) ≤ J := by
    apply (Ideal.span_singleton_mul_right_mono ha).mp
    change S a * S (2520 : R) ≤ S a * J
    calc
      S a * S (2520 : R) = (S (2520 : R) * I) * I ^ 2 := by rw [← hI]; ring
      _ ≤ S d * I ^ 2 := Ideal.mul_mono_left hsmall
      _ = S a * J := hJ
  obtain ⟨c, hc, hJ4⟩ := fourth_of_small (h2520 (Ideal.subset_span (by simp)))
  have he : S (a * c) * I = S (d ^ 4) := by
    calc
      S (a * c) * I = (S a * S c) * I := by rw [Ideal.span_singleton_mul_span_singleton]
      _ = (I * J) ^ 4 := by rw [← hI, ← hJ4]; ring
      _ = S (d ^ 4) := by rw [hIJ]; exact Ideal.span_singleton_pow d 4
  have hh : d ^ 4 ∈ S (a * c) := by
    apply Ideal.mul_le_left (J := I)
    rw [he]
    exact Ideal.subset_span (by simp)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp hh
  refine ⟨b, (Ideal.span_singleton_mul_right_inj (mul_ne_zero ha hc)).mp ?_⟩
  change S (a * c) * I = S (a * c) * S b
  rw [he, Ideal.span_singleton_mul_span_singleton, ← hb]

private theorem cube_up_to_unit (a b y : R) (ha : a ≠ 0) (hab : IsCoprime a b)
    (hy : a * b = y ^ 3) : ∃ v : R, ∃ u : Rˣ, a = (u : R) * v ^ 3 := by
  let I := S y ⊔ S a
  have hI : I ^ 3 = S a := by
    apply _root_.le_antisymm
    · have h := sup_pow_le (S y) (S a) 3
      rw [Ideal.span_singleton_pow, ← hy, ← Ideal.span_singleton_mul_span_singleton] at h
      exact h.trans (sup_le Ideal.mul_le_left le_rfl)
    · have ht : S (a ^ 2) ⊔ S b = ⊤ :=
        (Ideal.sup_eq_top_iff_isCoprime _ _).mpr (hab.pow_left (m := 2))
      calc
        S a = S a * (S (a ^ 2) ⊔ S b) := by rw [ht, ← Ideal.one_eq_top, mul_one]
        _ ≤ I ^ 3 := by
          rw [Ideal.mul_sup, Ideal.span_singleton_mul_span_singleton,
            Ideal.span_singleton_mul_span_singleton, hy, ← pow_succ',
            ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
          exact sup_le (pow_le_pow_left' (show S a ≤ I from le_sup_right) 3)
            (pow_le_pow_left' (show S y ≤ I from le_sup_left) 3)
  obtain ⟨v, hv⟩ := principal_of_cube ha hI
  rw [hv, Ideal.span_singleton_pow] at hI
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp hI
  exact ⟨v, u, by rw [← hu, mul_comm]⟩

private noncomputable def rt : ℝ := Real.sqrt 82

private theorem rt_sq : rt ^ 2 = 82 := Real.sq_sqrt (by norm_num)

private theorem rt_bounds : 9 < rt ∧ rt < 10 := by
  have hn : 0 ≤ rt := Real.sqrt_nonneg _
  constructor <;> nlinarith only [hn, rt_sq, sq_nonneg (rt - 9), sq_nonneg (rt - 10)]

private noncomputable def valR : R →+* ℝ :=
  Zsqrtd.lift ⟨rt, by rw [← pow_two, rt_sq]; norm_num⟩

private def eps : Rˣ := ⟨⟨9, 1⟩, ⟨-9, 1⟩, by decide, by decide⟩

private theorem eps_val : valR (eps : R) = 9 + rt := by
  change (9 : ℤ) + (1 : ℤ) * rt = _
  push_cast
  ring

private theorem val_re_im (z : R) : valR z = z.re + z.im * rt := rfl

private theorem unit_in_interval (u : Rˣ) (hl : 1 ≤ valR (u : R))
    (hh : valR (u : R) < valR (eps : R)) : u = 1 := by
  let z : R := u
  have hnorm : z.norm = 1 ∨ z.norm = -1 :=
    Int.isUnit_iff.mp (u.isUnit.map Zsqrtd.normMonoidHom)
  have hprod : valR z * valR (star z) = (z.norm : ℝ) := by
    rw [← map_mul, ← norm_eq_mul_conj, map_intCast]
  have hs : -1 ≤ valR (star z) ∧ valR (star z) ≤ 1 := by
    have h₁ : |valR z| * |valR (star z)| = 1 := by
      rw [← abs_mul, hprod]
      rcases hnorm with hn | hn <;> simp [hn]
    have h₂ : 1 ≤ |valR z| := hl.trans (le_abs_self _)
    apply abs_le.mp
    nlinarith only [h₁, mul_nonneg (sub_nonneg.mpr h₂) (abs_nonneg (valR (star z)))]
  have hre : 0 ≤ (z.re : ℝ) ∧ (z.re : ℝ) < 10 := by
    rw [val_re_im, re_star, im_star, Int.cast_neg] at hs
    rw [eps_val, val_re_im] at hh
    rw [val_re_im] at hl
    constructor <;> linarith only [hs.1, hs.2, hl, hh, rt_bounds.2]
  have him : 0 ≤ z.im ∧ z.im ≤ 1 := by
    rw [val_re_im, re_star, im_star, Int.cast_neg] at hs
    rw [eps_val, val_re_im] at hh
    rw [val_re_im] at hl
    have hlow : 0 ≤ (z.im : ℝ) * rt := by linarith only [hl, hs.2]
    have hpos : 0 < rt := by linarith only [rt_bounds.1]
    have h0 : 0 ≤ (z.im : ℝ) := nonneg_of_mul_nonneg_left hlow hpos
    have h1 : (z.im : ℝ) < 2 := by
      by_contra! hle
      have := mul_le_mul_of_nonneg_right hle hpos.le
      linarith only [hh, hs.1, rt_bounds.1, this]
    have h1' : z.im < 2 := by exact_mod_cast h1
    exact ⟨by exact_mod_cast h0, by omega⟩
  have hre' : 0 ≤ z.re ∧ z.re < 10 := by exact_mod_cast hre
  apply Units.ext
  change z = 1
  rcases (show z.im = 0 ∨ z.im = 1 by omega) with hz | hz
  · rw [norm_def, hz] at hnorm
    simp only [mul_zero, sub_zero] at hnorm
    apply Zsqrtd.ext _ hz
    change z.re = 1
    rcases hnorm with h | h <;> nlinarith [sq_nonneg z.re]
  · have hlt : (z.re : ℝ) < 9 := by
      change valR z < valR (eps : R) at hh
      rw [eps_val, val_re_im, hz, Int.cast_one, one_mul] at hh
      linarith only [hh]
    have hle : z.re ≤ 8 := by
      have : z.re < 9 := by exact_mod_cast hlt
      omega
    rw [norm_def, hz] at hnorm
    rcases hnorm with h | h <;>
      nlinarith only [h, mul_nonneg (show 0 ≤ 8 - z.re by omega) hre'.1]

private theorem valR_zpow (u : Rˣ) (n : ℤ) :
    valR ((u ^ n : Rˣ) : R) = valR (u : R) ^ n := by
  change ((Units.map valR.toMonoidHom (u ^ n) : ℝˣ) : ℝ) = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val]
  rfl

private theorem positive_units (u : Rˣ) (hu : 0 < valR (u : R)) : ∃ n : ℤ, u = eps ^ n := by
  have hegt : 1 < valR (eps : R) := by rw [eps_val]; linarith [rt_bounds.1]
  obtain ⟨n, hn, hn'⟩ := exists_mem_Ico_zpow hu hegt
  let v : Rˣ := u / eps ^ n
  have epos : 0 < valR (eps : R) := lt_trans zero_lt_one hegt
  have vp : valR (v : R) = valR (u : R) / valR (eps : R) ^ n := by
    change valR ((u : R) * ↑((eps ^ n)⁻¹ : Rˣ)) = _
    rw [map_mul, map_units_inv, valR_zpow, div_eq_mul_inv]
  have hvl : 1 ≤ valR (v : R) := by
    rw [vp, le_div_iff₀ (zpow_pos epos _), one_mul]
    exact hn
  have hvh : valR (v : R) < valR (eps : R) := by
    rw [vp, div_lt_iff₀ (zpow_pos epos _)]
    rwa [zpow_add_one₀ epos.ne', mul_comm] at hn'
  exact ⟨n, div_eq_one.mp (unit_in_interval v hvl hvh)⟩

private theorem unit_mod_cubes (u : Rˣ) :
    ∃ t : Rˣ, u = t ^ 3 ∨ u = eps * t ^ 3 ∨ u = eps⁻¹ * t ^ 3 := by
  have pos (v : Rˣ) (hv : 0 < valR (v : R)) :
      ∃ t : Rˣ, v = t ^ 3 ∨ v = eps * t ^ 3 ∨ v = eps⁻¹ * t ^ 3 := by
    obtain ⟨n, hn⟩ := positive_units v hv
    rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h0 | h1 | h2
    · refine ⟨eps ^ (n / 3), Or.inl ?_⟩
      conv_lhs => rw [hn, show n = (n / 3) * 3 by omega, zpow_mul, zpow_ofNat]
    · refine ⟨eps ^ (n / 3), Or.inr (Or.inl ?_)⟩
      conv_lhs => rw [hn, show n = 1 + (n / 3) * 3 by omega, zpow_add, zpow_one, zpow_mul, zpow_ofNat]
    · refine ⟨eps ^ (n / 3 + 1), Or.inr (Or.inr ?_)⟩
      conv_lhs => rw [hn, show n = -1 + (n / 3 + 1) * 3 by omega, zpow_add, zpow_neg_one, zpow_mul, zpow_ofNat]
  rcases lt_or_gt_of_ne (u.isUnit.map valR).ne_zero with hu | hu
  · obtain ⟨t, ht⟩ := pos (-u) (by simpa using hu)
    refine ⟨-t, ?_⟩
    rcases ht with ht | ht | ht
    · exact Or.inl (by rw [(by decide : Odd 3).neg_pow, ← ht, neg_neg])
    · exact Or.inr (Or.inl (by rw [(by decide : Odd 3).neg_pow, mul_neg, ← ht, neg_neg]))
    · exact Or.inr (Or.inr (by rw [(by decide : Odd 3).neg_pow, mul_neg, ← ht, neg_neg]))
  · exact pos u hu


private theorem im_cube (v : R) : (v ^ 3).im =
    v.im * (3 * v.re ^ 2 + 82 * v.im ^ 2) := by
  simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]
  ring

private theorem re_cube (v : R) : (v ^ 3).re =
    v.re ^ 3 + 246 * v.re * v.im ^ 2 := by
  simp only [pow_succ, pow_zero, one_mul, Zsqrtd.re_mul, Zsqrtd.im_mul]
  ring

private theorem of_thue
    (thue : ∀ a b : ℤ, a ^ 3 + 3 * a * b ^ 2 - 18 * b ^ 3 = 1 → a = 1 ∧ b = 0)
    (x y : ℕ) : x ^ 2 ≠ y ^ 3 + 82 := by
  intro h
  have hy8 : y % 8 = 7 := by
    have test : ∀ i j : Fin 8, i.val ^ 2 % 8 = (j.val ^ 3 + 82) % 8 → j.val = 7 := by decide
    apply test ⟨x % 8, Nat.mod_lt _ (by decide)⟩ ⟨y % 8, Nat.mod_lt _ (by decide)⟩
    have hx := (Nat.mod_modEq x 8).pow 2
    have hy := ((Nat.mod_modEq y 8).pow 3).add_right 82
    rw [h] at hx
    exact hx.trans hy.symm
  have hz : (x : ℤ) ^ 2 = (y : ℤ) ^ 3 + 82 := by exact_mod_cast h
  have prime41 : Prime (41 : ℤ) := by decide
  have hy41 : ¬ (41 : ℤ) ∣ (y : ℤ) := by
    rintro ⟨t, ht⟩
    have hxd : (41 : ℤ) ∣ (x : ℤ) ^ 2 :=
      ⟨41 ^ 2 * t ^ 3 + 2, by rw [hz, ht]; ring⟩
    obtain ⟨u, hu⟩ := prime41.dvd_of_dvd_pow hxd
    have hbad : (41 : ℤ) ^ 2 ∣ 82 :=
      ⟨u ^ 2 - 41 * t ^ 3, by rw [ht, hu] at hz; nlinarith only [hz]⟩
    norm_num at hbad
  have hc2 : IsCoprime (y : ℤ) 2 := by
    symm
    apply Int.prime_two.irreducible.coprime_iff_not_dvd.mpr
    exact_mod_cast (show ¬ 2 ∣ y by omega)
  have hc41 : IsCoprime (y : ℤ) 41 :=
    (prime41.irreducible.coprime_iff_not_dvd.mpr hy41).symm
  have hc : IsCoprime (((y : ℤ) : R) ^ 3) (164 : R) := by
    have hh := ((hc2.pow_right (n := 2)).mul_right hc41).pow_left (m := 3)
    have hmap := hh.map (Int.castRingHom R)
    norm_num at hmap ⊢
    exact hmap
  let z : R := ⟨x, 1⟩
  have hzn : z.norm = (y : ℤ) ^ 3 := by
    simp [z, norm_def]
    linarith only [hz]
  have hprod : z * star z = (((y : ℤ) : R)) ^ 3 := by
    rw [← norm_eq_mul_conj, hzn, Int.cast_pow]
  have hdiff : (z - star z) * s = 164 := by
    ext <;> simp [z, s, re_mul, im_mul]
  have hco : IsCoprime z (star z) := by
    apply (Ideal.sup_eq_top_iff_isCoprime _ _).mp
    have htop : S ((((y : ℤ) : R)) ^ 3) ⊔ S 164 = ⊤ :=
      (Ideal.sup_eq_top_iff_isCoprime _ _).mpr hc
    apply top_le_iff.mp
    rw [← htop]
    apply sup_le <;> apply (Ideal.span_singleton_le_iff_mem _).mpr
    · rw [← hprod]
      exact Ideal.mem_sup_left ((S z).mul_mem_right _ (Ideal.subset_span (by simp)))
    · rw [← hdiff]
      exact (S z ⊔ S (star z)).mul_mem_right _
        ((S z ⊔ S (star z)).sub_mem
          (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
          (Ideal.mem_sup_right (Ideal.subset_span (by simp))))
  have hz0 : z ≠ 0 := by
    intro he
    have him := congrArg Zsqrtd.im he
    norm_num [z] at him
  obtain ⟨v, u, hv⟩ := cube_up_to_unit z (star z) _ hz0 hco hprod
  obtain ⟨t, ht⟩ := unit_mod_cubes u
  let w := (t : R) * v
  have expand : ((t : R) ^ 3) * v ^ 3 = w ^ 3 := by rw [show w = (t : R) * v from rfl, mul_pow]
  rcases ht with ht | ht | ht
  · rw [ht, Units.val_pow_eq_pow_val, expand] at hv
    have hi := congrArg Zsqrtd.im hv
    change 1 = (w ^ 3).im at hi
    rw [im_cube] at hi
    have hh : 0 ≤ 3 * w.re ^ 2 + 82 * w.im ^ 2 := by positivity
    have hb : 0 < w.im := by
      by_contra! hle
      linarith only [hi, mul_nonpos_of_nonpos_of_nonneg hle hh]
    have hge : 1 ≤ w.im := by omega
    have hs : 1 ≤ w.im ^ 2 := by
      nlinarith only [mul_le_mul hge hge (by decide : (0 : ℤ) ≤ 1) hb.le]
    have hh' : 82 ≤ 3 * w.re ^ 2 + 82 * w.im ^ 2 := by
      nlinarith only [sq_nonneg w.re, hs]
    have := mul_le_mul hge hh' (by decide : (0 : ℤ) ≤ 82) hb.le
    linarith only [hi, this]
  · rw [ht, Units.val_mul, Units.val_pow_eq_pow_val, mul_assoc, expand] at hv
    have hi := congrArg Zsqrtd.im hv
    change 1 = 9 * (w ^ 3).im + 1 * (w ^ 3).re at hi
    rw [im_cube, re_cube] at hi
    have he : (w.re + 9 * w.im) ^ 3 + 3 * (w.re + 9 * w.im) * w.im ^ 2 -
        18 * w.im ^ 3 = 1 := by linear_combination -hi
    obtain ⟨ha, hb⟩ := thue _ _ he
    have hw : w = 1 := by ext <;> simp only [re_one, im_one] <;> omega
    rw [hw, one_pow, mul_one] at hv
    have hx : (x : ℤ) = 9 := congrArg Zsqrtd.re hv
    rw [hx] at hz
    nlinarith only [hz, show 0 ≤ (y : ℤ) ^ 3 by positivity]
  · rw [ht, Units.val_mul, Units.val_pow_eq_pow_val, mul_assoc, expand] at hv
    have hi := congrArg Zsqrtd.im hv
    change 1 = -9 * (w ^ 3).im + 1 * (w ^ 3).re at hi
    rw [im_cube, re_cube] at hi
    have he : (w.re + 9 * (-w.im)) ^ 3 + 3 * (w.re + 9 * (-w.im)) * (-w.im) ^ 2 -
        18 * (-w.im) ^ 3 = 1 := by linear_combination -hi
    obtain ⟨ha, hb⟩ := thue _ _ he
    have hw : w = 1 := by ext <;> simp only [re_one, im_one] <;> omega
    rw [hw, one_pow, mul_one] at hv
    have hx : (x : ℤ) = -9 := congrArg Zsqrtd.re hv
    omega

end Mordell82

private theorem mordell82 (x y : ℕ) : x ^ 2 ≠ y ^ 3 + 82 :=
  Mordell82.of_thue Mordell82Cubic.thue x y


theorem OMA.solution : OMA.R_oeis_a075788_R1_H3_R1.H2 := mordell82
