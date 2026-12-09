import OMAReductions.R_oeis_a230121_R2
import Mathlib

-- Credit: @RiverMint78

private lemma prime_ge_11 {p : ℕ} (hp : p.Prime) (hmod : p % 5 = 1 ∨ p % 5 = 4) : 11 ≤ p := by
  by_contra hlt
  have h2 := hp.two_le
  interval_cases p <;> first | omega | norm_num at hp

private lemma exists_root_quad {p : ℕ} (hp : p.Prime) (hmod : p % 5 = 1 ∨ p % 5 = 4) :
    ∃ w : ZMod p, w ^ 2 + 3 * w + 1 = 0 := by
  have hp11 : 11 ≤ p := prime_ge_11 hp hmod
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hsq5 : IsSquare (p : ZMod 5) := by
    have hcast : (p : ZMod 5) = ((p % 5 : ℕ) : ZMod 5) := (ZMod.natCast_mod p 5).symm
    rw [hcast]
    rcases hmod with h1 | h4
    · rw [h1]; exact ⟨1, by norm_num⟩
    · rw [h4]; exact ⟨2, by norm_num⟩
  have hqr : IsSquare (5 : ZMod p) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := 5) (q := p) (by decide) (by omega)).mp hsq5
  rcases hqr with ⟨u, hu⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  refine ⟨(u - 3) * (2 : ZMod p)⁻¹, ?_⟩
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2ne h2ne
  apply mul_left_cancel₀ h4ne
  have hcalc : (4 : ZMod p) * (((u - 3) * (2 : ZMod p)⁻¹) ^ 2 + 3 * ((u - 3) * (2 : ZMod p)⁻¹) + 1) =
      ((u - 3) * ((2 : ZMod p) * (2 : ZMod p)⁻¹)) ^ 2 + 6 * ((u - 3) * ((2 : ZMod p) * (2 : ZMod p)⁻¹)) + 4 := by
    ring
  rw [hcalc, mul_inv_cancel₀ h2ne, mul_one, mul_zero]
  have hu2 : u ^ 2 = 5 := by rw [sq, ← hu]
  linear_combination hu2

private lemma no_int_zero {x y : ℤ} (h : x ^ 2 - 3 * x * y + y ^ 2 = 0) : x = 0 ∧ y = 0 := by
  have h5 : (2 * x - 3 * y) ^ 2 = 5 * y ^ 2 := by linear_combination 4 * h
  have hAB : (2 * x - 3 * y).natAbs ^ 2 = 5 * y.natAbs ^ 2 := by
    apply Int.ofNat.inj
    change (((2 * x - 3 * y).natAbs ^ 2 : ℕ) : ℤ) = ((5 * y.natAbs ^ 2 : ℕ) : ℤ)
    push_cast
    rw [sq_abs, sq_abs, h5]
  by_cases hB : y.natAbs = 0
  · have hy : y = 0 := Int.natAbs_eq_zero.mp hB
    subst hy
    have hx2 : x ^ 2 = 0 := by linear_combination h
    exact ⟨sq_eq_zero_iff.mp hx2, rfl⟩
  · exfalso
    have hB_pos : 0 < y.natAbs := Nat.pos_of_ne_zero hB
    have hA : (2 * x - 3 * y).natAbs ≠ 0 := by
      intro hA0
      rw [hA0] at hAB
      nlinarith
    have hf := congrArg (fun n => n.factorization 5) hAB
    have hp5 : Nat.Prime 5 := by decide
    rw [Nat.factorization_pow, Nat.factorization_mul (by omega) (by positivity),
      Nat.factorization_pow, Finsupp.coe_add, Finsupp.coe_smul, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hp5.factorization_self, smul_eq_mul, smul_eq_mul] at hf
    omega

private lemma dvd2_both {r s : ℕ} (h : 2 ∣ r ^ 2 + 3 * r * s + s ^ 2) : 2 ∣ r ∧ 2 ∣ s := by
  have hr : r % 2 = 0 ∨ r % 2 = 1 := Nat.mod_two_eq_zero_or_one r
  have hs : s % 2 = 0 ∨ s % 2 = 1 := Nat.mod_two_eq_zero_or_one s
  have hrem : (r ^ 2 + 3 * r * s + s ^ 2) % 2 = ((r % 2) * (r % 2) + 3 * (r % 2) * (s % 2) + (s % 2) * (s % 2)) % 2 := by
    conv_lhs => rw [← Nat.div_add_mod r 2, ← Nat.div_add_mod s 2]
    ring_nf
    omega
  have h0 : (r ^ 2 + 3 * r * s + s ^ 2) % 2 = 0 := Nat.mod_eq_zero_of_dvd h
  rcases hr with hr | hr <;> rcases hs with hs | hs <;> rw [hr, hs] at hrem <;> omega

private lemma dvd3_both {r s : ℕ} (h : 3 ∣ r ^ 2 + 3 * r * s + s ^ 2) : 3 ∣ r ∧ 3 ∣ s := by
  have hr : r % 3 < 3 := Nat.mod_lt r (by omega)
  have hs : s % 3 < 3 := Nat.mod_lt s (by omega)
  have hrem : (r ^ 2 + 3 * r * s + s ^ 2) % 3 = ((r % 3) * (r % 3) + (s % 3) * (s % 3)) % 3 := by
    conv_lhs => rw [← Nat.div_add_mod r 3, ← Nat.div_add_mod s 3]
    ring_nf
    omega
  have h0 : (r ^ 2 + 3 * r * s + s ^ 2) % 3 = 0 := Nat.mod_eq_zero_of_dvd h
  interval_cases hrm : r % 3 <;> interval_cases hsm : s % 3 <;> simp_all <;> omega

private lemma same_sign_bounds {x y m p : ℤ} (hmp : m * m < p)
    (hx : -m ≤ x ∧ x ≤ m) (hy : -m ≤ y ∧ y ≤ m) (hnn : 0 ≤ x * y) :
    -p < x ^ 2 - 3 * x * y + y ^ 2 ∧ x ^ 2 - 3 * x * y + y ^ 2 < p := by
  have hrew : x ^ 2 - 3 * x * y + y ^ 2 = (x - y) ^ 2 - x * y := by ring
  rw [hrew]
  have hsame : (0 ≤ x ∧ 0 ≤ y) ∨ (x ≤ 0 ∧ y ≤ 0) := by
    rcases le_or_gt 0 x with hx0 | hx0
    · rcases le_or_gt 0 y with hy0 | hy0
      · exact Or.inl ⟨hx0, hy0⟩
      · rcases eq_or_lt_of_le hx0 with hx0' | hx0'
        · exact Or.inr ⟨by omega, le_of_lt hy0⟩
        · exfalso; nlinarith
    · rcases le_or_gt y 0 with hy0 | hy0
      · exact Or.inr ⟨le_of_lt hx0, hy0⟩
      · exfalso; nlinarith
  rcases hsame with ⟨hx0, hy0⟩ | ⟨hx0, hy0⟩
  · have hxy_le : x * y ≤ m * m := by nlinarith
    have hdiff : (x - y) ^ 2 ≤ m * m := by nlinarith
    constructor <;> linarith [sq_nonneg (x - y)]
  · have hxy_le : x * y ≤ m * m := by nlinarith
    have hdiff : (x - y) ^ 2 ≤ m * m := by nlinarith
    constructor <;> linarith [sq_nonneg (x - y)]

private lemma eq_zero_of_mul_lt {p q : ℤ} (h1 : -p < p * q) (h2 : p * q < p) : q = 0 := by
  nlinarith

private lemma elim_mult {p r s k : ℕ} (hp : p.Prime) (hp11 : 11 ≤ p)
    (hr0 : 0 < r) (hs0 : 0 < s) (hk1 : 1 ≤ k) (hk4 : k ≤ 4)
    (hk : r ^ 2 + 3 * r * s + s ^ 2 = p * k) :
    ∃ r' s' : ℕ, 0 < r' ∧ 0 < s' ∧ r' ^ 2 + 3 * r' * s' + s' ^ 2 = p := by
  interval_cases k
  · simp only [mul_one] at hk
    exact ⟨r, s, hr0, hs0, hk⟩
  · exfalso
    have h2 : 2 ∣ r ^ 2 + 3 * r * s + s ^ 2 := ⟨p, by rw [hk]; ring⟩
    obtain ⟨⟨r', rfl⟩, ⟨s', rfl⟩⟩ := dvd2_both h2
    have hcalc : (2 * r') ^ 2 + 3 * (2 * r') * (2 * s') + (2 * s') ^ 2 =
        2 * (2 * (r' ^ 2 + 3 * r' * s' + s' ^ 2)) := by ring
    rw [hcalc] at hk
    have hp_even : 2 ∣ p := ⟨r' ^ 2 + 3 * r' * s' + s' ^ 2, by omega⟩
    rcases hp.eq_one_or_self_of_dvd 2 hp_even with h | h <;> omega
  · exfalso
    have h3 : 3 ∣ r ^ 2 + 3 * r * s + s ^ 2 := ⟨p, by rw [hk]; ring⟩
    obtain ⟨⟨r', rfl⟩, ⟨s', rfl⟩⟩ := dvd3_both h3
    have hcalc : (3 * r') ^ 2 + 3 * (3 * r') * (3 * s') + (3 * s') ^ 2 =
        3 * (3 * (r' ^ 2 + 3 * r' * s' + s' ^ 2)) := by ring
    rw [hcalc] at hk
    have hp_3 : 3 ∣ p := ⟨r' ^ 2 + 3 * r' * s' + s' ^ 2, by omega⟩
    rcases hp.eq_one_or_self_of_dvd 3 hp_3 with h | h <;> omega
  · have h2 : 2 ∣ r ^ 2 + 3 * r * s + s ^ 2 := ⟨2 * p, by rw [hk]; ring⟩
    obtain ⟨⟨r', rfl⟩, ⟨s', rfl⟩⟩ := dvd2_both h2
    have hcalc : (2 * r') ^ 2 + 3 * (2 * r') * (2 * s') + (2 * s') ^ 2 =
        4 * (r' ^ 2 + 3 * r' * s' + s' ^ 2) := by ring
    rw [hcalc] at hk
    exact ⟨r', s', by omega, by omega, by omega⟩

private lemma exists_quad_rep_unsorted {p : ℕ} (hp : p.Prime) (hmod : p % 5 = 1 ∨ p % 5 = 4) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ r ^ 2 + 3 * r * s + s ^ 2 = p := by
  have hp11 : 11 ≤ p := prime_ge_11 hp hmod
  letI : NeZero p := ⟨by omega⟩
  obtain ⟨w, hw⟩ := exists_root_quad hp hmod
  set m := Nat.sqrt p
  have hm_sq : m * m < p := by
    have hle : m * m ≤ p := Nat.sqrt_le p
    rcases eq_or_lt_of_le hle with heq | hlt
    · exfalso
      rcases hp.eq_one_or_self_of_dvd m ⟨m, heq.symm⟩ with hm1 | hmp
      · rw [hm1] at heq
        omega
      · rw [hmp] at heq
        have : p * 2 ≤ p * p := Nat.mul_le_mul_left p (by omega)
        omega
    · exact hlt
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (m + 1) × Fin (m + 1)) := by
    simp only [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt p
  let f : Fin (m + 1) × Fin (m + 1) → ZMod p := fun ab => (ab.1.val : ZMod p) + w * (ab.2.val : ZMod p)
  obtain ⟨ab₁, ab₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  set x : ℤ := (ab₁.1.val : ℤ) - ab₂.1.val
  set y : ℤ := (ab₁.2.val : ℤ) - ab₂.2.val
  have hxy_ne : ¬ (x = 0 ∧ y = 0) := by
    rintro ⟨hx0, hy0⟩
    apply hne
    ext <;> omega
  have hx_le : - (m : ℤ) ≤ x ∧ x ≤ m := by
    have := ab₁.1.isLt; have := ab₂.1.isLt; omega
  have hy_le : - (m : ℤ) ≤ y ∧ y ≤ m := by
    have := ab₁.2.isLt; have := ab₂.2.isLt; omega
  have hxz : (x : ZMod p) = - w * (y : ZMod p) := by
    have hsub : ((ab₁.1.val : ZMod p) + w * (ab₁.2.val : ZMod p)) -
        ((ab₂.1.val : ZMod p) + w * (ab₂.2.val : ZMod p)) = 0 := sub_eq_zero.mpr hfeq
    have hcast : (x : ZMod p) + w * (y : ZMod p) =
        ((ab₁.1.val : ZMod p) + w * (ab₁.2.val : ZMod p)) -
        ((ab₂.1.val : ZMod p) + w * (ab₂.2.val : ZMod p)) := by
      push_cast [x, y]
      ring
    rw [hsub] at hcast
    simpa [neg_mul] using eq_neg_of_add_eq_zero_left hcast
  have hdvd_z : (p : ℤ) ∣ x ^ 2 - 3 * x * y + y ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hxz]
    calc (-w * (y : ZMod p)) ^ 2 - 3 * (-w * (y : ZMod p)) * (y : ZMod p) + (y : ZMod p) ^ 2
        = (y : ZMod p) ^ 2 * (w ^ 2 + 3 * w + 1) := by ring
      _ = 0 := by rw [hw, mul_zero]
  have hm_int : (m : ℤ) * m < p := by exact_mod_cast hm_sq
  have hxy_neg : x * y < 0 := by
    by_contra hnn
    push_neg at hnn
    have hbound := same_sign_bounds hm_int hx_le hy_le hnn
    rcases hdvd_z with ⟨q, hq⟩
    rw [hq] at hbound
    have hq0 : q = 0 := eq_zero_of_mul_lt hbound.1 hbound.2
    rw [hq0, mul_zero] at hq
    exact hxy_ne (no_int_zero hq)
  set r := x.natAbs
  set s := y.natAbs
  have hr0 : 0 < r := Int.natAbs_pos.mpr (by intro hx0; rw [hx0, zero_mul] at hxy_neg; exact lt_irrefl 0 hxy_neg)
  have hs0 : 0 < s := Int.natAbs_pos.mpr (by intro hy0; rw [hy0, mul_zero] at hxy_neg; exact lt_irrefl 0 hxy_neg)
  have hrm : r ≤ m := by omega
  have hsm : s ≤ m := by omega
  have hprod_eq : x * y = - ((r : ℤ) * s) := by
    have h1 : (r : ℤ) = |x| := Int.natCast_natAbs x
    have h2 : (s : ℤ) = |y| := Int.natCast_natAbs y
    rw [h1, h2, ← abs_mul, abs_of_neg hxy_neg]
    ring
  have hform_eq : x ^ 2 - 3 * x * y + y ^ 2 = ((r ^ 2 + 3 * r * s + s ^ 2 : ℕ) : ℤ) := by
    push_cast
    rw [Int.natAbs_sq, Int.natAbs_sq]
    linear_combination -3 * hprod_eq
  rw [hform_eq] at hdvd_z
  have hdvd_n : p ∣ r ^ 2 + 3 * r * s + s ^ 2 := Int.ofNat_dvd.mp hdvd_z
  rcases hdvd_n with ⟨k, hk⟩
  have hk_pos : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · have : 0 < r ^ 2 := sq_pos_of_pos hr0
      omega
    · exact hk'
  have hk_lt : k ≤ 4 := by
    have hr2 : r ^ 2 < p := by
      rw [sq]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hrm hrm) hm_sq
    have hs2 : s ^ 2 < p := by
      rw [sq]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul hsm hsm) hm_sq
    have hrs : r * s < p := Nat.lt_of_le_of_lt (Nat.mul_le_mul hrm hsm) hm_sq
    have h3rs : 3 * r * s < 3 * p := by
      calc 3 * r * s = 3 * (r * s) := by ring
        _ < 3 * p := by omega
    by_contra hk5
    have h5p : 5 * p ≤ p * k := by
      calc 5 * p = p * 5 := by ring
        _ ≤ p * k := Nat.mul_le_mul_left p (by omega)
    omega
  exact elim_mult hp hp11 hr0 hs0 hk_pos hk_lt hk

private lemma exists_quad_rep {p : ℕ} (hp : p.Prime) (hmod : p % 5 = 1 ∨ p % 5 = 4) :
    ∃ r s : ℕ, 0 < r ∧ r < s ∧ r ^ 2 + 3 * r * s + s ^ 2 = p := by
  have hp11 : 11 ≤ p := prime_ge_11 hp hmod
  obtain ⟨r, s, hr, hs, heq⟩ := exists_quad_rep_unsorted hp hmod
  have hne : r ≠ s := by
    rintro rfl
    have h5 : 5 ∣ p := ⟨r ^ 2, by linarith⟩
    rcases hp.eq_one_or_self_of_dvd 5 h5 with h | h <;> omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨r, s, hr, hlt, heq⟩
  · exact ⟨s, r, hs, hgt, by linarith⟩

theorem OMA.solution : OMA.R_oeis_a230121_R2.H1 := by
  intro n p hp hmod hdvd
  obtain ⟨r, s, hr, hrs, hp_eq⟩ := exists_quad_rep hp hmod
  have hrs2 : 2 ≤ r * s := by nlinarith
  have hrrs : r * s + 1 ≤ r * (r + s) := by nlinarith
  have hsrs : r * (r + s) ≤ s * (r + s) := by nlinarith
  have hq4 : 7 ≤ r ^ 2 + r * s + s ^ 2 := by nlinarith
  rcases hdvd with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk'
      · omega
      · exact hk'
    have hk_rs : 2 ≤ k * (r * s) := by
      have := Nat.mul_le_mul hk1 hrs2
      omega
    have hk_rrs : k * (r * s) + k ≤ k * (r * (r + s)) := by
      have := Nat.mul_le_mul_left k hrrs
      linarith
    have hk_srs : k * (r * (r + s)) ≤ k * (s * (r + s)) := Nat.mul_le_mul_left k hsrs
    refine ⟨k * (r * s) - 1, k * (r * (r + s)), k * (s * (r + s)), k * (r ^ 2 + r * s + s ^ 2),
      by omega, by omega, hk_srs, ?_, ?_⟩
    · have hsum : k * (r * s) + k * (r * (r + s)) + k * (s * (r + s)) = p * k := by
        rw [← hp_eq]; ring
      omega
    · apply OMA.R_oeis_a230121_R2.tri_sum
      have hx1 : 1 ≤ k * (r * s) := by omega
      zify [hx1]
      ring
  · have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk'
      · omega
      · exact hk'
    have hk_rs : 2 ≤ k * (r * s) := by
      have := Nat.mul_le_mul hk1 hrs2
      omega
    have hk_rrs : k * (r * s) + k ≤ k * (r * (r + s)) := by
      have := Nat.mul_le_mul_left k hrrs
      linarith
    have hk_srs : k * (r * (r + s)) ≤ k * (s * (r + s)) := Nat.mul_le_mul_left k hsrs
    have hk_q4 : 7 ≤ k * (r ^ 2 + r * s + s ^ 2) := by
      have := Nat.mul_le_mul hk1 hq4
      omega
    refine ⟨k * (r * s), k * (r * (r + s)) - 1, k * (s * (r + s)) - 1, k * (r ^ 2 + r * s + s ^ 2) - 1,
      by omega, by omega, by omega, ?_, ?_⟩
    · have hsum : k * (r * s) + k * (r * (r + s)) + k * (s * (r + s)) = p * k := by
        rw [← hp_eq]; ring
      omega
    · apply OMA.R_oeis_a230121_R2.tri_sum
      have hy1 : 1 ≤ k * (r * (r + s)) := by omega
      have hz1 : 1 ≤ k * (s * (r + s)) := by omega
      have ht1 : 1 ≤ k * (r ^ 2 + r * s + s ^ 2) := by omega
      zify [hy1, hz1, ht1]
      ring
