import OMAReductions.R_oeis_a102297_R1

/-!
Adapted from catalan-lean4, Copyright 2026 Yao Xu, Apache License 2.0.
https://github.com/cadamcat/catalan-lean4/tree/4bf1f742eb341decbdfc59ec56e1616f4d13e33b
See LICENSE in this repository. Only the indicated Catalan modules are used.
Changes for this proof include joining the modules into one file, replacing
imports, removing diagnostic commands and module options, and supplying
the final OMA interface. Original proofs are credited to Yao Xu.
-/

-- Source module Catalan.Classical.Lebesgue.Gaussian
section
namespace Catalan.Lebesgue

lemma lebesgue_solution_parity
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (x y : ℤ)
    (h : x ^ p = y ^ 2 + 1) : Even y ∧ Odd x := by
  have hpgt : 2 < p := lt_of_le_of_ne hp.two_le (Ne.symm hp2)
  have odd_not_even : ∀ z : ℤ, Odd z → Even z → False := by
    intro z ho he
    obtain ⟨a, ha⟩ := ho
    obtain ⟨b, hb⟩ := he
    omega
  have hy : Even y := by
    by_contra hye
    have hyodd : Odd y := (Int.even_or_odd y).resolve_left hye
    have hy2odd : Odd (y ^ 2) := by simpa only [pow_two] using hyodd.mul hyodd
    have hrhs : Even (y ^ 2 + 1) := hy2odd.add_one
    have hxpow : Even (x ^ p) := by
      rw [h]
      exact hrhs
    have hx_even : Even x := by
      by_contra hxe
      have hxodd : Odd x := (Int.even_or_odd x).resolve_left hxe
      exact odd_not_even (x ^ p) (hxodd.pow) hxpow
    obtain ⟨kx, hkx⟩ := hx_even
    obtain ⟨ky, hky⟩ := hyodd
    have hfour : (4 : ℤ) ∣ x ^ p := by
      refine ⟨x ^ (p - 2) * kx ^ 2, ?_⟩
      calc
        x ^ p = x ^ ((p - 2) + 2) :=
          congrArg (fun r : ℕ => x ^ r) (Nat.sub_add_cancel hpgt.le).symm
        _ = x ^ (p - 2) * x ^ 2 := pow_add x (p - 2) 2
        _ = 4 * (x ^ (p - 2) * kx ^ 2) := by rw [hkx]; ring
    obtain ⟨m, hm⟩ := hfour
    rw [h] at hm
    rw [hky] at hm
    have hmod : 4 * (ky ^ 2 + ky) + 2 = 4 * m := by
      nlinarith [hm]
    omega
  have hxpow : Odd (x ^ p) := by
    have hy2 : Even (y ^ 2) := by
      simpa only [pow_two] using hy.mul_left y
    rw [h]
    exact hy2.add_one
  have hx : Odd x := by
    by_contra hxo
    have hxe : Even x := (Int.even_or_odd x).resolve_right hxo
    have hpone : 1 ≤ p := hp.one_le
    have hxpow_even : Even (x ^ p) := by
      have he := Even.mul_left hxe (x ^ (p - 1))
      simpa only [← pow_succ, Nat.sub_add_cancel hpone] using he
    exact odd_not_even (x ^ p) hxpow hxpow_even
  exact ⟨hy, hx⟩

lemma gaussian_conjugate_coprime_of_even (y : ℤ) (hy : Even y) :
    IsCoprime (⟨1, y⟩ : GaussianInt) (⟨1, -y⟩ : GaussianInt) := by
  obtain ⟨k, hk⟩ := hy
  refine ⟨⟨1, -k⟩, ⟨0, -k⟩, ?_⟩
  subst y
  ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]
  all_goals ring

lemma gaussian_unit_pow_four (u : GaussianIntˣ) : u ^ 4 = 1 := by
  have hnorm : (u : GaussianInt).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (d := -1) (by norm_num) (u : GaussianInt)).mpr u.isUnit
  have hre_bound : -1 ≤ (u : GaussianInt).re ∧ (u : GaussianInt).re ≤ 1 := by
    rw [Zsqrtd.norm_def] at hnorm
    constructor <;> nlinarith [sq_nonneg (u : GaussianInt).re,
      sq_nonneg (u : GaussianInt).im]
  have him_bound : -1 ≤ (u : GaussianInt).im ∧ (u : GaussianInt).im ≤ 1 := by
    rw [Zsqrtd.norm_def] at hnorm
    constructor <;> nlinarith [sq_nonneg (u : GaussianInt).re,
      sq_nonneg (u : GaussianInt).im]
  have hre : (u : GaussianInt).re = -1 ∨ (u : GaussianInt).re = 0 ∨
      (u : GaussianInt).re = 1 := by omega
  have him : (u : GaussianInt).im = -1 ∨ (u : GaussianInt).im = 0 ∨
      (u : GaussianInt).im = 1 := by omega
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, Units.val_one]
  rcases hre with hre | hre | hre <;> rcases him with him | him | him
  all_goals
    try
      rw [Zsqrtd.norm_def, hre, him] at hnorm
      norm_num at hnorm
  all_goals
    change ((⟨(u : GaussianInt).re, (u : GaussianInt).im⟩ : GaussianInt) ^ 4) = 1
    rw [hre, him]
    ext <;> simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]

lemma gaussian_unit_pow_surjective (n : ℕ) (hn : Odd n)
    (u : GaussianIntˣ) : ∃ v : GaussianIntˣ, v ^ n = u := by
  have horder : orderOf u ∣ 4 := orderOf_dvd_of_pow_eq_one
    (gaussian_unit_pow_four u)
  have hcop4 : n.Coprime 4 := by
    have hcop4' := Nat.Coprime.pow_right 2 hn.coprime_two_left.symm
    norm_num at hcop4'
    exact hcop4'
  have hcop : n.Coprime (orderOf u) := Nat.Coprime.of_dvd_right horder hcop4
  obtain ⟨m, hm⟩ := exists_pow_eq_self_of_coprime hcop
  refine ⟨u ^ m, ?_⟩
  calc
    (u ^ m) ^ n = u ^ (m * n) := (pow_mul u m n).symm
    _ = u ^ (n * m) := by rw [Nat.mul_comm]
    _ = (u ^ n) ^ m := pow_mul u n m
    _ = u := hm

end Catalan.Lebesgue

end

-- Source module Catalan.Classical.Lebesgue.Coordinates
section
namespace Catalan.Lebesgue

lemma gaussian_re_dvd_re_pow_odd (z : GaussianInt) (n : ℕ) (hn : Odd n) :
    z.re ∣ (z ^ n).re
 := by
  obtain ⟨k, rfl⟩ := hn
  induction k with
  | zero => simp
  | succ k ih =>
      have he : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      have hrec : (z ^ (2 * (k + 1) + 1)).re =
          (z ^ (2 * k + 1)).re * (z.re ^ 2 - z.im ^ 2) -
            (z ^ (2 * k + 1)).im * (2 * z.re * z.im) := by
        rw [he, pow_add, pow_two]
        simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
        ring
      obtain ⟨t, ht⟩ := ih
      rw [hrec, ht]
      refine ⟨t * (z.re ^ 2 - z.im ^ 2) - 2 * (z ^ (2 * k + 1)).im * z.im, ?_⟩
      ring

lemma gaussian_re_pow_mod_four_of_even_im
    (z : GaussianInt) (hz : Even z.im) (n : ℕ) :
    (z ^ n).re ≡ z.re ^ n [ZMOD 4]
 := by
  have him (k : ℕ) : Even (z ^ k).im := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, Zsqrtd.im_mul]
        exact (hz.mul_left _).add (ih.mul_right _)
  induction n with
  | zero => simp
  | succ n ih =>
      have hcross : (4 : ℤ) ∣ (z ^ n).im * z.im := by
        obtain ⟨r, hr⟩ := (even_iff_two_dvd.mp (him n))
        obtain ⟨s, hs⟩ := (even_iff_two_dvd.mp hz)
        refine ⟨r * s, ?_⟩
        rw [hr, hs]
        ring
      rw [Int.modEq_iff_dvd] at ih ⊢
      simp only [pow_succ, Zsqrtd.re_mul]
      have he : z.re ^ n * z.re -
          ((z ^ n).re * z.re + (-1) * (z ^ n).im * z.im) =
          (z.re ^ n - (z ^ n).re) * z.re + (z ^ n).im * z.im := by ring
      rw [he]
      exact dvd_add (dvd_mul_of_dvd_left ih _) hcross

end Catalan.Lebesgue

end

-- Source module Catalan.Classical.Lebesgue.Normalize
section
namespace Catalan.Lebesgue

lemma gaussian_root_normalization
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (y : ℤ) (hy : Even y) (hy0 : y ≠ 0)
    (z : GaussianInt) (hz : z ^ p = (⟨1, y⟩ : GaussianInt)) :
    ∃ v : ℤ, Even v ∧ v ≠ 0 ∧ z = (⟨1, v⟩ : GaussianInt)
 := by
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hdiv : z.re ∣ (1 : ℤ) := by
    simpa only [hz] using gaussian_re_dvd_re_pow_odd z p hpodd
  have hrepm : z.re = 1 ∨ z.re = -1 := Int.isUnit_iff.mp (isUnit_iff_dvd_one.mpr hdiv)
  have hre2 : z.re ^ 2 = 1 := by
    rcases hrepm with h | h <;> simp [h]
  have hnormpow : z.norm ^ p = 1 + y ^ 2 := by
    calc
      z.norm ^ p = (z ^ p).norm :=
        (map_pow (Zsqrtd.normMonoidHom : GaussianInt →* ℤ) z p).symm
      _ = (⟨1, y⟩ : GaussianInt).norm := congrArg Zsqrtd.norm hz
      _ = 1 + y ^ 2 := by simp [Zsqrtd.norm_def, pow_two]
  have hnormodd : Odd z.norm := by
    apply (Int.odd_pow' hp.ne_zero).mp
    rw [hnormpow]
    exact (hy.pow_of_ne_zero (by decide : (2 : ℕ) ≠ 0)).one_add
  have hnorm : z.norm = 1 + z.im ^ 2 := by
    rw [Zsqrtd.norm_def]
    nlinarith only [hre2]
  have him2 : Even (z.im ^ 2) := by
    rw [hnorm] at hnormodd
    exact (Int.odd_add.mp hnormodd).mp odd_one
  have him : Even z.im := by
    by_contra h
    have ho : Odd z.im := Int.not_even_iff_odd.mp h
    exact (Int.not_even_iff_odd.mpr (ho.pow (n := 2))) him2
  have hre : z.re = 1 := by
    rcases hrepm with h | h
    · exact h
    · have hm := gaussian_re_pow_mod_four_of_even_im z him p
      rw [hz, h, hpodd.neg_one_pow] at hm
      norm_num [Int.ModEq] at hm
  refine ⟨z.im, him, ?_, ?_⟩
  · intro hi0
    have hz1 : z = 1 := by
      apply Zsqrtd.ext
      · exact hre
      · exact hi0
    rw [hz1, one_pow] at hz
    have hy1 := congrArg Zsqrtd.im hz
    exact hy0 (by simpa using hy1.symm)
  · exact Zsqrtd.ext hre rfl

end Catalan.Lebesgue

end

-- Source module Catalan.Classical.Lebesgue.Binomial
section
namespace Catalan.Lebesgue
open scoped BigOperators

private def gaussianRe : GaussianInt →+ ℤ where
  toFun z := z.re
  map_zero' := rfl
  map_add' _ _ := rfl

lemma gaussian_imag_pow_even (v : ℤ) (j : ℕ) :
    (⟨0, v⟩ : GaussianInt) ^ (2 * j) = (((-1 : ℤ) ^ j * v ^ (2 * j) : ℤ) : GaussianInt) := by
  have hsq : (⟨0, v⟩ : GaussianInt) ^ 2 = ((-v ^ 2 : ℤ) : GaussianInt) := by
    ext <;> simp [pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul]
  rw [pow_mul, hsq, ← Int.cast_pow]
  congr 1
  rw [neg_pow, pow_mul]

lemma gaussian_imag_pow_odd_re (v : ℤ) (j : ℕ) :
    ((⟨0, v⟩ : GaussianInt) ^ (2 * j + 1)).re = 0 := by
  rw [pow_succ, gaussian_imag_pow_even]
  simp only [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast, mul_zero, zero_mul, add_zero]

lemma gaussian_imag_pow_re (v : ℤ) (k : ℕ) :
    ((⟨0, v⟩ : GaussianInt) ^ k).re =
      if Even k then (-1 : ℤ) ^ (k / 2) * v ^ k else 0 := by
  rcases Nat.even_or_odd k with he | ho
  · obtain ⟨j, hj⟩ := he
    have hk : k = 2 * j := by omega
    rw [hk, gaussian_imag_pow_even, if_pos (even_two_mul j)]
    have hd : 2 * j / 2 = j := by omega
    simp only [Zsqrtd.re_intCast, hd]
  · obtain ⟨j, hj⟩ := ho
    have hk : k = 2 * j + 1 := by omega
    rw [hk, gaussian_imag_pow_odd_re, if_neg (by
      intro hEven
      obtain ⟨t, ht⟩ := hEven
      omega : ¬Even (2 * j + 1))]

lemma gaussian_re_binomial (v : ℤ) (p : ℕ) :
    ((⟨1, v⟩ : GaussianInt) ^ p).re =
      ∑ j ∈ Finset.range (p / 2 + 1), (-1 : ℤ) ^ j * (p.choose (2 * j) : ℤ) * v ^ (2 * j) := by
  classical
  have hz : (⟨1, v⟩ : GaussianInt) = (⟨0, v⟩ : GaussianInt) + 1 := by ext <;> simp
  have hfull : ((⟨1, v⟩ : GaussianInt) ^ p).re =
      ∑ k ∈ Finset.range (p + 1), ((⟨0, v⟩ : GaussianInt) ^ k).re * (p.choose k : ℤ) := by
    change gaussianRe ((⟨1, v⟩ : GaussianInt) ^ p) = _
    rw [hz, add_pow, map_sum]
    apply Finset.sum_congr rfl
    intro k _
    change (((⟨0, v⟩ : GaussianInt) ^ k * (1 : GaussianInt) ^ (p - k) * (p.choose k : GaussianInt))).re = _
    simp
  rw [hfull]
  have hfiltered :
      (∑ k ∈ Finset.range (p + 1), ((⟨0, v⟩ : GaussianInt) ^ k).re * (p.choose k : ℤ)) =
      ∑ k ∈ (Finset.range (p + 1)).filter Even,
        (-1 : ℤ) ^ (k / 2) * v ^ k * (p.choose k : ℤ) := by
    simp only [Finset.sum_filter, gaussian_imag_pow_re, ite_mul, zero_mul]
  rw [hfiltered]
  symm
  refine Finset.sum_bij (fun j _ => 2 * j) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    exact ⟨by omega, even_two_mul j⟩
  · intro i hi j hj hij
    omega
  · intro k hk
    obtain ⟨hklt, j, hj⟩ := Finset.mem_filter.mp hk
    refine ⟨j, ?_, ?_⟩
    · simp only [Finset.mem_range] at hklt ⊢
      omega
    · omega
  · intro j _
    have hj : 2 * j / 2 = j := by omega
    rw [hj]
    ring

end Catalan.Lebesgue

end

-- Source module Catalan.Classical.Lebesgue.Orders
section
namespace Catalan.Lebesgue

lemma lebesgue_even_term_order
    (p j : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hj : 2 ≤ j) (hjp : 2 * j ≤ p)
    (v : ℤ) (hv : Even v) (hv0 : v ≠ 0) :
    emultiplicity (2 : ℤ) ((p.choose 2 : ℤ) * v ^ 2) <
      emultiplicity (2 : ℤ) ((p.choose (2 * j) : ℤ) * v ^ (2 * j)) := by
  let twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp3 : 3 ≤ p := Nat.succ_le_of_lt (lt_of_le_of_ne hp.two_le (Ne.symm hp2))
  have hj0 : j ≠ 0 := by omega
  have hjodd0 : 2 * j - 1 ≠ 0 := by omega
  have hchoose0 : p.choose 2 ≠ 0 := Nat.choose_ne_zero (le_trans (by decide : 2 ≤ 3) hp3)
  have hchoosej0 : p.choose (2 * j) ≠ 0 := Nat.choose_ne_zero hjp
  have hchooseTail0 : (p - 2).choose (2 * j - 2) ≠ 0 := Nat.choose_ne_zero (by omega)
  have hchoose2 : (2 * j).choose 2 = j * (2 * j - 1) := by
    rw [Nat.choose_two_right]
    calc
      2 * j * (2 * j - 1) / 2 = (j * (2 * j - 1) * 2) / 2 := by congr 1; ring
      _ = j * (2 * j - 1) := Nat.mul_div_cancel _ (by decide)
  have hbin : p.choose (2 * j) * (j * (2 * j - 1)) =
      p.choose 2 * (p - 2).choose (2 * j - 2) := by
    simpa only [hchoose2] using (Nat.choose_mul (n := p) (k := 2 * j) (s := 2) (by omega))
  have hodd : padicValNat 2 (2 * j - 1) = 0 :=
    padicValNat.eq_zero_of_not_dvd (by omega)
  have horder : padicValNat 2 (p.choose (2 * j)) + padicValNat 2 j =
      padicValNat 2 (p.choose 2) + padicValNat 2 ((p - 2).choose (2 * j - 2)) := by
    have hh := congrArg (padicValNat 2) hbin
    rw [padicValNat.mul hchoosej0 (mul_ne_zero hj0 hjodd0),
      padicValNat.mul hj0 hjodd0, hodd, add_zero,
      padicValNat.mul hchoose0 hchooseTail0] at hh
    exact hh
  have hjorder : padicValNat 2 j < 2 * j - 2 :=
    ((padicValNat_le_nat_log j).trans_lt (Nat.log_lt_self 2 hj0)).trans_le (by omega)
  have hvabs0 : v.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hv0
  have hvorder : 1 ≤ padicValNat 2 v.natAbs :=
    one_le_padicValNat_of_dvd hvabs0 (even_iff_two_dvd.mp hv.natAbs)
  have hmain : padicValNat 2 (p.choose 2 * v.natAbs ^ 2) <
      padicValNat 2 (p.choose (2 * j) * v.natAbs ^ (2 * j)) := by
    rw [padicValNat.mul hchoose0 (pow_ne_zero _ hvabs0),
      padicValNat.mul hchoosej0 (pow_ne_zero _ hvabs0),
      padicValNat.pow, padicValNat.pow]
    have hjadd : (2 * j - 2) + 2 = 2 * j := by omega
    have hmul : 2 * j - 2 ≤ (2 * j - 2) * padicValNat 2 v.natAbs := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 * j - 2) hvorder
    have hdist : (2 * j - 2) * padicValNat 2 v.natAbs +
        2 * padicValNat 2 v.natAbs = 2 * j * padicValNat 2 v.natAbs := by
      rw [← Nat.add_mul, hjadd]
    omega
  have hA := Int.emultiplicity_natAbs 2 ((p.choose 2 : ℤ) * v ^ 2)
  have hB := Int.emultiplicity_natAbs 2 ((p.choose (2 * j) : ℤ) * v ^ (2 * j))
  norm_num only [Nat.cast_ofNat] at hA hB
  rw [← hA, ← hB]
  simp only [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow]
  rw [← padicValNat_eq_emultiplicity (mul_ne_zero hchoose0 (pow_ne_zero _ hvabs0)),
    ← padicValNat_eq_emultiplicity (mul_ne_zero hchoosej0 (pow_ne_zero _ hvabs0))]
  exact_mod_cast hmain

lemma int_sum_ne_zero_of_unique_min_order
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (i : ι) (hi : i ∈ s)
    (f : ι → ℤ) (hfi : f i ≠ 0)
    (hmin : ∀ j ∈ s, j ≠ i →
      emultiplicity (2 : ℤ) (f i) < emultiplicity (2 : ℤ) (f j)) :
    ∑ j ∈ s, f j ≠ 0 := by
  let twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfin : emultiplicity (2 : ℤ) (f i) < ⊤ :=
    emultiplicity_lt_top.mpr (padicValRat.finite_int_prime_iff.mpr hfi)
  have hsum : ∀ t : Finset ι,
      (∀ j ∈ t, emultiplicity (2 : ℤ) (f i) < emultiplicity (2 : ℤ) (f j)) →
        emultiplicity (2 : ℤ) (f i) < emultiplicity (2 : ℤ) (∑ j ∈ t, f j) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simpa only [Finset.sum_empty, emultiplicity_zero] using hfin
    | @insert j t hjt ih =>
      intro ht
      rw [Finset.sum_insert hjt]
      apply lt_of_lt_of_le _ min_le_emultiplicity_add
      apply lt_min
      · exact ht j (Finset.mem_insert_self _ _)
      · exact ih (fun k hk => ht k (Finset.mem_insert_of_mem hk))
  have htail := hsum (s.erase i) (fun j hj =>
    hmin j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
  have heq : emultiplicity (2 : ℤ) (∑ j ∈ s, f j) = emultiplicity (2 : ℤ) (f i) := by
    rw [← Finset.sum_erase_add _ _ hi]
    exact emultiplicity_add_of_gt htail
  intro hz
  rw [hz, emultiplicity_zero] at heq
  exact (ne_of_lt hfin) heq.symm

end Catalan.Lebesgue

end

-- Source module Catalan.Classical.Lebesgue.RealPart
section
namespace Catalan.Lebesgue
open scoped BigOperators

lemma gaussian_even_imag_real_ne_one
    (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (v : ℤ) (hv : Even v) (hv0 : v ≠ 0) :
    ((⟨1, v⟩ : GaussianInt) ^ p).re ≠ 1 := by
  classical
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  let f : ℕ → ℤ := fun j => (-1 : ℤ) ^ j * (p.choose (2 * j) : ℤ) * v ^ (2 * j)
  let s := (Finset.range (p / 2 + 1)).erase 0
  have h1s : 1 ∈ s := by
    simp only [s, Finset.mem_erase, Finset.mem_range]
    omega
  have hf1 : f 1 ≠ 0 := by
    change (-1 : ℤ) ^ 1 * (p.choose (2 * 1) : ℤ) * v ^ (2 * 1) ≠ 0
    norm_num only [pow_one, mul_one, neg_one_mul]
    exact mul_ne_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hp.two_le)))
      (pow_ne_zero 2 hv0)
  have h2prime : Prime (2 : ℤ) := by norm_num
  have horder (j : ℕ) : emultiplicity (2 : ℤ) (f j) =
      emultiplicity (2 : ℤ) ((p.choose (2 * j) : ℤ) * v ^ (2 * j)) := by
    dsimp only [f]
    rw [mul_assoc, emultiplicity_mul h2prime,
      emultiplicity_of_isUnit_right h2prime.not_isUnit (isUnit_one.neg.pow j), zero_add]
  have hmin : ∀ j ∈ s, j ≠ 1 → emultiplicity (2 : ℤ) (f 1) < emultiplicity (2 : ℤ) (f j) := by
    intro j hj hj1
    have hj' := Finset.mem_erase.mp hj
    have hjlt := Finset.mem_range.mp hj'.2
    have hj2 : 2 ≤ j := by omega
    have hjp : 2 * j ≤ p := by omega
    rw [horder 1, horder j]
    simpa only [mul_one] using lebesgue_even_term_order p j hp hp2 hj2 hjp v hv hv0
  have hnonzero := int_sum_ne_zero_of_unique_min_order s 1 h1s f hf1 hmin
  intro heq
  have hsum : (∑ j ∈ Finset.range (p / 2 + 1), f j) = 1 :=
    (gaussian_re_binomial v p).symm.trans heq
  have hsplit := Finset.sum_erase_add (s := Finset.range (p / 2 + 1)) (f := f)
    (show 0 ∈ Finset.range (p / 2 + 1) by simp)
  have hf0 : f 0 = 1 := by simp [f]
  change (∑ j ∈ s, f j) + f 0 = _ at hsplit
  rw [hf0, hsum] at hsplit
  exact hnonzero (by omega)

end Catalan.Lebesgue

end

-- Source module Catalan.Classical.Lebesgue
section
namespace Catalan.Lebesgue

lemma exists_gaussian_root_of_solution
    (p : ℕ) (hp : Odd p) (x y : ℤ) (hy : Even y)
    (h : x ^ p = y ^ 2 + 1) :
    ∃ z : GaussianInt, z ^ p = (⟨1, y⟩ : GaussianInt) := by
  have hprod : (⟨1, y⟩ : GaussianInt) * (⟨1, -y⟩ : GaussianInt) = (x : GaussianInt) ^ p := by
    rw [← Int.cast_pow, h]
    ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] <;> ring
  obtain ⟨z, u, hu⟩ := exists_associated_pow_of_mul_eq_pow'
    (gaussian_conjugate_coprime_of_even y hy) hprod
  obtain ⟨w, hw⟩ := gaussian_unit_pow_surjective p hp u
  refine ⟨z * (w : GaussianInt), ?_⟩
  rw [mul_pow, ← Units.val_pow_eq_pow_val, hw, hu]

end Catalan.Lebesgue

namespace Catalan

theorem lebesgue_q_two (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) :
    x ^ p ≠ y ^ 2 + 1 := by
  intro h
  obtain ⟨hyeven, _⟩ := Lebesgue.lebesgue_solution_parity p hp hp2 x y h
  obtain ⟨z, hz⟩ := Lebesgue.exists_gaussian_root_of_solution p (hp.odd_of_ne_two hp2) x y hyeven h
  obtain ⟨v, hv, hv0, hshape⟩ := Lebesgue.gaussian_root_normalization p hp hp2 y hyeven hy z hz
  apply Lebesgue.gaussian_even_imag_real_ne_one p hp hp2 v hv hv0
  have hre := congrArg Zsqrtd.re hz
  simpa only [hshape] using hre

end Catalan

end

theorem OMA.solution : OMA.R_oeis_a102297_R1.H2 := Catalan.lebesgue_q_two
