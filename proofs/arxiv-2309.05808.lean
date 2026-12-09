import OMAStatements.S_arxiv_2309_05808
import Mathlib

open OMA.S_arxiv_2309_05808

private lemma projective_eq_zero {s t A B C D : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : projectiveAtCritical s t A B C D) : A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  have h10 := h 1 0
  have h01 := h 0 1
  have h11 := h 1 1
  have h1m := h 1 (-1)
  have hB : B = 0 := by
    have : s * B = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hs.ne'
  have hC : C = 0 := by
    have : t * C = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left ht.ne'
  subst hB hC
  have hD : D = 0 := by
    have : s * D = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hs.ne'
  subst hD
  have hA : A = 0 := by
    have : t * A = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left ht.ne'
  exact ⟨hA, rfl, rfl, rfl⟩

private lemma abs_pow_le_self {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) (hn : 1 ≤ n) : |x| ^ n ≤ |x| := by
  calc |x| ^ n ≤ |x| ^ 1 := pow_le_pow_of_le_one (abs_nonneg x) hx hn
    _ = |x| := pow_one _

private lemma traceTerm_bound_A {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |traceTerm a b c b (-a) 0| ≤ 1356 * max |b| |c| := by
  set r := max |b| |c|
  have hbr : |b| ≤ r := le_max_left _ _
  have hcr : |c| ≤ r := le_max_right _ _
  have hr0 : 0 ≤ r := le_trans (abs_nonneg b) hbr
  have hb4 : |b| ^ 4 ≤ r := le_trans (abs_pow_le_self hb 4 (by norm_num)) hbr
  have hb2 : |b| ^ 2 ≤ r := le_trans (abs_pow_le_self hb 2 (by norm_num)) hbr
  have hc2 : |c| ^ 2 ≤ r := le_trans (abs_pow_le_self hc 2 (by norm_num)) hcr
  have hb2c2 : |b| ^ 2 * |c| ^ 2 ≤ r := by
    calc |b| ^ 2 * |c| ^ 2 ≤ |b| ^ 2 * 1 := by
          gcongr
          nlinarith [abs_nonneg c]
      _ = |b| ^ 2 := mul_one _
      _ ≤ r := hb2
  have ha2 : |a| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg a) ha
  have ha3 : |a| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg a) ha
  have ha4 : |a| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg a) ha
  unfold traceTerm harmonicCubic cubicD
  have h1 : |(24 * a - 216 * a ^ 3) * (b ^ 3 - 3 * b * c ^ 2) * b| ≤ 960 * r := by
    have hp1 : |24 * a - 216 * a ^ 3| ≤ 240 := by
      calc |24 * a - 216 * a ^ 3| ≤ |24 * a| + |216 * a ^ 3| := abs_sub _ _
        _ = 24 * |a| + 216 * |a| ^ 3 := by simp [abs_mul, abs_pow]
        _ ≤ 24 * 1 + 216 * 1 := by linarith
        _ = 240 := by norm_num
    have hp2 : |(b ^ 3 - 3 * b * c ^ 2) * b| ≤ 4 * r := by
      calc |(b ^ 3 - 3 * b * c ^ 2) * b|
          = |b ^ 4 - 3 * (b ^ 2 * c ^ 2)| := by ring_nf
        _ ≤ |b ^ 4| + |3 * (b ^ 2 * c ^ 2)| := abs_sub _ _
        _ = |b| ^ 4 + 3 * (|b| ^ 2 * |c| ^ 2) := by simp [abs_mul, abs_pow]
        _ ≤ r + 3 * r := by linarith
        _ = 4 * r := by ring
    calc |(24 * a - 216 * a ^ 3) * (b ^ 3 - 3 * b * c ^ 2) * b|
        = |24 * a - 216 * a ^ 3| * |(b ^ 3 - 3 * b * c ^ 2) * b| := by
            rw [mul_assoc, abs_mul]
      _ ≤ 240 * (4 * r) := by gcongr
      _ = 960 * r := by ring
  have h2 : |(12 * a ^ 2 - 54 * a ^ 4) * ((3 * b ^ 2 - 3 * c ^ 2) * -a - 6 * b * c * 0)| ≤
      396 * r := by
    have hp1 : |12 * a ^ 2 - 54 * a ^ 4| ≤ 66 := by
      calc |12 * a ^ 2 - 54 * a ^ 4| ≤ |12 * a ^ 2| + |54 * a ^ 4| := abs_sub _ _
        _ = 12 * |a| ^ 2 + 54 * |a| ^ 4 := by simp [abs_mul, abs_pow]
        _ ≤ 12 * 1 + 54 * 1 := by linarith
        _ = 66 := by norm_num
    have hp2 : |(3 * b ^ 2 - 3 * c ^ 2) * -a - 6 * b * c * 0| ≤ 6 * r := by
      have : (3 * b ^ 2 - 3 * c ^ 2) * -a - 6 * b * c * 0 = (3 * b ^ 2 - 3 * c ^ 2) * (-a) := by ring
      rw [this, abs_mul, abs_neg]
      calc |3 * b ^ 2 - 3 * c ^ 2| * |a|
          ≤ (|3 * b ^ 2| + |3 * c ^ 2|) * 1 := by gcongr; exact abs_sub _ _
        _ = 3 * |b| ^ 2 + 3 * |c| ^ 2 := by simp [abs_mul, abs_pow]
        _ ≤ 3 * r + 3 * r := by linarith
        _ = 6 * r := by ring
    calc |(12 * a ^ 2 - 54 * a ^ 4) * ((3 * b ^ 2 - 3 * c ^ 2) * -a - 6 * b * c * 0)|
        = |12 * a ^ 2 - 54 * a ^ 4| * |(3 * b ^ 2 - 3 * c ^ 2) * -a - 6 * b * c * 0| := abs_mul _ _
      _ ≤ 66 * (6 * r) := by gcongr
      _ = 396 * r := by ring
  calc |((24 * a - 216 * a ^ 3) * (b ^ 3 - 3 * b * c ^ 2) * b +
          (12 * a ^ 2 - 54 * a ^ 4) * ((3 * b ^ 2 - 3 * c ^ 2) * -a - 6 * b * c * 0))|
      ≤ |(24 * a - 216 * a ^ 3) * (b ^ 3 - 3 * b * c ^ 2) * b| +
        |(12 * a ^ 2 - 54 * a ^ 4) * ((3 * b ^ 2 - 3 * c ^ 2) * -a - 6 * b * c * 0)| := abs_add_le _ _
    _ ≤ 960 * r + 396 * r := by linarith
    _ = 1356 * r := by ring

private lemma traceTerm_bound_B {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |traceTerm b c a (-a) 0 b| ≤ 1356 * max |b| |c| := by
  set r := max |b| |c|
  have hbr : |b| ≤ r := le_max_left _ _
  have hcr : |c| ≤ r := le_max_right _ _
  have hb3 : |b| ^ 3 ≤ r := le_trans (abs_pow_le_self hb 3 (by norm_num)) hbr
  have hb2 : |b| ^ 2 ≤ r := le_trans (abs_pow_le_self hb 2 (by norm_num)) hbr
  have hb4 : |b| ^ 4 ≤ r := le_trans (abs_pow_le_self hb 4 (by norm_num)) hbr
  have hc3 : |c| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg c) hc
  have ha2 : |a| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg a) ha
  have hc_a2 : |c| * |a| ^ 2 ≤ 1 := by
    calc |c| * |a| ^ 2 ≤ 1 * 1 := by gcongr
      _ = 1 := one_mul 1
  unfold traceTerm harmonicCubic cubicD
  have h1 : |(24 * b - 216 * b ^ 3) * (c ^ 3 - 3 * c * a ^ 2) * -a| ≤ 960 * r := by
    have hp1 : |24 * b - 216 * b ^ 3| ≤ 240 * r := by
      calc |24 * b - 216 * b ^ 3| ≤ |24 * b| + |216 * b ^ 3| := abs_sub _ _
        _ = 24 * |b| + 216 * |b| ^ 3 := by simp [abs_mul, abs_pow]
        _ ≤ 24 * r + 216 * r := by linarith
        _ = 240 * r := by ring
    have hp2 : |(c ^ 3 - 3 * c * a ^ 2) * -a| ≤ 4 := by
      rw [abs_mul, abs_neg]
      calc |c ^ 3 - 3 * c * a ^ 2| * |a|
          ≤ (|c ^ 3| + |3 * c * a ^ 2|) * 1 := by gcongr; exact abs_sub _ _
        _ = |c| ^ 3 + 3 * (|c| * |a| ^ 2) := by simp [abs_mul, abs_pow, mul_assoc]
        _ ≤ 1 + 3 * 1 := by linarith
        _ = 4 := by norm_num
    calc |(24 * b - 216 * b ^ 3) * (c ^ 3 - 3 * c * a ^ 2) * -a|
        = |24 * b - 216 * b ^ 3| * |(c ^ 3 - 3 * c * a ^ 2) * -a| := by rw [mul_assoc, abs_mul]
      _ ≤ (240 * r) * 4 := by gcongr
      _ = 960 * r := by ring
  have h2 : |(12 * b ^ 2 - 54 * b ^ 4) * ((3 * c ^ 2 - 3 * a ^ 2) * 0 - 6 * c * a * b)| ≤
      396 * r := by
    have hp1 : |12 * b ^ 2 - 54 * b ^ 4| ≤ 66 * r := by
      calc |12 * b ^ 2 - 54 * b ^ 4| ≤ |12 * b ^ 2| + |54 * b ^ 4| := abs_sub _ _
        _ = 12 * |b| ^ 2 + 54 * |b| ^ 4 := by simp [abs_mul, abs_pow]
        _ ≤ 12 * r + 54 * r := by linarith
        _ = 66 * r := by ring
    have hp2 : |(3 * c ^ 2 - 3 * a ^ 2) * 0 - 6 * c * a * b| ≤ 6 := by
      have : (3 * c ^ 2 - 3 * a ^ 2) * 0 - 6 * c * a * b = -(6 * c * a * b) := by ring
      rw [this, abs_neg]
      calc |6 * c * a * b| = 6 * |c| * |a| * |b| := by simp [abs_mul]
        _ ≤ 6 * 1 * 1 * 1 := by gcongr
        _ = 6 := by norm_num
    calc |(12 * b ^ 2 - 54 * b ^ 4) * ((3 * c ^ 2 - 3 * a ^ 2) * 0 - 6 * c * a * b)|
        = |12 * b ^ 2 - 54 * b ^ 4| * |(3 * c ^ 2 - 3 * a ^ 2) * 0 - 6 * c * a * b| := abs_mul _ _
      _ ≤ (66 * r) * 6 := by gcongr
      _ = 396 * r := by ring
  calc |((24 * b - 216 * b ^ 3) * (c ^ 3 - 3 * c * a ^ 2) * -a +
          (12 * b ^ 2 - 54 * b ^ 4) * ((3 * c ^ 2 - 3 * a ^ 2) * 0 - 6 * c * a * b))|
      ≤ |(24 * b - 216 * b ^ 3) * (c ^ 3 - 3 * c * a ^ 2) * -a| +
        |(12 * b ^ 2 - 54 * b ^ 4) * ((3 * c ^ 2 - 3 * a ^ 2) * 0 - 6 * c * a * b)| := abs_add_le _ _
    _ ≤ 960 * r + 396 * r := by linarith
    _ = 1356 * r := by ring

private lemma traceTerm_bound_C {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |traceTerm c a b 0 b (-a)| ≤ 792 * max |b| |c| := by
  set r := max |b| |c|
  have hcr : |c| ≤ r := le_max_right _ _
  have hc2 : |c| ^ 2 ≤ r := le_trans (abs_pow_le_self hc 2 (by norm_num)) hcr
  have hc4 : |c| ^ 4 ≤ r := le_trans (abs_pow_le_self hc 4 (by norm_num)) hcr
  have ha2 : |a| ^ 2 ≤ 1 := by nlinarith [abs_nonneg a]
  have hb2 : |b| ^ 2 ≤ 1 := by nlinarith [abs_nonneg b]
  unfold traceTerm harmonicCubic cubicD
  have h1 : |(24 * c - 216 * c ^ 3) * (a ^ 3 - 3 * a * b ^ 2) * 0| = 0 := by simp
  have h2 : |(12 * c ^ 2 - 54 * c ^ 4) * ((3 * a ^ 2 - 3 * b ^ 2) * b - 6 * a * b * -a)| ≤
      792 * r := by
    have hp1 : |12 * c ^ 2 - 54 * c ^ 4| ≤ 66 * r := by
      calc |12 * c ^ 2 - 54 * c ^ 4| ≤ |12 * c ^ 2| + |54 * c ^ 4| := abs_sub _ _
        _ = 12 * |c| ^ 2 + 54 * |c| ^ 4 := by simp [abs_mul, abs_pow]
        _ ≤ 12 * r + 54 * r := by linarith
        _ = 66 * r := by ring
    have hp2 : |(3 * a ^ 2 - 3 * b ^ 2) * b - 6 * a * b * -a| ≤ 12 := by
      calc |(3 * a ^ 2 - 3 * b ^ 2) * b - 6 * a * b * -a|
          ≤ |(3 * a ^ 2 - 3 * b ^ 2) * b| + |6 * a * b * -a| := abs_sub _ _
        _ = |3 * a ^ 2 - 3 * b ^ 2| * |b| + 6 * |a| * |b| * |a| := by
            simp [abs_mul, abs_neg]
        _ ≤ (|3 * a ^ 2| + |3 * b ^ 2|) * 1 + 6 * 1 * 1 * 1 := by
            gcongr
            exact abs_sub _ _
        _ = 3 * |a| ^ 2 + 3 * |b| ^ 2 + 6 := by simp [abs_mul, abs_pow]
        _ ≤ 3 * 1 + 3 * 1 + 6 := by linarith
        _ = 12 := by norm_num
    calc |(12 * c ^ 2 - 54 * c ^ 4) * ((3 * a ^ 2 - 3 * b ^ 2) * b - 6 * a * b * -a)|
        = |12 * c ^ 2 - 54 * c ^ 4| * |(3 * a ^ 2 - 3 * b ^ 2) * b - 6 * a * b * -a| := abs_mul _ _
      _ ≤ (66 * r) * 12 := by gcongr
      _ = 792 * r := by ring
  calc |((24 * c - 216 * c ^ 3) * (a ^ 3 - 3 * a * b ^ 2) * 0 +
          (12 * c ^ 2 - 54 * c ^ 4) * ((3 * a ^ 2 - 3 * b ^ 2) * b - 6 * a * b * -a))|
      ≤ |(24 * c - 216 * c ^ 3) * (a ^ 3 - 3 * a * b ^ 2) * 0| +
        |(12 * c ^ 2 - 54 * c ^ 4) * ((3 * a ^ 2 - 3 * b ^ 2) * b - 6 * a * b * -a)| := abs_add_le _ _
    _ ≤ 0 + 792 * r := by linarith
    _ = 792 * r := zero_add _

private lemma traceCorrection_bound_1 {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |traceCorrection a b c b (-a) 0| ≤ 3504 * max |b| |c| := by
  unfold traceCorrection
  have hA := traceTerm_bound_A ha hb hc
  have hB := traceTerm_bound_B ha hb hc
  have hC := traceTerm_bound_C ha hb hc
  calc |traceTerm a b c b (-a) 0 + traceTerm b c a (-a) 0 b + traceTerm c a b 0 b (-a)|
      ≤ |traceTerm a b c b (-a) 0 + traceTerm b c a (-a) 0 b| + |traceTerm c a b 0 b (-a)| :=
          abs_add_le _ _
    _ ≤ (|traceTerm a b c b (-a) 0| + |traceTerm b c a (-a) 0 b|) + |traceTerm c a b 0 b (-a)| := by
          gcongr; exact abs_add_le _ _
    _ ≤ 1356 * max |b| |c| + 1356 * max |b| |c| + 792 * max |b| |c| := by linarith
    _ = 3504 * max |b| |c| := by ring

private lemma traceCorrection_bound_2 {a b c : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |traceCorrection a b c (-c) 0 a| ≤ 3504 * max |b| |c| := by
  set r := max |b| |c|
  have hbr : |b| ≤ r := le_max_left _ _
  have hcr : |c| ≤ r := le_max_right _ _
  have hb2 : |b| ^ 2 ≤ r := le_trans (abs_pow_le_self hb 2 (by norm_num)) hbr
  have hb4 : |b| ^ 4 ≤ r := le_trans (abs_pow_le_self hb 4 (by norm_num)) hbr
  have hc3 : |c| ^ 3 ≤ r := le_trans (abs_pow_le_self hc 3 (by norm_num)) hcr
  have hc2 : |c| ^ 2 ≤ r := le_trans (abs_pow_le_self hc 2 (by norm_num)) hcr
  have hc4 : |c| ^ 4 ≤ r := le_trans (abs_pow_le_self hc 4 (by norm_num)) hcr
  have ha2 : |a| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg a) ha
  have ha3 : |a| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg a) ha
  have ha4 : |a| ^ 4 ≤ 1 := pow_le_one₀ (abs_nonneg a) ha
  have hb3c : |b| ^ 3 * |c| ≤ r := by
    calc |b| ^ 3 * |c| ≤ 1 * r := by gcongr; exact pow_le_one₀ (abs_nonneg b) hb
      _ = r := one_mul r
  have hbc3 : |b| * |c| ^ 3 ≤ r := by
    calc |b| * |c| ^ 3 ≤ 1 * r := by gcongr
      _ = r := one_mul r
  unfold traceCorrection traceTerm harmonicCubic cubicD
  have h1 : |(24 * a - 216 * a ^ 3) * (b ^ 3 - 3 * b * c ^ 2) * -c +
      (12 * a ^ 2 - 54 * a ^ 4) * ((3 * b ^ 2 - 3 * c ^ 2) * 0 - 6 * b * c * a)| ≤ 1356 * r := by
    have hp1 : |(24 * a - 216 * a ^ 3) * (b ^ 3 - 3 * b * c ^ 2) * -c| ≤ 960 * r := by
      have hL : |24 * a - 216 * a ^ 3| ≤ 240 := by
        calc |24 * a - 216 * a ^ 3| ≤ |24 * a| + |216 * a ^ 3| := abs_sub _ _
          _ = 24 * |a| + 216 * |a| ^ 3 := by simp [abs_mul, abs_pow]
          _ ≤ 240 := by linarith
      have hR : |(b ^ 3 - 3 * b * c ^ 2) * -c| ≤ 4 * r := by
        rw [abs_mul, abs_neg]
        calc |b ^ 3 - 3 * b * c ^ 2| * |c|
            ≤ (|b ^ 3| + |3 * b * c ^ 2|) * |c| := by gcongr; exact abs_sub _ _
          _ = |b| ^ 3 * |c| + 3 * (|b| * |c| ^ 3) := by
              simp only [abs_mul, abs_pow, Nat.cast_ofNat]
              norm_num [abs_of_nonneg]
              rw [← sq_abs c]
              ring
          _ ≤ r + 3 * r := by linarith
          _ = 4 * r := by ring
      rw [mul_assoc, abs_mul]
      calc |24 * a - 216 * a ^ 3| * |(b ^ 3 - 3 * b * c ^ 2) * -c|
          ≤ 240 * (4 * r) := by gcongr
        _ = 960 * r := by ring
    have hp2 : |(12 * a ^ 2 - 54 * a ^ 4) * ((3 * b ^ 2 - 3 * c ^ 2) * 0 - 6 * b * c * a)| ≤
        396 * r := by
      have hL : |12 * a ^ 2 - 54 * a ^ 4| ≤ 66 := by
        calc |12 * a ^ 2 - 54 * a ^ 4| ≤ |12 * a ^ 2| + |54 * a ^ 4| := abs_sub _ _
          _ = 12 * |a| ^ 2 + 54 * |a| ^ 4 := by simp [abs_mul, abs_pow]
          _ ≤ 66 := by linarith
      have hR : |(3 * b ^ 2 - 3 * c ^ 2) * 0 - 6 * b * c * a| ≤ 6 * r := by
        have : (3 * b ^ 2 - 3 * c ^ 2) * 0 - 6 * b * c * a = -(6 * b * a * c) := by ring
        rw [this, abs_neg]
        calc |6 * b * a * c| = 6 * |b| * |a| * |c| := by simp [abs_mul]
          _ ≤ 6 * 1 * 1 * r := by gcongr
          _ = 6 * r := by ring
      rw [abs_mul]
      calc |12 * a ^ 2 - 54 * a ^ 4| * |(3 * b ^ 2 - 3 * c ^ 2) * 0 - 6 * b * c * a|
          ≤ 66 * (6 * r) := by gcongr
        _ = 396 * r := by ring
    exact le_trans (abs_add_le _ _) (by linarith)
  have h2 : |(24 * b - 216 * b ^ 3) * (c ^ 3 - 3 * c * a ^ 2) * 0 +
      (12 * b ^ 2 - 54 * b ^ 4) * ((3 * c ^ 2 - 3 * a ^ 2) * a - 6 * c * a * -c)| ≤ 792 * r := by
    have hz : (24 * b - 216 * b ^ 3) * (c ^ 3 - 3 * c * a ^ 2) * 0 = 0 := by ring
    rw [hz, zero_add, abs_mul]
    have hL : |12 * b ^ 2 - 54 * b ^ 4| ≤ 66 * r := by
      calc |12 * b ^ 2 - 54 * b ^ 4| ≤ |12 * b ^ 2| + |54 * b ^ 4| := abs_sub _ _
        _ = 12 * |b| ^ 2 + 54 * |b| ^ 4 := by simp [abs_mul, abs_pow]
        _ ≤ 12 * r + 54 * r := by linarith
        _ = 66 * r := by ring
    have hR : |(3 * c ^ 2 - 3 * a ^ 2) * a - 6 * c * a * -c| ≤ 12 := by
      calc |(3 * c ^ 2 - 3 * a ^ 2) * a - 6 * c * a * -c|
          ≤ |(3 * c ^ 2 - 3 * a ^ 2) * a| + |6 * c * a * -c| := abs_sub _ _
        _ = |3 * c ^ 2 - 3 * a ^ 2| * |a| + 6 * |c| * |a| * |c| := by
            simp [abs_mul, abs_neg]
        _ ≤ (|3 * c ^ 2| + |3 * a ^ 2|) * 1 + 6 * 1 * 1 * 1 := by
            gcongr
            exact abs_sub _ _
        _ = 3 * |c| ^ 2 + 3 * |a| ^ 2 + 6 := by simp [abs_mul, abs_pow]
        _ ≤ 3 * 1 + 3 * 1 + 6 := by
            have : |c| ^ 2 ≤ 1 := by nlinarith [abs_nonneg c]
            linarith
        _ = 12 := by norm_num
    calc |12 * b ^ 2 - 54 * b ^ 4| * |(3 * c ^ 2 - 3 * a ^ 2) * a - 6 * c * a * -c|
        ≤ (66 * r) * 12 := by gcongr
      _ = 792 * r := by ring
  have h3 : |(24 * c - 216 * c ^ 3) * (a ^ 3 - 3 * a * b ^ 2) * a +
      (12 * c ^ 2 - 54 * c ^ 4) * ((3 * a ^ 2 - 3 * b ^ 2) * -c - 6 * a * b * 0)| ≤ 1356 * r := by
    have hp1 : |(24 * c - 216 * c ^ 3) * (a ^ 3 - 3 * a * b ^ 2) * a| ≤ 960 * r := by
      have hL : |24 * c - 216 * c ^ 3| ≤ 240 * r := by
        calc |24 * c - 216 * c ^ 3| ≤ |24 * c| + |216 * c ^ 3| := abs_sub _ _
          _ = 24 * |c| + 216 * |c| ^ 3 := by simp [abs_mul, abs_pow]
          _ ≤ 24 * r + 216 * r := by linarith
          _ = 240 * r := by ring
      have hR : |(a ^ 3 - 3 * a * b ^ 2) * a| ≤ 4 := by
        rw [abs_mul]
        calc |a ^ 3 - 3 * a * b ^ 2| * |a|
            ≤ (|a ^ 3| + |3 * a * b ^ 2|) * 1 := by gcongr; exact abs_sub _ _
          _ = |a| ^ 3 + 3 * (|a| * |b| ^ 2) := by simp [abs_mul, abs_pow, mul_assoc]
          _ ≤ 1 + 3 * 1 := by
              have : |a| * |b| ^ 2 ≤ 1 := by
                calc |a| * |b| ^ 2 ≤ 1 * 1 := by gcongr; nlinarith [abs_nonneg b]
                  _ = 1 := one_mul 1
              linarith
          _ = 4 := by norm_num
      rw [mul_assoc, abs_mul]
      calc |24 * c - 216 * c ^ 3| * |(a ^ 3 - 3 * a * b ^ 2) * a|
          ≤ (240 * r) * 4 := by gcongr
        _ = 960 * r := by ring
    have hp2 : |(12 * c ^ 2 - 54 * c ^ 4) * ((3 * a ^ 2 - 3 * b ^ 2) * -c - 6 * a * b * 0)| ≤
        396 * r := by
      have hL : |12 * c ^ 2 - 54 * c ^ 4| ≤ 66 * r := by
        calc |12 * c ^ 2 - 54 * c ^ 4| ≤ |12 * c ^ 2| + |54 * c ^ 4| := abs_sub _ _
          _ = 12 * |c| ^ 2 + 54 * |c| ^ 4 := by simp [abs_mul, abs_pow]
          _ ≤ 12 * r + 54 * r := by linarith
          _ = 66 * r := by ring
      have hR : |(3 * a ^ 2 - 3 * b ^ 2) * -c - 6 * a * b * 0| ≤ 6 := by
        have : (3 * a ^ 2 - 3 * b ^ 2) * -c - 6 * a * b * 0 = (3 * a ^ 2 - 3 * b ^ 2) * (-c) := by ring
        rw [this, abs_mul, abs_neg]
        calc |3 * a ^ 2 - 3 * b ^ 2| * |c|
            ≤ (|3 * a ^ 2| + |3 * b ^ 2|) * 1 := by gcongr; exact abs_sub _ _
          _ = 3 * |a| ^ 2 + 3 * |b| ^ 2 := by simp [abs_mul, abs_pow]
          _ ≤ 3 * 1 + 3 * 1 := by
              have : |b| ^ 2 ≤ 1 := by nlinarith [abs_nonneg b]
              linarith
          _ = 6 := by norm_num
      rw [abs_mul]
      calc |12 * c ^ 2 - 54 * c ^ 4| * |(3 * a ^ 2 - 3 * b ^ 2) * -c - 6 * a * b * 0|
          ≤ (66 * r) * 6 := by gcongr
        _ = 396 * r := by ring
    exact le_trans (abs_add_le _ _) (by linarith)
  calc |((24 * a - 216 * a ^ 3) * (b ^ 3 - 3 * b * c ^ 2) * -c +
          (12 * a ^ 2 - 54 * a ^ 4) * ((3 * b ^ 2 - 3 * c ^ 2) * 0 - 6 * b * c * a)) +
        ((24 * b - 216 * b ^ 3) * (c ^ 3 - 3 * c * a ^ 2) * 0 +
          (12 * b ^ 2 - 54 * b ^ 4) * ((3 * c ^ 2 - 3 * a ^ 2) * a - 6 * c * a * -c)) +
        ((24 * c - 216 * c ^ 3) * (a ^ 3 - 3 * a * b ^ 2) * a +
          (12 * c ^ 2 - 54 * c ^ 4) * ((3 * a ^ 2 - 3 * b ^ 2) * -c - 6 * a * b * 0))|
      ≤ |_ + _| + |_| := abs_add_le _ _
    _ ≤ (|_| + |_|) + |_| := by gcongr; exact abs_add_le _ _
    _ ≤ (1356 * r + 792 * r) + 1356 * r := by linarith
    _ = 3504 * r := by ring

private lemma axis_of_trace {a b c : ℝ} (k1 k2 : ℝ)
    (hsph : a ^ 2 + b ^ 2 + c ^ 2 = 1) (hba : |b| ≤ |a|) (hca : |c| ≤ |a|)
    (hk1 : 8 ≤ |k1|) (hk2 : 8 ≤ |k2|)
    (heq1 : k1 * a * b + perturbationSize * traceCorrection a b c b (-a) 0 = 0)
    (heq2 : k2 * a * c + perturbationSize * traceCorrection a b c (-c) 0 a = 0) :
    b = 0 ∧ c = 0 := by
  have ha1 : |a| ≤ 1 := by
    rw [← sq_abs a] at hsph
    nlinarith [sq_nonneg b, sq_nonneg c, abs_nonneg a]
  have hb1 : |b| ≤ 1 := le_trans hba ha1
  have hc1 : |c| ≤ 1 := le_trans hca ha1
  set r := max |b| |c|
  have hr_nonneg : 0 ≤ r := le_trans (abs_nonneg b) (le_max_left _ _)
  have hmain : 80000 * |a| * r ≤ 3504 * r := by
    rcases le_total |b| |c| with hbc | hcb
    · have hrc : r = |c| := max_eq_right hbc
      have hcorr : 10000 * |k2| * |a| * r ≤ 3504 * r := by
        have h0 := traceCorrection_bound_2 ha1 hb1 hc1
        have htr : traceCorrection a b c (-c) 0 a = -(10000 * k2 * a * c) := by
          unfold perturbationSize at heq2
          linarith
        rw [htr, abs_neg] at h0
        have hmul : |10000 * k2 * a * c| = 10000 * |k2| * |a| * |c| := by
          simp [abs_mul]
        change _ ≤ 3504 * r at h0
        rw [hmul, ← hrc] at h0
        exact h0
      have h8 : 80000 * |a| * r ≤ 10000 * |k2| * |a| * r := by
        have : 0 ≤ |a| * r := mul_nonneg (abs_nonneg a) hr_nonneg
        nlinarith
      exact le_trans h8 hcorr
    · have hrb : r = |b| := max_eq_left hcb
      have hcorr : 10000 * |k1| * |a| * r ≤ 3504 * r := by
        have h0 := traceCorrection_bound_1 ha1 hb1 hc1
        have htr : traceCorrection a b c b (-a) 0 = -(10000 * k1 * a * b) := by
          unfold perturbationSize at heq1
          linarith
        rw [htr, abs_neg] at h0
        have hmul : |10000 * k1 * a * b| = 10000 * |k1| * |a| * |b| := by
          simp [abs_mul]
        change _ ≤ 3504 * r at h0
        rw [hmul, ← hrb] at h0
        exact h0
      have h8 : 80000 * |a| * r ≤ 10000 * |k1| * |a| * r := by
        have : 0 ≤ |a| * r := mul_nonneg (abs_nonneg a) hr_nonneg
        nlinarith
      exact le_trans h8 hcorr
  have ha_sq : 1 ≤ 3 * a ^ 2 := by
    rw [← sq_abs a, ← sq_abs b, ← sq_abs c] at hsph
    have : |b| ^ 2 ≤ |a| ^ 2 := sq_le_sq' (by linarith [abs_nonneg b]) hba
    have : |c| ^ 2 ≤ |a| ^ 2 := sq_le_sq' (by linarith [abs_nonneg c]) hca
    nlinarith [sq_abs a]
  have hr0 : r = 0 := by
    by_contra hne
    have hpos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hne)
    have hle : 80000 * |a| ≤ 3504 := by nlinarith
    have hsq : (80000 * |a|) ^ 2 ≤ 3504 ^ 2 := by
      nlinarith [abs_nonneg a]
    rw [mul_pow, sq_abs] at hsq
    nlinarith
  have hb0 : |b| = 0 := le_antisymm (by rw [← hr0]; exact le_max_left _ _) (abs_nonneg b)
  have hc0 : |c| = 0 := le_antisymm (by rw [← hr0]; exact le_max_right _ _) (abs_nonneg c)
  exact ⟨abs_eq_zero.mp hb0, abs_eq_zero.mp hc0⟩

private lemma not_vanishingShapeDerivative_sphere {x y z : ℝ} (hsph : x ^ 2 + y ^ 2 + z ^ 2 = 1) :
    ¬ vanishingShapeDerivative 1 2 3 x y z := by
  intro hv
  have h12 : traceDerivative 1 2 3 x y z y (-x) 0 = 0 :=
    (hv y (-x) 0 (by ring)).1
  have h23 : traceDerivative 1 2 3 x y z 0 z (-y) = 0 :=
    (hv 0 z (-y) (by ring)).1
  have h31 : traceDerivative 1 2 3 x y z (-z) 0 x = 0 :=
    (hv (-z) 0 x (by ring)).1
  have hc1 : traceCorrection x y z 0 z (-y) = traceCorrection y z x z (-y) 0 := by
    unfold traceCorrection; ring
  have hc2 : traceCorrection x y z (-z) 0 x = traceCorrection z x y x (-z) 0 := by
    unfold traceCorrection; ring
  have hc3 : traceCorrection x y z y (-x) 0 = traceCorrection y z x (-x) 0 y := by
    unfold traceCorrection; ring
  have hc4 : traceCorrection x y z 0 z (-y) = traceCorrection z x y (-y) 0 z := by
    unfold traceCorrection; ring
  have h_axes : (y = 0 ∧ z = 0) ∨ (z = 0 ∧ x = 0) ∨ (x = 0 ∧ y = 0) := by
    rcases le_total |y| |x| with hyx | hxy
    · rcases le_total |z| |x| with hzx | hxz
      · left
        refine axis_of_trace 8 (-16) hsph hyx hzx (by norm_num) (by norm_num) ?_ ?_
        · unfold traceDerivative at h12; linarith
        · unfold traceDerivative at h31; linarith
      · right; right
        refine axis_of_trace (-16) 8 (by linarith) hxz (le_trans hyx hxz) (by norm_num) (by norm_num) ?_ ?_
        · unfold traceDerivative at h31; rw [hc2] at h31; linarith
        · unfold traceDerivative at h23; rw [hc4] at h23; linarith
    · rcases le_total |z| |y| with hzy | hyz
      · right; left
        refine axis_of_trace 8 8 (by linarith) hzy hxy (by norm_num) (by norm_num) ?_ ?_
        · unfold traceDerivative at h23; rw [hc1] at h23; linarith
        · unfold traceDerivative at h12; rw [hc3] at h12; linarith
      · right; right
        refine axis_of_trace (-16) 8 (by linarith) (le_trans hxy hyz) hyz (by norm_num) (by norm_num) ?_ ?_
        · unfold traceDerivative at h31; rw [hc2] at h31; linarith
        · unfold traceDerivative at h23; rw [hc4] at h23; linarith
  rcases h_axes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hcub := (hv 0 1 0 (by ring)).2 (by norm_num)
    unfold cubicDerivative radiusTerm harmonicCubic cubicD cubicDD perturbationSize at hcub
    have hx4 : x ^ 4 = 1 := by nlinarith
    nlinarith
  · have hcub := (hv 0 0 1 (by ring)).2 (by norm_num)
    unfold cubicDerivative radiusTerm harmonicCubic cubicD cubicDD perturbationSize at hcub
    have hy4 : y ^ 4 = 1 := by nlinarith
    nlinarith
  · have hcub := (hv 1 0 0 (by ring)).2 (by norm_num)
    unfold cubicDerivative radiusTerm harmonicCubic cubicD cubicDD perturbationSize at hcub
    have hz4 : z ^ 4 = 1 := by nlinarith
    nlinarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2309_05808.main) := by
  rintro ⟨r, hr, hmax⟩
  haveI : CompactSpace UnitSphere := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
  haveI : Nonempty UnitSphere := by
    let p0 : E := !₂[1, 0, 0]
    have hp0 : p0 ∈ Metric.sphere (0 : E) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
      simp [p0, Fin.sum_univ_three]
    exact ⟨⟨p0, hp0⟩⟩
  obtain ⟨p, -, hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hr.continuousOn
  obtain ⟨s, t, A, B, C, D, hs, ht, hproj, himp⟩ := hmax p hp
  have hvan : vanishingAt p := himp (projective_eq_zero hs ht hproj)
  have hsph : (p.val 0) ^ 2 + (p.val 1) ^ 2 + (p.val 2) ^ 2 = 1 := by
    have hp' := p.property
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq] at hp'
    have hsq : ∑ i : Fin 3, ‖p.val i‖ ^ 2 = 1 := by
      calc ∑ i : Fin 3, ‖p.val i‖ ^ 2 = (√(∑ i : Fin 3, ‖p.val i‖ ^ 2)) ^ 2 :=
            (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
        _ = 1 ^ 2 := by rw [hp']
        _ = 1 := one_pow 2
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using hsq
  exact not_vanishingShapeDerivative_sphere hsph hvan
