import OMAStatements.S_mo_323713

-- Credit: @Oceanswave

/-!
Disproof of MathOverflow 323713.

For every finite ternary word `w : List (Fin 3)` and every `x ∈ [0, 1]`, we encode `(w, x)` into a
point `base3 w x ∈ [0, 1]` whose ternary expansion is `w`, followed by the separator digit `2`,
followed by the binary digits of `x` written in `{0, 1}`. Because no digit `2` occurs after position
`w.length`, the map `(w, x) ↦ base3 w x` is injective on `List (Fin 3) × [0, 1]`; for every `x`,
`{base3 w x | w}` is dense in `[0, 1]`; and for every `w`, `x ↦ base3 w x` is continuous at every
non-dyadic point `x ∈ (0, 1)`.

Assigning `f t x = 2 ^ -(encode3 w + 1)` when `t = base3 w x` and `f t t = 1` on the remaining
indices `t ∉ range base3`, all three hypotheses hold. Yet for every `r ∈ (0, 1)` and every
non-dyadic `x ∈ (r, 1)` outside the at-most-one point satisfying `∃ w, base3 w x = r`, the partial
sum `y ↦ ∑'_{t ≤ r} f t y` agrees on `(r, 1)` with the uniformly convergent series
`∑'_w (if base3 w y ≤ r then wt w else 0)` of locally constant functions near `x`, hence is
continuous at `x`. This gives a positive-measure set of continuity points for every `r ∈ (0, 1)`,
refuting the almost-everywhere discontinuity claim.
-/

namespace OMA.P_mo_323713

open MeasureTheory

private def I : Set ℝ := Set.Icc 0 1

private noncomputable def pSum (f : I → ℝ → ℝ) (r x : ℝ) : ℝ :=
  ∑' t : I, if (t : ℝ) ≤ r then f t x else 0

private noncomputable def bit (j : ℕ) (x : ℝ) : Bool :=
  if x = 1 then true else decide (Nat.floor ((2 : ℝ) ^ (j + 1) * x) % 2 = 1)

private lemma floor_two_pow_succ_div_two {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Nat.floor ((2 : ℝ) ^ (n + 1) * x) / 2 = Nat.floor ((2 : ℝ) ^ n * x) := by
  set k := Nat.floor ((2 : ℝ) ^ n * x)
  have h1 : (k : ℝ) ≤ (2 : ℝ) ^ n * x := Nat.floor_le (by positivity)
  have h2 : (2 : ℝ) ^ n * x < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlo : 2 * k ≤ Nat.floor ((2 : ℝ) ^ (n + 1) * x) := by
    apply Nat.le_floor
    push_cast
    rw [pow_succ']
    linarith
  have hhi : Nat.floor ((2 : ℝ) ^ (n + 1) * x) < 2 * k + 2 := by
    rw [Nat.floor_lt (by positivity)]
    push_cast
    rw [pow_succ']
    linarith
  omega

private lemma not_all_bit_true_of_lt_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    ¬ ∀ j : ℕ, bit j x = true := by
  intro hall
  have hmod : ∀ j : ℕ, Nat.floor ((2 : ℝ) ^ (j + 1) * x) % 2 = 1 := by
    intro j
    have hj := hall j
    unfold bit at hj
    rw [if_neg (ne_of_lt hx1)] at hj
    exact of_decide_eq_true hj
  have hfl : ∀ n : ℕ, Nat.floor ((2 : ℝ) ^ n * x) = 2 ^ n - 1 := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, one_mul, Nat.sub_self]
      exact Nat.floor_eq_zero.mpr hx1
    | succ n ih =>
      have hdiv := floor_two_pow_succ_div_two hx0 n
      have hm := hmod n
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      rw [ih] at hdiv
      have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
      omega
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - x))
  have hlt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
  have hbig : 1 < (2 : ℝ) ^ n * (1 - x) := by
    have hpos : 0 < 1 - x := by linarith
    have h1 : 1 / (1 - x) < (2 : ℝ) ^ n := lt_trans hn hlt
    have h2 := (div_lt_iff₀ hpos).mp h1
    linarith
  have hle : ((2 ^ n - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ n * x := by
    rw [← hfl n]
    exact Nat.floor_le (by positivity)
  have hcast : ((2 ^ n - 1 : ℕ) : ℝ) = (2 : ℝ) ^ n - 1 := by
    rw [Nat.cast_sub (Nat.one_le_two_pow : 1 ≤ 2 ^ n)]
    simp
  rw [hcast] at hle
  linarith

private lemma bit_injective {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I)
    (h : ∀ j : ℕ, bit j x = bit j y) : x = y := by
  by_cases hx1 : x = 1
  · by_contra hne
    have hy1 : y < 1 := lt_of_le_of_ne hy.2 (fun h1 => hne (hx1.trans h1.symm))
    apply not_all_bit_true_of_lt_one hy.1 hy1
    intro j
    rw [← h j, bit, if_pos hx1]
  · by_cases hy1 : y = 1
    · exfalso
      have hxlt : x < 1 := lt_of_le_of_ne hx.2 hx1
      apply not_all_bit_true_of_lt_one hx.1 hxlt
      intro j
      rw [h j, bit, if_pos hy1]
    · have hxlt : x < 1 := lt_of_le_of_ne hx.2 hx1
      have hylt : y < 1 := lt_of_le_of_ne hy.2 hy1
      have hfl : ∀ n : ℕ, Nat.floor ((2 : ℝ) ^ n * x) = Nat.floor ((2 : ℝ) ^ n * y) := by
        intro n
        induction n with
        | zero =>
          simp only [pow_zero, one_mul]
          rw [Nat.floor_eq_zero.mpr hxlt, Nat.floor_eq_zero.mpr hylt]
        | succ n ih =>
          have hdx := floor_two_pow_succ_div_two hx.1 n
          have hdy := floor_two_pow_succ_div_two hy.1 n
          have hbit := h n
          unfold bit at hbit
          rw [if_neg hx1, if_neg hy1] at hbit
          have hmod : Nat.floor ((2 : ℝ) ^ (n + 1) * x) % 2 =
              Nat.floor ((2 : ℝ) ^ (n + 1) * y) % 2 := by
            by_cases h1 : Nat.floor ((2 : ℝ) ^ (n + 1) * x) % 2 = 1
            · rw [decide_eq_true h1] at hbit
              have h2 := of_decide_eq_true hbit.symm
              omega
            · rw [decide_eq_false h1] at hbit
              have h2 := of_decide_eq_false hbit.symm
              omega
          omega
      by_contra hne
      have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / |x - y|)
      have hlt : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      have hbig : 1 < (2 : ℝ) ^ n * |x - y| := by
        have h1 := (div_lt_iff₀ hpos).mp (lt_trans hn hlt)
        linarith
      have hxlo : (Nat.floor ((2 : ℝ) ^ n * x) : ℝ) ≤ (2 : ℝ) ^ n * x :=
        Nat.floor_le (mul_nonneg (by positivity) hx.1)
      have hxhi : (2 : ℝ) ^ n * x < (Nat.floor ((2 : ℝ) ^ n * x) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hylo : (Nat.floor ((2 : ℝ) ^ n * x) : ℝ) ≤ (2 : ℝ) ^ n * y := by
        rw [hfl n]
        exact Nat.floor_le (mul_nonneg (by positivity) hy.1)
      have hyhi : (2 : ℝ) ^ n * y < (Nat.floor ((2 : ℝ) ^ n * x) : ℝ) + 1 := by
        rw [hfl n]
        exact Nat.lt_floor_add_one _
      have habs : |(2 : ℝ) ^ n * x - (2 : ℝ) ^ n * y| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith
      have hfactor : |(2 : ℝ) ^ n * x - (2 : ℝ) ^ n * y| = (2 : ℝ) ^ n * |x - y| := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
      linarith

private noncomputable def digit (w : List (Fin 3)) (x : ℝ) (i : ℕ) : ℕ :=
  if h : i < w.length then (w[i]'h).val
  else if i = w.length then 2
  else if bit (i - w.length - 1) x then 1 else 0

private lemma digit_le_two (w : List (Fin 3)) (x : ℝ) (i : ℕ) : digit w x i ≤ 2 := by
  unfold digit
  split_ifs with h1 h2 h3
  · exact Nat.le_of_lt_succ (w[i]'h1).isLt
  · exact le_rfl
  · norm_num
  · norm_num

private lemma digit_le_one_of_gt (w : List (Fin 3)) (x : ℝ) {i : ℕ} (hi : w.length < i) :
    digit w x i ≤ 1 := by
  unfold digit
  rw [dif_neg (not_lt.mpr (le_of_lt hi)), if_neg (ne_of_gt hi)]
  split_ifs <;> norm_num

private noncomputable def base3 (w : List (Fin 3)) (x : ℝ) : ℝ :=
  ∑' i : ℕ, (digit w x i : ℝ) * (1 / 3 : ℝ) ^ (i + 1)

private lemma summable_two_mul_third_pow :
    Summable (fun i : ℕ => (2 : ℝ) * (1 / 3 : ℝ) ^ (i + 1)) := by
  have h := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
    (by norm_num : (1 / 3 : ℝ) < 1)
  have h2 := h.mul_left ((2 : ℝ) * (1 / 3))
  refine h2.congr fun i => ?_
  rw [pow_succ', mul_assoc]

private lemma tsum_two_mul_third_pow_shift (k : ℕ) :
    ∑' j : ℕ, (2 : ℝ) * (1 / 3 : ℝ) ^ (j + k + 1) = (1 / 3 : ℝ) ^ k := by
  have hgeom : ∑' j : ℕ, (1 / 3 : ℝ) ^ j = (1 - (1 / 3 : ℝ))⁻¹ :=
    tsum_geometric_of_lt_one (by norm_num) (by norm_num)
  have hrewrite : (fun j : ℕ => (2 : ℝ) * (1 / 3 : ℝ) ^ (j + k + 1)) =
      fun j : ℕ => ((2 : ℝ) * (1 / 3 : ℝ) ^ (k + 1)) * (1 / 3 : ℝ) ^ j := by
    ext j
    rw [mul_assoc, ← pow_add]
    congr 2
    omega
  rw [hrewrite, tsum_mul_left, hgeom, pow_succ]
  ring

private lemma summable_two_mul_third_pow_shift (k : ℕ) :
    Summable (fun j : ℕ => (2 : ℝ) * (1 / 3 : ℝ) ^ (j + k + 1)) := by
  have hrew : (fun j : ℕ => (2 : ℝ) * (1 / 3 : ℝ) ^ (j + k + 1)) =
      fun j : ℕ => ((2 : ℝ) * (1 / 3 : ℝ) ^ (k + 1)) * (1 / 3 : ℝ) ^ j := by
    funext j
    rw [mul_assoc, ← pow_add]
    congr 2
    omega
  rw [hrew]
  exact (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 3 : ℝ) < 1)).mul_left _

private lemma summable_base3_shift (w : List (Fin 3)) (x : ℝ) (k : ℕ) :
    Summable (fun j : ℕ => (digit w x (j + k) : ℝ) * (1 / 3 : ℝ) ^ (j + k + 1)) := by
  refine Summable.of_nonneg_of_le (fun j => by positivity) (fun j => ?_)
    (summable_two_mul_third_pow_shift k)
  have hd : (digit w x (j + k) : ℝ) ≤ 2 := by exact_mod_cast digit_le_two w x (j + k)
  gcongr

private lemma summable_base3 (w : List (Fin 3)) (x : ℝ) :
    Summable (fun i : ℕ => (digit w x i : ℝ) * (1 / 3 : ℝ) ^ (i + 1)) := by
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) summable_two_mul_third_pow
  have hd : (digit w x i : ℝ) ≤ 2 := by exact_mod_cast digit_le_two w x i
  gcongr

private lemma base3_mem (w : List (Fin 3)) (x : ℝ) : base3 w x ∈ I := by
  refine ⟨tsum_nonneg (fun i => by positivity), ?_⟩
  calc
    base3 w x ≤ ∑' i : ℕ, (2 : ℝ) * (1 / 3 : ℝ) ^ (i + 1) := by
      refine (summable_base3 w x).tsum_le_tsum (fun i => ?_) summable_two_mul_third_pow
      have hd : (digit w x i : ℝ) ≤ 2 := by exact_mod_cast digit_le_two w x i
      gcongr
    _ = 1 := by
      have h := tsum_two_mul_third_pow_shift 0
      simp only [add_zero, pow_zero] at h
      exact h

private lemma base3_lt_of_first_diff {w₁ w₂ : List (Fin 3)} {x₁ x₂ : ℝ} {k : ℕ}
    (hagree : ∀ i < k, digit w₁ x₁ i = digit w₂ x₂ i)
    (hlt : digit w₂ x₂ k < digit w₁ x₁ k) :
    base3 w₂ x₂ < base3 w₁ x₁ := by
  have hs1 := summable_base3 w₁ x₁
  have hs2 := summable_base3 w₂ x₂
  have hsp1 := (hs1.sum_add_tsum_nat_add (k + 1)).symm
  have hsp2 := (hs2.sum_add_tsum_nat_add (k + 1)).symm
  unfold base3
  rw [hsp1, hsp2, Finset.sum_range_succ, Finset.sum_range_succ]
  have hpref : ∑ i ∈ Finset.range k, (digit w₁ x₁ i : ℝ) * (1 / 3 : ℝ) ^ (i + 1) =
      ∑ i ∈ Finset.range k, (digit w₂ x₂ i : ℝ) * (1 / 3 : ℝ) ^ (i + 1) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hagree i (Finset.mem_range.mp hi)]
  have htail1 : 0 ≤ ∑' j : ℕ, (digit w₁ x₁ (j + (k + 1)) : ℝ) * (1 / 3 : ℝ) ^ (j + (k + 1) + 1) :=
    tsum_nonneg fun j => by positivity
  have htail2_dom : Summable (fun j : ℕ => (2 : ℝ) * (1 / 3 : ℝ) ^ (j + (k + 1) + 1)) := by
    have hrew : (fun j : ℕ => (2 : ℝ) * (1 / 3 : ℝ) ^ (j + (k + 1) + 1)) =
        fun j : ℕ => ((2 : ℝ) * (1 / 3 : ℝ) ^ (k + 2)) * (1 / 3 : ℝ) ^ j := by
      funext j
      rw [mul_assoc, ← pow_add]
      congr 2
      omega
    rw [hrew]
    exact (summable_geometric_of_lt_one (by positivity) (by norm_num : (1 / 3 : ℝ) < 1)).mul_left _
  have htail2_lt : ∑' j : ℕ, (digit w₂ x₂ (j + (k + 1)) : ℝ) * (1 / 3 : ℝ) ^ (j + (k + 1) + 1) <
      (1 / 3 : ℝ) ^ (k + 1) := by
    rw [← tsum_two_mul_third_pow_shift (k + 1)]
    refine Summable.tsum_lt_tsum_of_nonneg (i := w₂.length) (fun j => by positivity)
      (fun j => ?_) ?_ htail2_dom
    · have hd : (digit w₂ x₂ (j + (k + 1)) : ℝ) ≤ 2 := by
        exact_mod_cast digit_le_two w₂ x₂ (j + (k + 1))
      gcongr
    · have hd : (digit w₂ x₂ (w₂.length + (k + 1)) : ℝ) < 2 := by
        have h1 : digit w₂ x₂ (w₂.length + (k + 1)) ≤ 1 :=
          digit_le_one_of_gt w₂ x₂ (by omega)
        exact_mod_cast (by omega : digit w₂ x₂ (w₂.length + (k + 1)) < 2)
      exact mul_lt_mul_of_pos_right hd (by positivity)
  have hstep : (digit w₂ x₂ k : ℝ) * (1 / 3 : ℝ) ^ (k + 1) + (1 / 3 : ℝ) ^ (k + 1) ≤
      (digit w₁ x₁ k : ℝ) * (1 / 3 : ℝ) ^ (k + 1) := by
    have hd : (digit w₂ x₂ k : ℝ) + 1 ≤ (digit w₁ x₁ k : ℝ) := by exact_mod_cast hlt
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 3) (k + 1)]
  linarith

private lemma base3_injective {w₁ w₂ : List (Fin 3)} {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ I) (hx₂ : x₂ ∈ I) (heq : base3 w₁ x₁ = base3 w₂ x₂) :
    w₁ = w₂ ∧ x₁ = x₂ := by
  classical
  have hdig : ∀ i : ℕ, digit w₁ x₁ i = digit w₂ x₂ i := by
    by_contra hne
    have hex : ∃ i : ℕ, digit w₁ x₁ i ≠ digit w₂ x₂ i := by
      by_contra hall
      exact hne fun i => by
        by_contra hi
        exact hall ⟨i, hi⟩
    set k := Nat.find hex
    have hk : digit w₁ x₁ k ≠ digit w₂ x₂ k := Nat.find_spec hex
    have hmin : ∀ i < k, digit w₁ x₁ i = digit w₂ x₂ i := fun i hi => by
      by_contra hdiff
      exact Nat.find_min hex hi hdiff
    rcases lt_or_gt_of_ne hk with hlt | hgt
    · exact absurd heq (ne_of_lt (base3_lt_of_first_diff (fun i hi => (hmin i hi).symm) hlt))
    · exact absurd heq.symm (ne_of_lt (base3_lt_of_first_diff hmin hgt))
  have hlen : w₁.length = w₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := digit_le_one_of_gt w₁ x₁ hlt
      have h2 : digit w₂ x₂ w₂.length = 2 := by
        unfold digit
        rw [dif_neg (lt_irrefl _), if_pos rfl]
      have he := hdig w₂.length
      omega
    · have h2 := digit_le_one_of_gt w₂ x₂ hgt
      have h1 : digit w₁ x₁ w₁.length = 2 := by
        unfold digit
        rw [dif_neg (lt_irrefl _), if_pos rfl]
      have he := hdig w₁.length
      omega
  have hw : w₁ = w₂ := by
    refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
    have he := hdig i
    unfold digit at he
    rw [dif_pos hi₁, dif_pos hi₂] at he
    exact Fin.ext he
  have hx : x₁ = x₂ := by
    refine bit_injective hx₁ hx₂ fun j => ?_
    have he := hdig (w₁.length + 1 + j)
    unfold digit at he
    have hnot1 : ¬ (w₁.length + 1 + j < w₁.length) := by omega
    have hnot2 : ¬ (w₁.length + 1 + j < w₂.length) := by omega
    have hne1 : w₁.length + 1 + j ≠ w₁.length := by omega
    have hne2 : w₁.length + 1 + j ≠ w₂.length := by omega
    rw [dif_neg hnot1, if_neg hne1, dif_neg hnot2, if_neg hne2] at he
    rw [← hlen] at he
    have hidx : w₁.length + 1 + j - w₁.length - 1 = j := by omega
    rw [hidx] at he
    cases h1 : bit j x₁ <;> cases h2 : bit j x₂ <;> simp [h1, h2] at he ⊢
  exact ⟨hw, hx⟩

private def toBase3 : ℕ → ℕ → List (Fin 3)
  | 0, _ => []
  | k + 1, m => toBase3 k (m / 3) ++ [⟨m % 3, Nat.mod_lt m (by norm_num)⟩]

private lemma toBase3_length (k m : ℕ) : (toBase3 k m).length = k := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    simp [toBase3, ih]

private lemma toBase3_prefix_sum (k m : ℕ) (x : ℝ) :
    ∑ i ∈ Finset.range k, (digit (toBase3 k m) x i : ℝ) * (1 / 3 : ℝ) ^ (i + 1) =
      ((m % 3 ^ k : ℕ) : ℝ) * (1 / 3 : ℝ) ^ k := by
  induction k generalizing m with
  | zero =>
    simp [pow_zero, Nat.mod_one]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hlen : (toBase3 k (m / 3)).length = k := toBase3_length k (m / 3)
    have hlen1 : (toBase3 (k + 1) m).length = k + 1 := toBase3_length (k + 1) m
    have hpre : ∑ i ∈ Finset.range k, (digit (toBase3 (k + 1) m) x i : ℝ) * (1 / 3 : ℝ) ^ (i + 1) =
        ∑ i ∈ Finset.range k, (digit (toBase3 k (m / 3)) x i : ℝ) * (1 / 3 : ℝ) ^ (i + 1) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i < k := Finset.mem_range.mp hi
      have hi1 : i < (toBase3 (k + 1) m).length := by omega
      have hi2 : i < (toBase3 k (m / 3)).length := by omega
      unfold digit
      rw [dif_pos hi1, dif_pos hi2]
      congr 2
      simp only [toBase3]
      rw [List.getElem_append_left hi2]
    have hlast : digit (toBase3 (k + 1) m) x k = m % 3 := by
      have hk1 : k < (toBase3 (k + 1) m).length := by omega
      unfold digit
      rw [dif_pos hk1]
      simp only [toBase3]
      rw [List.getElem_append_right (by omega : (toBase3 k (m / 3)).length ≤ k)]
      simp [hlen]
    rw [hpre, ih (m / 3), hlast]
    have hmod_nat : 3 * ((m / 3) % 3 ^ k) + m % 3 = m % 3 ^ (k + 1) := by
      have hdiv : m / 3 = 3 ^ k * ((m / 3) / 3 ^ k) + (m / 3) % 3 ^ k :=
        (Nat.div_add_mod (m / 3) (3 ^ k)).symm
      have hm : m = 3 ^ (k + 1) * ((m / 3) / 3 ^ k) + (3 * ((m / 3) % 3 ^ k) + m % 3) := by
        calc
          m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
          _ = 3 * (3 ^ k * ((m / 3) / 3 ^ k) + (m / 3) % 3 ^ k) + m % 3 := by rw [← hdiv]
          _ = 3 ^ (k + 1) * ((m / 3) / 3 ^ k) + (3 * ((m / 3) % 3 ^ k) + m % 3) := by
            rw [pow_succ']
            ring
      have hlt : 3 * ((m / 3) % 3 ^ k) + m % 3 < 3 ^ (k + 1) := by
        have h1 : (m / 3) % 3 ^ k < 3 ^ k := Nat.mod_lt _ (by positivity)
        have h2 : m % 3 < 3 := Nat.mod_lt _ (by norm_num)
        rw [pow_succ']
        omega
      conv_rhs => rw [hm]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hmod_real : ((m % 3 ^ (k + 1) : ℕ) : ℝ) =
        3 * (((m / 3) % 3 ^ k : ℕ) : ℝ) + ((m % 3 : ℕ) : ℝ) := by
      exact_mod_cast hmod_nat.symm
    rw [hmod_real, pow_succ]
    ring

private lemma base3_dense (x : ℝ) {y : ℝ} (hy : y ∈ I) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : List (Fin 3), |base3 w x - y| < ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 3 : ℝ) < 1)
  set m := min (3 ^ k - 1) (Nat.floor ((3 : ℝ) ^ k * y))
  have hm_lt : m < 3 ^ k := by
    have hpos : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
    have hle : m ≤ 3 ^ k - 1 := min_le_left _ _
    omega
  refine ⟨toBase3 k m, ?_⟩
  have hsplit := ((summable_base3 (toBase3 k m) x).sum_add_tsum_nat_add k).symm
  have htail_nonneg :
      0 ≤ ∑' j : ℕ, (digit (toBase3 k m) x (j + k) : ℝ) * (1 / 3 : ℝ) ^ (j + k + 1) :=
    tsum_nonneg fun j => by positivity
  have htail_le :
      ∑' j : ℕ, (digit (toBase3 k m) x (j + k) : ℝ) * (1 / 3 : ℝ) ^ (j + k + 1) ≤
        (1 / 3 : ℝ) ^ k := by
    rw [← tsum_two_mul_third_pow_shift k]
    refine (summable_base3_shift (toBase3 k m) x k).tsum_le_tsum
      (fun j => ?_) (summable_two_mul_third_pow_shift k)
    have hd : (digit (toBase3 k m) x (j + k) : ℝ) ≤ 2 := by
      exact_mod_cast digit_le_two (toBase3 k m) x (j + k)
    gcongr
  have hval : base3 (toBase3 k m) x =
      (m : ℝ) * (1 / 3 : ℝ) ^ k +
        ∑' j : ℕ, (digit (toBase3 k m) x (j + k) : ℝ) * (1 / 3 : ℝ) ^ (j + k + 1) := by
    unfold base3
    rw [hsplit, toBase3_prefix_sum, Nat.mod_eq_of_lt hm_lt]
  have hy_lo : (m : ℝ) * (1 / 3 : ℝ) ^ k ≤ y := by
    have hm1_nat : m ≤ Nat.floor ((3 : ℝ) ^ k * y) := min_le_right _ _
    have hm1 : (m : ℝ) ≤ (Nat.floor ((3 : ℝ) ^ k * y) : ℝ) := by
      exact_mod_cast hm1_nat
    have hfl : (Nat.floor ((3 : ℝ) ^ k * y) : ℝ) ≤ (3 : ℝ) ^ k * y :=
      Nat.floor_le (by have := hy.1; positivity)
    have h3 : (m : ℝ) ≤ (3 : ℝ) ^ k * y := le_trans hm1 hfl
    have hpow : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := by positivity
    have hmul := mul_le_mul_of_nonneg_right h3 hpow
    have hcancel : (3 : ℝ) ^ k * y * (1 / 3 : ℝ) ^ k = y := by
      rw [mul_right_comm, ← mul_pow]
      norm_num
    linarith
  have hy_hi : y ≤ ((m : ℝ) + 1) * (1 / 3 : ℝ) ^ k := by
    by_cases hcase : Nat.floor ((3 : ℝ) ^ k * y) ≤ 3 ^ k - 1
    · have hm_eq : m = Nat.floor ((3 : ℝ) ^ k * y) := min_eq_right hcase
      have hfl : (3 : ℝ) ^ k * y < (m : ℝ) + 1 := by
        rw [hm_eq]
        exact Nat.lt_floor_add_one _
      have hmul := mul_le_mul_of_nonneg_right (le_of_lt hfl) (by positivity : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k)
      have hcancel : (3 : ℝ) ^ k * y * (1 / 3 : ℝ) ^ k = y := by
        rw [mul_right_comm, ← mul_pow]
        norm_num
      linarith
    · have hm_eq : m = 3 ^ k - 1 := min_eq_left (by omega)
      have h1 : ((m : ℝ) + 1) = (3 : ℝ) ^ k := by
        rw [hm_eq, Nat.cast_sub (Nat.one_le_pow k 3 (by norm_num))]
        push_cast
        ring
      rw [h1, ← mul_pow]
      have hy2 := hy.2
      norm_num
      exact hy2
  have habs : |base3 (toBase3 k m) x - y| ≤ (1 / 3 : ℝ) ^ k := by
    rw [abs_le]
    constructor <;> linarith
  exact lt_of_le_of_lt habs hk

private def Dyadics : Set ℝ :=
  ⋃ (k : ℕ) (m : ℕ), {(m : ℝ) / (2 : ℝ) ^ k}

private lemma dyadics_countable : Dyadics.Countable :=
  Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => Set.countable_singleton _

private lemma eventually_bit_eq {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hnd : x ∉ Dyadics)
    (j : ℕ) : ∀ᶠ y in nhds x, bit j y = bit j x := by
  set m := Nat.floor ((2 : ℝ) ^ (j + 1) * x)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (j + 1) := by positivity
  have hle : (m : ℝ) ≤ (2 : ℝ) ^ (j + 1) * x := Nat.floor_le (by have := hx.1; positivity)
  have hne : (m : ℝ) ≠ (2 : ℝ) ^ (j + 1) * x := by
    intro heq
    apply hnd
    refine Set.mem_iUnion.mpr ⟨j + 1, Set.mem_iUnion.mpr ⟨m, ?_⟩⟩
    rw [Set.mem_singleton_iff, eq_div_iff (ne_of_gt hpos)]
    linarith
  have hlt1 : (m : ℝ) < (2 : ℝ) ^ (j + 1) * x := lt_of_le_of_ne hle hne
  have hlt2 : (2 : ℝ) ^ (j + 1) * x < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hU_open : IsOpen ({y : ℝ | y < 1} ∩
      ({y : ℝ | (m : ℝ) < (2 : ℝ) ^ (j + 1) * y} ∩
       {y : ℝ | (2 : ℝ) ^ (j + 1) * y < (m : ℝ) + 1})) := by
    refine (isOpen_lt continuous_id continuous_const).inter ?_
    refine (isOpen_lt continuous_const (continuous_const.mul continuous_id)).inter ?_
    exact isOpen_lt (continuous_const.mul continuous_id) continuous_const
  have hxU : x ∈ {y : ℝ | y < 1} ∩
      ({y : ℝ | (m : ℝ) < (2 : ℝ) ^ (j + 1) * y} ∩
       {y : ℝ | (2 : ℝ) ^ (j + 1) * y < (m : ℝ) + 1}) := ⟨hx.2, hlt1, hlt2⟩
  filter_upwards [hU_open.mem_nhds hxU] with y hy
  have hy_fl : Nat.floor ((2 : ℝ) ^ (j + 1) * y) = m := by
    have hy_gt : (m : ℝ) < (2 : ℝ) ^ (j + 1) * y := hy.2.1
    have hy_lt : (2 : ℝ) ^ (j + 1) * y < (m : ℝ) + 1 := hy.2.2
    rw [Nat.floor_eq_iff (by have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith)]
    exact ⟨le_of_lt hy_gt, hy_lt⟩
  unfold bit
  rw [if_neg (ne_of_lt hy.1), if_neg (ne_of_lt hx.2), hy_fl]

private lemma continuousAt_base3 (w : List (Fin 3)) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hnd : x ∉ Dyadics) : ContinuousAt (base3 w) x := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 3 : ℝ) < 1)
  have hev_i : ∀ i ∈ Finset.range N, ∀ᶠ y in nhds x, digit w y i = digit w x i := by
    intro i _
    by_cases h1 : i < w.length
    · refine Filter.Eventually.of_forall fun y => ?_
      unfold digit
      rw [dif_pos h1, dif_pos h1]
    · by_cases h2 : i = w.length
      · refine Filter.Eventually.of_forall fun y => ?_
        unfold digit
        rw [dif_neg h1, if_pos h2, dif_neg h1, if_pos h2]
      · filter_upwards [eventually_bit_eq hx hnd (i - w.length - 1)] with y hy
        unfold digit
        rw [dif_neg h1, if_neg h2, dif_neg h1, if_neg h2, hy]
  have hev : ∀ᶠ y in nhds x, ∀ i ∈ Finset.range N, digit w y i = digit w x i :=
    (Filter.eventually_all_finset (Finset.range N)).mpr hev_i
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have hagree := hball hy
  have hsx := ((summable_base3 w x).sum_add_tsum_nat_add N).symm
  have hsy := ((summable_base3 w y).sum_add_tsum_nat_add N).symm
  have hpref : ∑ i ∈ Finset.range N, (digit w y i : ℝ) * (1 / 3 : ℝ) ^ (i + 1) =
      ∑ i ∈ Finset.range N, (digit w x i : ℝ) * (1 / 3 : ℝ) ^ (i + 1) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hagree i hi]
  have htx0 : 0 ≤ ∑' j : ℕ, (digit w x (j + N) : ℝ) * (1 / 3 : ℝ) ^ (j + N + 1) :=
    tsum_nonneg fun j => by positivity
  have hty0 : 0 ≤ ∑' j : ℕ, (digit w y (j + N) : ℝ) * (1 / 3 : ℝ) ^ (j + N + 1) :=
    tsum_nonneg fun j => by positivity
  have htx1 : ∑' j : ℕ, (digit w x (j + N) : ℝ) * (1 / 3 : ℝ) ^ (j + N + 1) ≤
      (1 / 3 : ℝ) ^ N := by
    rw [← tsum_two_mul_third_pow_shift N]
    refine (summable_base3_shift w x N).tsum_le_tsum (fun j => ?_)
      (summable_two_mul_third_pow_shift N)
    have hd : (digit w x (j + N) : ℝ) ≤ 2 := by exact_mod_cast digit_le_two w x (j + N)
    gcongr
  have hty1 : ∑' j : ℕ, (digit w y (j + N) : ℝ) * (1 / 3 : ℝ) ^ (j + N + 1) ≤
      (1 / 3 : ℝ) ^ N := by
    rw [← tsum_two_mul_third_pow_shift N]
    refine (summable_base3_shift w y N).tsum_le_tsum (fun j => ?_)
      (summable_two_mul_third_pow_shift N)
    have hd : (digit w y (j + N) : ℝ) ≤ 2 := by exact_mod_cast digit_le_two w y (j + N)
    gcongr
  rw [Real.dist_eq]
  have hdiff : base3 w y - base3 w x =
      (∑' j : ℕ, (digit w y (j + N) : ℝ) * (1 / 3 : ℝ) ^ (j + N + 1)) -
      (∑' j : ℕ, (digit w x (j + N) : ℝ) * (1 / 3 : ℝ) ^ (j + N + 1)) := by
    unfold base3
    rw [hsy, hsx, hpref]
    ring
  rw [hdiff]
  have habs : |(∑' j : ℕ, (digit w y (j + N) : ℝ) * (1 / 3 : ℝ) ^ (j + N + 1)) -
      (∑' j : ℕ, (digit w x (j + N) : ℝ) * (1 / 3 : ℝ) ^ (j + N + 1))| ≤ (1 / 3 : ℝ) ^ N := by
    rw [abs_le]
    constructor <;> linarith
  exact lt_of_le_of_lt habs hN

private def encode3 : List (Fin 3) → ℕ
  | [] => 0
  | a :: l => 3 * encode3 l + a.val + 1

private lemma encode3_injective : Function.Injective encode3 := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons b l₂ =>
      simp only [encode3] at h
      omega
  | cons a l₁ ih =>
    intro l₂ h
    cases l₂ with
    | nil =>
      simp only [encode3] at h
      omega
    | cons b l₂ =>
      simp only [encode3] at h
      have ha : a.val < 3 := a.isLt
      have hb : b.val < 3 := b.isLt
      have hv : a.val = b.val := by omega
      have he : encode3 l₁ = encode3 l₂ := by omega
      rw [Fin.ext hv, ih he]

private noncomputable def wt (w : List (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) ^ (encode3 w + 1)

private lemma wt_pos (w : List (Fin 3)) : 0 < wt w := by
  unfold wt
  positivity

private lemma summable_wt : Summable wt := by
  have hgeom : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hinj : Function.Injective (fun w : List (Fin 3) => encode3 w + 1) :=
    fun _ _ h => encode3_injective (Nat.succ.inj h)
  exact hgeom.comp_injective hinj

private noncomputable def f (t : I) (y : ℝ) : ℝ :=
  @dite ℝ (∃ p : List (Fin 3) × I, base3 p.1 p.2.1 = t.1) (Classical.propDecidable _)
    (fun h => if y = (Classical.choose h).2.1 then wt (Classical.choose h).1 else 0)
    (fun _ => if y = t.1 then 1 else 0)

private lemma f_base3 (w : List (Fin 3)) (x : I) (y : ℝ) :
    f ⟨base3 w x.1, base3_mem w x.1⟩ y = if y = x.1 then wt w else 0 := by
  have hex : ∃ p : List (Fin 3) × I, base3 p.1 p.2.1 = base3 w x.1 := ⟨(w, x), rfl⟩
  unfold f
  rw [dif_pos hex]
  have heq := base3_injective (Classical.choose hex).2.2 x.2 (Classical.choose_spec hex)
  rw [heq.1, heq.2]

private lemma f_eq_zero_of_ne (t : I) {x : ℝ} (_hx : x ∈ I)
    (hnb : ∀ w : List (Fin 3), base3 w x ≠ t.1) (hne : t.1 ≠ x) : f t x = 0 := by
  by_cases hex : ∃ p : List (Fin 3) × I, base3 p.1 p.2.1 = t.1
  · unfold f
    rw [dif_pos hex, if_neg]
    intro hxeq
    exact hnb (Classical.choose hex).1 (by rw [hxeq]; exact Classical.choose_spec hex)
  · unfold f
    rw [dif_neg hex, if_neg hne.symm]

private lemma f_hyp1 :
    ∀ t : I, ∃ x ∈ I, 0 < f t x ∧ ∀ y ∈ I, y ≠ x → f t y = 0 := by
  intro t
  by_cases hex : ∃ p : List (Fin 3) × I, base3 p.1 p.2.1 = t.1
  · refine ⟨(Classical.choose hex).2.1, (Classical.choose hex).2.2, ?_, ?_⟩
    · unfold f
      rw [dif_pos hex, if_pos rfl]
      exact wt_pos _
    · intro y _ hy
      unfold f
      rw [dif_pos hex, if_neg hy]
  · refine ⟨t.1, t.2, ?_, ?_⟩
    · unfold f
      rw [dif_neg hex, if_pos rfl]
      norm_num
    · intro y _ hy
      unfold f
      rw [dif_neg hex, if_neg hy]

private lemma f_hyp2 : ∀ x ∈ I, Summable (fun t : I => f t x) := by
  intro x hx
  have hdecomp : (fun t : I => f t x) =
      (fun t : I => (if t = ⟨x, hx⟩ then f t x else 0) +
        (if t ≠ ⟨x, hx⟩ then f t x else 0)) := by
    ext t
    by_cases ht : t = ⟨x, hx⟩ <;> simp [ht]
  rw [hdecomp]
  refine Summable.add ?_ ?_
  · refine summable_of_ne_finset_zero (s := {⟨x, hx⟩}) fun t ht => ?_
    rw [Finset.mem_singleton] at ht
    exact if_neg ht
  · let g : List (Fin 3) → I := fun w => ⟨base3 w x, base3_mem w x⟩
    have hg : Function.Injective g := fun w₁ w₂ h =>
      (base3_injective hx hx (congrArg Subtype.val h)).1
    have hsupp : ∀ t : I, t ∉ Set.range g → (if t ≠ ⟨x, hx⟩ then f t x else 0) = 0 := by
      intro t ht
      by_cases hteq : t = ⟨x, hx⟩
      · simp [hteq]
      · rw [if_pos hteq]
        refine f_eq_zero_of_ne t hx (fun w hw => ht ⟨w, Subtype.ext hw⟩) ?_
        intro hval
        exact hteq (Subtype.ext hval)
    refine (hg.summable_iff hsupp).mp ?_
    refine Summable.of_nonneg_of_le (fun w => ?_) (fun w => ?_) summable_wt
    · dsimp only [Function.comp_def, g]
      split_ifs
      · rw [f_base3 w ⟨x, hx⟩ x, if_pos rfl]
        exact le_of_lt (wt_pos w)
      · exact le_rfl
    · dsimp only [Function.comp_def, g]
      split_ifs
      · rw [f_base3 w ⟨x, hx⟩ x, if_pos rfl]
      · exact le_of_lt (wt_pos w)

private lemma f_hyp3 :
    ∀ x ∈ I, I ⊆ closure {r : ℝ | ∃ t : I, (t : ℝ) = r ∧ 0 < f t x} := by
  intro x hx y hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨w, hw⟩ := base3_dense x hy hε
  refine ⟨base3 w x, ⟨⟨base3 w x, base3_mem w x⟩, rfl, ?_⟩, ?_⟩
  · rw [f_base3 w ⟨x, hx⟩ x, if_pos rfl]
    exact wt_pos w
  · rw [Real.dist_eq, abs_sub_comm]
    exact hw

private lemma pSum_eq_of_gt {r y : ℝ} (hy : y ∈ I) (hry : r < y) :
    pSum f r y = ∑' w : List (Fin 3), if base3 w y ≤ r then wt w else 0 := by
  let g : List (Fin 3) → I := fun w => ⟨base3 w y, base3_mem w y⟩
  have hg : Function.Injective g := fun w₁ w₂ h =>
    (base3_injective hy hy (congrArg Subtype.val h)).1
  have hsupp : Function.support (fun t : I => if (t : ℝ) ≤ r then f t y else 0) ⊆ Set.range g := by
    intro t ht
    rw [Function.mem_support] at ht
    have htr : (t : ℝ) ≤ r := by
      by_contra hnot
      exact ht (if_neg hnot)
    rw [if_pos htr] at ht
    by_contra hnot
    have hnb : ∀ w : List (Fin 3), base3 w y ≠ t.1 := fun w hw => hnot ⟨w, Subtype.ext hw⟩
    exact ht (f_eq_zero_of_ne t hy hnb (ne_of_lt (lt_of_le_of_lt htr hry)))
  unfold pSum
  rw [← hg.tsum_eq hsupp]
  refine tsum_congr fun w => ?_
  dsimp only [g]
  by_cases hle : base3 w y ≤ r
  · rw [if_pos hle, if_pos hle, f_base3 w ⟨y, hy⟩ y, if_pos rfl]
  · rw [if_neg hle, if_neg hle]

private lemma continuousWithinAt_pSum {r x : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Ioo r 1) (hnd : x ∉ Dyadics)
    (havoid : ∀ w : List (Fin 3), base3 w x ≠ r) :
    ContinuousWithinAt (pSum f r) I x := by
  have hx01 : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hr.1 hx.1, hx.2⟩
  have hxI : x ∈ I := ⟨le_of_lt hx01.1, le_of_lt hx01.2⟩
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨S, hS⟩ := Metric.tendsto_atTop.mp summable_wt.hasSum (ε / 2) (half_pos hε)
  have hS_dist : dist (∑ w ∈ S, wt w) (∑' w, wt w) < ε / 2 := hS S le_rfl
  have htail_lt : ∑' w : ↑(S : Set (List (Fin 3)))ᶜ, wt w < ε / 2 := by
    have hsplit := summable_wt.sum_add_tsum_compl (s := S)
    have h0 : 0 ≤ ∑' w : ↑(S : Set (List (Fin 3)))ᶜ, wt w :=
      tsum_nonneg fun w => le_of_lt (wt_pos w.1)
    rw [Real.dist_eq] at hS_dist
    have hsub : (∑' w, wt w) - ∑ w ∈ S, wt w = ∑' w : ↑(S : Set (List (Fin 3)))ᶜ, wt w := by
      linarith
    rw [abs_sub_comm, hsub, abs_of_nonneg h0] at hS_dist
    exact hS_dist
  let term : List (Fin 3) → ℝ → ℝ := fun w y => if base3 w y ≤ r then wt w else 0
  have hterm_ev : ∀ w ∈ S, ∀ᶠ y in nhds x, term w y = term w x := by
    intro w _
    have hc := continuousAt_base3 w hx01 hnd
    rcases lt_or_gt_of_ne (havoid w) with hlt | hgt
    · have hopen : Set.Iio r ∈ nhds (base3 w x) := isOpen_Iio.mem_nhds hlt
      filter_upwards [hc.preimage_mem_nhds hopen] with y hy
      dsimp only [term]
      rw [if_pos (le_of_lt hy), if_pos (le_of_lt hlt)]
    · have hopen : Set.Ioi r ∈ nhds (base3 w x) := isOpen_Ioi.mem_nhds hgt
      filter_upwards [hc.preimage_mem_nhds hopen] with y hy
      dsimp only [term]
      rw [if_neg (not_le.mpr hy), if_neg (not_le.mpr hgt)]
  have hev_ioo : ∀ᶠ y in nhds x, y ∈ Set.Ioo r 1 := isOpen_Ioo.mem_nhds hx
  have hev_all : ∀ᶠ y in nhds x, y ∈ Set.Ioo r 1 ∧ ∀ w ∈ S, term w y = term w x :=
    hev_ioo.and ((Filter.eventually_all_finset S).mpr hterm_ev)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev_all
  refine ⟨δ, hδ, fun y hy => ?_⟩
  obtain ⟨hy_ioo, hy_agree⟩ := hball hy
  have hyI : y ∈ I := ⟨le_of_lt (lt_trans hr.1 hy_ioo.1), le_of_lt hy_ioo.2⟩
  have hsum_term : ∀ z : ℝ, Summable (fun w => term w z) := fun z =>
    Summable.of_nonneg_of_le (fun w => by dsimp only [term]; split_ifs <;> [exact le_of_lt (wt_pos w); exact le_rfl])
      (fun w => by dsimp only [term]; split_ifs <;> [exact le_rfl; exact le_of_lt (wt_pos w)])
      summable_wt
  have hpx : pSum f r x = (∑ w ∈ S, term w x) + ∑' w : ↑(S : Set (List (Fin 3)))ᶜ, term w.1 x := by
    rw [pSum_eq_of_gt hxI hx.1, ← (hsum_term x).sum_add_tsum_compl (s := S)]
  have hpy : pSum f r y = (∑ w ∈ S, term w y) + ∑' w : ↑(S : Set (List (Fin 3)))ᶜ, term w.1 y := by
    rw [pSum_eq_of_gt hyI hy_ioo.1, ← (hsum_term y).sum_add_tsum_compl (s := S)]
  have hfin_eq : ∑ w ∈ S, term w y = ∑ w ∈ S, term w x := Finset.sum_congr rfl hy_agree
  have htx0 : 0 ≤ ∑' w : ↑(S : Set (List (Fin 3)))ᶜ, term w.1 x :=
    tsum_nonneg fun w => by dsimp only [term]; split_ifs <;> [exact le_of_lt (wt_pos w.1); exact le_rfl]
  have hty0 : 0 ≤ ∑' w : ↑(S : Set (List (Fin 3)))ᶜ, term w.1 y :=
    tsum_nonneg fun w => by dsimp only [term]; split_ifs <;> [exact le_of_lt (wt_pos w.1); exact le_rfl]
  have htx_le : ∑' w : ↑(S : Set (List (Fin 3)))ᶜ, term w.1 x ≤
      ∑' w : ↑(S : Set (List (Fin 3)))ᶜ, wt w.1 :=
    ((hsum_term x).subtype _).tsum_le_tsum
      (fun w => by dsimp only [term]; split_ifs <;> [exact le_rfl; exact le_of_lt (wt_pos w.1)])
      (summable_wt.subtype _)
  have hty_le : ∑' w : ↑(S : Set (List (Fin 3)))ᶜ, term w.1 y ≤
      ∑' w : ↑(S : Set (List (Fin 3)))ᶜ, wt w.1 :=
    ((hsum_term y).subtype _).tsum_le_tsum
      (fun w => by dsimp only [term]; split_ifs <;> [exact le_rfl; exact le_of_lt (wt_pos w.1)])
      (summable_wt.subtype _)
  rw [Real.dist_eq, hpy, hpx, hfin_eq]
  have hsub_eq :
      (∑ w ∈ S, term w x) + (∑' w : ↑(S : Set (List (Fin 3)))ᶜ, term w.1 y) -
      ((∑ w ∈ S, term w x) + (∑' w : ↑(S : Set (List (Fin 3)))ᶜ, term w.1 x)) =
      (∑' w : ↑(S : Set (List (Fin 3)))ᶜ, term w.1 y) -
      (∑' w : ↑(S : Set (List (Fin 3)))ᶜ, term w.1 x) := by ring
  rw [hsub_eq, abs_lt]
  constructor <;> linarith

private lemma not_ae_discontinuous {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ (∀ᵐ x ∂(volume.restrict I), ¬ ContinuousWithinAt (pSum f r) I x) := by
  intro hae
  have hI_meas : MeasurableSet I := measurableSet_Icc
  rw [ae_restrict_iff' hI_meas, ae_iff] at hae
  let hitSet : Set ℝ := {x : ℝ | x ∈ I ∧ ∃ w : List (Fin 3), base3 w x = r}
  have hhit_sub : hitSet.Subsingleton := by
    intro x₁ hx₁ x₂ hx₂
    rcases hx₁.2 with ⟨w₁, hw₁⟩
    rcases hx₂.2 with ⟨w₂, hw₂⟩
    exact (base3_injective hx₁.1 hx₂.1 (hw₁.trans hw₂.symm)).2
  let bad : Set ℝ := Dyadics ∪ hitSet
  have hbad_null : volume bad = 0 :=
    (dyadics_countable.union hhit_sub.countable).measure_zero volume
  have hsub : Set.Ioo r 1 \ bad ⊆ {x : ℝ | ¬ (x ∈ I → ¬ ContinuousWithinAt (pSum f r) I x)} := by
    intro x hx
    have hx_ioo : x ∈ Set.Ioo r 1 := hx.1
    have hx_I : x ∈ I := ⟨le_of_lt (lt_trans hr.1 hx_ioo.1), le_of_lt hx_ioo.2⟩
    have hnd : x ∉ Dyadics := fun h => hx.2 (Or.inl h)
    have havoid : ∀ w : List (Fin 3), base3 w x ≠ r := fun w hw => hx.2 (Or.inr ⟨hx_I, w, hw⟩)
    intro hnot
    exact hnot hx_I (continuousWithinAt_pSum hr hx_ioo hnd havoid)
  have hvol_zero : volume (Set.Ioo r 1) = 0 := by
    rw [← measure_sdiff_null hbad_null]
    exact measure_mono_null hsub hae
  rw [Real.volume_Ioo] at hvol_zero
  have hpos : 0 < ENNReal.ofReal (1 - r) := ENNReal.ofReal_pos.mpr (by linarith [hr.2])
  exact ne_of_gt hpos hvol_zero

end OMA.P_mo_323713

open OMA.P_mo_323713 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323713.main) := by
  intro h
  have hae := h f f_hyp1 f_hyp2 f_hyp3
  change ∀ᵐ r ∂(volume.restrict I), ∀ᵐ x ∂(volume.restrict I),
    ¬ ContinuousWithinAt (pSum f r) I x at hae
  have hI_meas : MeasurableSet I := measurableSet_Icc
  rw [ae_restrict_iff' hI_meas, ae_iff] at hae
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆
      {r : ℝ | ¬ (r ∈ I → ∀ᵐ x ∂(volume.restrict I), ¬ ContinuousWithinAt (pSum f r) I x)} := by
    intro r hr hnot
    exact not_ae_discontinuous hr (hnot ⟨le_of_lt hr.1, le_of_lt hr.2⟩)
  have hvol_zero : volume (Set.Ioo (0 : ℝ) 1) = 0 :=
    measure_mono_null hsub hae
  rw [Real.volume_Ioo] at hvol_zero
  have hpos : (0 : ENNReal) < ENNReal.ofReal (1 - 0) := ENNReal.ofReal_pos.mpr (by norm_num)
  exact ne_of_gt hpos hvol_zero
