import FormalConjectures.ErdosProblems.«263»

/-!
Write the sequence as a power of two. Its exponent increases by one each step,
with a quadratic bonus whenever the current bonus has fallen behind the index.
Between jumps the bonus stays constant, so the index always catches up.
For an asymptotic sequence, the reciprocal tail after a late jump is bounded
by a geometric series. It is too small to bridge the gap to a rational sum.
-/

open Filter Finset

namespace OMAaux

def bonus : ℕ → ℕ
  | 0 => 0
  | n + 1 => if bonus n ≤ n then (2 * n + 3) ^ 2 else bonus n

lemma bonus_mono : Monotone bonus := by
  apply monotone_nat_of_le_succ
  intro n
  rw [bonus]
  split <;> first | omega | nlinarith

/-- If there were a last jump, the constant bonus would eventually be overtaken. -/
lemma next_jump (N : ℕ) : ∃ n ≥ N, bonus n ≤ n := by
  by_contra! h
  have fixed : ∀ k, bonus (N + k) = bonus N := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simpa [bonus, if_neg (h _ (Nat.le_add_right N k)).not_ge] using ih
  have := h (N + bonus N) (Nat.le_add_right _ _)
  rw [fixed] at this
  omega

def seq (n : ℕ) : ℕ := 2 ^ (n + bonus n)

lemma seq_mono : StrictMono seq := by
  intro i j hij
  exact Nat.pow_lt_pow_right (by decide) (add_lt_add_of_lt_of_le hij (bonus_mono hij.le))

lemma roots_bounded : ¬ Tendsto (fun n : ℕ => (seq n : ℝ) ^ (1 / (n : ℝ))) atTop atTop := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.eventually_gt_atTop (4 : ℝ))
  obtain ⟨n, hn, hj⟩ := next_jump (N + 1)
  have hpow : seq n ≤ 4 ^ n := by
    rw [seq, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hroot := Real.rpow_le_rpow (Nat.cast_nonneg (seq n))
    (show (seq n : ℝ) ≤ (4 : ℝ) ^ n by exact_mod_cast hpow) (by positivity : 0 ≤ 1 / (n : ℝ))
  rw [one_div, Real.pow_rpow_inv_natCast (by norm_num) (by omega)] at hroot
  exact (hN n (by omega)).not_ge (by simpa [one_div] using hroot)

/-- Clearing denominators gives a positive integer for every scaled tail of a rational sum. -/
lemma rational_gap (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (hs : Summable fun i => 1 / (b i : ℝ)) (q : ℚ) (hq : (q : ℝ) = ∑' i, 1 / (b i : ℝ))
    (m : ℕ) :
    1 ≤ (q.den * (∏ i ∈ range m, b i) : ℕ) * ∑' k, 1 / (b (k + m) : ℝ) := by
  let D := ∏ i ∈ range m, b i
  let P := ∑ i ∈ range m, ∏ j ∈ (range m).erase i, b j
  have clear_sum : (D : ℝ) * ∑ i ∈ range m, 1 / (b i : ℝ) = P := by
    dsimp [D, P]
    rw [mul_sum, Nat.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_prod_erase _ b hi]
    push_cast
    field_simp [Nat.ne_of_gt (hb i)]
  let z : ℤ := D * q.num - q.den * P
  have hz : (q.den * D : ℕ) * (∑' k, 1 / (b (k + m) : ℝ)) = (z : ℝ) := by
    have split := hs.sum_add_tsum_nat_add m
    rw [← hq] at split
    have num : (q : ℝ) * q.den = q.num := by exact_mod_cast Rat.mul_den_eq_num q
    dsimp only [z]
    push_cast
    rw [← clear_sum, ← num, ← split]
    ring
  have htail := ((summable_nat_add_iff m).mpr hs).tsum_pos
    (fun k => (by positivity : (0 : ℝ) ≤ 1 / (b (k + m) : ℝ))) 0
    (one_div_pos.mpr (Nat.cast_pos.mpr (hb _)))
  have hD : 0 < D := prod_pos fun i _ => hb i
  have hd := q.den_pos
  have hzpos : (0 : ℝ) < z := hz ▸ (by positivity)
  have : (0 : ℤ) < z := by exact_mod_cast hzpos
  rw [show (∏ i ∈ range m, b i) = D from rfl, hz]
  exact_mod_cast (show (1 : ℤ) ≤ z by omega)

/-- Doubling at every step bounds each shifted reciprocal series by a geometric series. -/
lemma geometric_tail (b : ℕ → ℕ) (hb : ∀ i, 0 < b i) (m : ℕ)
    (bound_after : ∀ i ≥ m, seq i ≤ 2 * b i) :
    Summable (fun k => 1 / (b (k + m) : ℝ)) ∧
    ∑' k, 1 / (b (k + m) : ℝ) ≤ 4 / (seq m : ℝ) := by
  let c := 4 / (seq m : ℝ)
  have bound (k : ℕ) : 1 / (b (k + m) : ℝ) ≤ c / 2 / 2 ^ k := by
    have grow : seq m * 2 ^ k ≤ seq (k + m) := by
      rw [seq, ← pow_add, seq]
      exact Nat.pow_le_pow_right (by decide) (by have := bonus_mono (Nat.le_add_left m k); omega)
    have bound := grow.trans (bound_after _ (Nat.le_add_left _ _))
    have hs : 0 < seq m := Nat.pow_pos (by decide)
    dsimp [c]
    rw [div_div, div_div, div_le_div_iff₀ (by exact_mod_cast hb _) (by positivity)]
    have : (seq m : ℝ) * 2 ^ k ≤ 2 * (b (k + m) : ℝ) := by exact_mod_cast bound
    linarith
  have sum := Summable.of_nonneg_of_le (fun k => by positivity) bound (summable_geometric_two' c)
  exact ⟨sum, (sum.tsum_le_tsum bound (summable_geometric_two' c)).trans_eq (tsum_geometric_two' c)⟩

lemma irrational_sum (b : ℕ → ℕ) (hb : ∀ i, 0 < b i)
    (hr : Tendsto (fun i => (seq i : ℝ) / (b i : ℝ)) atTop (nhds 1)) :
    Irrational (∑' i, 1 / (b i : ℝ)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hr.eventually
    (Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)))
  have bounds (i : ℕ) (hi : N ≤ i) : b i ≤ 2 * seq i ∧ seq i ≤ 2 * b i := by
    obtain ⟨lo, up⟩ := hN i hi
    have pos : (0 : ℝ) < b i := Nat.cast_pos.mpr (hb i)
    rw [lt_div_iff₀ pos] at lo
    rw [div_lt_iff₀ pos] at up
    constructor
    · exact_mod_cast (by linarith : (b i : ℝ) ≤ 2 * (seq i : ℝ))
    · exact_mod_cast (by linarith : (seq i : ℝ) ≤ 2 * (b i : ℝ))

  have tail (m : ℕ) (hm : N ≤ m) :=
    geometric_tail b hb m fun i hi => (bounds i (hm.trans hi)).2
  rintro ⟨q, hq⟩
  obtain ⟨n, hn, jump⟩ := next_jump (N + q.den + ∑ i ∈ range N, b i)
  let m := n + 1
  let D := ∏ i ∈ range m, b i
  have hnexp : n ≤ 2 ^ n := Nat.le_of_lt (Nat.lt_two_pow_self)
  -- At this jump every earlier denominator fits under the same power of two.
  have factor (i : ℕ) (hi : i ∈ range m) : b i ≤ 2 ^ (2 * n + 1) := by
    by_cases h : i < N
    · have small : b i ≤ ∑ j ∈ range N, b j :=
        single_le_sum (fun j _ => Nat.zero_le (b j)) (mem_range.mpr h)
      exact (show b i ≤ 2 ^ n by omega).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · have hseq := seq_mono.monotone (show i ≤ n by simpa [m] using mem_range.mp hi)
      calc b i ≤ 2 * seq i := (bounds i (by omega)).1
        _ ≤ 2 * seq n := Nat.mul_le_mul_left _ hseq
        _ ≤ 2 ^ (2 * n + 1) := by
          rw [seq, pow_succ, mul_comm]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
  have hD : D ≤ (2 ^ (2 * n + 1)) ^ m := by
    simpa [D] using (prod_le_prod (s := range m) (fun i _ => Nat.zero_le (b i)) factor)
  -- The new quadratic bonus beats the exponent of the whole product.
  have hsmall : q.den * D * 4 < seq m := by
    calc q.den * D * 4 ≤ 2 ^ n * (2 ^ (2 * n + 1)) ^ m * 2 ^ 2 :=
          Nat.mul_le_mul_right 4 (Nat.mul_le_mul (by omega) hD)
      _ < seq m := by
        rw [← pow_mul, ← pow_add, ← pow_add, seq]
        apply Nat.pow_lt_pow_right (by decide)
        simp only [m, bonus, if_pos jump]
        nlinarith
  have gap := rational_gap b hb ((summable_nat_add_iff N).mp (tail N le_rfl).1) q hq m
  have upper := mul_le_mul_of_nonneg_left (tail m (by dsimp [m]; omega)).2
    (Nat.cast_nonneg (q.den * D) (α := ℝ))
  have hs : 0 < seq m := Nat.pow_pos (by decide)
  have bad : (1 : ℝ) ≤ ((q.den * D : ℕ) : ℝ) * (4 / (seq m : ℝ)) := gap.trans upper
  rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr hs)] at bad
  have lt : ((q.den * D : ℕ) : ℝ) * 4 < (seq m : ℝ) := by exact_mod_cast hsmall
  linarith

end OMAaux

theorem OMA.solution : type_of% @Erdos263.erdos_263.parts.ii := by
  intro h
  exact OMAaux.roots_bounded (h _ ⟨fun n => Nat.pow_pos (by decide), OMAaux.seq_mono,
    fun b hb => OMAaux.irrational_sum b hb.1 hb.2⟩)
