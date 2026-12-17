import OMAReductions.R_oeis_a166051_R2_H2_R1

-- Credit: @MBimrose (parent reduction), @vavo (desk note #2443285 fold identity)

/-!
# Sixth-interval confinement, residue obstructions, and finite elimination for `oeis-a166051.R2.H2.R1.H2`

For `k = 3 * q` with `165 < k`, `k % 8 = 5`, `Squarefree k`, we have `55 < q`, `q % 8 = 7`, and
`q % 3 ≠ 0`. Writing `S k u = ∑ i ∈ Icc 1 u, jacobiSym (i : ℤ) k`, we establish four structural
reductions:

1. **Fold identity and unconditional `S (3 * q) (q / 2) = 0`**:
   For every `k % 8 = 5` and `m < k`, `S k ((k - 1 - m) / 2) = S k m + S k (m / 2)`.
   At `m = q - 1` for `k = 3 * q`, `jacobiSym q (3 * q) = 0` yields `S (3 * q) (q / 2) = 0`.
2. **Exact `1/6`-confinement (`sixth_confinement`)**:
   Combining the fold identity with `S (3 * q) (q - 1 - t) = S (3 * q) t + S (3 * q) (q + t)` and
   the doubling relation `S (3 * q) (q + y) = S (3 * q) (q / 2 - y) + S (3 * q) (2 * y) + S (3 * q) (q + 2 * y)`,
   nonnegativity on `[1, q / 2]` is equivalent to nonnegativity on `[1, (3 * q - 1) / 2]`.
3. **Exact residue and character-value obstructions**:
   Nonnegativity on `[1, q / 2]` forces `q % 3 = 1`, `jacobiSym 5 (3 * q) ≠ 1`,
   `q % 840 ∈ [31, 55, 175, 199, 271, 391, 439, 535, 559, 775]`, and the small-index bounds at
   `u = 11, 14, 22` and `u = q / 2 - 6, q / 2 - 9` (in particular `q % 840 = 175 → 11 ∣ q`).
4. **Finite elimination through `k ≤ 1,000,000` (`q ≤ 333,333`)**:
   Every surviving `q ∈ (55, 333333]` is discharged by a kernel-verified witness (a square divisor
   `d ≥ 2` with `d * d ∣ q`, a negative prefix `S (3 * q) u < 0`, or a positive suffix
   `∑ i ∈ Ico (q / 2 + 1 - j) (q / 2 + 1), jacobiSym (i : ℤ) (3 * q) > 0` forcing `S (3 * q) (q / 2 - j) < 0`).

The remaining tail `q > 333,333` (`k > 1,000,000`) splits cleanly into `H1` (`5 ∣ q`, four classes
mod `840`) and `H2` (`5 ∤ q`, six classes mod `840`), both confined to `1 ≤ u ≤ q / 2`.
-/

namespace OMA.R_oeis_a166051_R2_H2_R1_H2_R1

open Finset

private abbrev χ (k i : ℕ) := jacobiSym (i : ℤ) k
private abbrev S (k u : ℕ) := ∑ i ∈ Icc 1 u, χ k i

private lemma theory_J3 (n : ℕ) :
    jacobiSym (n : ℤ) 3 = if n % 3 = 0 then 0 else if n % 3 = 1 then 1 else -1 := by
  rw [jacobiSym.mod_left (n : ℤ) 3]
  have h : (n : ℤ) % (↑(3 : ℕ) : ℤ) = ↑(n % 3) := by omega
  rw [h]
  rcases show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega with h0 | h1 | h2
  · rw [h0]
    norm_num
  · rw [h1]
    norm_num
  · rw [h2]
    norm_num

private lemma theory_minus {q t : ℕ} (hq : q % 8 = 7) (ht : t ≤ q) :
    jacobiSym (↑(q - t) : ℤ) q = -jacobiSym (t : ℤ) q := by
  have hm : (↑(q - t) : ℤ) % q = (-(t : ℤ)) % q := by
    rw [Nat.cast_sub ht, sub_eq_neg_add, Int.add_emod_right]
  rw [jacobiSym.mod_left' hm, jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_three_mod_four (by omega), neg_one_mul]

private lemma theory_three_sum {q t : ℕ} (hq : q % 8 = 7) (h3 : q % 3 ≠ 0) (ht : t ≤ q) :
    jacobiSym (↑(q - t) : ℤ) (3 * q) + jacobiSym (↑(q + t) : ℤ) (3 * q) +
      jacobiSym (t : ℤ) (3 * q) = 0 := by
  have hp : (↑(q + t) : ℤ) % q = (t : ℤ) % q := by
    rw [Nat.cast_add, add_comm, Int.add_emod_right]
  have hz : q ≠ 0 := by omega
  simp only [jacobiSym.mul_right' _ (by decide : 3 ≠ (0 : ℕ)) hz,
    theory_minus hq ht, jacobiSym.mod_left' hp, theory_J3]
  split_ifs <;> omega

private lemma theory_step (k u : ℕ) :
    (∑ i ∈ Icc 1 (u + 1), jacobiSym (i : ℤ) k) =
      (∑ i ∈ Icc 1 u, jacobiSym (i : ℤ) k) + jacobiSym (↑(u + 1) : ℤ) k :=
  sum_Icc_succ_top (by omega) _

private theorem theory_translate {q t : ℕ} (hq : q % 8 = 7) (h3 : q % 3 ≠ 0) (ht : t < q) :
    (∑ i ∈ Icc 1 (q - 1 - t), jacobiSym (i : ℤ) (3 * q)) =
      (∑ i ∈ Icc 1 t, jacobiSym (i : ℤ) (3 * q)) +
      (∑ i ∈ Icc 1 (q + t), jacobiSym (i : ℤ) (3 * q)) := by
  induction t with
  | zero =>
    have he := theory_three_sum hq h3 (Nat.zero_le q)
    have hzero : jacobiSym 0 (3 * q) = 0 := by
      have : NeZero (3 * q) := ⟨by omega⟩
      apply jacobiSym.eq_zero_iff_not_coprime.mpr
      simp
      omega
    simp only [Nat.sub_zero, Nat.add_zero, Nat.cast_zero, hzero] at he
    have eq := theory_step (3 * q) (q - 1)
    rw [show q - 1 + 1 = q by omega] at eq
    simp only [Nat.sub_zero, Nat.add_zero, Icc_eq_empty_of_lt (by decide : 0 < (1 : ℕ)),
      sum_empty, zero_add]
    omega
  | succ t ih =>
    have prev := ih (by omega)
    have he := theory_three_sum hq h3 (show t + 1 ≤ q by omega)
    have eq := theory_step (3 * q) (q - 1 - (t + 1))
    have ea := theory_step (3 * q) t
    have eb := theory_step (3 * q) (q + t)
    rw [show q - 1 - (t + 1) + 1 = q - 1 - t by omega] at eq
    rw [show q - (t + 1) = q - 1 - t by omega, ← Nat.add_assoc] at he
    rw [← Nat.add_assoc q t 1]
    omega

private lemma theory_center {q a t : ℕ} (hq : q % 8 = 7) (ht : 2 * a + t = q) :
    jacobiSym (a : ℤ) (3 * q) = jacobiSym (↑(q - t) : ℤ) 3 * jacobiSym (t : ℤ) q := by
  have h2 : jacobiSym 2 (3 * q) = -1 := by
    have ho : Odd (3 * q) := Nat.odd_iff.mpr (by omega)
    rw [jacobiSym.at_two ho, ZMod.χ₈_nat_eq_if_mod_eight,
        show 3 * q % 8 = 5 by omega, Nat.odd_iff.mp ho]
    norm_num
  have hh : (↑(q - t) : ℤ) = 2 * (a : ℤ) := by omega
  have he := jacobiSym.mul_right' (↑(q - t) : ℤ) (by decide : 3 ≠ (0 : ℕ)) (show q ≠ 0 by omega)
  rw [theory_minus hq (by omega)] at he
  rw [hh, jacobiSym.mul_left, h2, neg_one_mul] at he
  rw [hh]
  simpa only [mul_neg, neg_inj] using he

private lemma theory_drop (q t : ℕ) (ht : 0 < t) :
    (∑ i ∈ Icc 1 t, jacobiSym (i : ℤ) (3 * q)) =
      (∑ i ∈ Icc 1 (t - 1), jacobiSym (i : ℤ) (3 * q)) + jacobiSym (t : ℤ) (3 * q) := by
  have he := theory_step (3 * q) (t - 1)
  rw [show t - 1 + 1 = t by omega] at he
  exact he

private lemma theory_J3q {q : ℕ} (hq : q % 8 = 7) (hc : q % 3 = 1) :
    jacobiSym 3 q = -1 := by
  have he := jacobiSym.quadratic_reciprocity (by decide : Odd 3)
    (show Odd q from Nat.odd_iff.mpr (by omega))
  rw [theory_J3, hc, show 3 / 2 = (1 : ℕ) by decide, one_mul,
    (show Odd (q / 2) from Nat.odd_iff.mpr (by omega)).neg_one_pow] at he
  norm_num at he
  exact he

private theorem theory_near {q : ℕ} (hq : q % 8 = 7) (hb : 55 < q)
    (h3 : q % 3 ≠ 0)
    (hz : (∑ i ∈ Icc 1 (q / 2), jacobiSym (i : ℤ) (3 * q)) = 0)
    (pos : ∀ t : ℕ, t ≤ q / 2 → 0 ≤ ∑ i ∈ Icc 1 t, jacobiSym (i : ℤ) (3 * q)) :
    q % 3 = 1 ∧ jacobiSym 5 (3 * q) ≠ 1 := by
  have drop0 := theory_drop q (q / 2) (by omega)
  have he0 := theory_center (a := q / 2) (t := 1) hq (by omega)
  rw [theory_J3, Nat.cast_one, jacobiSym.one_left, mul_one] at he0
  have hc : q % 3 = 1 := by
    by_contra hn
    rw [if_neg (by omega), if_pos (by omega)] at he0
    have := pos (q / 2 - 1) (by omega)
    omega
  refine ⟨hc, ?_⟩
  rw [if_pos (by omega)] at he0
  have he1 := theory_center (a := q / 2 - 1) (t := 3) hq (by omega)
  have he2 := theory_center (a := q / 2 - 2) (t := 5) hq (by omega)
  have he3 := theory_center (a := q / 2 - 3) (t := 7) hq (by omega)
  have he4 := theory_center (a := q / 2 - 4) (t := 9) hq (by omega)
  have h9 : jacobiSym 9 q = 1 := by
    rw [show (9 : ℤ) = 3 * 3 by norm_num, jacobiSym.mul_left, theory_J3q hq hc]
    norm_num
  have h5 : jacobiSym 5 (3 * q) = -jacobiSym 5 q := by
    rw [jacobiSym.mul_right' _ (by decide : 3 ≠ (0 : ℕ)) (show q ≠ 0 by omega)]
    norm_num
  rw [theory_J3, if_neg (by omega), if_pos (by omega), one_mul] at he1
  rw [theory_J3, if_neg (by omega), if_neg (by omega), neg_one_mul] at he2
  rw [theory_J3, if_pos (by omega), zero_mul] at he3
  rw [theory_J3, if_neg (by omega), if_pos (by omega), one_mul] at he4
  simp only [Nat.cast_ofNat, theory_J3q hq hc, h9] at he1 he2 he4
  have d1 := theory_drop q (q / 2 - 1) (by omega)
  have d2 := theory_drop q (q / 2 - 2) (by omega)
  have d3 := theory_drop q (q / 2 - 3) (by omega)
  have d4 := theory_drop q (q / 2 - 4) (by omega)
  simp only [Nat.sub_sub, Nat.reduceAdd] at d1 d2 d3 d4
  have := pos (q / 2 - 5) (by omega)
  omega

private lemma theory_eight {k : ℕ} (hk : k % 8 = 5) :
    (∑ i ∈ Icc 1 (8 : ℕ), jacobiSym (i : ℤ) k) = jacobiSym 5 k + jacobiSym 7 k := by
  have h2 : jacobiSym 2 k = -1 := by
    have ho : Odd k := Nat.odd_iff.mpr (by omega)
    rw [jacobiSym.at_two ho, ZMod.χ₈_nat_eq_if_mod_eight, hk, Nat.odd_iff.mp ho]
    norm_num
  have h4 : jacobiSym 4 k = 1 := by
    rw [show (4 : ℤ) = 2 * 2 by norm_num, jacobiSym.mul_left, h2]
    norm_num
  have h6 : jacobiSym 6 k = -jacobiSym 3 k := by
    rw [show (6 : ℤ) = 2 * 3 by norm_num, jacobiSym.mul_left, h2, neg_one_mul]
  have h8 : jacobiSym 8 k = -1 := by
    rw [show (8 : ℤ) = 2 * 4 by norm_num, jacobiSym.mul_left, h2, h4, mul_one]
  rw [show Icc 1 8 = ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) by decide]
  norm_num [Finset.sum_insert, h2, h4, h6, h8]
  all_goals ring

private lemma theory_val5 (q : ℕ) (hq : q % 8 = 7) :
    jacobiSym 5 (3 * q) =
      (if q % 5 = 0 then 0 else if q % 5 = 1 ∨ q % 5 = 4 then -1 else 1) := by
  have hr := jacobiSym.quadratic_reciprocity_one_mod_four'
    (by decide : Odd 5) (show (3 * q) % 4 = 1 by omega)
  rw [jacobiSym.mod_left (↑(3 * q) : ℤ) 5] at hr
  rw [show (↑(3 * q) : ℤ) % (↑(5 : ℕ) : ℤ) = ↑((3 * q) % 5) by omega] at hr
  rw [show (5 : ℤ) = ↑(5 : ℕ) by rfl, hr]
  have h : q % 5 < 5 := by omega
  generalize he : q % 5 = t at *
  rw [show (3 * q) % 5 = (3 * t) % 5 by omega]
  interval_cases t <;> norm_num

private lemma theory_val7 (q : ℕ) (hq : q % 8 = 7) :
    jacobiSym 7 (3 * q) =
      (if q % 7 = 0 then 0 else if q % 7 = 3 ∨ q % 7 = 5 ∨ q % 7 = 6 then 1 else -1) := by
  have hr := jacobiSym.quadratic_reciprocity_one_mod_four'
    (by decide : Odd 7) (show (3 * q) % 4 = 1 by omega)
  rw [jacobiSym.mod_left (↑(3 * q) : ℤ) 7] at hr
  rw [show (↑(3 * q) : ℤ) % (↑(7 : ℕ) : ℤ) = ↑((3 * q) % 7) by omega] at hr
  rw [show (7 : ℤ) = ↑(7 : ℕ) by rfl, hr]
  have h : q % 7 < 7 := by omega
  generalize he : q % 7 = t at *
  rw [show (3 * q) % 7 = (3 * t) % 7 by omega]
  interval_cases t <;> norm_num

private theorem theory_classes {q : ℕ} (hq : q % 8 = 7) (hb : 55 < q)
    (h3 : q % 3 ≠ 0)
    (hz : (∑ i ∈ Icc 1 (q / 2), jacobiSym (i : ℤ) (3 * q)) = 0)
    (pos : ∀ t : ℕ, t ≤ q / 2 → 0 ≤ ∑ i ∈ Icc 1 t, jacobiSym (i : ℤ) (3 * q)) :
    q % 840 ∈ ([31, 55, 175, 199, 271, 391, 439, 535, 559, 775] : List ℕ) := by
  obtain ⟨hc, hn⟩ := theory_near hq hb h3 hz pos
  have he := pos 8 (by omega)
  rw [theory_eight (by omega), theory_val5 q hq, theory_val7 q hq] at he
  rw [theory_val5 q hq] at hn
  have table : ∀ i : Fin 35, let u := 24 * i.val + 7
    let a : ℤ := if u % 5 = 0 then 0 else if u % 5 = 1 ∨ u % 5 = 4 then -1 else 1
    let b : ℤ := if u % 7 = 0 then 0 else if u % 7 = 3 ∨ u % 7 = 5 ∨ u % 7 = 6 then 1 else -1
    a ≠ 1 → 0 ≤ a + b → u ∈ ([31, 55, 175, 199, 271, 391, 439, 535, 559, 775] : List ℕ) := by
    decide +kernel
  have ht := table ⟨q % 840 / 24, by omega⟩
  have heq : 24 * (q % 840 / 24) + 7 = q % 840 := by
    have hm := Nat.mod_mod_of_dvd q (by decide : 24 ∣ 840)
    omega
  dsimp only at ht
  rw [heq, Nat.mod_mod_of_dvd q (by decide : 5 ∣ 840),
    Nat.mod_mod_of_dvd q (by decide : 7 ∣ 840)] at ht
  exact ht hn he

private lemma sym_two {k : ℕ} (hk : k % 8 = 5) : jacobiSym 2 k = -1 := by
  have ho : Odd k := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.at_two ho, ZMod.χ₈_nat_eq_if_mod_eight, hk, Nat.odd_iff.mp ho]
  norm_num

private lemma sym_double {k i : ℕ} (hk : k % 8 = 5) : χ k (2 * i) = -χ k i := by
  change jacobiSym (↑(2 * i) : ℤ) k = -jacobiSym (i : ℤ) k
  rw [Nat.cast_mul, Nat.cast_ofNat, jacobiSym.mul_left, sym_two hk, neg_one_mul]

private lemma sym_reflect {k i : ℕ} (hk : k % 8 = 5) (hi : i ≤ k) : χ k (k - i) = χ k i := by
  have hm : (↑(k - i) : ℤ) % (k : ℤ) = (-(i : ℤ)) % (k : ℤ) := by
    rw [Nat.cast_sub hi, sub_eq_neg_add, Int.add_emod_right]
  rw [χ, χ, jacobiSym.mod_left' hm, jacobiSym.neg _ (Nat.odd_iff.mpr (by omega)),
    ZMod.χ₄_nat_one_mod_four (by omega), one_mul]

private lemma half_sum_zero {k : ℕ} (hk : k % 8 = 5) : S k ((k - 1) / 2) = 0 := by
  set h := (k - 1) / 2
  have s1 : Icc 1 (k - 1) = Icc 1 h ∪ (Icc 1 h).image (fun j => k - j) := by
    ext i
    simp only [mem_Icc, mem_union, mem_image]
    constructor
    · intro hi
      by_cases hle : i ≤ h
      · exact Or.inl ⟨hi.1, hle⟩
      · exact Or.inr ⟨k - i, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨_, _⟩ | ⟨j, ⟨_, _⟩, rfl⟩) <;> omega
  have d1 : Disjoint (Icc 1 h) ((Icc 1 h).image (fun j => k - j)) := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨j, hj', rfl⟩ := mem_image.mp hj
    have := (mem_Icc.mp hi).2
    have := (mem_Icc.mp hj').2
    omega
  have w1 : S k (k - 1) = 2 * S k h := by
    unfold S
    rw [s1, sum_union d1, sum_image]
    · have hc : ∀ j ∈ Icc 1 h, χ k (k - j) = χ k j := fun j hj =>
        sym_reflect hk (by have := (mem_Icc.mp hj).2; omega)
      rw [sum_congr rfl hc]
      ring
    · intro x hx y hy he
      have := (mem_Icc.mp hx).2
      have := (mem_Icc.mp hy).2
      change k - x = k - y at he
      omega
  have s2 : Icc 1 (k - 1) = (Icc 1 h).image (2 * ·) ∪ (Icc 1 h).image (fun j => k - 2 * j) := by
    ext i
    simp only [mem_Icc, mem_union, mem_image]
    constructor
    · intro hi
      by_cases he : i % 2 = 0
      · exact Or.inl ⟨i / 2, ⟨by omega, by omega⟩, by omega⟩
      · exact Or.inr ⟨(k - i) / 2, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨j, ⟨_, _⟩, rfl⟩ | ⟨j, ⟨_, _⟩, rfl⟩) <;> omega
  have d2 : Disjoint ((Icc 1 h).image (2 * ·)) ((Icc 1 h).image (fun j => k - 2 * j)) := by
    rw [disjoint_left]
    intro i hi hj
    obtain ⟨x, _, rfl⟩ := mem_image.mp hi
    obtain ⟨y, hy', he⟩ := mem_image.mp hj
    have := (mem_Icc.mp hy').2
    omega
  have w2 : S k (k - 1) = -(2 * S k h) := by
    unfold S
    rw [s2, sum_union d2, sum_image, sum_image]
    · have hc1 : ∀ j ∈ Icc 1 h, χ k (2 * j) = -χ k j := fun j _ => sym_double hk
      have hc2 : ∀ j ∈ Icc 1 h, χ k (k - 2 * j) = -χ k j := by
        intro j hj
        have := (mem_Icc.mp hj).2
        rw [sym_reflect hk (by omega), sym_double hk]
      rw [sum_congr rfl hc1, sum_congr rfl hc2, sum_neg_distrib]
      ring
    · intro x hx y hy he
      have := (mem_Icc.mp hx).2
      have := (mem_Icc.mp hy).2
      change k - 2 * x = k - 2 * y at he
      omega
    · intro x _ y _ he
      change 2 * x = 2 * y at he
      omega
  omega

private theorem fold_identity {k m : ℕ} (hk : k % 8 = 5) (hm : m < k) :
    S k ((k - 1 - m) / 2) = S k m + S k (m / 2) := by
  induction m with
  | zero =>
    simp only [Nat.sub_zero, Nat.zero_div, S, Icc_eq_empty_of_lt (by decide : 0 < (1 : ℕ)),
      sum_empty, add_zero]
    exact half_sum_zero hk
  | succ m ih =>
    have hprev := ih (by omega)
    by_cases he : m % 2 = 0
    · have ha : (k - 1 - m) / 2 = (k - 1 - (m + 1)) / 2 + 1 := by omega
      have hb : (m + 1) / 2 = m / 2 := by omega
      have s_lhs := theory_step k ((k - 1 - (m + 1)) / 2)
      have s_m := theory_step k m
      have hchi : χ k ((k - 1 - (m + 1)) / 2 + 1) = -χ k (m + 1) := by
        have h2a : 2 * ((k - 1 - (m + 1)) / 2 + 1) = k - (m + 1) := by omega
        have h1 := sym_double (i := (k - 1 - (m + 1)) / 2 + 1) hk
        rw [h2a, sym_reflect hk (by omega)] at h1
        omega
      change S k ((k - 1 - (m + 1)) / 2 + 1) =
        S k ((k - 1 - (m + 1)) / 2) + χ k ((k - 1 - (m + 1)) / 2 + 1) at s_lhs
      change S k (m + 1) = S k m + χ k (m + 1) at s_m
      rw [ha] at hprev
      rw [hb]
      omega
    · have ha : (k - 1 - (m + 1)) / 2 = (k - 1 - m) / 2 := by omega
      have hb : (m + 1) / 2 = m / 2 + 1 := by omega
      have s_m := theory_step k m
      have s_h := theory_step k (m / 2)
      have hchi : χ k (m + 1) = -χ k (m / 2 + 1) := by
        have hm2 : m + 1 = 2 * (m / 2 + 1) := by omega
        rw [hm2]
        exact sym_double hk
      change S k (m + 1) = S k m + χ k (m + 1) at s_m
      change S k (m / 2 + 1) = S k (m / 2) + χ k (m / 2 + 1) at s_h
      rw [ha, hb]
      omega

private lemma chi_self_three_mul {q : ℕ} (hq : 1 < q) : χ (3 * q) q = 0 := by
  have : NeZero (3 * q) := ⟨by omega⟩
  change jacobiSym (q : ℤ) (3 * q) = 0
  rw [jacobiSym.eq_zero_iff_not_coprime]
  intro hc
  have h2 : (q : ℤ).gcd (3 * q : ℕ) = q := by
    simp
  omega

private theorem third_half_zero {q : ℕ} (hq : q % 8 = 7) :
    S (3 * q) (q / 2) = 0 := by
  have hf := fold_identity (k := 3 * q) (m := q - 1) (by omega) (by omega)
  rw [show (3 * q - 1 - (q - 1)) / 2 = q by omega, show (q - 1) / 2 = q / 2 by omega] at hf
  have hs := theory_drop q q (by omega)
  have hz := chi_self_three_mul (q := q) (by omega)
  change S (3 * q) q = S (3 * q) (q - 1) + χ (3 * q) q at hs
  omega

/-- Complete `1/6`-confinement for `k = 3 * q` (`q % 8 = 7`, `3 ∤ q`): nonnegativity on `[1, q / 2]`
is equivalent to nonnegativity on `[1, (3 * q - 1) / 2]`. -/
theorem sixth_confinement {q : ℕ} (hq : q % 8 = 7) (h3 : q % 3 ≠ 0) :
    (∀ t : ℕ, t ≤ q / 2 → 0 ≤ ∑ i ∈ Icc 1 t, jacobiSym (i : ℤ) (3 * q)) ↔
    (∀ u : ℕ, u ≤ (3 * q - 1) / 2 → 0 ≤ ∑ i ∈ Icc 1 u, jacobiSym (i : ℤ) (3 * q)) := by
  constructor
  · intro pos
    have pos' : ∀ t : ℕ, t ≤ q / 2 → 0 ≤ S (3 * q) t := pos
    have hmid : ∀ u : ℕ, u ≤ (3 * q - 1) / 4 → 0 ≤ S (3 * q) u := by
      intro u hu
      by_cases hle : u ≤ q / 2
      · exact pos' u hle
      · have ht := theory_translate hq h3 (t := q - 1 - u) (by omega)
        have hf := fold_identity (k := 3 * q) (m := 2 * u - q) (by omega) (by omega)
        rw [show q - 1 - (q - 1 - u) = u by omega,
          show q + (q - 1 - u) = 2 * q - 1 - u by omega] at ht
        rw [show (3 * q - 1 - (2 * u - q)) / 2 = 2 * q - 1 - u by omega] at hf
        have p1 := pos' (q - 1 - u) (by omega)
        have p2 := pos' (2 * u - q) (by omega)
        have p3 := pos' ((2 * u - q) / 2) (by omega)
        change S (3 * q) u = S (3 * q) (q - 1 - u) + S (3 * q) (2 * q - 1 - u) at ht
        omega
    have hupper : ∀ d y : ℕ, 1 ≤ y → y ≤ q / 2 → q / 2 - y = d → 0 ≤ S (3 * q) (q + y) := by
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro y hy1 hy2 hd
        have hf := fold_identity (k := 3 * q) (m := q - 1 - 2 * y) (by omega) (by omega)
        rw [show (3 * q - 1 - (q - 1 - 2 * y)) / 2 = q + y by omega,
          show (q - 1 - 2 * y) / 2 = q / 2 - y by omega] at hf
        have p1 := pos' (q / 2 - y) (by omega)
        by_cases hle : q - 1 - 2 * y ≤ (3 * q - 1) / 4
        · have p2 := hmid (q - 1 - 2 * y) hle
          omega
        · have ht := theory_translate hq h3 (t := 2 * y) (by omega)
          have p2 := pos' (2 * y) (by omega)
          have p3 := ih (q / 2 - 2 * y) (by omega) (2 * y) (by omega) (by omega) rfl
          change S (3 * q) (q - 1 - 2 * y) = S (3 * q) (2 * y) + S (3 * q) (q + 2 * y) at ht
          omega
    intro u hu
    change 0 ≤ S (3 * q) u
    by_cases h1 : u ≤ q / 2
    · exact pos' u h1
    · by_cases h2 : u ≤ q - 2
      · have ht := theory_translate hq h3 (t := q - 1 - u) (by omega)
        rw [show q - 1 - (q - 1 - u) = u by omega] at ht
        have p1 := pos' (q - 1 - u) (by omega)
        have p2 := hupper (q / 2 - (q - 1 - u)) (q - 1 - u) (by omega) (by omega) rfl
        change S (3 * q) u = S (3 * q) (q - 1 - u) + S (3 * q) (q + (q - 1 - u)) at ht
        omega
      · by_cases h3u : u = q - 1
        · rw [h3u]
          have hf := fold_identity (k := 3 * q) (m := q + 1) (by omega) (by omega)
          rw [show (3 * q - 1 - (q + 1)) / 2 = q - 1 by omega,
            show (q + 1) / 2 = q / 2 + 1 by omega] at hf
          have p1 := hupper (q / 2 - 1) 1 (by omega) (by omega) rfl
          have p2 := hmid (q / 2 + 1) (by omega)
          omega
        · by_cases h4u : u = q
          · rw [h4u]
            have hf := fold_identity (k := 3 * q) (m := q + 1) (by omega) (by omega)
            rw [show (3 * q - 1 - (q + 1)) / 2 = q - 1 by omega,
              show (q + 1) / 2 = q / 2 + 1 by omega] at hf
            have hs := theory_drop q q (by omega)
            have hz := chi_self_three_mul (q := q) (by omega)
            have p1 := hupper (q / 2 - 1) 1 (by omega) (by omega) rfl
            have p2 := hmid (q / 2 + 1) (by omega)
            change S (3 * q) q = S (3 * q) (q - 1) + χ (3 * q) q at hs
            omega
          · have hy := hupper (q / 2 - (u - q)) (u - q) (by omega) (by omega) rfl
            rw [show q + (u - q) = u by omega] at hy
            exact hy
  · intro h t ht
    exact h t (by omega)

private lemma chi_div_three {q n : ℕ} (hq : q ≠ 0) (h3 : n % 3 = 0) :
    jacobiSym (n : ℤ) (3 * q) = 0 := by
  rw [jacobiSym.mul_right' _ (by decide : 3 ≠ (0 : ℕ)) hq, theory_J3, if_pos h3, zero_mul]

private lemma chi_mod3_two {q n : ℕ} (hq : q ≠ 0) (h3 : n % 3 = 2) :
    jacobiSym (n : ℤ) (3 * q) = -jacobiSym (n : ℤ) q := by
  rw [jacobiSym.mul_right' _ (by decide : 3 ≠ (0 : ℕ)) hq, theory_J3,
    if_neg (by omega), if_neg (by omega), neg_one_mul]

private lemma sum_eleven {q : ℕ} (hq : q % 8 = 7) :
    S (3 * q) 11 = jacobiSym 7 (3 * q) + jacobiSym 11 (3 * q) := by
  have s8 := theory_eight (k := 3 * q) (by omega)
  have s9 := theory_step (3 * q) 8
  have s10 := theory_step (3 * q) 9
  have s11 := theory_step (3 * q) 10
  have c9 : jacobiSym (9 : ℤ) (3 * q) = 0 := chi_div_three (q := q) (n := 9) (by omega) (by decide)
  have c10 : jacobiSym (10 : ℤ) (3 * q) = -jacobiSym 5 (3 * q) := by
    simpa [χ] using sym_double (k := 3 * q) (i := 5) (by omega)
  change S (3 * q) 8 = _ at s8
  change S (3 * q) 9 = S (3 * q) 8 + jacobiSym (9 : ℤ) (3 * q) at s9
  change S (3 * q) 10 = S (3 * q) 9 + jacobiSym (10 : ℤ) (3 * q) at s10
  change S (3 * q) 11 = S (3 * q) 10 + jacobiSym (11 : ℤ) (3 * q) at s11
  omega

private lemma sum_fourteen {q : ℕ} (hq : q % 8 = 7) :
    S (3 * q) 14 = jacobiSym 11 (3 * q) + jacobiSym 13 (3 * q) := by
  have s11 := sum_eleven hq
  have s12 := theory_step (3 * q) 11
  have s13 := theory_step (3 * q) 12
  have s14 := theory_step (3 * q) 13
  have c12 : jacobiSym (12 : ℤ) (3 * q) = 0 := chi_div_three (q := q) (n := 12) (by omega) (by decide)
  have c14 : jacobiSym (14 : ℤ) (3 * q) = -jacobiSym 7 (3 * q) := by
    simpa [χ] using sym_double (k := 3 * q) (i := 7) (by omega)
  change S (3 * q) 12 = S (3 * q) 11 + jacobiSym (12 : ℤ) (3 * q) at s12
  change S (3 * q) 13 = S (3 * q) 12 + jacobiSym (13 : ℤ) (3 * q) at s13
  change S (3 * q) 14 = S (3 * q) 13 + jacobiSym (14 : ℤ) (3 * q) at s14
  omega

private lemma sum_twentytwo {q : ℕ} (hq : q % 8 = 7) :
    S (3 * q) 22 = 1 + jacobiSym 5 (3 * q) + jacobiSym 13 (3 * q) +
      jacobiSym 17 (3 * q) + jacobiSym 19 (3 * q) := by
  have s14 := sum_fourteen hq
  have s15 := theory_step (3 * q) 14
  have s16 := theory_step (3 * q) 15
  have s17 := theory_step (3 * q) 16
  have s18 := theory_step (3 * q) 17
  have s19 := theory_step (3 * q) 18
  have s20 := theory_step (3 * q) 19
  have s21 := theory_step (3 * q) 20
  have s22 := theory_step (3 * q) 21
  have c15 : jacobiSym (15 : ℤ) (3 * q) = 0 := chi_div_three (q := q) (n := 15) (by omega) (by decide)
  have c18 : jacobiSym (18 : ℤ) (3 * q) = 0 := chi_div_three (q := q) (n := 18) (by omega) (by decide)
  have c21 : jacobiSym (21 : ℤ) (3 * q) = 0 := chi_div_three (q := q) (n := 21) (by omega) (by decide)
  have h2 : jacobiSym 2 (3 * q) = -1 := sym_two (by omega)
  have c16 : jacobiSym (16 : ℤ) (3 * q) = 1 := by
    rw [show (16 : ℤ) = 2 * 2 * (2 * 2) by norm_num, jacobiSym.mul_left, jacobiSym.mul_left, h2]
    norm_num
  have c20 : jacobiSym (20 : ℤ) (3 * q) = jacobiSym 5 (3 * q) := by
    rw [show (20 : ℤ) = 2 * (2 * 5) by norm_num, jacobiSym.mul_left, jacobiSym.mul_left, h2]
    ring
  have c22 : jacobiSym (22 : ℤ) (3 * q) = -jacobiSym 11 (3 * q) := by
    simpa [χ] using sym_double (k := 3 * q) (i := 11) (by omega)
  change S (3 * q) 15 = S (3 * q) 14 + jacobiSym (15 : ℤ) (3 * q) at s15
  change S (3 * q) 16 = S (3 * q) 15 + jacobiSym (16 : ℤ) (3 * q) at s16
  change S (3 * q) 17 = S (3 * q) 16 + jacobiSym (17 : ℤ) (3 * q) at s17
  change S (3 * q) 18 = S (3 * q) 17 + jacobiSym (18 : ℤ) (3 * q) at s18
  change S (3 * q) 19 = S (3 * q) 18 + jacobiSym (19 : ℤ) (3 * q) at s19
  change S (3 * q) 20 = S (3 * q) 19 + jacobiSym (20 : ℤ) (3 * q) at s20
  change S (3 * q) 21 = S (3 * q) 20 + jacobiSym (21 : ℤ) (3 * q) at s21
  change S (3 * q) 22 = S (3 * q) 21 + jacobiSym (22 : ℤ) (3 * q) at s22
  omega

private lemma sum_near_ext {q : ℕ} (hq : q % 8 = 7) (hb : 55 < q) (hc : q % 3 = 1) :
    S (3 * q) (q / 2 - 6) = -jacobiSym 5 (3 * q) - jacobiSym 11 (3 * q) ∧
    S (3 * q) (q / 2 - 9) = -2 * jacobiSym 5 (3 * q) - jacobiSym 11 (3 * q) - jacobiSym 17 (3 * q) := by
  have hz := third_half_zero hq
  have he0 := theory_center (a := q / 2) (t := 1) hq (by omega)
  have he1 := theory_center (a := q / 2 - 1) (t := 3) hq (by omega)
  have he2 := theory_center (a := q / 2 - 2) (t := 5) hq (by omega)
  have he3 := theory_center (a := q / 2 - 3) (t := 7) hq (by omega)
  have he4 := theory_center (a := q / 2 - 4) (t := 9) hq (by omega)
  have he5 := theory_center (a := q / 2 - 5) (t := 11) hq (by omega)
  have he6 := theory_center (a := q / 2 - 6) (t := 13) hq (by omega)
  have he7 := theory_center (a := q / 2 - 7) (t := 15) hq (by omega)
  have he8 := theory_center (a := q / 2 - 8) (t := 17) hq (by omega)
  have h9 : jacobiSym 9 q = 1 := by
    rw [show (9 : ℤ) = 3 * 3 by norm_num, jacobiSym.mul_left, theory_J3q hq hc]
    norm_num
  have h5 : jacobiSym 5 (3 * q) = -jacobiSym 5 q := chi_mod3_two (q := q) (n := 5) (by omega) (by decide)
  have h11 : jacobiSym 11 (3 * q) = -jacobiSym 11 q := chi_mod3_two (q := q) (n := 11) (by omega) (by decide)
  have h17 : jacobiSym 17 (3 * q) = -jacobiSym 17 q := chi_mod3_two (q := q) (n := 17) (by omega) (by decide)
  have h15 : jacobiSym 15 q = jacobiSym 5 (3 * q) := by
    rw [show (15 : ℤ) = 3 * 5 by norm_num, jacobiSym.mul_left, theory_J3q hq hc, h5]
    ring
  rw [theory_J3, if_pos (by omega), zero_mul] at he0
  rw [theory_J3, if_neg (by omega), if_pos (by omega), one_mul] at he1
  rw [theory_J3, if_neg (by omega), if_neg (by omega), neg_one_mul] at he2
  rw [theory_J3, if_pos (by omega), zero_mul] at he3
  rw [theory_J3, if_neg (by omega), if_pos (by omega), one_mul] at he4
  rw [theory_J3, if_neg (by omega), if_neg (by omega), neg_one_mul] at he5
  rw [theory_J3, if_pos (by omega), zero_mul] at he6
  rw [theory_J3, if_neg (by omega), if_pos (by omega), one_mul] at he7
  rw [theory_J3, if_neg (by omega), if_neg (by omega), neg_one_mul] at he8
  simp only [Nat.cast_ofNat, theory_J3q hq hc, h9, h15] at he1 he2 he4 he5 he7 he8
  have d0 := theory_drop q (q / 2) (by omega)
  have d1 := theory_drop q (q / 2 - 1) (by omega)
  have d2 := theory_drop q (q / 2 - 2) (by omega)
  have d3 := theory_drop q (q / 2 - 3) (by omega)
  have d4 := theory_drop q (q / 2 - 4) (by omega)
  have d5 := theory_drop q (q / 2 - 5) (by omega)
  have d6 := theory_drop q (q / 2 - 6) (by omega)
  have d7 := theory_drop q (q / 2 - 7) (by omega)
  have d8 := theory_drop q (q / 2 - 8) (by omega)
  simp only [Nat.sub_sub, Nat.reduceAdd] at d1 d2 d3 d4 d5 d6 d7 d8
  change S (3 * q) (q / 2) = S (3 * q) (q / 2 - 1) + _ at d0
  change S (3 * q) (q / 2 - 1) = S (3 * q) (q / 2 - 2) + _ at d1
  change S (3 * q) (q / 2 - 2) = S (3 * q) (q / 2 - 3) + _ at d2
  change S (3 * q) (q / 2 - 3) = S (3 * q) (q / 2 - 4) + _ at d3
  change S (3 * q) (q / 2 - 4) = S (3 * q) (q / 2 - 5) + _ at d4
  change S (3 * q) (q / 2 - 5) = S (3 * q) (q / 2 - 6) + _ at d5
  change S (3 * q) (q / 2 - 6) = S (3 * q) (q / 2 - 7) + _ at d6
  change S (3 * q) (q / 2 - 7) = S (3 * q) (q / 2 - 8) + _ at d7
  change S (3 * q) (q / 2 - 8) = S (3 * q) (q / 2 - 9) + _ at d8
  constructor <;> omega

private lemma dvd_eleven_of_zero {q : ℕ} (hq : q % 8 = 7) (hz : jacobiSym 11 (3 * q) = 0) :
    11 ∣ q := by
  by_contra h11
  have hr := jacobiSym.quadratic_reciprocity_one_mod_four'
    (by decide : Odd 11) (show (3 * q) % 4 = 1 by omega)
  rw [jacobiSym.mod_left (↑(3 * q) : ℤ) 11] at hr
  rw [show (↑(3 * q) : ℤ) % (↑(11 : ℕ) : ℤ) = ↑((3 * q) % 11) by omega] at hr
  rw [show (11 : ℤ) = ↑(11 : ℕ) by rfl, hr] at hz
  have hlt : q % 11 < 11 := by omega
  have hne : q % 11 ≠ 0 := fun h0 => h11 (Nat.dvd_of_mod_eq_zero h0)
  generalize ht : q % 11 = t at *
  rw [show (3 * q) % 11 = (3 * t) % 11 by omega] at hz
  interval_cases t <;> first | exact absurd rfl hne | norm_num at hz

private def jacAux : Nat → Nat → Nat → Int → Int
  | 0, _, _, _ => 2
  | fuel + 1, a, n, acc =>
    let r := a % n
    if r == 0 then
      if n == 1 then acc else 0
    else if r == 1 then
      acc
    else if r % 2 == 0 then
      jacAux fuel (r / 2) n (if n % 8 == 3 || n % 8 == 5 then -acc else acc)
    else
      jacAux fuel n r (if r % 4 == 3 && n % 4 == 3 then -acc else acc)

private lemma sym_at_two_odd {n : ℕ} (hn : Odd n) :
    jacobiSym 2 n = if n % 8 = 3 ∨ n % 8 = 5 then -1 else 1 := by
  rw [jacobiSym.at_two hn, ZMod.χ₈_nat_eq_if_mod_eight, Nat.odd_iff.mp hn]
  have hodd : n % 8 % 2 = 1 := by rcases hn with ⟨t, rfl⟩; omega
  have hlt : n % 8 < 8 := by omega
  generalize hm : n % 8 = m at *
  interval_cases m <;> first | (norm_num at hodd; done) | norm_num

private lemma neg_one_pow_qr {r n : ℕ} (hr : Odd r) (hn : Odd n) :
    ((-1 : ℤ) ^ (r / 2 * (n / 2))) = if r % 4 = 3 ∧ n % 4 = 3 then -1 else 1 := by
  by_cases h : r % 4 = 3 ∧ n % 4 = 3
  · rw [if_pos h]
    have h1 : Odd (r / 2) := Nat.odd_iff.mpr (by omega)
    have h2 : Odd (n / 2) := Nat.odd_iff.mpr (by omega)
    exact (h1.mul h2).neg_one_pow
  · rw [if_neg h]
    have hr' : r % 4 = 1 ∨ r % 4 = 3 := by rcases hr with ⟨t, rfl⟩; omega
    have hn' : n % 4 = 1 ∨ n % 4 = 3 := by rcases hn with ⟨t, rfl⟩; omega
    have hev : Even (r / 2 * (n / 2)) := by
      rcases hr' with hr1 | hr3
      · exact (Nat.even_iff.mpr (by omega)).mul_right _
      · rcases hn' with hn1 | hn3
        · exact (Nat.even_iff.mpr (by omega)).mul_left _
        · exact absurd ⟨hr3, hn3⟩ h
    exact hev.neg_one_pow

private lemma jacAux_sound : ∀ fuel a n acc,
    Odd n → (acc = 1 ∨ acc = -1) → jacAux fuel a n acc ≠ 2 →
    jacAux fuel a n acc = acc * jacobiSym (a : ℤ) n
  | 0, _, _, _, _, _, hne => absurd rfl hne
  | fuel + 1, a, n, acc, hn, hacc, hne => by
    have hmod : jacobiSym (a : ℤ) n = jacobiSym (↑(a % n) : ℤ) n := by
      rw [jacobiSym.mod_left (a : ℤ) n, ← Int.natCast_emod]
    rw [hmod]
    unfold jacAux at hne ⊢
    dsimp only at hne ⊢
    set r := a % n
    by_cases hr0 : r = 0
    · simp only [hr0, beq_self_eq_true, ↓reduceIte, Nat.cast_zero] at hne ⊢
      by_cases hn1 : n = 1
      · simp [hn1]
      · have hnz : NeZero n := ⟨by rcases hn with ⟨t, rfl⟩; omega⟩
        have hz : jacobiSym 0 n = 0 := by
          apply jacobiSym.eq_zero_iff_not_coprime.mpr
          simp
          omega
        simp [hn1, hz]
    · simp only [beq_iff_eq, hr0, ↓reduceIte] at hne ⊢
      by_cases hr1 : r = 1
      · simp [hr1]
      · simp only [hr1, ↓reduceIte] at hne ⊢
        by_cases hre : r % 2 = 0
        · simp only [hre, ↓reduceIte] at hne ⊢
          set acc' := if n % 8 == 3 || n % 8 == 5 then -acc else acc
          have hacc' : acc' = 1 ∨ acc' = -1 := by
            dsimp [acc']
            split_ifs <;> rcases hacc with rfl | rfl <;> simp
          have ih := jacAux_sound fuel (r / 2) n acc' hn hacc' hne
          rw [ih]
          have hrmul : (r : ℤ) = 2 * (↑(r / 2) : ℤ) := by omega
          rw [hrmul, jacobiSym.mul_left, sym_at_two_odd hn]
          have hrel : acc' = acc * (if n % 8 = 3 ∨ n % 8 = 5 then -1 else 1) := by
            dsimp [acc']
            by_cases hc : n % 8 = 3 ∨ n % 8 = 5
            · rcases hc with h3 | h5
              · simp [h3]
              · simp [h5]
            · have h3 : n % 8 ≠ 3 := fun h => hc (Or.inl h)
              have h5 : n % 8 ≠ 5 := fun h => hc (Or.inr h)
              simp [h3, h5]
          rw [hrel]
          ring
        · simp only [hre, ↓reduceIte] at hne ⊢
          have hro : Odd r := Nat.odd_iff.mpr (by omega)
          set acc' := if r % 4 == 3 && n % 4 == 3 then -acc else acc
          have hacc' : acc' = 1 ∨ acc' = -1 := by
            dsimp [acc']
            split_ifs <;> rcases hacc with rfl | rfl <;> simp
          have ih := jacAux_sound fuel n r acc' hro hacc' hne
          rw [ih, jacobiSym.quadratic_reciprocity hro hn, neg_one_pow_qr hro hn]
          have hrel : acc' = acc * (if r % 4 = 3 ∧ n % 4 = 3 then -1 else 1) := by
            dsimp [acc']
            by_cases hc : r % 4 = 3 ∧ n % 4 = 3
            · simp [hc.1, hc.2]
            · simp only [Bool.and_eq_true, beq_iff_eq, hc, ↓reduceIte, mul_one]
          rw [hrel]
          ring

private def sumTree (k : Nat) : Nat → Nat → Nat → Option Int
  | _, _, 0 => some 0
  | 0, _, _ => none
  | d + 1, i, len =>
    if len == 1 then
      let v := jacAux 40 i k 1
      if v == 2 then none else some v
    else
      let half := len / 2
      match sumTree k d i half, sumTree k d (i + half) (len - half) with
      | some s1, some s2 => some (s1 + s2)
      | _, _ => none

private lemma sumTree_sound (k : Nat) (hk : Odd k) : ∀ d i len s,
    sumTree k d i len = some s →
    s = ∑ m ∈ Ico i (i + len), jacobiSym (m : ℤ) k
  | _, i, 0, s, h => by
    simp only [sumTree, Option.some.injEq] at h
    subst h
    simp
  | 0, _, _ + 1, _, h => by simp [sumTree] at h
  | d + 1, i, len + 1, s, h => by
    unfold sumTree at h
    dsimp only at h
    by_cases h1 : len + 1 = 1
    · simp only [h1, beq_self_eq_true, ↓reduceIte] at h ⊢
      by_cases hv : jacAux 40 i k 1 = 2
      · simp [hv] at h
      · simp only [beq_iff_eq, hv, ↓reduceIte, Option.some.injEq] at h
        have hval := jacAux_sound 40 i k 1 hk (Or.inl rfl) hv
        rw [one_mul] at hval
        rw [← h, hval]
        have hset : Ico i (i + 1) = {i} := by
          ext m
          simp only [mem_Ico, mem_singleton]
          omega
        rw [hset, sum_singleton]
    · simp only [beq_iff_eq, h1, ↓reduceIte] at h
      set half := (len + 1) / 2
      cases hs1 : sumTree k d i half with
      | none => simp [hs1] at h
      | some s1 =>
        cases hs2 : sumTree k d (i + half) (len + 1 - half) with
        | none => simp [hs1, hs2] at h
        | some s2 =>
          simp only [hs1, hs2, Option.some.injEq] at h
          have e1 := sumTree_sound k hk d i half s1 hs1
          have e2 := sumTree_sound k hk d (i + half) (len + 1 - half) s2 hs2
          have hu : Ico i (i + (len + 1)) =
              Ico i (i + half) ∪ Ico (i + half) (i + half + (len + 1 - half)) := by
            ext m
            simp only [mem_Ico, mem_union]
            omega
          have hd : Disjoint (Ico i (i + half))
              (Ico (i + half) (i + half + (len + 1 - half))) := by
            rw [disjoint_left]
            intro m hm1 hm2
            have := (mem_Ico.mp hm1).2
            have := (mem_Ico.mp hm2).1
            omega
          rw [hu, sum_union hd, ← e1, ← e2, ← h]

private def sumIcoNeg (k len i : Nat) : Bool :=
  match sumTree k 15 i len with
  | none => false
  | some s => decide (s < 0)

private lemma sumIcoNeg_sound (k : Nat) (hk : Odd k) (len i : Nat)
    (h : sumIcoNeg k len i = true) :
    ∑ m ∈ Ico i (i + len), jacobiSym (m : ℤ) k < 0 := by
  unfold sumIcoNeg at h
  cases hs : sumTree k 15 i len with
  | none => simp [hs] at h
  | some s =>
    simp only [hs, decide_eq_true_eq] at h
    rw [← sumTree_sound k hk 15 i len s hs]
    exact h

private def sumIcoPos (k len i : Nat) : Bool :=
  match sumTree k 15 i len with
  | none => false
  | some s => decide (0 < s)

private lemma sumIcoPos_sound (k : Nat) (hk : Odd k) (len i : Nat)
    (h : sumIcoPos k len i = true) :
    0 < ∑ m ∈ Ico i (i + len), jacobiSym (m : ℤ) k := by
  unfold sumIcoPos at h
  cases hs : sumTree k 15 i len with
  | none => simp [hs] at h
  | some s =>
    simp only [hs, decide_eq_true_eq] at h
    rw [← sumTree_sound k hk 15 i len s hs]
    exact h

private def rAt : Nat → Nat
  | 0 => 31
  | 1 => 55
  | 2 => 175
  | 3 => 199
  | 4 => 271
  | 5 => 391
  | 6 => 439
  | 7 => 535
  | 8 => 559
  | _ => 775

private def qOfIdx (idx : Nat) : Nat :=
  840 * (idx / 10) + rAt (idx % 10)

private def passesFilter (q : Nat) : Bool :=
  let k := 3 * q
  let c5 := jacAux 40 5 k 1
  let c7 := jacAux 40 7 k 1
  let c11 := jacAux 40 11 k 1
  let c13 := jacAux 40 13 k 1
  let c17 := jacAux 40 17 k 1
  let c19 := jacAux 40 19 k 1
  if c5 == 2 || c7 == 2 || c11 == 2 || c13 == 2 || c17 == 2 || c19 == 2 then
    true
  else
    decide (0 ≤ c7 + c11) &&
    decide (0 ≤ c11 + c13) &&
    decide (0 ≤ 1 + c5 + c13 + c17 + c19) &&
    decide (0 ≤ -c5 - c11) &&
    decide (0 ≤ -2 * c5 - c11 - c17)

private lemma passesFilter_of_bounds {q : ℕ} (hq : q % 8 = 7)
    (h11 : 0 ≤ jacobiSym 7 (3 * q) + jacobiSym 11 (3 * q))
    (h14 : 0 ≤ jacobiSym 11 (3 * q) + jacobiSym 13 (3 * q))
    (h22 : 0 ≤ 1 + jacobiSym 5 (3 * q) + jacobiSym 13 (3 * q) +
      jacobiSym 17 (3 * q) + jacobiSym 19 (3 * q))
    (hn6 : 0 ≤ -jacobiSym 5 (3 * q) - jacobiSym 11 (3 * q))
    (hn9 : 0 ≤ -2 * jacobiSym 5 (3 * q) - jacobiSym 11 (3 * q) - jacobiSym 17 (3 * q)) :
    passesFilter q = true := by
  have hk : Odd (3 * q) := Nat.odd_iff.mpr (by omega)
  unfold passesFilter
  dsimp only
  by_cases h2 : jacAux 40 5 (3 * q) 1 = 2 ∨ jacAux 40 7 (3 * q) 1 = 2 ∨
      jacAux 40 11 (3 * q) 1 = 2 ∨ jacAux 40 13 (3 * q) 1 = 2 ∨
      jacAux 40 17 (3 * q) 1 = 2 ∨ jacAux 40 19 (3 * q) 1 = 2
  · rcases h2 with h | h | h | h | h | h <;> simp [h]
  · push Not at h2
    obtain ⟨n5, n7, n11, n13, n17, n19⟩ := h2
    have e5 := jacAux_sound 40 5 (3 * q) 1 hk (Or.inl rfl) n5
    have e7 := jacAux_sound 40 7 (3 * q) 1 hk (Or.inl rfl) n7
    have e11 := jacAux_sound 40 11 (3 * q) 1 hk (Or.inl rfl) n11
    have e13 := jacAux_sound 40 13 (3 * q) 1 hk (Or.inl rfl) n13
    have e17 := jacAux_sound 40 17 (3 * q) 1 hk (Or.inl rfl) n17
    have e19 := jacAux_sound 40 19 (3 * q) 1 hk (Or.inl rfl) n19
    simp only [one_mul, Nat.cast_ofNat] at e5 e7 e11 e13 e17 e19
    have hcond : (jacAux 40 5 (3 * q) 1 == 2 || jacAux 40 7 (3 * q) 1 == 2 ||
        jacAux 40 11 (3 * q) 1 == 2 || jacAux 40 13 (3 * q) 1 == 2 ||
        jacAux 40 17 (3 * q) 1 == 2 || jacAux 40 19 (3 * q) 1 == 2) = false := by
      simp [n5, n7, n11, n13, n17, n19]
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      e5, e7, e11, e13, e17, e19]
    exact ⟨⟨⟨⟨h11, h14⟩, h22⟩, hn6⟩, hn9⟩

private def checkWitness (q w : Nat) : Bool :=
  let m := w % 3
  let v := w / 3
  if m == 0 then
    decide (2 ≤ v) && decide (q % (v * v) = 0)
  else if m == 1 then
    decide (1 ≤ v) && decide (v ≤ q / 2) && sumIcoNeg (3 * q) v 1
  else
    decide (1 ≤ v) && decide (v < q / 2) && sumIcoPos (3 * q) v (q / 2 + 1 - v)

private lemma checkWitness_sound {q w : ℕ} (hq : q % 8 = 7) (hsf : Squarefree (3 * q))
    (hw : checkWitness q w = true) :
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ q / 2 ∧ ∑ i ∈ Icc 1 u, jacobiSym (i : ℤ) (3 * q) < 0 := by
  have hk : Odd (3 * q) := Nat.odd_iff.mpr (by omega)
  unfold checkWitness at hw
  dsimp only at hw
  by_cases h0 : w % 3 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hw
    have hdvd : (w / 3) * (w / 3) ∣ 3 * q := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hw.2) 3
    have hu : IsUnit (w / 3) := hsf (w / 3) hdvd
    rw [Nat.isUnit_iff] at hu
    omega
  · simp only [beq_iff_eq, h0, ↓reduceIte] at hw
    by_cases h1 : w % 3 = 1
    · simp only [h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hw
      have hneg := sumIcoNeg_sound (3 * q) hk (w / 3) 1 hw.2
      have hset : Ico 1 (1 + w / 3) = Icc 1 (w / 3) := by
        ext m
        simp only [mem_Ico, mem_Icc]
        omega
      rw [hset] at hneg
      exact ⟨w / 3, hw.1.1, hw.1.2, hneg⟩
    · simp only [h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hw
      have hpos := sumIcoPos_sound (3 * q) hk (w / 3) (q / 2 + 1 - w / 3) hw.2
      rw [show q / 2 + 1 - w / 3 + w / 3 = q / 2 + 1 by omega] at hpos
      have hu : Icc 1 (q / 2) = Icc 1 (q / 2 - w / 3) ∪ Ico (q / 2 + 1 - w / 3) (q / 2 + 1) := by
        ext m
        simp only [mem_Icc, mem_Ico, mem_union]
        omega
      have hd : Disjoint (Icc 1 (q / 2 - w / 3)) (Ico (q / 2 + 1 - w / 3) (q / 2 + 1)) := by
        rw [disjoint_left]
        intro m hm1 hm2
        have := (mem_Icc.mp hm1).2
        have := (mem_Ico.mp hm2).1
        omega
      have hzero := third_half_zero hq
      unfold S χ at hzero
      rw [hu, sum_union hd] at hzero
      exact ⟨q / 2 - w / 3, by omega, by omega, by omega⟩

private def checkRange : Nat → Nat → List Nat → Bool
  | _, 0, _ => true
  | idx, n + 1, ws =>
    let q := qOfIdx idx
    if passesFilter q then
      match ws with
      | [] => false
      | w :: ws' => checkWitness q w && checkRange (idx + 1) n ws'
    else
      checkRange (idx + 1) n ws

private lemma checkRange_sound : ∀ idx n ws,
    checkRange idx n ws = true →
    ∀ i, idx ≤ i → i < idx + n → passesFilter (qOfIdx i) = true →
      ∃ w, checkWitness (qOfIdx i) w = true
  | _, 0, _, _, _, hi1, hi2, _ => by omega
  | idx, n + 1, ws, h, i, hi1, hi2, hf => by
    unfold checkRange at h
    dsimp only at h
    by_cases hpf : passesFilter (qOfIdx idx) = true
    · rw [if_pos hpf] at h
      cases ws with
      | nil => simp at h
      | cons w ws' =>
        simp only [Bool.and_eq_true] at h
        by_cases heq : i = idx
        · subst heq
          exact ⟨w, h.1⟩
        · exact checkRange_sound (idx + 1) n ws' h.2 i (by omega) (by omega) hf
    · rw [if_neg hpf] at h
      by_cases heq : i = idx
      · subst heq
        exact absurd hf hpf
      · exact checkRange_sound (idx + 1) n ws h i (by omega) (by omega) hf

private def chunk_0 : PLift (checkRange 2 180
  [103, 61, 112, 70, 427, 319, 15, 904, 53, 103, 21, 103, 103, 103, 184, 679, 97, 94, 1330,
   39, 101, 130, 58, 265, 89, 33, 187, 112, 107, 130, 58, 106, 260, 61, 94, 94, 51, 80, 220,
   15, 53, 130, 97, 175, 15, 57, 202, 103, 88, 1372, 115, 130, 188, 107, 112, 103, 202, 328,
   53, 58, 53, 103, 103, 15] = true) :=
  ⟨by decide +kernel⟩
private def chunk_1 : PLift (checkRange 182 180
  [152, 97, 53, 51, 175, 58, 94, 69, 175, 184, 15, 94, 80, 175, 814, 130, 107, 133, 53, 57,
   1214, 139, 238, 112, 71, 112, 70, 112, 143, 74, 33, 112, 107, 472, 80, 98, 94, 94, 80,
   87, 238, 15, 103, 98, 98, 139, 175, 97, 53, 80, 106, 256, 98, 112, 94, 69, 61, 94, 71,
   93] = true) :=
  ⟨by decide +kernel⟩
private def chunk_2 : PLift (checkRange 362 180
  [130, 112, 15, 188, 349, 103, 98, 200, 175, 139, 70, 39, 98, 70, 103, 58, 15, 139, 83,
   139, 130, 15, 143, 94, 175, 71, 97, 115, 130, 256, 358, 98, 71, 139, 319, 58, 112, 112,
   292, 103, 53, 53, 53, 98, 97, 97, 111, 607, 103, 89, 61, 80, 4036, 3473, 106, 112, 2438,
   229, 139] = true) :=
  ⟨by decide +kernel⟩
private def chunk_3 : PLift (checkRange 542 180
  [1372, 418, 112, 87, 94, 634, 33, 80, 53, 130, 94, 103, 250, 139, 79, 697, 80, 58, 103,
   53, 70, 238, 103, 115, 94, 123, 130, 106, 79, 93, 33, 98, 134, 130, 134, 331, 79, 139,
   53, 115, 83, 130, 97, 15, 112, 92, 139, 112, 15, 129, 51, 61, 247, 427, 184, 70, 103, 15,
   125, 175] = true) :=
  ⟨by decide +kernel⟩
private def chunk_4 : PLift (checkRange 722 180
  [80, 71, 130, 70, 97, 184, 250, 881, 103, 110, 53, 175, 71, 103, 115, 15, 61, 80, 112,
   103, 80, 166, 61, 223, 94, 97, 15, 247, 130, 33, 98, 188, 103, 112, 141, 115, 53, 103,
   15, 1867, 58, 89, 92, 112, 98, 130, 139, 57, 143, 103, 83, 15, 125, 175, 58, 103, 53, 94,
   238, 155, 98, 111, 94] = true) :=
  ⟨by decide +kernel⟩
private def chunk_5 : PLift (checkRange 902 180
  [94, 70, 139, 202, 179, 53, 94, 80, 97, 115, 53, 106, 223, 130, 80, 112, 98, 103, 112, 70,
   115, 15, 139, 53, 70, 89, 58, 103, 103, 83, 130, 319, 79, 89, 556, 202, 53, 70, 169, 134,
   89, 112, 115, 139, 125, 159, 53, 106, 112, 130, 15, 106, 98, 125, 112, 205, 103, 130,
   328] = true) :=
  ⟨by decide +kernel⟩
private def chunk_6 : PLift (checkRange 1082 180
  [98, 170, 103, 115, 142, 58, 98, 112, 123, 83, 112, 53, 61, 130, 106, 39, 346, 247, 256,
   98, 115, 265, 53, 115, 184, 65, 94, 103, 130, 80, 475, 139, 112, 125, 98, 53, 71, 79,
   103, 115, 74, 238, 80, 103, 80, 166, 129, 112, 94, 103, 112, 175, 139, 15, 70, 80, 98,
   115, 142, 130, 133, 184, 103, 69, 103, 112, 436] = true) :=
  ⟨by decide +kernel⟩
private def chunk_7 : PLift (checkRange 1262 180
  [65, 112, 139, 175, 103, 177, 110, 89, 184, 184, 260, 53, 499, 112, 107, 925, 112, 70, 71,
   94, 247, 805, 98, 80, 94, 182, 130, 103, 51, 79, 94, 58, 15, 89, 70, 130, 103, 183, 112,
   247, 103, 472, 475, 53, 175, 115, 110, 53, 115, 97, 15, 319, 112, 94, 130, 130, 15, 53,
   94, 106, 70] = true) :=
  ⟨by decide +kernel⟩
private def chunk_8 : PLift (checkRange 1442 180
  [202, 1075, 141, 70, 80, 112, 115, 61, 130, 53, 134, 97, 418, 134, 229, 71, 256, 33, 175,
   80, 2918, 53, 51, 53, 70, 15, 112, 805, 499, 223, 103, 58, 103, 106, 98, 103, 553, 71,
   184, 94, 21, 139, 175, 58, 58, 98, 94, 805, 103, 58, 53, 80, 53, 15, 139, 112, 15, 80,
   130, 175, 79] = true) :=
  ⟨by decide +kernel⟩
private def chunk_9 : PLift (checkRange 1622 180
  [107, 53, 112, 310, 71, 139, 74, 155, 292, 61, 130, 175, 112, 103, 201, 74, 112, 53, 175,
   71, 112, 57, 97, 103, 175, 80, 133, 98, 97, 103, 70, 98, 89, 139, 103, 53, 15, 241, 562,
   80, 112, 598, 130, 139, 166, 112, 110, 80, 130, 103, 103, 2695, 33, 94, 94, 175, 15, 65,
   112, 112, 103, 103] = true) :=
  ⟨by decide +kernel⟩
private def chunk_10 : PLift (checkRange 1802 180
  [89, 70, 130, 98, 715, 166, 142, 724, 61, 103, 98, 115, 159, 142, 83, 202, 70, 53, 213,
   98, 241, 823, 184, 70, 70, 247, 5227, 94, 142, 57, 103, 139, 94, 94, 130, 94, 130, 80,
   202, 51, 184, 187, 83, 53, 92, 53, 103, 115, 80, 319, 115, 112, 112, 823, 202, 53, 15,
   219, 103, 263, 175, 94, 15] = true) :=
  ⟨by decide +kernel⟩
private def chunk_11 : PLift (checkRange 1982 180
  [130, 125, 87, 115, 70, 103, 98, 53, 832, 15, 103, 184, 130, 422, 130, 112, 58, 112, 103,
   250, 70, 97, 238, 229, 58, 71, 53, 80, 58, 15, 80, 15, 139, 112, 15, 112, 547, 39, 133,
   71, 98, 139, 70, 616, 103, 58, 112, 97, 139, 142, 1228, 130, 89, 115, 115, 112, 61, 146,
   53, 736, 15, 130] = true) :=
  ⟨by decide +kernel⟩
private def chunk_12 : PLift (checkRange 2162 180
  [139, 130, 15, 106, 202, 175, 112, 94, 107, 106, 58, 115, 70, 134, 53, 80, 92, 106, 53,
   70, 103, 313, 97, 643, 39, 103, 202, 283, 94, 170, 53, 53, 103, 97, 70, 98, 130, 134, 93,
   177, 103, 53, 823, 169, 125, 58, 53, 58, 237, 130, 53, 94, 15, 80, 33, 139, 454, 130] = true) :=
  ⟨by decide +kernel⟩
private def chunk_13 : PLift (checkRange 2342 172
  [94, 89, 89, 169, 112, 80, 15, 94, 53, 112, 175, 319, 112, 103, 70, 71, 15, 103, 65, 53,
   89, 256, 58, 106, 80, 112, 74, 15, 71, 202, 286, 106, 139, 112, 183, 53, 13747, 98, 97,
   103, 133, 61, 143, 69, 112, 94, 130, 80, 139, 124, 184, 70, 106, 94, 134] = true) :=
  ⟨by decide +kernel⟩
private def chunk_14 : PLift (checkRange 2514 154
  [103, 103, 110, 179, 71, 97, 53, 53, 74, 70, 106, 94, 103, 249, 112, 188, 53, 112, 499,
   220, 355, 70, 15, 166, 98, 53, 53, 98, 643, 115, 94, 53, 130, 220, 70, 112, 223, 15, 98,
   71, 355, 184, 112, 15, 328, 112, 71, 94, 80, 103, 112, 71, 61, 187, 58] = true) :=
  ⟨by decide +kernel⟩
private def chunk_15 : PLift (checkRange 2668 131
  [14273, 115, 33, 175, 232, 98, 188, 106, 202, 103, 223, 70, 409, 97, 15, 80, 139, 71, 187,
   15, 103, 80, 112, 220, 103, 70, 70, 319, 94, 71, 139, 130, 103, 69, 103, 610, 70, 175,
   103, 103, 94, 139, 58, 97, 53, 112] = true) :=
  ⟨by decide +kernel⟩
private def chunk_16 : PLift (checkRange 2799 180
  [142, 80, 112, 33, 80, 53, 98, 70, 103, 215, 70, 283, 328, 97, 103, 98, 98, 125, 80, 97,
   115, 112, 112, 53, 295, 70, 71, 98, 89, 184, 139, 112, 53, 112, 15, 94, 202, 376, 58,
   169, 267, 98, 94, 142, 201, 283, 139, 70, 58, 53, 106, 58, 71, 71, 70, 130, 175, 106, 97,
   187] = true) :=
  ⟨by decide +kernel⟩
private def chunk_17 : PLift (checkRange 2979 135
  [53, 33, 107, 98, 202, 139, 112, 134, 15, 112, 128, 53, 103, 53, 53, 15, 80, 112, 110, 70,
   83, 71, 349, 94, 385, 94, 152, 33, 80, 202, 83, 202, 103, 130, 89, 382, 103, 83, 15, 184,
   97, 97, 94, 115, 125, 53, 139, 328, 94] = true) :=
  ⟨by decide +kernel⟩
private def chunk_18 : PLift (checkRange 3114 12
  [21670, 112, 53] = true) :=
  ⟨by decide +kernel⟩
private def chunk_19 : PLift (checkRange 3126 167
  [683, 53, 247, 71, 115, 142, 6587, 58, 98, 53, 71, 133, 98, 94, 310, 61, 79, 53, 200, 15,
   1039, 94, 53, 103, 106, 247, 53, 3712, 247, 61, 103, 80, 310, 133, 33, 259, 130, 71, 98,
   101, 94, 130, 111, 71, 58, 139, 143, 70, 133, 15, 184, 103, 112, 313, 61, 472, 107] = true) :=
  ⟨by decide +kernel⟩
private def chunk_20 : PLift (checkRange 3293 1
  [24091] = true) :=
  ⟨by decide +kernel⟩
private def chunk_21 : PLift (checkRange 3294 180
  [106, 97, 80, 71, 213, 71, 112, 130, 169, 110, 106, 139, 74, 61, 98, 179, 130, 89, 112,
   328, 103, 53, 80, 130, 175, 130, 92, 112, 98, 94, 112, 15, 97, 80, 70, 83, 98, 112, 184,
   115, 112, 674, 115, 184, 103, 53, 15, 89, 112, 232, 106, 58, 265, 15, 103, 98, 112, 125,
   103, 103, 175, 535, 291] = true) :=
  ⟨by decide +kernel⟩
private def chunk_22 : PLift (checkRange 3474 180
  [98, 53, 124, 125, 219, 112, 134, 103, 166, 679, 70, 112, 130, 97, 70, 69, 89, 202, 94,
   101, 94, 112, 110, 202, 112, 139, 106, 134, 15, 61, 70, 15, 103, 202, 51, 130, 74, 80,
   115, 103, 265, 80, 98, 130, 202, 115, 1732, 98, 112, 15, 178, 139, 112, 94, 53, 184, 80,
   83, 125] = true) :=
  ⟨by decide +kernel⟩
private def chunk_23 : PLift (checkRange 3654 39
  [80, 15, 38, 103, 103, 142, 98, 112, 65, 94, 20762, 112, 98] = true) :=
  ⟨by decide +kernel⟩
private def chunk_24 : PLift (checkRange 3693 180
  [71, 112, 112, 58, 112, 103, 53, 53, 15, 112, 98, 2272, 106, 112, 53, 184, 89, 112, 112,
   15, 188, 61, 103, 58, 499, 263, 103, 175, 112, 112, 303, 472, 97, 3625, 58, 89, 112, 103,
   98, 71, 115, 5273, 103, 97, 79, 58, 1147, 70, 58, 106, 74, 89, 53, 80, 175, 70, 103, 134,
   112, 97, 92, 71] = true) :=
  ⟨by decide +kernel⟩
private def chunk_25 : PLift (checkRange 3873 96
  [80, 94, 97, 58, 21, 553, 58, 130, 1192, 314, 139, 112, 103, 128, 98, 87, 309, 188, 112,
   4931, 39, 319, 98, 15, 61, 53, 175, 571, 139, 58, 80, 70, 112, 130] = true) :=
  ⟨by decide +kernel⟩

private lemma finite_range_witness {q : ℕ} (hb : 55 < q) (hle : q ≤ 333333)
    (hcls : q % 840 ∈ ([31, 55, 175, 199, 271, 391, 439, 535, 559, 775] : List ℕ))
    (hf : passesFilter q = true) :
    ∃ w, checkWitness q w = true := by
  have hex : ∃ j : ℕ, j < 10 ∧ rAt j = q % 840 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcls
    rcases hcls with h | h | h | h | h | h | h | h | h | h
    · exact ⟨0, by omega, by rw [h]; rfl⟩
    · exact ⟨1, by omega, by rw [h]; rfl⟩
    · exact ⟨2, by omega, by rw [h]; rfl⟩
    · exact ⟨3, by omega, by rw [h]; rfl⟩
    · exact ⟨4, by omega, by rw [h]; rfl⟩
    · exact ⟨5, by omega, by rw [h]; rfl⟩
    · exact ⟨6, by omega, by rw [h]; rfl⟩
    · exact ⟨7, by omega, by rw [h]; rfl⟩
    · exact ⟨8, by omega, by rw [h]; rfl⟩
    · exact ⟨9, by omega, by rw [h]; rfl⟩
  obtain ⟨j, hj, hrj⟩ := hex
  set idx := 10 * (q / 840) + j
  have hqeq : qOfIdx idx = q := by
    unfold qOfIdx
    rw [show idx / 10 = q / 840 by omega, show idx % 10 = j by omega, hrj]
    omega
  have hlo : 2 ≤ idx := by
    by_contra hlt
    have : idx = 0 ∨ idx = 1 := by omega
    rcases this with h0 | h1
    · rw [h0] at hqeq
      change 31 = q at hqeq
      omega
    · rw [h1] at hqeq
      change 55 = q at hqeq
      omega
  have hhi : idx < 3969 := by
    by_contra hge
    have hqge : 333415 ≤ q := by
      rw [← hqeq]
      unfold qOfIdx
      have hdiv : 396 ≤ idx / 10 := by omega
      by_cases hgt : 396 < idx / 10
      · have : 0 ≤ rAt (idx % 10) := Nat.zero_le _
        omega
      · have hdeq : idx / 10 = 396 := by omega
        have hrem : idx % 10 = 9 := by omega
        rw [hdeq, hrem]
        decide
    omega
  rw [← hqeq] at hf ⊢
  exact (
  if h0 : idx < 182 then
    checkRange_sound 2 180 _ chunk_0.down idx (by omega) h0 hf
  else
  if h1 : idx < 362 then
    checkRange_sound 182 180 _ chunk_1.down idx (by omega) h1 hf
  else
  if h2 : idx < 542 then
    checkRange_sound 362 180 _ chunk_2.down idx (by omega) h2 hf
  else
  if h3 : idx < 722 then
    checkRange_sound 542 180 _ chunk_3.down idx (by omega) h3 hf
  else
  if h4 : idx < 902 then
    checkRange_sound 722 180 _ chunk_4.down idx (by omega) h4 hf
  else
  if h5 : idx < 1082 then
    checkRange_sound 902 180 _ chunk_5.down idx (by omega) h5 hf
  else
  if h6 : idx < 1262 then
    checkRange_sound 1082 180 _ chunk_6.down idx (by omega) h6 hf
  else
  if h7 : idx < 1442 then
    checkRange_sound 1262 180 _ chunk_7.down idx (by omega) h7 hf
  else
  if h8 : idx < 1622 then
    checkRange_sound 1442 180 _ chunk_8.down idx (by omega) h8 hf
  else
  if h9 : idx < 1802 then
    checkRange_sound 1622 180 _ chunk_9.down idx (by omega) h9 hf
  else
  if h10 : idx < 1982 then
    checkRange_sound 1802 180 _ chunk_10.down idx (by omega) h10 hf
  else
  if h11 : idx < 2162 then
    checkRange_sound 1982 180 _ chunk_11.down idx (by omega) h11 hf
  else
  if h12 : idx < 2342 then
    checkRange_sound 2162 180 _ chunk_12.down idx (by omega) h12 hf
  else
  if h13 : idx < 2514 then
    checkRange_sound 2342 172 _ chunk_13.down idx (by omega) h13 hf
  else
  if h14 : idx < 2668 then
    checkRange_sound 2514 154 _ chunk_14.down idx (by omega) h14 hf
  else
  if h15 : idx < 2799 then
    checkRange_sound 2668 131 _ chunk_15.down idx (by omega) h15 hf
  else
  if h16 : idx < 2979 then
    checkRange_sound 2799 180 _ chunk_16.down idx (by omega) h16 hf
  else
  if h17 : idx < 3114 then
    checkRange_sound 2979 135 _ chunk_17.down idx (by omega) h17 hf
  else
  if h18 : idx < 3126 then
    checkRange_sound 3114 12 _ chunk_18.down idx (by omega) h18 hf
  else
  if h19 : idx < 3293 then
    checkRange_sound 3126 167 _ chunk_19.down idx (by omega) h19 hf
  else
  if h20 : idx < 3294 then
    checkRange_sound 3293 1 _ chunk_20.down idx (by omega) h20 hf
  else
  if h21 : idx < 3474 then
    checkRange_sound 3294 180 _ chunk_21.down idx (by omega) h21 hf
  else
  if h22 : idx < 3654 then
    checkRange_sound 3474 180 _ chunk_22.down idx (by omega) h22 hf
  else
  if h23 : idx < 3693 then
    checkRange_sound 3654 39 _ chunk_23.down idx (by omega) h23 hf
  else
  if h24 : idx < 3873 then
    checkRange_sound 3693 180 _ chunk_24.down idx (by omega) h24 hf
  else
    checkRange_sound 3873 96 _ chunk_25.down idx (by omega) (by omega) hf
  )

private lemma mod5_of_no5 {q : ℕ}
    (hno5 : q % 840 ∈ ([31, 199, 271, 391, 439, 559] : List ℕ)) :
    q % 5 = 1 ∨ q % 5 = 4 := by
  have hm : q % 840 % 5 = q % 5 := Nat.mod_mod_of_dvd q (by decide : 5 ∣ 840)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hno5
  rcases hno5 with h | h | h | h | h | h <;> (rw [h] at hm; omega)

private lemma mod5_of_div5 {q : ℕ}
    (h5 : q % 840 ∈ ([55, 175, 535, 775] : List ℕ)) :
    q % 5 = 0 := by
  have hm : q % 840 % 5 = q % 5 := Nat.mod_mod_of_dvd q (by decide : 5 ∣ 840)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
  rcases h5 with h | h | h | h <;> (rw [h] at hm; omega)

private lemma no5_of_cls {q : ℕ}
    (hcls : q % 840 ∈ ([31, 55, 175, 199, 271, 391, 439, 535, 559, 775] : List ℕ))
    (h5 : q % 840 ∉ ([55, 175, 535, 775] : List ℕ)) :
    q % 840 ∈ ([31, 199, 271, 391, 439, 559] : List ℕ) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcls h5 ⊢
  rcases hcls with h | h | h | h | h | h | h | h | h | h <;> simp [h] at h5 ⊢

/-- The `5 ∣ q` tail of `oeis-a166051.R2.H2.R1.H2` (`k = 3 * q > 1,000,000`),
confined to `u ≤ q / 2` and the four admissible classes mod `840` plus
the character-sum obstructions at `u = 11, 14, 22` and `q / 2 - 6, q / 2 - 9`. -/
def H1 : Prop :=
  ∀ q : ℕ, 333333 < q → Squarefree (3 * q) →
    q % 840 ∈ ([55, 175, 535, 775] : List ℕ) →
    (q % 840 = 175 → 11 ∣ q) →
    jacobiSym 11 (3 * q) ≠ 1 →
    0 ≤ jacobiSym 11 (3 * q) + jacobiSym 13 (3 * q) →
    jacobiSym 11 (3 * q) + jacobiSym 17 (3 * q) ≤ 0 →
    0 ≤ 1 + jacobiSym 13 (3 * q) + jacobiSym 17 (3 * q) + jacobiSym 19 (3 * q) →
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ q / 2 ∧
      ∑ i ∈ Icc 1 u, jacobiSym (i : ℤ) (3 * q) < 0

/-- The `5 ∤ q` tail of `oeis-a166051.R2.H2.R1.H2` (`k = 3 * q > 1,000,000`),
confined to `u ≤ q / 2` and the six admissible classes mod `840` (where
`(5 / (3 * q)) = -1`, `(7 / (3 * q)) = 1`) plus the obstructions at `u = 14, 22`. -/
def H2 : Prop :=
  ∀ q : ℕ, 333333 < q → Squarefree (3 * q) →
    q % 840 ∈ ([31, 199, 271, 391, 439, 559] : List ℕ) →
    0 ≤ jacobiSym 11 (3 * q) + jacobiSym 13 (3 * q) →
    0 ≤ jacobiSym 13 (3 * q) + jacobiSym 17 (3 * q) + jacobiSym 19 (3 * q) →
    ∃ u : ℕ, 1 ≤ u ∧ u ≤ q / 2 ∧
      ∑ i ∈ Icc 1 u, jacobiSym (i : ℤ) (3 * q) < 0

theorem main : H1 → H2 → OMA.R_oeis_a166051_R2_H2_R1.H2 := by
  intro h1 h2 k hk h8 hsf h24
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, k = 3 * q := ⟨k / 3, by omega⟩
  have hq8 : q % 8 = 7 := by omega
  have hqb : 55 < q := by omega
  have hq3 : q % 3 ≠ 0 := by
    intro h3
    have h9 : 3 * 3 ∣ 3 * q := by
      rcases Nat.dvd_of_mod_eq_zero h3 with ⟨m, hm⟩
      exact ⟨m, by omega⟩
    have hu : IsUnit (3 : ℕ) := hsf 3 h9
    rw [Nat.isUnit_iff] at hu
    omega
  by_contra hnone
  have hpos : ∀ t : ℕ, t ≤ q / 2 → 0 ≤ ∑ i ∈ Icc 1 t, jacobiSym (i : ℤ) (3 * q) := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0
      simp
    · by_contra hlt
      exact hnone ⟨t, by omega, by omega, by omega⟩
  have hzero := third_half_zero hq8
  have hnear := theory_near hq8 hqb hq3 hzero hpos
  have hcls := theory_classes hq8 hqb hq3 hzero hpos
  have h11 : 0 ≤ jacobiSym 7 (3 * q) + jacobiSym 11 (3 * q) := by
    have := hpos 11 (by omega)
    have he := sum_eleven hq8
    change S (3 * q) 11 ≥ 0 at this
    omega
  have h14 : 0 ≤ jacobiSym 11 (3 * q) + jacobiSym 13 (3 * q) := by
    have := hpos 14 (by omega)
    have he := sum_fourteen hq8
    change S (3 * q) 14 ≥ 0 at this
    omega
  have h22 : 0 ≤ 1 + jacobiSym 5 (3 * q) + jacobiSym 13 (3 * q) +
      jacobiSym 17 (3 * q) + jacobiSym 19 (3 * q) := by
    have := hpos 22 (by omega)
    have he := sum_twentytwo hq8
    change S (3 * q) 22 ≥ 0 at this
    omega
  have hnext := sum_near_ext hq8 hqb hnear.1
  have hn6 : 0 ≤ -jacobiSym 5 (3 * q) - jacobiSym 11 (3 * q) := by
    have := hpos (q / 2 - 6) (by omega)
    change S (3 * q) (q / 2 - 6) ≥ 0 at this
    omega
  have hn9 : 0 ≤ -2 * jacobiSym 5 (3 * q) - jacobiSym 11 (3 * q) - jacobiSym 17 (3 * q) := by
    have := hpos (q / 2 - 9) (by omega)
    change S (3 * q) (q / 2 - 9) ≥ 0 at this
    omega
  by_cases hle : q ≤ 333333
  · have hpf := passesFilter_of_bounds hq8 h11 h14 h22 hn6 hn9
    obtain ⟨w, hw⟩ := finite_range_witness hqb hle hcls hpf
    obtain ⟨u, hu1, hu2, huneg⟩ := checkWitness_sound hq8 hsf hw
    exact hnone ⟨u, hu1, by omega, huneg⟩
  · have hgt : 333333 < q := by omega
    by_cases h5 : q % 840 ∈ ([55, 175, 535, 775] : List ℕ)
    · have hq5 : q % 5 = 0 := mod5_of_div5 h5
      have hc5 : jacobiSym 5 (3 * q) = 0 := by
        rw [theory_val5 q hq8, if_pos hq5]
      have h175 : q % 840 = 175 → 11 ∣ q := by
        intro h175
        have hq7 : q % 7 = 0 := by
          have hm := Nat.mod_mod_of_dvd q (by decide : 7 ∣ 840)
          rw [h175] at hm
          omega
        have hc7 : jacobiSym 7 (3 * q) = 0 := by
          rw [theory_val7 q hq8, if_pos hq7]
        exact dvd_eleven_of_zero hq8 (by linarith [h11, hn6, hc5, hc7])
      have h11ne : jacobiSym 11 (3 * q) ≠ 1 := by linarith [hn6, hc5]
      have h1117 : jacobiSym 11 (3 * q) + jacobiSym 17 (3 * q) ≤ 0 := by linarith [hn9, hc5]
      have h22' : 0 ≤ 1 + jacobiSym 13 (3 * q) + jacobiSym 17 (3 * q) + jacobiSym 19 (3 * q) := by
        linarith [h22, hc5]
      obtain ⟨u, hu1, hu2, huneg⟩ := h1 q hgt hsf h5 h175 h11ne h14 h1117 h22'
      exact hnone ⟨u, hu1, by omega, huneg⟩
    · have hno5 : q % 840 ∈ ([31, 199, 271, 391, 439, 559] : List ℕ) := no5_of_cls hcls h5
      have hq5 : q % 5 = 1 ∨ q % 5 = 4 := mod5_of_no5 hno5
      have hc5 : jacobiSym 5 (3 * q) = -1 := by
        have hne0 : q % 5 ≠ 0 := by rcases hq5 with h | h <;> omega
        rw [theory_val5 q hq8, if_neg hne0, if_pos hq5]
      have h22' : 0 ≤ jacobiSym 13 (3 * q) + jacobiSym 17 (3 * q) + jacobiSym 19 (3 * q) := by
        linarith [h22, hc5]
      obtain ⟨u, hu1, hu2, huneg⟩ := h2 q hgt hsf hno5 h14 h22'
      exact hnone ⟨u, hu1, by omega, huneg⟩

end OMA.R_oeis_a166051_R2_H2_R1_H2_R1
