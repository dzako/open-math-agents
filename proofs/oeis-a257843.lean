import OMAStatements.S_oeis_a257843
import Mathlib

open OMA.S_oeis_a257843

/-- The equation over `ℕ`. -/
private lemma sol_iff {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    (4 : ℚ) / 89 = 1 / x + 1 / y + 1 / z ↔ 4 * x * y * z = 89 * (y * z + x * z + x * y) := by
  have hx' : (x : ℚ) ≠ 0 := by positivity
  have hy' : (y : ℚ) ≠ 0 := by positivity
  have hz' : (z : ℚ) ≠ 0 := by positivity
  rw [div_add_div _ _ hx' hy', div_add_div _ _ (mul_ne_zero hx' hy') hz',
    div_eq_div_iff (by norm_num) (by positivity)]
  constructor
  · intro h
    have : ((4 * x * y * z : ℕ) : ℚ) = ((89 * (y * z + x * z + x * y) : ℕ) : ℚ) := by
      push_cast; linear_combination h
    exact_mod_cast this
  · intro h
    have : ((4 * x * y * z : ℕ) : ℚ) = ((89 * (y * z + x * z + x * y) : ℕ) : ℚ) := by
      rw [h]
    push_cast at this; linear_combination this

/-- The finite check: for every candidate pair `(x, y)` the forced `z` obeys the claims. -/
private def good (x y : ℕ) : Bool :=
  let d := 4 * x * y - 89 * x - 89 * y
  if 23 ≤ x ∧ x < y ∧ 89 * x + 89 * y < 4 * x * y ∧ (89 * x * y) % d = 0 ∧
      y < 89 * x * y / d then
    decide (89 * x * y / d ≤ 108936 ∧ (x = 23 → 690 ≤ y ∧ (y = 690 → 89 * x * y / d = 61410)))
  else true

private def chk : Bool :=
  (List.range 67).all fun x => (List.range (178 * x / (4 * x - 89) + 1)).all fun y => good x y

private lemma chk_true : chk = true := by decide +kernel

private lemma key {x y z : ℕ} (h : Sol 89 x y z) :
    z ≤ 108936 ∧ 23 ≤ x ∧ (x = 23 → 690 ≤ y ∧ (y = 690 → z = 61410)) := by
  obtain ⟨hx, hxy, hyz, he⟩ := h
  rw [Nat.cast_ofNat, sol_iff hx (by omega) (by omega)] at he
  have hz0 : 0 < z := by omega
  -- bounds on x
  have hx1 : 23 ≤ x := by
    by_contra hc
    have : 4 * x * y * z ≤ 88 * y * z := by
      have : 4 * x ≤ 88 := by omega
      calc 4 * x * y * z = (4 * x) * (y * z) := by ring
        _ ≤ 88 * (y * z) := Nat.mul_le_mul_right _ this
        _ = 88 * y * z := by ring
    nlinarith [Nat.mul_pos (by omega : 0 < y) hz0, Nat.mul_pos hx hz0, Nat.mul_pos hx (by omega : 0 < y)]
  have hx2 : x < 67 := by
    by_contra hc
    have h1 : x * z ≤ y * z := Nat.mul_le_mul_right _ hxy.le
    have h2 : x * y ≤ y * z := by nlinarith
    have : 268 * (y * z) ≤ 4 * x * y * z := by
      have : 268 ≤ 4 * x := by omega
      calc 268 * (y * z) ≤ (4 * x) * (y * z) := Nat.mul_le_mul_right _ this
        _ = 4 * x * y * z := by ring
    nlinarith [Nat.mul_pos (by omega : 0 < y) hz0]
  -- bound on y: (4x - 89) y < 178 x
  have hyb : (4 * x - 89) * y < 178 * x := by
    have e1 : (4 * x - 89) * y * z + 89 * y * z = 4 * x * y * z := by
      have : 4 * x - 89 + 89 = 4 * x := by omega
      calc (4 * x - 89) * y * z + 89 * y * z = (4 * x - 89 + 89) * y * z := by ring
        _ = 4 * x * y * z := by rw [this]
    have : (4 * x - 89) * y * z < 178 * x * z := by
      have : x * y < x * z := Nat.mul_lt_mul_of_pos_left hyz hx
      nlinarith
    by_contra hc
    push_neg at hc
    have := Nat.mul_le_mul_right z hc
    omega
  have hyr : y < 178 * x / (4 * x - 89) + 1 := by
    have : y ≤ 178 * x / (4 * x - 89) :=
      (Nat.le_div_iff_mul_le (by omega)).2 (by rw [Nat.mul_comm]; exact hyb.le)
    omega
  -- z is forced
  set d := 4 * x * y - 89 * x - 89 * y with hd
  have hdz : d * z = 89 * x * y := by
    have h4 : 89 * x + 89 * y ≤ 4 * x * y := by nlinarith
    have : d + 89 * x + 89 * y = 4 * x * y := by omega
    nlinarith
  have hdpos : 0 < d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · rw [h0] at hdz; nlinarith [Nat.mul_pos hx (by omega : 0 < y)]
    · exact h0
  have hzq : 89 * x * y / d = z := by
    rw [← hdz, Nat.mul_div_cancel_left _ hdpos]
  have hg : good x y = true := by
    have := chk_true
    simp only [chk, List.all_eq_true, List.mem_range] at this
    exact this x hx2 y hyr
  have hlt : 89 * x + 89 * y < 4 * x * y := by omega
  have hmod : (89 * x * y) % d = 0 := by rw [← hdz]; simp
  simp only [good, ← hd, hzq] at hg
  rw [if_pos ⟨hx1, hxy, hlt, hmod, hyz⟩] at hg
  simp only [decide_eq_true_eq] at hg
  exact ⟨hg.1, hx1, hg.2⟩

private lemma sol1 : Sol 89 23 690 61410 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

private lemma sol2 : Sol 89 24 306 108936 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a257843.main := by
  have lex : ∀ a b c, Sol 89 a b c → LexLE 23 690 61410 a b c := by
    intro a b c h
    obtain ⟨-, h1, h2⟩ := key h
    unfold LexLE
    rcases Nat.lt_or_ge 23 a with ha | ha
    · exact Or.inl ha
    · have ha' : a = 23 := by omega
      obtain ⟨hb, hc⟩ := h2 ha'
      rcases Nat.lt_or_ge 690 b with hb' | hb'
      · exact Or.inr ⟨ha'.symm, Or.inl hb'⟩
      · have hb'' : b = 690 := by omega
        exact Or.inr ⟨ha'.symm, Or.inr ⟨hb''.symm, (hc hb'').ge⟩⟩
  have mx : ∀ a b c, Sol 89 a b c → c ≤ 108936 := fun a b c h => (key h).1
  exact ⟨⟨sol1, lex⟩, ⟨sol2, mx⟩, ⟨23, 690, 61410, 24, 306, 108936, ⟨sol1, lex⟩, ⟨sol2, mx⟩,
    by decide⟩⟩
