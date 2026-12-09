import OMAReductions.R_oeis_a074636_R1
import Mathlib

/-!
# Proof of oeis-a074636.R1.H1

Verifies for every `1 ≤ n ≤ 300` that `b n k` reaches `0` using
constant-quotient arithmetic progression jumps (`jumpStep`) across a shared DAG
with endpoint-certified `Int.fdiv` invariants (pure `decide +kernel`, zero `native_decide`).
-/

namespace OEIS_A074636_H1

open OMA.S_oeis_a074636

private def step1 (p : ℕ × ℤ) : ℕ × ℤ :=
  (p.1 + 1, p.2 - Int.fdiv (p.1 : ℤ) p.2)

private theorem step1_iter (n : ℕ) : ∀ t, step1^[t] (1, (n : ℤ)) = (t + 1, b n (t + 1))
  | 0 => rfl
  | t + 1 => by
    rw [Function.iterate_succ_apply', step1_iter n t, step1]
    rfl

private def validJump (k : ℕ) (y q : ℤ) (d : ℕ) : Bool :=
  decide (1 ≤ k) && decide (1 ≤ d) &&
    let k1 : ℤ := ((k + d - 1 : ℕ) : ℤ)
    let y1 : ℤ := y - ((d - 1 : ℕ) : ℤ) * q
    if decide (0 < y) then
      decide (0 < y1) &&
      decide (q * y ≤ (k : ℤ)) && decide ((k : ℤ) < (q + 1) * y) &&
      decide (q * y1 ≤ k1) && decide (k1 < (q + 1) * y1)
    else
      decide (y < 0) && decide (y1 < 0) &&
      decide ((q + 1) * y < (k : ℤ)) && decide ((k : ℤ) ≤ q * y) &&
      decide ((q + 1) * y1 < k1) && decide (k1 ≤ q * y1)

private def calcJumpD (k : ℕ) (y q : ℤ) : ℕ :=
  if 0 < y then
    if q = 0 then
      if (k : ℤ) < y then (y - (k : ℤ)).toNat else 1
    else
      let num := (q + 1) * y - (k : ℤ)
      let den := 1 + q * (q + 1)
      let d1 := if 0 < num then ((num - 1) / den + 1).toNat else 1
      let d2 := ((y - 1) / q).toNat
      max 1 (min d1 d2)
  else
    let d1 := ((-y - 1) / (-q)).toNat
    let d2 := ((q * y - (k : ℤ)) / (1 + q * q)).toNat
    max 1 (min d1 d2 + 1)

private def jumpStep (p : ℕ × ℤ) : ℕ × ℤ :=
  let k := p.1
  let y := p.2
  if y = 0 ∨ k = 0 then step1 p
  else
    let q := Int.fdiv (k : ℤ) y
    let d := calcJumpD k y q
    if validJump k y q d then (k + d, y - (d : ℤ) * q)
    else step1 p

private lemma affine_nonneg {a b : ℤ} {d i : ℕ} (hi : i < d)
    (h0 : 0 ≤ a) (h1 : 0 ≤ a + ((d - 1 : ℕ) : ℤ) * b) :
    0 ≤ a + (i : ℤ) * b := by
  rcases d with _ | m
  · omega
  · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | him
    · exact h1
    · cases i with
      | zero => simpa using h0
      | succ j =>
        have hpos : (0 : ℤ) < (m : ℤ) := by omega
        have hcomb : (m : ℤ) * (a + ((j + 1 : ℕ) : ℤ) * b) =
            ((m - (j + 1) : ℕ) : ℤ) * a + ((j + 1 : ℕ) : ℤ) * (a + ((m : ℕ) : ℤ) * b) := by
          push_cast [show j + 1 ≤ m by omega]; ring
        have hp1 : (0 : ℤ) ≤ ((m - (j + 1) : ℕ) : ℤ) := Int.natCast_nonneg _
        have hp2 : (0 : ℤ) ≤ ((j + 1 : ℕ) : ℤ) := Int.natCast_nonneg _
        have ha1 : 0 ≤ ((m - (j + 1) : ℕ) : ℤ) * a := mul_nonneg hp1 h0
        have ha2 : 0 ≤ ((j + 1 : ℕ) : ℤ) * (a + ((m : ℕ) : ℤ) * b) := mul_nonneg hp2 h1
        have hmul : 0 ≤ (m : ℤ) * (a + ((j + 1 : ℕ) : ℤ) * b) := by linarith
        by_contra hlt
        push Not at hlt
        have : (m : ℤ) * (a + ((j + 1 : ℕ) : ℤ) * b) < 0 := mul_neg_of_pos_of_neg hpos hlt
        omega

private lemma nat_div_eq_of_bounds {m d q : ℕ} (hd : 0 < d)
    (hle : q * d ≤ m) (hlt : m < (q + 1) * d) : m / d = q := by
  have hdm := Nat.div_add_mod m d
  have hmlt := Nat.mod_lt m hd
  by_cases h1 : m / d < q
  · have hm1 : (m / d + 1) * d ≤ q * d := Nat.mul_le_mul_right d (by omega)
    have : d * (m / d) + d = (m / d + 1) * d := by ring
    omega
  · by_cases h2 : q < m / d
    · have hm2 : (q + 1) * d ≤ (m / d) * d := Nat.mul_le_mul_right d (by omega)
      have : d * (m / d) = (m / d) * d := Nat.mul_comm _ _
      omega
    · omega

private lemma fdiv_nat_pos {m : ℕ} {b q : ℤ} (hm : 1 ≤ m) (hb : 0 < b)
    (hle : q * b ≤ m) (hlt : (m : ℤ) < (q + 1) * b) :
    Int.fdiv (m : ℤ) b = q := by
  cases m with
  | zero => omega
  | succ m' =>
    have hq0 : 0 ≤ q := by nlinarith
    cases b with
    | negSucc _ => exfalso; simp only [Int.negSucc_eq] at hb; omega
    | ofNat bn =>
      cases bn with
      | zero => exfalso; simp only [Int.ofNat_eq_natCast, Nat.cast_zero] at hb; omega
      | succ bn' =>
        cases q with
        | negSucc _ => exfalso; simp only [Int.negSucc_eq] at hq0; omega
        | ofNat qn =>
          simp only [Int.ofNat_eq_natCast] at hle hlt ⊢
          have hle' : qn * (bn' + 1) ≤ m' + 1 := by exact_mod_cast hle
          have hlt' : m' + 1 < (qn + 1) * (bn' + 1) := by exact_mod_cast hlt
          have hdiv := nat_div_eq_of_bounds (Nat.succ_pos bn') hle' hlt'
          change Int.fdiv (Int.ofNat (m' + 1)) (Int.ofNat (bn' + 1)) = Int.ofNat qn
          rw [← hdiv]
          rfl

private lemma fdiv_nat_neg {m : ℕ} {b q : ℤ} (hm : 1 ≤ m) (hb : b < 0)
    (hlt : (q + 1) * b < m) (hle : (m : ℤ) ≤ q * b) :
    Int.fdiv (m : ℤ) b = q := by
  have hq0 : q < 0 := by nlinarith
  cases b with
  | ofNat _ => exfalso; simp only [Int.ofNat_eq_natCast] at hb; omega
  | negSucc bn =>
    cases m with
    | zero => omega
    | succ m' =>
      cases q with
      | ofNat _ => exfalso; simp only [Int.ofNat_eq_natCast] at hq0; omega
      | negSucc qn =>
        have hlt' : qn * (bn + 1) ≤ m' := by
          have : (Int.negSucc qn + 1) * Int.negSucc bn = ((qn * (bn + 1) : ℕ) : ℤ) := by
            simp only [Int.negSucc_eq]; push_cast; ring
          omega
        have hle' : m' < (qn + 1) * (bn + 1) := by
          have : Int.negSucc qn * Int.negSucc bn = (((qn + 1) * (bn + 1) : ℕ) : ℤ) := by
            simp only [Int.negSucc_eq]; push_cast; ring
          omega
        have hdiv := nat_div_eq_of_bounds (Nat.succ_pos bn) hlt' hle'
        change Int.fdiv (Int.ofNat (m' + 1)) (Int.negSucc bn) = Int.negSucc qn
        rw [← hdiv]
        rfl

private lemma validJump_fdiv_all {k : ℕ} {y q : ℤ} {d : ℕ}
    (hv : validJump k y q d = true) :
    ∀ i < d, Int.fdiv ((k + i : ℕ) : ℤ) (y - (i : ℤ) * q) = q := by
  intro i hi
  simp only [validJump, Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨hk1, hd1⟩, hbranch⟩
  by_cases hy : 0 < y
  · rw [if_pos hy] at hbranch
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbranch
    rcases hbranch with ⟨⟨⟨⟨hy1, hq0⟩, hlt0⟩, hq1⟩, hlt1⟩
    have hyi : 0 < y - (i : ℤ) * q := by
      have h := affine_nonneg (a := y - 1) (b := -q) hi (by omega) (by
        have hcast : ((d - 1 : ℕ) : ℤ) * (-q) = -(((d - 1 : ℕ) : ℤ) * q) := by ring
        omega)
      have hcast : (i : ℤ) * (-q) = -((i : ℤ) * q) := by ring
      omega
    have hle_i : q * (y - (i : ℤ) * q) ≤ ((k + i : ℕ) : ℤ) := by
      have h0 : 0 ≤ (k : ℤ) - q * y := by omega
      have h1 : 0 ≤ ((k : ℤ) - q * y) + ((d - 1 : ℕ) : ℤ) * (1 + q * q) := by
        have hk1c : ((k + d - 1 : ℕ) : ℤ) = (k : ℤ) + ((d - 1 : ℕ) : ℤ) := by
          rw [show k + d - 1 = k + (d - 1) by omega]; push_cast; ring
        have hcast : ((d - 1 : ℕ) : ℤ) * (1 + q * q) = ((d - 1 : ℕ) : ℤ) + q * (((d - 1 : ℕ) : ℤ) * q) := by ring
        linarith
      have h := affine_nonneg hi h0 h1
      have hcast : (i : ℤ) * (1 + q * q) = (i : ℤ) + q * ((i : ℤ) * q) := by ring
      push_cast; linarith
    have hlt_i : ((k + i : ℕ) : ℤ) < (q + 1) * (y - (i : ℤ) * q) := by
      have h0 : 0 ≤ (q + 1) * y - (k : ℤ) - 1 := by omega
      have h1 : 0 ≤ ((q + 1) * y - (k : ℤ) - 1) + ((d - 1 : ℕ) : ℤ) * (-(1 + (q + 1) * q)) := by
        have hk1c : ((k + d - 1 : ℕ) : ℤ) = (k : ℤ) + ((d - 1 : ℕ) : ℤ) := by
          rw [show k + d - 1 = k + (d - 1) by omega]; push_cast; ring
        have hcast : ((d - 1 : ℕ) : ℤ) * (-(1 + (q + 1) * q)) = -((d - 1 : ℕ) : ℤ) - (q + 1) * (((d - 1 : ℕ) : ℤ) * q) := by ring
        linarith
      have h := affine_nonneg hi h0 h1
      have hcast : (i : ℤ) * (-(1 + (q + 1) * q)) = -(i : ℤ) - (q + 1) * ((i : ℤ) * q) := by ring
      push_cast; linarith
    exact fdiv_nat_pos (by omega) hyi hle_i hlt_i
  · rw [if_neg hy] at hbranch
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbranch
    rcases hbranch with ⟨⟨⟨⟨⟨hy0, hy1⟩, hlt0⟩, hle0⟩, hlt1⟩, hle1⟩
    have hyi : y - (i : ℤ) * q < 0 := by
      have h := affine_nonneg (a := -y - 1) (b := q) hi (by omega) (by omega)
      omega
    have hlt_i : (q + 1) * (y - (i : ℤ) * q) < ((k + i : ℕ) : ℤ) := by
      have h0 : 0 ≤ (k : ℤ) - (q + 1) * y - 1 := by omega
      have h1 : 0 ≤ ((k : ℤ) - (q + 1) * y - 1) + ((d - 1 : ℕ) : ℤ) * (1 + (q + 1) * q) := by
        have hk1c : ((k + d - 1 : ℕ) : ℤ) = (k : ℤ) + ((d - 1 : ℕ) : ℤ) := by
          rw [show k + d - 1 = k + (d - 1) by omega]; push_cast; ring
        have hcast : ((d - 1 : ℕ) : ℤ) * (1 + (q + 1) * q) = ((d - 1 : ℕ) : ℤ) + (q + 1) * (((d - 1 : ℕ) : ℤ) * q) := by ring
        linarith
      have h := affine_nonneg hi h0 h1
      have hcast : (i : ℤ) * (1 + (q + 1) * q) = (i : ℤ) + (q + 1) * ((i : ℤ) * q) := by ring
      push_cast; linarith
    have hle_i : ((k + i : ℕ) : ℤ) ≤ q * (y - (i : ℤ) * q) := by
      have h0 : 0 ≤ q * y - (k : ℤ) := by omega
      have h1 : 0 ≤ (q * y - (k : ℤ)) + ((d - 1 : ℕ) : ℤ) * (-(1 + q * q)) := by
        have hk1c : ((k + d - 1 : ℕ) : ℤ) = (k : ℤ) + ((d - 1 : ℕ) : ℤ) := by
          rw [show k + d - 1 = k + (d - 1) by omega]; push_cast; ring
        have hcast : ((d - 1 : ℕ) : ℤ) * (-(1 + q * q)) = -((d - 1 : ℕ) : ℤ) - q * (((d - 1 : ℕ) : ℤ) * q) := by ring
        linarith
      have h := affine_nonneg hi h0 h1
      have hcast : (i : ℤ) * (-(1 + q * q)) = -(i : ℤ) - q * ((i : ℤ) * q) := by ring
      push_cast; linarith
    exact fdiv_nat_neg (by omega) hyi hlt_i hle_i

private theorem validJump_sound {k : ℕ} {y q : ℤ} {d : ℕ}
    (hv : validJump k y q d = true) :
    step1^[d] (k, y) = (k + d, y - (d : ℤ) * q) := by
  have hall := validJump_fdiv_all hv
  have hgen : ∀ m ≤ d, step1^[m] (k, y) = (k + m, y - (m : ℤ) * q) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih (by omega), step1]
      have hf := hall m (by omega)
      rw [hf]
      ext
      · dsimp; omega
      · dsimp; ring
  exact hgen d le_rfl

private theorem jumpStep_sound (p : ℕ × ℤ) : ∃ m : ℕ, jumpStep p = step1^[m] p := by
  rcases p with ⟨k, y⟩
  unfold jumpStep
  by_cases h0 : y = 0 ∨ k = 0
  · rw [if_pos h0]; exact ⟨1, rfl⟩
  · rw [if_neg h0]
    dsimp only
    by_cases hval : validJump k y (Int.fdiv (k : ℤ) y) (calcJumpD k y (Int.fdiv (k : ℤ) y)) = true
    · rw [if_pos hval]
      exact ⟨_, (validJump_sound hval).symm⟩
    · rw [if_neg hval]
      exact ⟨1, rfl⟩

private def stepJumpN : ℕ → (ℕ × ℤ) → (ℕ × ℤ)
  | 0, p => p
  | s + 1, p => stepJumpN s (jumpStep p)

private theorem stepJumpN_sound (s : ℕ) (p : ℕ × ℤ) :
    ∃ m : ℕ, stepJumpN s p = step1^[m] p := by
  induction s generalizing p with
  | zero => exact ⟨0, rfl⟩
  | succ s ih =>
    obtain ⟨m1, hm1⟩ := jumpStep_sound p
    obtain ⟨m2, hm2⟩ := ih (jumpStep p)
    refine ⟨m2 + m1, ?_⟩
    rw [stepJumpN, hm2, hm1, ← Function.iterate_add_apply]

private def reachesZero (p : ℕ × ℤ) : Prop :=
  ∃ m : ℕ, (step1^[m] p).2 = 0

private inductive BT (α : Type) where
  | leaf : α → BT α
  | node : BT α → BT α → BT α

private def BT.get {α : Type} (t : BT α) (len i : ℕ) : α :=
  match t with
  | .leaf x => x
  | .node l r =>
    let half := len / 2
    if i < half then l.get half i else r.get (len - half) (i - half)

private def dagN : ℕ := 659
private def dagBT : BT (ℕ × ℤ × ℕ × ℕ) :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (1, 1, 1, 659)) (.leaf (1, 2, 4, 659))) (.node (.leaf (1, 3, 3, 659)) (.node (.leaf (1, 4, 56, 659)) (.leaf (1, 5, 10, 659))))) (.node (.node (.leaf (1, 6, 6, 659)) (.leaf (1, 7, 53, 659))) (.node (.leaf (1, 8, 81, 659)) (.node (.leaf (1, 9, 51, 659)) (.leaf (1, 10, 20, 659)))))) (.node (.node (.node (.leaf (1, 11, 26, 659)) (.leaf (1, 12, 4, 659))) (.node (.leaf (1, 13, 77, 659)) (.node (.leaf (1, 14, 64, 659)) (.leaf (1, 15, 37, 659))))) (.node (.node (.leaf (1, 16, 35, 659)) (.leaf (1, 17, 91, 659))) (.node (.leaf (1, 18, 5, 659)) (.node (.leaf (1, 19, 5, 659)) (.leaf (1, 20, 101, 659))))))) (.node (.node (.node (.node (.leaf (1, 21, 18, 659)) (.leaf (1, 22, 41, 659))) (.node (.leaf (1, 23, 70, 659)) (.node (.leaf (1, 24, 25, 659)) (.leaf (1, 25, 37, 659))))) (.node (.node (.leaf (1, 26, 23, 659)) (.leaf (1, 27, 36, 659))) (.node (.leaf (1, 28, 11, 659)) (.node (.leaf (1, 29, 135, 659)) (.leaf (1, 30, 36, 659)))))) (.node (.node (.node (.leaf (1, 31, 21, 659)) (.leaf (1, 32, 82, 659))) (.node (.leaf (1, 33, 6, 659)) (.node (.leaf (1, 34, 150, 300)) (.leaf (1, 35, 38, 659))))) (.node (.node (.leaf (1, 36, 25, 659)) (.node (.leaf (1, 37, 37, 659)) (.leaf (1, 38, 150, 303)))) (.node (.leaf (1, 39, 47, 659)) (.node (.leaf (1, 40, 130, 303)) (.leaf (1, 41, 23, 659)))))))) (.node (.node (.node (.node (.node (.leaf (1, 42, 60, 659)) (.leaf (1, 43, 30, 659))) (.node (.leaf (1, 44, 57, 659)) (.node (.leaf (1, 45, 129, 659)) (.leaf (1, 46, 67, 659))))) (.node (.node (.leaf (1, 47, 8, 659)) (.leaf (1, 48, 150, 304))) (.node (.leaf (1, 49, 55, 659)) (.node (.leaf (1, 50, 85, 659)) (.leaf (1, 51, 75, 659)))))) (.node (.node (.node (.leaf (1, 52, 29, 659)) (.leaf (1, 53, 41, 659))) (.node (.leaf (1, 54, 7, 659)) (.node (.leaf (1, 55, 21, 659)) (.leaf (1, 56, 13, 659))))) (.node (.node (.leaf (1, 57, 150, 338)) (.leaf (1, 58, 150, 340))) (.node (.leaf (1, 59, 135, 304)) (.node (.leaf (1, 60, 14, 659)) (.leaf (1, 61, 149, 340))))))) (.node (.node (.node (.node (.leaf (1, 62, 124, 303)) (.leaf (1, 63, 130, 303))) (.node (.leaf (1, 64, 150, 353)) (.node (.leaf (1, 65, 9, 659)) (.leaf (1, 66, 7, 659))))) (.node (.node (.leaf (1, 67, 13, 659)) (.leaf (1, 68, 131, 659))) (.node (.leaf (1, 69, 128, 300)) (.node (.leaf (1, 70, 150, 354)) (.leaf (1, 71, 22, 659)))))) (.node (.node (.node (.leaf (1, 72, 8, 659)) (.leaf (1, 73, 17, 659))) (.node (.leaf (1, 74, 150, 356)) (.node (.leaf (1, 75, 95, 659)) (.leaf (1, 76, 10, 659))))) (.node (.node (.leaf (1, 77, 78, 659)) (.node (.leaf (1, 78, 37, 659)) (.leaf (1, 79, 28, 659)))) (.node (.leaf (1, 80, 146, 338)) (.node (.leaf (1, 81, 13, 659)) (.leaf (1, 82, 150, 361))))))))) (.node (.node (.node (.node (.node (.node (.leaf (1, 83, 63, 659)) (.leaf (1, 84, 91, 659))) (.node (.leaf (1, 85, 8, 659)) (.node (.leaf (1, 86, 137, 340)) (.leaf (1, 87, 150, 363))))) (.node (.node (.leaf (1, 88, 10, 659)) (.leaf (1, 89, 150, 366))) (.node (.leaf (1, 90, 95, 659)) (.node (.leaf (1, 91, 15, 659)) (.leaf (1, 92, 27, 659)))))) (.node (.node (.node (.leaf (1, 93, 130, 338)) (.leaf (1, 94, 89, 659))) (.node (.leaf (1, 95, 15, 659)) (.node (.leaf (1, 96, 119, 340)) (.leaf (1, 97, 150, 368))))) (.node (.node (.leaf (1, 98, 115, 659)) (.leaf (1, 99, 73, 659))) (.node (.leaf (1, 100, 65, 659)) (.node (.leaf (1, 101, 70, 659)) (.leaf (1, 102, 48, 659))))))) (.node (.node (.node (.node (.leaf (1, 103, 117, 659)) (.leaf (1, 104, 150, 388))) (.node (.leaf (1, 105, 132, 338)) (.node (.leaf (1, 106, 24, 659)) (.leaf (1, 107, 150, 389))))) (.node (.node (.leaf (1, 108, 16, 659)) (.leaf (1, 109, 117, 300))) (.node (.leaf (1, 110, 150, 390)) (.node (.leaf (1, 111, 132, 338)) (.leaf (1, 112, 9, 659)))))) (.node (.node (.node (.leaf (1, 113, 102, 659)) (.leaf (1, 114, 75, 659))) (.node (.leaf (1, 115, 87, 659)) (.node (.leaf (1, 116, 9, 659)) (.leaf (1, 117, 150, 393))))) (.node (.node (.leaf (1, 118, 137, 393)) (.node (.leaf (1, 119, 104, 300)) (.leaf (1, 120, 103, 300)))) (.node (.leaf (1, 121, 113, 659)) (.node (.leaf (1, 122, 61, 659)) (.leaf (1, 123, 50, 659)))))))) (.node (.node (.node (.node (.node (.leaf (1, 124, 129, 659)) (.leaf (1, 125, 54, 659))) (.node (.leaf (1, 126, 120, 338)) (.node (.leaf (1, 127, 116, 353)) (.leaf (1, 128, 20, 659))))) (.node (.node (.leaf (1, 129, 17, 659)) (.leaf (1, 130, 117, 659))) (.node (.leaf (1, 131, 65, 659)) (.node (.leaf (1, 132, 150, 403)) (.leaf (1, 133, 142, 363)))))) (.node (.node (.node (.leaf (1, 134, 14, 659)) (.leaf (1, 135, 122, 659))) (.node (.leaf (1, 136, 53, 659)) (.node (.leaf (1, 137, 87, 303)) (.leaf (1, 138, 14, 659))))) (.node (.node (.leaf (1, 139, 32, 659)) (.leaf (1, 140, 150, 354))) (.node (.leaf (1, 141, 150, 411)) (.node (.leaf (1, 142, 16, 659)) (.leaf (1, 143, 53, 659))))))) (.node (.node (.node (.node (.leaf (1, 144, 44, 659)) (.leaf (1, 145, 51, 659))) (.node (.leaf (1, 146, 150, 414)) (.node (.leaf (1, 147, 46, 659)) (.leaf (1, 148, 109, 340))))) (.node (.node (.leaf (1, 149, 150, 416)) (.leaf (1, 150, 96, 368))) (.node (.leaf (1, 151, 10, 659)) (.node (.leaf (1, 152, 84, 659)) (.leaf (1, 153, 10, 659)))))) (.node (.node (.node (.leaf (1, 154, 10, 659)) (.leaf (1, 155, 150, 424))) (.node (.leaf (1, 156, 98, 340)) (.node (.leaf (1, 157, 121, 659)) (.leaf (1, 158, 102, 340))))) (.node (.node (.leaf (1, 159, 97, 659)) (.node (.leaf (1, 160, 43, 659)) (.leaf (1, 161, 150, 439)))) (.node (.leaf (1, 162, 54, 659)) (.node (.leaf (1, 163, 141, 389)) (.leaf (1, 164, 77, 659)))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (1, 165, 81, 659)) (.leaf (1, 166, 117, 361))) (.node (.leaf (1, 167, 150, 440)) (.node (.leaf (1, 168, 141, 390)) (.leaf (1, 169, 120, 354))))) (.node (.node (.leaf (1, 170, 127, 414)) (.leaf (1, 171, 129, 388))) (.node (.leaf (1, 172, 10, 659)) (.node (.leaf (1, 173, 129, 356)) (.leaf (1, 174, 10, 659)))))) (.node (.node (.node (.leaf (1, 175, 35, 659)) (.leaf (1, 176, 92, 340))) (.node (.leaf (1, 177, 76, 659)) (.node (.leaf (1, 178, 109, 356)) (.leaf (1, 179, 17, 659))))) (.node (.node (.leaf (1, 180, 62, 659)) (.leaf (1, 181, 20, 659))) (.node (.leaf (1, 182, 80, 659)) (.node (.leaf (1, 183, 94, 300)) (.leaf (1, 184, 113, 390))))))) (.node (.node (.node (.node (.leaf (1, 185, 56, 659)) (.leaf (1, 186, 150, 518))) (.node (.leaf (1, 187, 38, 659)) (.node (.leaf (1, 188, 150, 519)) (.leaf (1, 189, 107, 354))))) (.node (.node (.leaf (1, 190, 133, 424)) (.leaf (1, 191, 127, 659))) (.node (.leaf (1, 192, 150, 520)) (.node (.leaf (1, 193, 46, 659)) (.leaf (1, 194, 150, 521)))))) (.node (.node (.node (.leaf (1, 195, 41, 659)) (.leaf (1, 196, 150, 522))) (.node (.leaf (1, 197, 24, 659)) (.node (.leaf (1, 198, 32, 659)) (.leaf (1, 199, 142, 520))))) (.node (.node (.leaf (1, 200, 63, 659)) (.node (.leaf (1, 201, 62, 659)) (.leaf (1, 202, 51, 659)))) (.node (.leaf (1, 203, 150, 524)) (.node (.leaf (1, 204, 21, 659)) (.leaf (1, 205, 61, 659)))))))) (.node (.node (.node (.node (.node (.leaf (1, 206, 99, 659)) (.leaf (1, 207, 150, 528))) (.node (.leaf (1, 208, 150, 529)) (.node (.leaf (1, 209, 120, 659)) (.leaf (1, 210, 56, 659))))) (.node (.node (.leaf (1, 211, 88, 528)) (.leaf (1, 212, 46, 659))) (.node (.leaf (1, 213, 147, 659)) (.node (.leaf (1, 214, 150, 530)) (.leaf (1, 215, 150, 538)))))) (.node (.node (.node (.leaf (1, 216, 150, 539)) (.leaf (1, 217, 87, 659))) (.node (.leaf (1, 218, 39, 659)) (.node (.leaf (1, 219, 50, 519)) (.leaf (1, 220, 14, 659))))) (.node (.node (.leaf (1, 221, 41, 659)) (.leaf (1, 222, 150, 540))) (.node (.leaf (1, 223, 150, 579)) (.node (.leaf (1, 224, 150, 580)) (.leaf (1, 225, 63, 659))))))) (.node (.node (.node (.node (.leaf (1, 226, 36, 659)) (.leaf (1, 227, 150, 582))) (.node (.leaf (1, 228, 31, 659)) (.node (.leaf (1, 229, 150, 585)) (.leaf (1, 230, 150, 586))))) (.node (.node (.leaf (1, 231, 115, 659)) (.leaf (1, 232, 150, 587))) (.node (.leaf (1, 233, 70, 659)) (.node (.leaf (1, 234, 123, 403)) (.leaf (1, 235, 150, 592)))))) (.node (.node (.node (.leaf (1, 236, 137, 659)) (.leaf (1, 237, 123, 529))) (.node (.leaf (1, 238, 68, 659)) (.node (.leaf (1, 239, 30, 659)) (.leaf (1, 240, 20, 659))))) (.node (.node (.leaf (1, 241, 74, 353)) (.node (.leaf (1, 242, 126, 416)) (.leaf (1, 243, 150, 607)))) (.node (.leaf (1, 244, 150, 609)) (.node (.leaf (1, 245, 150, 611)) (.leaf (1, 246, 32, 659))))))))) (.node (.node (.node (.node (.node (.node (.leaf (1, 247, 125, 659)) (.leaf (1, 248, 63, 659))) (.node (.leaf (1, 249, 150, 614)) (.node (.leaf (1, 250, 113, 361)) (.leaf (1, 251, 150, 615))))) (.node (.node (.leaf (1, 252, 37, 519)) (.leaf (1, 253, 107, 361))) (.node (.leaf (1, 254, 150, 616)) (.node (.leaf (1, 255, 13, 659)) (.leaf (1, 256, 56, 659)))))) (.node (.node (.node (.leaf (1, 257, 150, 617)) (.leaf (1, 258, 84, 538))) (.node (.leaf (1, 259, 27, 659)) (.node (.leaf (1, 260, 150, 619)) (.leaf (1, 261, 50, 659))))) (.node (.node (.leaf (1, 262, 150, 621)) (.leaf (1, 263, 70, 659))) (.node (.leaf (1, 264, 90, 528)) (.node (.leaf (1, 265, 150, 622)) (.leaf (1, 266, 150, 630))))))) (.node (.node (.node (.node (.leaf (1, 267, 20, 659)) (.leaf (1, 268, 62, 659))) (.node (.leaf (1, 269, 144, 622)) (.node (.leaf (1, 270, 150, 634)) (.leaf (1, 271, 69, 659))))) (.node (.node (.leaf (1, 272, 146, 403)) (.leaf (1, 273, 52, 659))) (.node (.leaf (1, 274, 150, 635)) (.node (.leaf (1, 275, 79, 659)) (.leaf (1, 276, 116, 416)))))) (.node (.node (.node (.leaf (1, 277, 89, 403)) (.leaf (1, 278, 150, 636))) (.node (.leaf (1, 279, 150, 643)) (.node (.leaf (1, 280, 54, 659)) (.leaf (1, 281, 81, 411))))) (.node (.node (.leaf (1, 282, 125, 622)) (.node (.leaf (1, 283, 150, 659)) (.leaf (1, 284, 69, 659)))) (.node (.leaf (1, 285, 28, 659)) (.node (.leaf (1, 286, 141, 414)) (.leaf (1, 287, 50, 659)))))))) (.node (.node (.node (.node (.node (.leaf (1, 288, 150, 644)) (.leaf (1, 289, 150, 647))) (.node (.leaf (1, 290, 120, 301)) (.node (.leaf (1, 291, 150, 652)) (.leaf (1, 292, 38, 659))))) (.node (.node (.leaf (1, 293, 12, 659)) (.leaf (1, 294, 29, 659))) (.node (.leaf (1, 295, 128, 659)) (.node (.leaf (1, 296, 88, 659)) (.leaf (1, 297, 57, 659)))))) (.node (.node (.node (.leaf (1, 298, 150, 658)) (.leaf (1, 299, 41, 659))) (.node (.leaf (1, 300, 72, 659)) (.node (.leaf (589, -47, 150, 301)) (.leaf (1222, -134, 150, 302))))) (.node (.node (.leaf (2178, -13, 66, 659)) (.node (.leaf (540, -27, 120, 659)) (.leaf (732, 144, 150, 305)))) (.node (.leaf (1232, 37, 150, 306)) (.node (.leaf (2788, 120, 150, 307)) (.leaf (3118, 148, 150, 308))))))) (.node (.node (.node (.node (.leaf (3739, -301, 150, 309)) (.leaf (3991, -96, 150, 310))) (.node (.leaf (4227, 294, 150, 311)) (.node (.leaf (4832, 35, 150, 312)) (.leaf (7527, -178, 150, 313))))) (.node (.node (.leaf (11747, 1167, 150, 314)) (.leaf (11976, -129, 150, 315))) (.node (.leaf (12859, 277, 150, 316)) (.node (.leaf (13077, 220, 150, 317)) (.leaf (13583, -88, 150, 318)))))) (.node (.node (.node (.leaf (14118, 93, 150, 319)) (.leaf (15048, 2145, 150, 320))) (.node (.leaf (16854, -874, 150, 321)) (.node (.leaf (17235, -706, 150, 322)) (.leaf (18198, -699, 150, 323))))) (.node (.node (.leaf (19514, -695, 150, 324)) (.node (.leaf (19755, -1516, 150, 325)) (.leaf (26269, -303, 150, 326)))) (.node (.leaf (28531, -617, 150, 327)) (.node (.leaf (43352, 1100, 150, 328)) (.leaf (43939, -1072, 150, 329))))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf (44107, 987, 150, 330)) (.leaf (44402, -598, 150, 331))) (.node (.leaf (44606, 1, 150, 332)) (.node (.leaf (59022, -440, 150, 333)) (.leaf (59247, 884, 150, 334))))) (.node (.node (.leaf (59768, 1745, 150, 335)) (.leaf (60097, 664, 150, 336))) (.node (.leaf (60247, -1562, 150, 337)) (.node (.leaf (60408, 1115, 71, 659)) (.leaf (466, -72, 150, 339)))))) (.node (.node (.node (.leaf (1158, 192, 66, 659)) (.leaf (660, 6, 150, 341))) (.node (.leaf (1286, 34, 150, 342)) (.node (.leaf (2403, -25, 150, 343)) (.leaf (3413, -113, 150, 344))))) (.node (.node (.leaf (4027, -145, 150, 345)) (.leaf (4248, -29, 150, 346))) (.node (.leaf (5975, 496, 150, 347)) (.node (.leaf (8168, -35, 150, 348)) (.leaf (11075, 398, 150, 349))))))) (.node (.node (.node (.node (.leaf (11853, -434, 150, 350)) (.leaf (12392, -515, 150, 351))) (.node (.leaf (13290, 178, 150, 352)) (.node (.leaf (15287, -26, 46, 659)) (.leaf (480, -51, 112, 659))))) (.node (.node (.leaf (489, -487, 150, 355)) (.leaf (1689, 28, 34, 659))) (.node (.leaf (620, 39, 150, 357)) (.node (.leaf (1712, -285, 150, 358)) (.leaf (4106, -1368, 150, 359)))))) (.node (.node (.node (.leaf (5989, -223, 150, 360)) (.leaf (6514, 189, 34, 659))) (.node (.leaf (973, -73, 150, 362)) (.node (.leaf (1733, 44, 17, 659)) (.leaf (1083, -40, 150, 364))))) (.node (.node (.leaf (2195, 439, 150, 365)) (.node (.leaf (3618, -317, 18, 659)) (.leaf (722, -43, 150, 367)))) (.node (.leaf (1926, -135, 15, 659)) (.node (.leaf (435, -40, 150, 369)) (.leaf (1115, -33, 150, 370)))))))) (.node (.node (.node (.node (.node (.leaf (2208, 273, 150, 371)) (.leaf (2766, -209, 150, 372))) (.node (.leaf (6595, -124, 150, 373)) (.node (.leaf (7633, 362, 150, 374)) (.leaf (13997, 636, 150, 375))))) (.node (.node (.leaf (14223, 432, 150, 376)) (.leaf (15315, 316, 150, 377))) (.node (.leaf (15574, -965, 150, 378)) (.node (.leaf (20829, 633, 150, 379)) (.leaf (21497, 630, 150, 380)))))) (.node (.node (.node (.leaf (23669, -2955, 150, 381)) (.leaf (31597, -297, 150, 382))) (.node (.leaf (32137, 1382, 150, 383)) (.node (.leaf (35500, -22, 150, 384)) (.leaf (35675, 607, 150, 385))))) (.node (.node (.leaf (37155, -1319, 150, 386)) (.leaf (37592, -1136, 150, 387))) (.node (.leaf (38121, -121, 2, 659)) (.node (.leaf (809, -32, 81, 659)) (.leaf (871, 120, 67, 659))))))) (.node (.node (.node (.node (.leaf (732, -142, 150, 391)) (.leaf (2185, -27, 150, 392))) (.node (.leaf (2564, 93, 9, 659)) (.node (.leaf (1224, -8, 150, 394)) (.leaf (1686, -63, 150, 395))))) (.node (.node (.leaf (3241, -203, 150, 396)) (.leaf (3427, 76, 150, 397))) (.node (.leaf (4723, 125, 150, 398)) (.node (.leaf (5045, 350, 150, 399)) (.leaf (7541, 173, 150, 400)))))) (.node (.node (.node (.leaf (7895, 261, 150, 401)) (.leaf (10392, 301, 150, 402))) (.node (.leaf (10596, -93, 99, 659)) (.node (.leaf (759, -17, 150, 404)) (.leaf (1378, 95, 150, 405))))) (.node (.node (.leaf (2869, 315, 150, 406)) (.node (.leaf (3303, -550, 150, 407)) (.leaf (7816, -258, 150, 408)))) (.node (.leaf (8125, 467, 150, 409)) (.node (.leaf (13043, -411, 150, 410)) (.leaf (13797, 159, 89, 659))))))))) (.node (.node (.node (.node (.node (.node (.leaf (639, 104, 150, 412)) (.leaf (1576, 64, 150, 413))) (.node (.leaf (2624, -1309, 117, 659)) (.node (.leaf (659, 6, 150, 415)) (.leaf (1064, -117, 13, 659))))) (.node (.node (.leaf (719, 357, 150, 417)) (.leaf (1534, 36, 150, 418))) (.node (.leaf (2041, 403, 150, 419)) (.node (.leaf (3379, 225, 150, 420)) (.leaf (3742, -134, 150, 421)))))) (.node (.node (.node (.leaf (5763, 257, 150, 422)) (.leaf (5990, 107, 150, 423))) (.node (.leaf (7123, 30, 52, 659)) (.node (.leaf (1010, -112, 150, 425)) (.leaf (1484, 9, 150, 426))))) (.node (.node (.leaf (2272, -222, 150, 427)) (.leaf (2918, 241, 150, 428))) (.node (.leaf (4906, 320, 150, 429)) (.node (.leaf (5448, 198, 150, 430)) (.leaf (8661, 139, 150, 431))))))) (.node (.node (.node (.node (.leaf (9013, 291, 150, 432)) (.leaf (9224, -56, 150, 433))) (.node (.leaf (10136, -203, 150, 434)) (.node (.leaf (10294, -350, 150, 435)) (.leaf (10527, 209, 150, 436))))) (.node (.node (.leaf (12189, 1522, 150, 437)) (.leaf (20558, 529, 150, 438))) (.node (.leaf (21394, -691, 36, 659)) (.node (.leaf (661, -18, 10, 659)) (.leaf (880, 108, 150, 441)))))) (.node (.node (.node (.leaf (1870, 72, 150, 442)) (.leaf (2343, -16, 150, 443))) (.node (.leaf (5599, -239, 150, 444)) (.node (.leaf (9848, -1085, 150, 445)) (.leaf (10205, -50, 150, 446))))) (.node (.node (.leaf (10580, -250, 150, 447)) (.node (.leaf (16386, -744, 150, 448)) (.leaf (17273, 2874, 150, 449)))) (.node (.leaf (17968, 2991, 150, 450)) (.node (.leaf (27829, 987, 150, 451)) (.leaf (28226, 496, 150, 452)))))))) (.node (.node (.node (.node (.node (.leaf (28548, 586, 150, 453)) (.leaf (28740, -657, 150, 454))) (.node (.leaf (28982, 260, 150, 455)) (.node (.leaf (29204, 158, 150, 456)) (.leaf (29948, -943, 150, 457))))) (.node (.node (.leaf (39866, 2205, 150, 458)) (.leaf (41870, 2089, 150, 459))) (.node (.leaf (42050, -970, 150, 460)) (.node (.leaf (42801, -3, 150, 461)) (.leaf (59981, -860, 150, 462)))))) (.node (.node (.node (.leaf (60244, 1768, 150, 463)) (.leaf (60979, -1344, 150, 464))) (.node (.leaf (61468, 1967, 150, 465)) (.node (.leaf (61640, -936, 150, 466)) (.leaf (62245, -2045, 150, 467))))) (.node (.node (.leaf (63672, -614, 150, 468)) (.node (.leaf (63859, -1402, 150, 469)) (.leaf (64297, -876, 150, 470)))) (.node (.leaf (73400, -686, 150, 471)) (.node (.leaf (75203, -6263, 150, 472)) (.leaf (75705, 739, 150, 473))))))) (.node (.node (.node (.node (.leaf (75971, -551, 150, 474)) (.leaf (80580, 3223, 150, 475))) (.node (.leaf (80839, -994, 150, 476)) (.node (.leaf (106900, 678, 150, 477)) (.leaf (107507, -360, 150, 478))))) (.node (.node (.leaf (107711, 1266, 150, 479)) (.leaf (142398, -1858, 150, 480))) (.node (.leaf (142608, 7906, 150, 481)) (.node (.leaf (143543, -2008, 150, 482)) (.leaf (145185, 2435, 150, 483)))))) (.node (.node (.node (.leaf (145553, -4025, 150, 484)) (.leaf (146132, 3720, 150, 485))) (.node (.leaf (146292, -364, 150, 486)) (.node (.leaf (146451, 1183, 150, 487)) (.leaf (146618, 1259, 150, 488))))) (.node (.node (.leaf (146786, 773, 150, 489)) (.node (.leaf (147455, 1098, 150, 490)) (.leaf (148415, 11414, 150, 491)))) (.node (.leaf (149121, 6204, 150, 492)) (.node (.leaf (149490, -2248, 150, 493)) (.leaf (149764, -705, 150, 494)))))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf (197967, 349, 150, 495)) (.leaf (198424, -3639, 150, 496))) (.node (.leaf (199101, -343, 150, 497)) (.node (.leaf (199617, -11082, 150, 498)) (.leaf (200000, -16, 150, 499))))) (.node (.node (.leaf (200615, -2499, 150, 500)) (.leaf (201544, 370, 150, 501))) (.node (.leaf (201765, -3664, 150, 502)) (.node (.leaf (203630, 7813, 150, 503)) (.leaf (204252, -5352, 150, 504)))))) (.node (.node (.node (.leaf (204452, -1482, 150, 505)) (.leaf (207187, 846, 150, 506))) (.node (.leaf (207736, 3343, 150, 507)) (.node (.leaf (208518, -2772, 150, 508)) (.leaf (208715, 941, 150, 509))))) (.node (.node (.leaf (213186, 1253, 150, 510)) (.leaf (218950, 4838, 150, 511))) (.node (.leaf (219422, 3663, 150, 512)) (.node (.leaf (220279, -3440, 150, 513)) (.leaf (221774, -10076, 150, 514))))))) (.node (.node (.node (.node (.leaf (222494, -7935, 150, 515)) (.leaf (222722, 286, 150, 516))) (.node (.leaf (222935, -5270, 150, 517)) (.node (.leaf (223136, 3499, 29, 659)) (.leaf (709, -233, 69, 659))))) (.node (.node (.leaf (523, 13, 17, 303)) (.leaf (712, -82, 18, 659))) (.node (.leaf (1649, -156, 57, 659)) (.node (.leaf (1068, -266, 150, 523)) (.leaf (1518, -211, 74, 659)))))) (.node (.node (.node (.leaf (1442, 99, 150, 525)) (.leaf (1901, 85, 150, 526))) (.node (.leaf (3213, 89, 150, 527)) (.node (.leaf (4689, 157, 5, 659)) (.leaf (1191, -132, 25, 393))))) (.node (.node (.leaf (1041, -104, 8, 522)) (.node (.leaf (748, -64, 150, 531)) (.leaf (1327, -20, 150, 532)))) (.node (.leaf (1580, 77, 150, 533)) (.node (.leaf (2897, 64, 150, 534)) (.leaf (4271, -211, 150, 535)))))))) (.node (.node (.node (.node (.node (.leaf (4713, 212, 150, 536)) (.leaf (5125, -289, 150, 537))) (.node (.leaf (5441, 337, 115, 659)) (.node (.leaf (1075, -60, 31, 521)) (.leaf (1552, 164, 85, 355))))) (.node (.node (.leaf (1673, -87, 150, 541)) (.leaf (3182, -53, 150, 542))) (.node (.leaf (3385, 110, 150, 543)) (.node (.leaf (3849, 163, 150, 544)) (.leaf (6201, -270, 150, 545)))))) (.node (.node (.node (.leaf (6635, -427, 150, 546)) (.leaf (7264, -311, 150, 547))) (.node (.leaf (11283, 66, 150, 548)) (.node (.leaf (15345, -40, 150, 549)) (.leaf (16382, 1485, 150, 550))))) (.node (.node (.leaf (16576, 122, 150, 551)) (.leaf (17526, 79, 150, 552))) (.node (.leaf (18168, -719, 150, 553)) (.node (.leaf (18538, -1076, 150, 554)) (.leaf (24766, -42, 150, 555))))))) (.node (.node (.node (.node (.leaf (24951, 49, 150, 556)) (.leaf (25858, -537, 150, 557))) (.node (.leaf (26168, 1034, 150, 558)) (.node (.leaf (26483, -553, 150, 559)) (.leaf (29441, -792, 150, 560))))) (.node (.node (.leaf (32563, 864, 150, 561)) (.leaf (34261, -615, 150, 562))) (.node (.leaf (45449, -1954, 150, 563)) (.node (.leaf (45642, 829, 150, 564)) (.leaf (46063, -2411, 150, 565)))))) (.node (.node (.node (.leaf (46621, -4655, 150, 566)) (.leaf (46992, 999, 150, 567))) (.node (.leaf (49850, 1452, 150, 568)) (.node (.leaf (75894, -162, 150, 569)) (.leaf (76097, 1120, 150, 570))))) (.node (.node (.leaf (76265, -1383, 150, 571)) (.node (.leaf (76619, 2164, 150, 572)) (.leaf (76775, -1047, 150, 573)))) (.node (.leaf (76927, 303, 150, 574)) (.node (.leaf (77113, -11009, 150, 575)) (.leaf (82578, 2923, 150, 576))))))))) (.node (.node (.node (.node (.node (.node (.leaf (93873, -62, 150, 577)) (.leaf (94094, -1140, 150, 578))) (.node (.leaf (94281, -2323, 48, 659)) (.node (.leaf (751, 20, 16, 659)) (.leaf (854, 15, 150, 581))))) (.node (.node (.leaf (2024, 139, 19, 659)) (.leaf (1098, 79, 150, 583))) (.node (.leaf (2007, 101, 150, 584)) (.node (.leaf (3316, -5, 11, 419)) (.leaf (830, -72, 89, 659)))))) (.node (.node (.node (.leaf (1076, -98, 118, 659)) (.leaf (886, -93, 150, 588))) (.node (.leaf (1645, -42, 150, 589)) (.node (.leaf (2409, -191, 150, 590)) (.leaf (3789, -242, 150, 591))))) (.node (.node (.leaf (4074, 97, 126, 659)) (.leaf (709, 45, 150, 593))) (.node (.leaf (1321, -186, 150, 594)) (.node (.leaf (1902, -235, 150, 595)) (.leaf (3800, 286, 150, 596))))))) (.node (.node (.node (.node (.leaf (5985, 361, 150, 597)) (.leaf (6574, 437, 150, 598))) (.node (.leaf (6982, -423, 150, 599)) (.node (.leaf (7440, -566, 150, 600)) (.leaf (10448, -576, 150, 601))))) (.node (.node (.leaf (10885, -248, 150, 602)) (.leaf (12352, -127, 150, 603))) (.node (.leaf (19784, 640, 150, 604)) (.node (.leaf (30121, 3765, 150, 605)) (.leaf (30570, 1171, 150, 606)))))) (.node (.node (.node (.leaf (30869, -493, 32, 659)) (.leaf (868, -87, 150, 608))) (.node (.leaf (1582, 97, 115, 659)) (.node (.leaf (1693, -112, 150, 610)) (.leaf (1997, 120, 32, 659))))) (.node (.node (.leaf (962, -66, 150, 612)) (.node (.leaf (2689, 109, 150, 613)) (.leaf (3343, 236, 131, 659)))) (.node (.leaf (600, 9, 66, 518)) (.node (.leaf (712, 4, 25, 530)) (.leaf (687, -4, 9, 592)))))))) (.node (.node (.node (.node (.node (.leaf (903, -47, 150, 618)) (.leaf (3365, 670, 110, 659))) (.node (.leaf (815, -49, 150, 620)) (.node (.leaf (1681, 161, 9, 659)) (.leaf (1291, -85, 93, 417))))) (.node (.node (.leaf (772, -51, 150, 623)) (.leaf (1837, 88, 150, 624))) (.node (.leaf (3322, -327, 150, 625)) (.node (.leaf (3626, 169, 150, 626)) (.leaf (5747, 85, 150, 627)))))) (.node (.node (.node (.leaf (6252, 62, 150, 628)) (.leaf (7382, 215, 150, 629))) (.node (.leaf (11952, -452, 91, 659)) (.node (.leaf (1055, -25, 150, 631)) (.leaf (3901, -1298, 150, 632))))) (.node (.node (.leaf (4975, 320, 150, 633)) (.node (.leaf (6949, -865, 66, 659)) (.leaf (931, -4, 36, 659)))) (.node (.leaf (1222, -64, 140, 659)) (.node (.leaf (1717, 109, 150, 637)) (.leaf (2894, -13, 150, 638))))))) (.node (.node (.node (.node (.leaf (3174, -52, 150, 639)) (.leaf (3628, -173, 150, 640))) (.node (.leaf (4179, 310, 150, 641)) (.node (.leaf (6486, 132, 150, 642)) (.leaf (7458, -86, 65, 659))))) (.node (.node (.leaf (1314, 81, 144, 659)) (.leaf (947, -110, 150, 645))) (.node (.leaf (1415, -100, 150, 646)) (.node (.leaf (2365, -141, 53, 659)) (.leaf (1021, -59, 150, 648)))))) (.node (.node (.node (.leaf (1455, -37, 150, 649)) (.leaf (1871, 466, 150, 650))) (.node (.leaf (5116, -1702, 150, 651)) (.node (.leaf (5544, -224, 36, 659)) (.leaf (1352, -133, 150, 653))))) (.node (.node (.leaf (2284, -148, 150, 654)) (.node (.leaf (4273, 35, 150, 655)) (.leaf (5044, -154, 150, 656)))) (.node (.leaf (5354, 533, 150, 657)) (.node (.leaf (5595, -50, 8, 659)) (.leaf (920, 227, 42, 415))))))))))))

private def edgeOk (u : ℕ) : Bool :=
  let e := dagBT.get dagN u
  let p : ℕ × ℤ := (e.1, e.2.1)
  let s := e.2.2.1
  let v := e.2.2.2
  let q := stepJumpN s p
  if v = dagN then decide (q.2 = 0)
  else decide (v < dagN) &&
    let e2 := dagBT.get dagN v
    decide (q = (e2.1, e2.2.1))

private def checkEdgeRange (start : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 => edgeOk start && checkEdgeRange (start + 1) c

private theorem checkEdgeRange_sound {start c : ℕ} (h : checkEdgeRange start c = true) :
    ∀ u, start ≤ u → u < start + c → edgeOk u = true := by
  induction c generalizing start with
  | zero => intro u hu1 hu2; omega
  | succ c ih =>
    simp only [checkEdgeRange, Bool.and_eq_true] at h
    intro u hu1 hu2
    by_cases heq : u = start
    · subst heq; exact h.1
    · exact ih h.2 u (by omega) (by omega)

private theorem range_join {a b c : ℕ}
    (h1 : ∀ u, a ≤ u → u < b → edgeOk u = true)
    (h2 : ∀ u, b ≤ u → u < c → edgeOk u = true) :
    ∀ u, a ≤ u → u < c → edgeOk u = true := fun u hua huc =>
  if hub : u < b then h1 u hua hub else h2 u (by omega) huc

private abbrev J (a b : ℕ) := ∀ u, a ≤ u → u < b → edgeOk u = true

private lemma JB {a n : ℕ} (h : checkEdgeRange a n = true) : J a (a + n) :=
  checkEdgeRange_sound h

private theorem e0 : checkEdgeRange 0 128 = true := by decide +kernel
private theorem e1 : checkEdgeRange 128 128 = true := by decide +kernel
private theorem e2 : checkEdgeRange 256 128 = true := by decide +kernel
private theorem e3 : checkEdgeRange 384 128 = true := by decide +kernel
private theorem e4 : checkEdgeRange 512 128 = true := by decide +kernel
private theorem e5 : checkEdgeRange 640 19 = true := by decide +kernel

private theorem edgeOk_all : ∀ u < dagN, edgeOk u = true := by
  intro u hu
  have h : J 0 659 :=
    range_join (range_join (range_join (range_join (range_join (JB e0) (JB e1)) (JB e2)) (JB e3)) (JB e4)) (JB e5)
  exact h u (Nat.zero_le u) (by simpa [dagN] using hu)

private def canReachZero : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, u =>
    if u < dagN then
      let v := (dagBT.get dagN u).2.2.2
      if v = dagN then true else canReachZero fuel v
    else false

private theorem canReachZero_sound : ∀ fuel u, canReachZero fuel u = true →
    reachesZero ((dagBT.get dagN u).1, (dagBT.get dagN u).2.1) := by
  intro fuel
  induction fuel with
  | zero => intro u h; simp [canReachZero] at h
  | succ f ih =>
    intro u h
    unfold canReachZero at h
    by_cases hu : u < dagN
    · rw [if_pos hu] at h
      by_cases hv : (dagBT.get dagN u).2.2.2 = dagN
      · have he := edgeOk_all u hu
        simp only [edgeOk] at he
        rw [if_pos hv] at he
        simp only [decide_eq_true_eq] at he
        obtain ⟨m, hm⟩ := stepJumpN_sound (dagBT.get dagN u).2.2.1 ((dagBT.get dagN u).1, (dagBT.get dagN u).2.1)
        exact ⟨m, by rw [← hm]; exact he⟩
      · rw [if_neg hv] at h
        have he := edgeOk_all u hu
        simp only [edgeOk] at he
        rw [if_neg hv] at he
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he
        obtain ⟨m1, hm1⟩ := stepJumpN_sound (dagBT.get dagN u).2.2.1 ((dagBT.get dagN u).1, (dagBT.get dagN u).2.1)
        obtain ⟨m2, hm2⟩ := ih _ h
        refine ⟨m2 + m1, ?_⟩
        rw [Function.iterate_add_apply, ← hm1, he.2]
        exact hm2
    · rw [if_neg hu] at h; contradiction

private def checkStart (start : ℕ) : ℕ → Bool
  | 0 => true
  | c + 1 =>
    let e := dagBT.get dagN start
    decide (e.1 = 1) && decide (e.2.1 = ((start + 1 : ℕ) : ℤ)) &&
    canReachZero 81 start && checkStart (start + 1) c

private theorem checkStart_sound {start c : ℕ} (h : checkStart start c = true) :
    ∀ u, start ≤ u → u < start + c → reachesZero (1, ((u + 1 : ℕ) : ℤ)) := by
  induction c generalizing start with
  | zero => intro u hu1 hu2; omega
  | succ c ih =>
    simp only [checkStart, Bool.and_eq_true, decide_eq_true_eq] at h
    intro u hu1 hu2
    by_cases heq : u = start
    · subst heq
      have hr := canReachZero_sound 81 u h.1.2
      rw [h.1.1.1, h.1.1.2] at hr
      exact hr
    · exact ih h.2 u (by omega) (by omega)

private theorem sBlk_0 : checkStart 0 50 = true := by decide +kernel
private theorem sBlk_1 : checkStart 50 50 = true := by decide +kernel
private theorem sBlk_2 : checkStart 100 50 = true := by decide +kernel
private theorem sBlk_3 : checkStart 150 50 = true := by decide +kernel
private theorem sBlk_4 : checkStart 200 50 = true := by decide +kernel
private theorem sBlk_5 : checkStart 250 50 = true := by decide +kernel

end OEIS_A074636_H1

theorem OMA.solution : OMA.R_oeis_a074636_R1.H1 := by
  intro n hn1 hn2
  have hreach : OEIS_A074636_H1.reachesZero (1, (n : ℤ)) := by
    have hsub : ∀ u, u < 300 → OEIS_A074636_H1.reachesZero (1, ((u + 1 : ℕ) : ℤ)) := by
      intro u hu
      by_cases h0 : u < 50
      · exact OEIS_A074636_H1.checkStart_sound OEIS_A074636_H1.sBlk_0 u (Nat.zero_le u) h0
      · by_cases h1 : u < 100
        · exact OEIS_A074636_H1.checkStart_sound OEIS_A074636_H1.sBlk_1 u (by omega) h1
        · by_cases h2 : u < 150
          · exact OEIS_A074636_H1.checkStart_sound OEIS_A074636_H1.sBlk_2 u (by omega) h2
          · by_cases h3 : u < 200
            · exact OEIS_A074636_H1.checkStart_sound OEIS_A074636_H1.sBlk_3 u (by omega) h3
            · by_cases h4 : u < 250
              · exact OEIS_A074636_H1.checkStart_sound OEIS_A074636_H1.sBlk_4 u (by omega) h4
              · exact OEIS_A074636_H1.checkStart_sound OEIS_A074636_H1.sBlk_5 u (by omega) hu
    have hr := hsub (n - 1) (by omega)
    rwa [show n - 1 + 1 = n by omega] at hr
  obtain ⟨m, hm⟩ := hreach
  rw [OEIS_A074636_H1.step1_iter] at hm
  exact ⟨m + 1, by omega, hm⟩
