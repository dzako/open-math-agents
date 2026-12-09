import OMAReductions.R_oeis_a091508_R1

namespace OMA.P_oeis_a091508_R1_H1

open OMA.S_oeis_a091508

private def bIter : ℕ → ℕ → ℕ → ℕ
  | cur, _, 0 => cur
  | cur, idx, steps + 1 =>
    let g := Nat.gcd (idx + 2) cur
    let nxt := if g = 1 then cur + (idx + 2) else cur / g
    bIter nxt (idx + 1) steps

private lemma bIter_eq (n : ℕ) : ∀ steps idx, bIter (b n idx) idx steps = b n (idx + steps)
  | 0, idx => by simp [bIter]
  | steps + 1, idx => by
    unfold bIter
    have hstep : (if Nat.gcd (idx + 2) (b n idx) = 1 then b n idx + (idx + 2)
        else b n idx / Nat.gcd (idx + 2) (b n idx)) = b n (idx + 1) := rfl
    dsimp only
    rw [hstep, bIter_eq n steps (idx + 1)]
    congr 1; omega

private def wits : List ℕ := [0, 0, 1, 110, 6, 4, 2, 24, 21, 24, 110, 110, 3, 6, 4, 4, 5, 21, 24, 21, 8, 110, 24, 24, 3, 110, 110, 10, 110, 8, 6, 5, 7, 18, 4, 5, 18, 8, 21, 21, 110, 7, 21, 18, 8, 8, 110, 110, 110, 110, 24, 14, 10, 8, 110, 7, 110, 15, 10, 6, 4, 8, 8, 8, 14, 110, 5, 110, 9, 6, 18, 18, 18, 8, 5, 24, 110, 9, 8, 15, 135, 21, 21, 14, 24, 10, 7, 7, 7, 135, 18, 110, 8, 14, 8, 8, 110, 6, 110, 16, 18, 8, 110, 14, 12, 8, 14, 8, 6, 9, 8, 8, 21, 12, 7, 21, 10, 8, 15, 15, 4, 110, 6, 15, 16, 10, 8, 135, 15, 24, 8, 110, 21, 14, 110, 110, 8, 15, 110, 7, 9, 110, 6, 6, 8, 8, 18, 9, 15, 9, 8, 8, 44, 7, 24, 18, 110, 18, 9, 9, 110, 44, 15, 12, 24, 9, 21, 21, 24, 8, 14, 110, 9, 24, 10, 21, 14, 110, 7, 8, 5, 10, 135, 135, 21, 14, 110, 24, 9, 8, 14, 14, 10, 16, 8, 8, 6, 9, 6, 15, 7, 14, 16, 10, 8, 110, 8, 8, 12, 7, 14, 8, 14, 10, 8, 8, 6, 9, 8, 14, 24, 14, 9, 7, 21, 8, 8, 16, 18, 15, 12, 12, 11, 21, 21, 44, 18, 16, 8, 8, 5, 9, 15, 21, 14, 18, 110, 110, 23, 14, 15, 9, 110, 24, 10, 10, 14, 23, 135, 110, 14, 9, 24, 24, 21, 9, 110, 135, 21, 14, 14, 14, 110, 14, 110, 6, 7, 8, 15, 15, 15, 110, 7, 21, 18, 10, 110, 110, 9, 9, 6, 21, 135, 18, 8, 14, 16, 135, 9, 24, 8]

private def checkBlock (lo len : ℕ) : Bool :=
  (List.range len).all fun d =>
    let n := lo + d
    decide (n = 0) || decide (300 < n) || decide (bIter n 0 (wits.getD n 0) = 1)

set_option maxRecDepth 8000 in
private lemma chk0 : checkBlock 0 100 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk100 : checkBlock 100 100 = true := by rfl
set_option maxRecDepth 8000 in
private lemma chk200 : checkBlock 200 101 = true := by rfl

private lemma solve_block {lo len n : ℕ}
    (h1 : lo ≤ n) (h2 : n < lo + len) (h0 : 0 < n) (hle : n ≤ 300)
    (hchk : checkBlock lo len = true) :
    ∃ j : ℕ, b n j = 1 := by
  unfold checkBlock at hchk
  rw [List.all_eq_true] at hchk
  have h := hchk (n - lo) (List.mem_range.mpr (by omega))
  have heq : lo + (n - lo) = n := by omega
  simp only [heq, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h_0 | h_gt) | hok
  · omega
  · omega
  · refine ⟨wits.getD n 0, ?_⟩
    have hb0 : b n 0 = n := rfl
    have hiter := bIter_eq n (wits.getD n 0) 0
    rw [hb0, Nat.zero_add] at hiter
    rw [← hiter]
    exact hok

end OMA.P_oeis_a091508_R1_H1

theorem OMA.solution : OMA.R_oeis_a091508_R1.H1 := by
  intro n hle h0
  by_cases h100 : n < 100
  · exact OMA.P_oeis_a091508_R1_H1.solve_block (by omega) (by omega) h0 hle OMA.P_oeis_a091508_R1_H1.chk0
  · by_cases h200 : n < 200
    · exact OMA.P_oeis_a091508_R1_H1.solve_block (by omega) (by omega) h0 hle OMA.P_oeis_a091508_R1_H1.chk100
    · exact OMA.P_oeis_a091508_R1_H1.solve_block (by omega) (by omega) h0 hle OMA.P_oeis_a091508_R1_H1.chk200
