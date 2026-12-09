import OMAReductions.R_oeis_a317595_R1_H2_R1

private def good : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | k, (p,q) :: rest => decide (p.Prime ∧ q.Prime ∧ p+q=2*k) && good (k+1) rest

private theorem realize (rows : List (ℕ × ℕ)) (k n : ℕ) (h : good k rows = true)
    (lo : k ≤ n) (hi : n < k + rows.length) : OMA.S_oeis_a317595.DefinedAt n := by
  induction rows generalizing k with
  | nil => simp at hi; omega
  | cons pair tail ih =>
    rcases pair with ⟨p,q⟩
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases hn : n = k
    · subst n; exact ⟨p,q,h.1⟩
    · apply ih (k+1) h.2 (by omega)
      simp only [List.length_cons] at hi
      omega

private def row301 : List (ℕ × ℕ) := [(3,599), (3,601), (5,601), (7,601), (3,607), (5,607), (7,607), (3,613), (5,613), (3,617), (3,619), (5,619), (7,619), (11,617), (11,619), (13,619), (3,631), (5,631), (7,631), (23,617)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block301 (n : ℕ) (a : 301 ≤ n) (b : n < 321) : OMA.S_oeis_a317595.DefinedAt n :=
  realize row301 301 n (by decide) a b

private def row321 : List (ℕ × ℕ) := [(11,631), (3,641), (3,643), (5,643), (3,647), (5,647), (7,647), (3,653), (5,653), (7,653), (3,659), (3,661), (5,661), (7,661), (11,659), (11,661), (13,661), (3,673), (5,673), (3,677)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block321 (n : ℕ) (a : 321 ≤ n) (b : n < 341) : OMA.S_oeis_a317595.DefinedAt n :=
  realize row321 321 n (by decide) a b

private def row341 : List (ℕ × ℕ) := [(5,677), (7,677), (3,683), (5,683), (7,683), (19,673), (3,691), (5,691), (7,691), (17,683), (11,691), (3,701), (5,701), (7,701), (19,691), (3,709), (5,709), (7,709), (17,701), (11,709)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block341 (n : ℕ) (a : 341 ≤ n) (b : n < 361) : OMA.S_oeis_a317595.DefinedAt n :=
  realize row341 341 n (by decide) a b

private def row361 : List (ℕ × ℕ) := [(3,719), (5,719), (7,719), (19,709), (3,727), (5,727), (7,727), (3,733), (5,733), (7,733), (3,739), (5,739), (3,743), (5,743), (7,743), (13,739), (3,751), (5,751), (7,751), (3,757)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block361 (n : ℕ) (a : 361 ≤ n) (b : n < 381) : OMA.S_oeis_a317595.DefinedAt n :=
  realize row361 361 n (by decide) a b

private def row381 : List (ℕ × ℕ) := [(5,757), (3,761), (5,761), (7,761), (13,757), (3,769), (5,769), (3,773), (5,773), (7,773), (13,769), (11,773), (13,773), (19,769), (3,787), (5,787), (7,787), (23,773), (11,787), (3,797)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block381 (n : ℕ) (a : 381 ≤ n) (b : n < 401) : OMA.S_oeis_a317595.DefinedAt n :=
  realize row381 381 n (by decide) a b

private def row401 : List (ℕ × ℕ) := [(5,797), (7,797), (19,787), (11,797), (13,797), (3,809), (3,811), (5,811), (7,811), (11,809), (11,811), (3,821), (3,823), (5,823), (3,827), (3,829), (5,829), (7,829), (11,827), (11,829)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block401 (n : ℕ) (a : 401 ≤ n) (b : n < 421) : OMA.S_oeis_a317595.DefinedAt n :=
  realize row401 401 n (by decide) a b

private def row421 : List (ℕ × ℕ) := [(3,839), (5,839), (7,839), (19,829), (11,839), (13,839), (31,823), (3,853), (5,853), (3,857), (3,859), (5,859), (3,863), (5,863), (7,863), (13,859), (11,863), (13,863), (19,859), (3,877)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block421 (n : ℕ) (a : 421 ≤ n) (b : n < 441) : OMA.S_oeis_a317595.DefinedAt n :=
  realize row421 421 n (by decide) a b

private def row441 : List (ℕ × ℕ) := [(5,877), (3,881), (3,883), (5,883), (3,887), (5,887), (7,887), (13,883), (11,887), (13,887), (19,883), (17,887), (19,887), (31,877), (3,907), (5,907), (3,911), (5,911), (7,911), (13,907)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block441 (n : ℕ) (a : 441 ≤ n) (b : n < 461) : OMA.S_oeis_a317595.DefinedAt n :=
  realize row441 441 n (by decide) a b

private def row461 : List (ℕ × ℕ) := [(3,919), (5,919), (7,919), (17,911), (11,919), (3,929), (5,929), (7,929), (19,919), (3,937), (5,937), (3,941), (5,941), (7,941), (3,947), (5,947), (7,947), (3,953), (5,953), (7,953)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block461 (n : ℕ) (a : 461 ≤ n) (b : n < 481) : OMA.S_oeis_a317595.DefinedAt n :=
  realize row461 461 n (by decide) a b

private def row481 : List (ℕ × ℕ) := [(43,919), (11,953), (13,953), (31,937), (3,967), (5,967), (3,971), (5,971), (7,971), (3,977), (5,977), (7,977), (3,983), (5,983), (7,983), (73,919), (3,991), (5,991), (7,991), (3,997)]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem block481 (n : ℕ) (a : 481 ≤ n) (b : n < 501) : OMA.S_oeis_a317595.DefinedAt n :=
  realize row481 481 n (by decide) a b

theorem OMA.solution : OMA.R_oeis_a317595_R1_H2_R1.H1 := by
  intro n hn hmax _
  by_cases h301 : n < 321
  · exact block301 n (by omega) h301
  by_cases h321 : n < 341
  · exact block321 n (by omega) h321
  by_cases h341 : n < 361
  · exact block341 n (by omega) h341
  by_cases h361 : n < 381
  · exact block361 n (by omega) h361
  by_cases h381 : n < 401
  · exact block381 n (by omega) h381
  by_cases h401 : n < 421
  · exact block401 n (by omega) h401
  by_cases h421 : n < 441
  · exact block421 n (by omega) h421
  by_cases h441 : n < 461
  · exact block441 n (by omega) h441
  by_cases h461 : n < 481
  · exact block461 n (by omega) h461
  exact block481 n (by omega) (by omega)
