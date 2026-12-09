import OMAReductions.R_oeis_a179481_R1

open OMA.S_oeis_a179481

private def fast (n x : ℕ) : ℕ := (2 * n - 1 - x).divMaxPow 2

private theorem fast_eq (n x : ℕ) : fast n x = f n x := by
  unfold fast f oddPart
  rw [Nat.factorization_def _ Nat.prime_two]
  exact Nat.eq_div_of_mul_eq_left (by positivity) (Nat.divMaxPow_mul_pow_padicValNat 2 _)

private def walk (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => x == 1
  | t + 1, x => (x != 1) && walk n t (fast n x)

private theorem walk_sound {n t x : ℕ} (h : walk n t x = true) :
    (f n)^[t] x = 1 ∧ ∀ j < t, (f n)^[j] x ≠ 1 := by
  induction t generalizing x with
  | zero =>
    exact ⟨beq_iff_eq.mp h, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ t ih =>
    obtain ⟨hx, htail⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨hreturn, hearlier⟩ := ih htail
    rw [fast_eq] at hreturn hearlier
    refine ⟨by rwa [Function.iterate_succ_apply], ?_⟩
    intro j hj
    cases j with
    | zero => simpa using hx
    | succ j =>
      rw [Function.iterate_succ_apply]
      exact hearlier j (by omega)

private theorem per_eq {n p : ℕ} (hp : 0 < p)
    (h : walk n (p - 1) (fast n 1) = true) : per n = p := by
  obtain ⟨hreturn, hearlier⟩ := walk_sound h
  rw [fast_eq] at hreturn hearlier
  unfold per
  apply IsLeast.csInf_eq
  refine ⟨⟨hp, ?_⟩, ?_⟩
  · rw [show p = (p - 1) + 1 by omega, Function.iterate_succ_apply]
    exact hreturn
  · rintro j ⟨hj, heq⟩
    by_contra! hlt
    rw [show j = (j - 1) + 1 by omega, Function.iterate_succ_apply] at heq
    exact hearlier (j - 1) (by omega) heq

private def claim (n : ℕ) : Prop :=
  (∀ j : ℕ, 2 ≤ j → j < n → per j < per n) → (2 * n - 1).Prime

private theorem covered {n j pn pj : ℕ} (hj : 2 ≤ j) (hlt : j < n)
    (hn : per n = pn) (hj' : per j = pj) (hle : pn ≤ pj) : claim n := by
  intro h
  have hc := h j hj hlt
  omega


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p4 : per 4 = 2 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p5 : per 5 = 1 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p6 : per 6 = 3 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p8 : per 8 = 2 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p10 : per 10 = 5 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p11 : per 11 = 2 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p12 : per 12 = 6 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p13 : per 13 = 5 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p14 : per 14 = 5 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p15 : per 15 = 7 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p17 : per 17 = 1 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p18 : per 18 = 6 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p19 : per 19 = 9 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p20 : per 20 = 6 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p23 : per 23 = 6 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p24 : per 24 = 12 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p25 : per 25 = 10 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p26 : per 26 = 4 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p27 : per 27 = 13 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p28 : per 28 = 10 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p29 : per 29 = 3 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p30 : per 30 = 15 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p32 : per 32 = 2 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p33 : per 33 = 1 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p34 : per 34 = 17 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p35 : per 35 = 10 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p36 : per 36 = 18 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p38 : per 38 = 10 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p39 : per 39 = 14 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p40 : per 40 = 20 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p41 : per 41 = 13 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p42 : per 42 = 21 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p43 : per 43 = 2 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p44 : per 44 = 14 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p46 : per 46 = 6 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p47 : per 47 = 4 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p48 : per 48 = 18 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p50 : per 50 = 9 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p52 : per 52 = 26 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p53 : per 53 = 4 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p54 : per 54 = 27 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p56 : per 56 = 18 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p58 : per 58 = 22 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p59 : per 59 = 4 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p60 : per 60 = 12 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p61 : per 61 = 27 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p62 : per 62 = 10 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p63 : per 63 = 25 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p65 : per 65 = 1 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p66 : per 66 = 33 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p67 : per 67 = 6 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p68 : per 68 = 18 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p70 : per 70 = 35 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p71 : per 71 = 22 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p72 : per 72 = 30 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p73 : per 73 = 3 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p74 : per 74 = 22 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p75 : per 75 = 37 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p77 : per 77 = 12 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p78 : per 78 = 10 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p80 : per 80 = 26 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p81 : per 81 = 12 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p82 : per 82 = 41 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p83 : per 83 = 8 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p84 : per 84 = 42 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p85 : per 85 = 39 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p86 : per 86 = 3 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p87 : per 87 = 43 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p88 : per 88 = 30 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p89 : per 89 = 13 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p90 : per 90 = 45 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p92 : per 92 = 30 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p93 : per 93 = 7 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p94 : per 94 = 20 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p95 : per 95 = 10 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p96 : per 96 = 48 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p98 : per 98 = 6 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p100 : per 100 = 50 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p101 : per 101 = 13 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p102 : per 102 = 42 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p103 : per 103 = 3 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p104 : per 104 = 34 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p105 : per 105 = 17 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p106 : per 106 = 53 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p107 : per 107 = 34 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p108 : per 108 = 12 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p109 : per 109 = 6 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p110 : per 110 = 10 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p111 : per 111 = 12 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p113 : per 113 = 30 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p114 : per 114 = 57 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p116 : per 116 = 16 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p118 : per 118 = 46 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p119 : per 119 = 38 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p120 : per 120 = 60 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p122 : per 122 = 41 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p123 : per 123 = 42 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p124 : per 124 = 16 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p125 : per 125 = 17 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p127 : per 127 = 54 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p128 : per 128 = 2 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p130 : per 130 = 16 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p131 : per 131 = 42 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p132 : per 132 = 66 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p133 : per 133 = 9 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p134 : per 134 = 10 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p136 : per 136 = 68 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p137 : per 137 = 2 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p138 : per 138 = 8 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p140 : per 140 = 16 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p143 : per 143 = 16 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p144 : per 144 = 30 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p145 : per 145 = 33 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p146 : per 146 = 26 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p147 : per 147 = 73 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p148 : per 148 = 58 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p149 : per 149 = 21 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p150 : per 150 = 66 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p151 : per 151 = 22 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p152 : per 152 = 50 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p153 : per 153 = 13 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p155 : per 155 = 50 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p156 : per 156 = 78 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p158 : per 158 = 4 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p159 : per 159 = 79 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p160 : per 160 = 70 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p161 : per 161 = 21 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p162 : per 162 = 38 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p163 : per 163 = 13 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p164 : per 164 = 16 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p165 : per 165 = 28 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p167 : per 167 = 12 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p168 : per 168 = 66 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p170 : per 170 = 14 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p171 : per 171 = 2 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p172 : per 172 = 74 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p173 : per 173 = 20 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p174 : per 174 = 87 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p176 : per 176 = 20 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p178 : per 178 = 70 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p179 : per 179 = 10 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p180 : per 180 = 90 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p181 : per 181 = 85 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p182 : per 182 = 29 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p183 : per 183 = 14 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p184 : per 184 = 92 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p185 : per 185 = 30 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p186 : per 186 = 78 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p187 : per 187 = 93 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p188 : per 188 = 50 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p189 : per 189 = 21 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p190 : per 190 = 95 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p191 : per 191 = 6 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p192 : per 192 = 96 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p193 : per 193 = 28 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p194 : per 194 = 13 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p195 : per 195 = 97 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p196 : per 196 = 44 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p197 : per 197 = 29 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p198 : per 198 = 78 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p200 : per 200 = 8 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p202 : per 202 = 30 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p203 : per 203 = 54 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p204 : per 204 = 90 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p206 : per 206 = 34 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p207 : per 207 = 86 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p208 : per 208 = 82 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p209 : per 209 = 31 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p210 : per 210 = 105 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p212 : per 212 = 70 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p213 : per 213 = 18 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p214 : per 214 = 30 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p215 : per 215 = 28 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p218 : per 218 = 16 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p219 : per 219 = 98 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p221 : per 221 = 22 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p222 : per 222 = 111 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p223 : per 223 = 22 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p224 : per 224 = 74 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p226 : per 226 = 10 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p227 : per 227 = 14 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p228 : per 228 = 4 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p230 : per 230 = 36 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p232 : per 232 = 116 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p233 : per 233 = 6 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p234 : per 234 = 117 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p235 : per 235 = 30 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p236 : per 236 = 24 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p237 : per 237 = 17 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p238 : per 238 = 90 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p239 : per 239 = 78 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p240 : per 240 = 120 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p241 : per 241 = 5 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p242 : per 242 = 34 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p243 : per 243 = 20 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p244 : per 244 = 122 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p245 : per 245 = 35 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p246 : per 246 = 123 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p247 : per 247 = 26 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p248 : per 248 = 32 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p249 : per 249 = 46 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p251 : per 251 = 82 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p252 : per 252 = 126 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p253 : per 253 = 19 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p254 : per 254 = 78 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p255 : per 255 = 127 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p256 : per 256 = 2 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p257 : per 257 = 1 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p258 : per 258 = 102 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p259 : per 259 = 114 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p260 : per 260 = 86 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p262 : per 262 = 131 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p263 : per 263 = 28 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p264 : per 264 = 18 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p265 : per 265 = 126 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p266 : per 266 = 45 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p267 : per 267 = 11 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p268 : per 268 = 106 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p269 : per 269 = 41 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p270 : per 270 = 106 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p271 : per 271 = 135 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p272 : per 272 = 90 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p273 : per 273 = 3 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p274 : per 274 = 137 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p275 : per 275 = 28 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p276 : per 276 = 126 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p277 : per 277 = 16 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p278 : per 278 = 16 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p279 : per 279 = 139 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p280 : per 280 = 42 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p281 : per 281 = 18 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p282 : per 282 = 141 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p283 : per 283 = 3 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p284 : per 284 = 26 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p287 : per 287 = 94 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p288 : per 288 = 110 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p290 : per 290 = 50 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p291 : per 291 = 122 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p292 : per 292 = 130 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p293 : per 293 = 2 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p294 : per 294 = 147 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p295 : per 295 = 44 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p296 : per 296 = 98 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p298 : per 298 = 10 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p299 : per 299 = 98 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p300 : per 300 = 150 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p302 : per 302 = 17 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p303 : per 303 = 110 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p304 : per 304 = 152 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p305 : per 305 = 38 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p306 : per 306 = 138 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p307 : per 307 = 153 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p308 : per 308 = 10 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p310 : per 310 = 155 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p311 : per 311 = 98 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p312 : per 312 = 14 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p313 : per 313 = 125 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p314 : per 314 = 23 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p315 : per 315 = 32 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p317 : per 317 = 47 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p318 : per 318 = 12 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p319 : per 319 = 42 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p320 : per 320 = 106 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p323 : per 323 = 12 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p324 : per 324 = 162 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p325 : per 325 = 67 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p326 : per 326 = 16 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p327 : per 327 = 163 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p328 : per 328 = 130 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p329 : per 329 = 4 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p330 : per 330 = 165 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p332 : per 332 = 10 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p333 : per 333 = 16 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p334 : per 334 = 154 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p335 : per 335 = 36 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p336 : per 336 = 34 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p338 : per 338 = 90 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p339 : per 339 = 169 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p340 : per 340 = 22 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p341 : per 341 = 51 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p343 : per 343 = 15 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p344 : per 344 = 40 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p345 : per 345 = 31 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p347 : per 347 = 12 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p348 : per 348 = 138 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p349 : per 349 = 14 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p350 : per 350 = 26 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p351 : per 351 = 175 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p352 : per 352 = 16 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p353 : per 353 = 40 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p354 : per 354 = 150 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p355 : per 355 = 177 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p356 : per 356 = 34 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p357 : per 357 = 26 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p358 : per 358 = 32 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p359 : per 359 = 118 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p360 : per 360 = 180 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p361 : per 361 = 26 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p362 : per 362 = 14 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p363 : per 363 = 31 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p365 : per 365 = 121 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p366 : per 366 = 28 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p368 : per 368 = 44 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p369 : per 369 = 77 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p371 : per 371 = 16 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p372 : per 372 = 186 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p373 : per 373 = 33 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p374 : per 374 = 65 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p375 : per 375 = 158 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p376 : per 376 = 188 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p377 : per 377 = 9 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p378 : per 378 = 28 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p379 : per 379 = 189 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p380 : per 380 = 56 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p382 : per 382 = 16 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p383 : per 383 = 14 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p384 : per 384 = 174 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p386 : per 386 = 8 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p387 : per 387 = 193 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p388 : per 388 = 10 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p389 : per 389 = 16 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p390 : per 390 = 90 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p391 : per 391 = 36 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p392 : per 392 = 126 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p393 : per 393 = 9 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p394 : per 394 = 197 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p395 : per 395 = 130 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p396 : per 396 = 46 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p397 : per 397 = 17 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p398 : per 398 = 28 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p399 : per 399 = 199 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p400 : per 400 = 94 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p401 : per 401 = 34 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p402 : per 402 = 48 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p403 : per 403 = 66 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p404 : per 404 = 134 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p407 : per 407 = 134 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p408 : per 408 = 162 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p409 : per 409 = 29 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p410 : per 410 = 4 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p412 : per 412 = 206 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p413 : per 413 = 6 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p414 : per 414 = 207 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p416 : per 416 = 50 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p417 : per 417 = 84 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p418 : per 418 = 166 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p419 : per 419 = 44 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p420 : per 420 = 210 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p421 : per 421 = 203 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p422 : per 422 = 15 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p423 : per 423 = 37 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p424 : per 424 = 166 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p425 : per 425 = 23 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p426 : per 426 = 198 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p427 : per 427 = 213 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p428 : per 428 = 16 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p430 : per 430 = 215 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p431 : per 431 = 28 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p432 : per 432 = 216 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p433 : per 433 = 37 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p434 : per 434 = 68 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p435 : per 435 = 194 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p436 : per 436 = 62 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p437 : per 437 = 20 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p438 : per 438 = 150 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p439 : per 439 = 219 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p440 : per 440 = 146 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p442 : per 442 = 221 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p443 : per 443 = 56 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p444 : per 444 = 222 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p445 : per 445 = 8 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p446 : per 446 = 69 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p447 : per 447 = 206 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p448 : per 448 = 178 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p449 : per 449 = 62 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p450 : per 450 = 70 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p451 : per 451 = 56 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p452 : per 452 = 22 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p453 : per 453 = 47 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p454 : per 454 = 227 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p455 : per 455 = 150 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p457 : per 457 = 99 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p458 : per 458 = 28 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p459 : per 459 = 194 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p461 : per 461 = 25 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p462 : per 462 = 210 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p463 : per 463 = 43 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p464 : per 464 = 50 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p466 : per 466 = 66 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p467 : per 467 = 154 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p468 : per 468 = 16 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p470 : per 470 = 82 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p471 : per 471 = 235 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p472 : per 472 = 114 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p473 : per 473 = 20 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p474 : per 474 = 237 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p475 : per 475 = 16 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p476 : per 476 = 158 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p478 : per 478 = 190 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p479 : per 479 = 70 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p480 : per 480 = 106 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p481 : per 481 = 78 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p482 : per 482 = 85 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p483 : per 483 = 42 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p484 : per 484 = 242 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p485 : per 485 = 32 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p487 : per 487 = 64 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p488 : per 488 = 30 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p490 : per 490 = 58 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p491 : per 491 = 14 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p492 : per 492 = 246 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p493 : per 493 = 49 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p494 : per 494 = 70 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p495 : per 495 = 76 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p496 : per 496 = 248 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p497 : per 497 = 3 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p498 : per 498 = 198 :=
  per_eq (by decide) (by decide +kernel)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem p500 : per 500 = 14 :=
  per_eq (by decide) (by decide +kernel)

private theorem b0 (n : ℕ) (hl : 2 ≤ n) (hu : n ≤ 26) :
    claim n := by
  interval_cases n
  · intro _; norm_num
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 4) (by decide) (by decide) p5 p4 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 6) (by decide) (by decide) p8 p6 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 10) (by decide) (by decide) p11 p10 (by decide)
  · intro _; norm_num
  · exact covered (j := 12) (by decide) (by decide) p13 p12 (by decide)
  · exact covered (j := 12) (by decide) (by decide) p14 p12 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 15) (by decide) (by decide) p17 p15 (by decide)
  · exact covered (j := 15) (by decide) (by decide) p18 p15 (by decide)
  · intro _; norm_num
  · exact covered (j := 19) (by decide) (by decide) p20 p19 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 19) (by decide) (by decide) p23 p19 (by decide)
  · intro _; norm_num
  · exact covered (j := 24) (by decide) (by decide) p25 p24 (by decide)
  · exact covered (j := 24) (by decide) (by decide) p26 p24 (by decide)

private theorem b1 (n : ℕ) (hl : 27 ≤ n) (hu : n ≤ 51) :
    claim n := by
  interval_cases n
  · intro _; norm_num
  · exact covered (j := 27) (by decide) (by decide) p28 p27 (by decide)
  · exact covered (j := 27) (by decide) (by decide) p29 p27 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 30) (by decide) (by decide) p32 p30 (by decide)
  · exact covered (j := 30) (by decide) (by decide) p33 p30 (by decide)
  · intro _; norm_num
  · exact covered (j := 34) (by decide) (by decide) p35 p34 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 36) (by decide) (by decide) p38 p36 (by decide)
  · exact covered (j := 36) (by decide) (by decide) p39 p36 (by decide)
  · intro _; norm_num
  · exact covered (j := 40) (by decide) (by decide) p41 p40 (by decide)
  · intro _; norm_num
  · exact covered (j := 42) (by decide) (by decide) p43 p42 (by decide)
  · exact covered (j := 42) (by decide) (by decide) p44 p42 (by decide)
  · intro _; norm_num
  · exact covered (j := 42) (by decide) (by decide) p46 p42 (by decide)
  · exact covered (j := 42) (by decide) (by decide) p47 p42 (by decide)
  · exact covered (j := 42) (by decide) (by decide) p48 p42 (by decide)
  · intro _; norm_num
  · exact covered (j := 42) (by decide) (by decide) p50 p42 (by decide)
  · intro _; norm_num

private theorem b2 (n : ℕ) (hl : 52 ≤ n) (hu : n ≤ 76) :
    claim n := by
  interval_cases n
  · intro _; norm_num
  · exact covered (j := 52) (by decide) (by decide) p53 p52 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 54) (by decide) (by decide) p56 p54 (by decide)
  · intro _; norm_num
  · exact covered (j := 54) (by decide) (by decide) p58 p54 (by decide)
  · exact covered (j := 54) (by decide) (by decide) p59 p54 (by decide)
  · exact covered (j := 54) (by decide) (by decide) p60 p54 (by decide)
  · exact covered (j := 54) (by decide) (by decide) p61 p54 (by decide)
  · exact covered (j := 54) (by decide) (by decide) p62 p54 (by decide)
  · exact covered (j := 54) (by decide) (by decide) p63 p54 (by decide)
  · intro _; norm_num
  · exact covered (j := 54) (by decide) (by decide) p65 p54 (by decide)
  · intro _; norm_num
  · exact covered (j := 66) (by decide) (by decide) p67 p66 (by decide)
  · exact covered (j := 66) (by decide) (by decide) p68 p66 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 70) (by decide) (by decide) p71 p70 (by decide)
  · exact covered (j := 70) (by decide) (by decide) p72 p70 (by decide)
  · exact covered (j := 70) (by decide) (by decide) p73 p70 (by decide)
  · exact covered (j := 70) (by decide) (by decide) p74 p70 (by decide)
  · intro _; norm_num
  · intro _; norm_num

private theorem b3 (n : ℕ) (hl : 77 ≤ n) (hu : n ≤ 101) :
    claim n := by
  interval_cases n
  · exact covered (j := 75) (by decide) (by decide) p77 p75 (by decide)
  · exact covered (j := 75) (by decide) (by decide) p78 p75 (by decide)
  · intro _; norm_num
  · exact covered (j := 75) (by decide) (by decide) p80 p75 (by decide)
  · exact covered (j := 75) (by decide) (by decide) p81 p75 (by decide)
  · intro _; norm_num
  · exact covered (j := 82) (by decide) (by decide) p83 p82 (by decide)
  · intro _; norm_num
  · exact covered (j := 84) (by decide) (by decide) p85 p84 (by decide)
  · exact covered (j := 84) (by decide) (by decide) p86 p84 (by decide)
  · intro _; norm_num
  · exact covered (j := 87) (by decide) (by decide) p88 p87 (by decide)
  · exact covered (j := 87) (by decide) (by decide) p89 p87 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 90) (by decide) (by decide) p92 p90 (by decide)
  · exact covered (j := 90) (by decide) (by decide) p93 p90 (by decide)
  · exact covered (j := 90) (by decide) (by decide) p94 p90 (by decide)
  · exact covered (j := 90) (by decide) (by decide) p95 p90 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 96) (by decide) (by decide) p98 p96 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 100) (by decide) (by decide) p101 p100 (by decide)

private theorem b4 (n : ℕ) (hl : 102 ≤ n) (hu : n ≤ 126) :
    claim n := by
  interval_cases n
  · exact covered (j := 100) (by decide) (by decide) p102 p100 (by decide)
  · exact covered (j := 100) (by decide) (by decide) p103 p100 (by decide)
  · exact covered (j := 100) (by decide) (by decide) p104 p100 (by decide)
  · exact covered (j := 100) (by decide) (by decide) p105 p100 (by decide)
  · intro _; norm_num
  · exact covered (j := 106) (by decide) (by decide) p107 p106 (by decide)
  · exact covered (j := 106) (by decide) (by decide) p108 p106 (by decide)
  · exact covered (j := 106) (by decide) (by decide) p109 p106 (by decide)
  · exact covered (j := 106) (by decide) (by decide) p110 p106 (by decide)
  · exact covered (j := 106) (by decide) (by decide) p111 p106 (by decide)
  · intro _; norm_num
  · exact covered (j := 106) (by decide) (by decide) p113 p106 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 114) (by decide) (by decide) p116 p114 (by decide)
  · intro _; norm_num
  · exact covered (j := 114) (by decide) (by decide) p118 p114 (by decide)
  · exact covered (j := 114) (by decide) (by decide) p119 p114 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 120) (by decide) (by decide) p122 p120 (by decide)
  · exact covered (j := 120) (by decide) (by decide) p123 p120 (by decide)
  · exact covered (j := 120) (by decide) (by decide) p124 p120 (by decide)
  · exact covered (j := 120) (by decide) (by decide) p125 p120 (by decide)
  · intro _; norm_num

private theorem b5 (n : ℕ) (hl : 127 ≤ n) (hu : n ≤ 151) :
    claim n := by
  interval_cases n
  · exact covered (j := 120) (by decide) (by decide) p127 p120 (by decide)
  · exact covered (j := 120) (by decide) (by decide) p128 p120 (by decide)
  · intro _; norm_num
  · exact covered (j := 120) (by decide) (by decide) p130 p120 (by decide)
  · exact covered (j := 120) (by decide) (by decide) p131 p120 (by decide)
  · intro _; norm_num
  · exact covered (j := 132) (by decide) (by decide) p133 p132 (by decide)
  · exact covered (j := 132) (by decide) (by decide) p134 p132 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 136) (by decide) (by decide) p137 p136 (by decide)
  · exact covered (j := 136) (by decide) (by decide) p138 p136 (by decide)
  · intro _; norm_num
  · exact covered (j := 136) (by decide) (by decide) p140 p136 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 136) (by decide) (by decide) p143 p136 (by decide)
  · exact covered (j := 136) (by decide) (by decide) p144 p136 (by decide)
  · exact covered (j := 136) (by decide) (by decide) p145 p136 (by decide)
  · exact covered (j := 136) (by decide) (by decide) p146 p136 (by decide)
  · intro _; norm_num
  · exact covered (j := 147) (by decide) (by decide) p148 p147 (by decide)
  · exact covered (j := 147) (by decide) (by decide) p149 p147 (by decide)
  · exact covered (j := 147) (by decide) (by decide) p150 p147 (by decide)
  · exact covered (j := 147) (by decide) (by decide) p151 p147 (by decide)

private theorem b6 (n : ℕ) (hl : 152 ≤ n) (hu : n ≤ 176) :
    claim n := by
  interval_cases n
  · exact covered (j := 147) (by decide) (by decide) p152 p147 (by decide)
  · exact covered (j := 147) (by decide) (by decide) p153 p147 (by decide)
  · intro _; norm_num
  · exact covered (j := 147) (by decide) (by decide) p155 p147 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 156) (by decide) (by decide) p158 p156 (by decide)
  · intro _; norm_num
  · exact covered (j := 159) (by decide) (by decide) p160 p159 (by decide)
  · exact covered (j := 159) (by decide) (by decide) p161 p159 (by decide)
  · exact covered (j := 159) (by decide) (by decide) p162 p159 (by decide)
  · exact covered (j := 159) (by decide) (by decide) p163 p159 (by decide)
  · exact covered (j := 159) (by decide) (by decide) p164 p159 (by decide)
  · exact covered (j := 159) (by decide) (by decide) p165 p159 (by decide)
  · intro _; norm_num
  · exact covered (j := 159) (by decide) (by decide) p167 p159 (by decide)
  · exact covered (j := 159) (by decide) (by decide) p168 p159 (by decide)
  · intro _; norm_num
  · exact covered (j := 159) (by decide) (by decide) p170 p159 (by decide)
  · exact covered (j := 159) (by decide) (by decide) p171 p159 (by decide)
  · exact covered (j := 159) (by decide) (by decide) p172 p159 (by decide)
  · exact covered (j := 159) (by decide) (by decide) p173 p159 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 174) (by decide) (by decide) p176 p174 (by decide)

private theorem b7 (n : ℕ) (hl : 177 ≤ n) (hu : n ≤ 201) :
    claim n := by
  interval_cases n
  · intro _; norm_num
  · exact covered (j := 174) (by decide) (by decide) p178 p174 (by decide)
  · exact covered (j := 174) (by decide) (by decide) p179 p174 (by decide)
  · intro _; norm_num
  · exact covered (j := 180) (by decide) (by decide) p181 p180 (by decide)
  · exact covered (j := 180) (by decide) (by decide) p182 p180 (by decide)
  · exact covered (j := 180) (by decide) (by decide) p183 p180 (by decide)
  · intro _; norm_num
  · exact covered (j := 184) (by decide) (by decide) p185 p184 (by decide)
  · exact covered (j := 184) (by decide) (by decide) p186 p184 (by decide)
  · intro _; norm_num
  · exact covered (j := 187) (by decide) (by decide) p188 p187 (by decide)
  · exact covered (j := 187) (by decide) (by decide) p189 p187 (by decide)
  · intro _; norm_num
  · exact covered (j := 190) (by decide) (by decide) p191 p190 (by decide)
  · intro _; norm_num
  · exact covered (j := 192) (by decide) (by decide) p193 p192 (by decide)
  · exact covered (j := 192) (by decide) (by decide) p194 p192 (by decide)
  · intro _; norm_num
  · exact covered (j := 195) (by decide) (by decide) p196 p195 (by decide)
  · exact covered (j := 195) (by decide) (by decide) p197 p195 (by decide)
  · exact covered (j := 195) (by decide) (by decide) p198 p195 (by decide)
  · intro _; norm_num
  · exact covered (j := 195) (by decide) (by decide) p200 p195 (by decide)
  · intro _; norm_num

private theorem b8 (n : ℕ) (hl : 202 ≤ n) (hu : n ≤ 226) :
    claim n := by
  interval_cases n
  · exact covered (j := 195) (by decide) (by decide) p202 p195 (by decide)
  · exact covered (j := 195) (by decide) (by decide) p203 p195 (by decide)
  · exact covered (j := 195) (by decide) (by decide) p204 p195 (by decide)
  · intro _; norm_num
  · exact covered (j := 195) (by decide) (by decide) p206 p195 (by decide)
  · exact covered (j := 195) (by decide) (by decide) p207 p195 (by decide)
  · exact covered (j := 195) (by decide) (by decide) p208 p195 (by decide)
  · exact covered (j := 195) (by decide) (by decide) p209 p195 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 210) (by decide) (by decide) p212 p210 (by decide)
  · exact covered (j := 210) (by decide) (by decide) p213 p210 (by decide)
  · exact covered (j := 210) (by decide) (by decide) p214 p210 (by decide)
  · exact covered (j := 210) (by decide) (by decide) p215 p210 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 210) (by decide) (by decide) p218 p210 (by decide)
  · exact covered (j := 210) (by decide) (by decide) p219 p210 (by decide)
  · intro _; norm_num
  · exact covered (j := 210) (by decide) (by decide) p221 p210 (by decide)
  · intro _; norm_num
  · exact covered (j := 222) (by decide) (by decide) p223 p222 (by decide)
  · exact covered (j := 222) (by decide) (by decide) p224 p222 (by decide)
  · intro _; norm_num
  · exact covered (j := 222) (by decide) (by decide) p226 p222 (by decide)

private theorem b9 (n : ℕ) (hl : 227 ≤ n) (hu : n ≤ 251) :
    claim n := by
  interval_cases n
  · exact covered (j := 222) (by decide) (by decide) p227 p222 (by decide)
  · exact covered (j := 222) (by decide) (by decide) p228 p222 (by decide)
  · intro _; norm_num
  · exact covered (j := 222) (by decide) (by decide) p230 p222 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 232) (by decide) (by decide) p233 p232 (by decide)
  · intro _; norm_num
  · exact covered (j := 234) (by decide) (by decide) p235 p234 (by decide)
  · exact covered (j := 234) (by decide) (by decide) p236 p234 (by decide)
  · exact covered (j := 234) (by decide) (by decide) p237 p234 (by decide)
  · exact covered (j := 234) (by decide) (by decide) p238 p234 (by decide)
  · exact covered (j := 234) (by decide) (by decide) p239 p234 (by decide)
  · intro _; norm_num
  · exact covered (j := 240) (by decide) (by decide) p241 p240 (by decide)
  · exact covered (j := 240) (by decide) (by decide) p242 p240 (by decide)
  · exact covered (j := 240) (by decide) (by decide) p243 p240 (by decide)
  · intro _; norm_num
  · exact covered (j := 244) (by decide) (by decide) p245 p244 (by decide)
  · intro _; norm_num
  · exact covered (j := 246) (by decide) (by decide) p247 p246 (by decide)
  · exact covered (j := 246) (by decide) (by decide) p248 p246 (by decide)
  · exact covered (j := 246) (by decide) (by decide) p249 p246 (by decide)
  · intro _; norm_num
  · exact covered (j := 246) (by decide) (by decide) p251 p246 (by decide)

private theorem b10 (n : ℕ) (hl : 252 ≤ n) (hu : n ≤ 276) :
    claim n := by
  interval_cases n
  · intro _; norm_num
  · exact covered (j := 252) (by decide) (by decide) p253 p252 (by decide)
  · exact covered (j := 252) (by decide) (by decide) p254 p252 (by decide)
  · intro _; norm_num
  · exact covered (j := 255) (by decide) (by decide) p256 p255 (by decide)
  · exact covered (j := 255) (by decide) (by decide) p257 p255 (by decide)
  · exact covered (j := 255) (by decide) (by decide) p258 p255 (by decide)
  · exact covered (j := 255) (by decide) (by decide) p259 p255 (by decide)
  · exact covered (j := 255) (by decide) (by decide) p260 p255 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 262) (by decide) (by decide) p263 p262 (by decide)
  · exact covered (j := 262) (by decide) (by decide) p264 p262 (by decide)
  · exact covered (j := 262) (by decide) (by decide) p265 p262 (by decide)
  · exact covered (j := 262) (by decide) (by decide) p266 p262 (by decide)
  · exact covered (j := 262) (by decide) (by decide) p267 p262 (by decide)
  · exact covered (j := 262) (by decide) (by decide) p268 p262 (by decide)
  · exact covered (j := 262) (by decide) (by decide) p269 p262 (by decide)
  · exact covered (j := 262) (by decide) (by decide) p270 p262 (by decide)
  · intro _; norm_num
  · exact covered (j := 271) (by decide) (by decide) p272 p271 (by decide)
  · exact covered (j := 271) (by decide) (by decide) p273 p271 (by decide)
  · intro _; norm_num
  · exact covered (j := 274) (by decide) (by decide) p275 p274 (by decide)
  · exact covered (j := 274) (by decide) (by decide) p276 p274 (by decide)

private theorem b11 (n : ℕ) (hl : 277 ≤ n) (hu : n ≤ 301) :
    claim n := by
  interval_cases n
  · exact covered (j := 274) (by decide) (by decide) p277 p274 (by decide)
  · exact covered (j := 274) (by decide) (by decide) p278 p274 (by decide)
  · intro _; norm_num
  · exact covered (j := 279) (by decide) (by decide) p280 p279 (by decide)
  · exact covered (j := 279) (by decide) (by decide) p281 p279 (by decide)
  · intro _; norm_num
  · exact covered (j := 282) (by decide) (by decide) p283 p282 (by decide)
  · exact covered (j := 282) (by decide) (by decide) p284 p282 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 282) (by decide) (by decide) p287 p282 (by decide)
  · exact covered (j := 282) (by decide) (by decide) p288 p282 (by decide)
  · intro _; norm_num
  · exact covered (j := 282) (by decide) (by decide) p290 p282 (by decide)
  · exact covered (j := 282) (by decide) (by decide) p291 p282 (by decide)
  · exact covered (j := 282) (by decide) (by decide) p292 p282 (by decide)
  · exact covered (j := 282) (by decide) (by decide) p293 p282 (by decide)
  · intro _; norm_num
  · exact covered (j := 294) (by decide) (by decide) p295 p294 (by decide)
  · exact covered (j := 294) (by decide) (by decide) p296 p294 (by decide)
  · intro _; norm_num
  · exact covered (j := 294) (by decide) (by decide) p298 p294 (by decide)
  · exact covered (j := 294) (by decide) (by decide) p299 p294 (by decide)
  · intro _; norm_num
  · intro _; norm_num

private theorem b12 (n : ℕ) (hl : 302 ≤ n) (hu : n ≤ 326) :
    claim n := by
  interval_cases n
  · exact covered (j := 300) (by decide) (by decide) p302 p300 (by decide)
  · exact covered (j := 300) (by decide) (by decide) p303 p300 (by decide)
  · intro _; norm_num
  · exact covered (j := 304) (by decide) (by decide) p305 p304 (by decide)
  · exact covered (j := 304) (by decide) (by decide) p306 p304 (by decide)
  · intro _; norm_num
  · exact covered (j := 307) (by decide) (by decide) p308 p307 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 310) (by decide) (by decide) p311 p310 (by decide)
  · exact covered (j := 310) (by decide) (by decide) p312 p310 (by decide)
  · exact covered (j := 310) (by decide) (by decide) p313 p310 (by decide)
  · exact covered (j := 310) (by decide) (by decide) p314 p310 (by decide)
  · exact covered (j := 310) (by decide) (by decide) p315 p310 (by decide)
  · intro _; norm_num
  · exact covered (j := 310) (by decide) (by decide) p317 p310 (by decide)
  · exact covered (j := 310) (by decide) (by decide) p318 p310 (by decide)
  · exact covered (j := 310) (by decide) (by decide) p319 p310 (by decide)
  · exact covered (j := 310) (by decide) (by decide) p320 p310 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 310) (by decide) (by decide) p323 p310 (by decide)
  · intro _; norm_num
  · exact covered (j := 324) (by decide) (by decide) p325 p324 (by decide)
  · exact covered (j := 324) (by decide) (by decide) p326 p324 (by decide)

private theorem b13 (n : ℕ) (hl : 327 ≤ n) (hu : n ≤ 351) :
    claim n := by
  interval_cases n
  · intro _; norm_num
  · exact covered (j := 327) (by decide) (by decide) p328 p327 (by decide)
  · exact covered (j := 327) (by decide) (by decide) p329 p327 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 330) (by decide) (by decide) p332 p330 (by decide)
  · exact covered (j := 330) (by decide) (by decide) p333 p330 (by decide)
  · exact covered (j := 330) (by decide) (by decide) p334 p330 (by decide)
  · exact covered (j := 330) (by decide) (by decide) p335 p330 (by decide)
  · exact covered (j := 330) (by decide) (by decide) p336 p330 (by decide)
  · intro _; norm_num
  · exact covered (j := 330) (by decide) (by decide) p338 p330 (by decide)
  · intro _; norm_num
  · exact covered (j := 339) (by decide) (by decide) p340 p339 (by decide)
  · exact covered (j := 339) (by decide) (by decide) p341 p339 (by decide)
  · intro _; norm_num
  · exact covered (j := 339) (by decide) (by decide) p343 p339 (by decide)
  · exact covered (j := 339) (by decide) (by decide) p344 p339 (by decide)
  · exact covered (j := 339) (by decide) (by decide) p345 p339 (by decide)
  · intro _; norm_num
  · exact covered (j := 339) (by decide) (by decide) p347 p339 (by decide)
  · exact covered (j := 339) (by decide) (by decide) p348 p339 (by decide)
  · exact covered (j := 339) (by decide) (by decide) p349 p339 (by decide)
  · exact covered (j := 339) (by decide) (by decide) p350 p339 (by decide)
  · intro _; norm_num

private theorem b14 (n : ℕ) (hl : 352 ≤ n) (hu : n ≤ 376) :
    claim n := by
  interval_cases n
  · exact covered (j := 351) (by decide) (by decide) p352 p351 (by decide)
  · exact covered (j := 351) (by decide) (by decide) p353 p351 (by decide)
  · exact covered (j := 351) (by decide) (by decide) p354 p351 (by decide)
  · intro _; norm_num
  · exact covered (j := 355) (by decide) (by decide) p356 p355 (by decide)
  · exact covered (j := 355) (by decide) (by decide) p357 p355 (by decide)
  · exact covered (j := 355) (by decide) (by decide) p358 p355 (by decide)
  · exact covered (j := 355) (by decide) (by decide) p359 p355 (by decide)
  · intro _; norm_num
  · exact covered (j := 360) (by decide) (by decide) p361 p360 (by decide)
  · exact covered (j := 360) (by decide) (by decide) p362 p360 (by decide)
  · exact covered (j := 360) (by decide) (by decide) p363 p360 (by decide)
  · intro _; norm_num
  · exact covered (j := 360) (by decide) (by decide) p365 p360 (by decide)
  · exact covered (j := 360) (by decide) (by decide) p366 p360 (by decide)
  · intro _; norm_num
  · exact covered (j := 360) (by decide) (by decide) p368 p360 (by decide)
  · exact covered (j := 360) (by decide) (by decide) p369 p360 (by decide)
  · intro _; norm_num
  · exact covered (j := 360) (by decide) (by decide) p371 p360 (by decide)
  · intro _; norm_num
  · exact covered (j := 372) (by decide) (by decide) p373 p372 (by decide)
  · exact covered (j := 372) (by decide) (by decide) p374 p372 (by decide)
  · exact covered (j := 372) (by decide) (by decide) p375 p372 (by decide)
  · intro _; norm_num

private theorem b15 (n : ℕ) (hl : 377 ≤ n) (hu : n ≤ 401) :
    claim n := by
  interval_cases n
  · exact covered (j := 376) (by decide) (by decide) p377 p376 (by decide)
  · exact covered (j := 376) (by decide) (by decide) p378 p376 (by decide)
  · intro _; norm_num
  · exact covered (j := 379) (by decide) (by decide) p380 p379 (by decide)
  · intro _; norm_num
  · exact covered (j := 379) (by decide) (by decide) p382 p379 (by decide)
  · exact covered (j := 379) (by decide) (by decide) p383 p379 (by decide)
  · exact covered (j := 379) (by decide) (by decide) p384 p379 (by decide)
  · intro _; norm_num
  · exact covered (j := 379) (by decide) (by decide) p386 p379 (by decide)
  · intro _; norm_num
  · exact covered (j := 387) (by decide) (by decide) p388 p387 (by decide)
  · exact covered (j := 387) (by decide) (by decide) p389 p387 (by decide)
  · exact covered (j := 387) (by decide) (by decide) p390 p387 (by decide)
  · exact covered (j := 387) (by decide) (by decide) p391 p387 (by decide)
  · exact covered (j := 387) (by decide) (by decide) p392 p387 (by decide)
  · exact covered (j := 387) (by decide) (by decide) p393 p387 (by decide)
  · intro _; norm_num
  · exact covered (j := 394) (by decide) (by decide) p395 p394 (by decide)
  · exact covered (j := 394) (by decide) (by decide) p396 p394 (by decide)
  · exact covered (j := 394) (by decide) (by decide) p397 p394 (by decide)
  · exact covered (j := 394) (by decide) (by decide) p398 p394 (by decide)
  · intro _; norm_num
  · exact covered (j := 399) (by decide) (by decide) p400 p399 (by decide)
  · exact covered (j := 399) (by decide) (by decide) p401 p399 (by decide)

private theorem b16 (n : ℕ) (hl : 402 ≤ n) (hu : n ≤ 426) :
    claim n := by
  interval_cases n
  · exact covered (j := 399) (by decide) (by decide) p402 p399 (by decide)
  · exact covered (j := 399) (by decide) (by decide) p403 p399 (by decide)
  · exact covered (j := 399) (by decide) (by decide) p404 p399 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 399) (by decide) (by decide) p407 p399 (by decide)
  · exact covered (j := 399) (by decide) (by decide) p408 p399 (by decide)
  · exact covered (j := 399) (by decide) (by decide) p409 p399 (by decide)
  · exact covered (j := 399) (by decide) (by decide) p410 p399 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 412) (by decide) (by decide) p413 p412 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 414) (by decide) (by decide) p416 p414 (by decide)
  · exact covered (j := 414) (by decide) (by decide) p417 p414 (by decide)
  · exact covered (j := 414) (by decide) (by decide) p418 p414 (by decide)
  · exact covered (j := 414) (by decide) (by decide) p419 p414 (by decide)
  · intro _; norm_num
  · exact covered (j := 420) (by decide) (by decide) p421 p420 (by decide)
  · exact covered (j := 420) (by decide) (by decide) p422 p420 (by decide)
  · exact covered (j := 420) (by decide) (by decide) p423 p420 (by decide)
  · exact covered (j := 420) (by decide) (by decide) p424 p420 (by decide)
  · exact covered (j := 420) (by decide) (by decide) p425 p420 (by decide)
  · exact covered (j := 420) (by decide) (by decide) p426 p420 (by decide)

private theorem b17 (n : ℕ) (hl : 427 ≤ n) (hu : n ≤ 451) :
    claim n := by
  interval_cases n
  · intro _; norm_num
  · exact covered (j := 427) (by decide) (by decide) p428 p427 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 430) (by decide) (by decide) p431 p430 (by decide)
  · intro _; norm_num
  · exact covered (j := 432) (by decide) (by decide) p433 p432 (by decide)
  · exact covered (j := 432) (by decide) (by decide) p434 p432 (by decide)
  · exact covered (j := 432) (by decide) (by decide) p435 p432 (by decide)
  · exact covered (j := 432) (by decide) (by decide) p436 p432 (by decide)
  · exact covered (j := 432) (by decide) (by decide) p437 p432 (by decide)
  · exact covered (j := 432) (by decide) (by decide) p438 p432 (by decide)
  · intro _; norm_num
  · exact covered (j := 439) (by decide) (by decide) p440 p439 (by decide)
  · intro _; norm_num
  · intro _; norm_num
  · exact covered (j := 442) (by decide) (by decide) p443 p442 (by decide)
  · intro _; norm_num
  · exact covered (j := 444) (by decide) (by decide) p445 p444 (by decide)
  · exact covered (j := 444) (by decide) (by decide) p446 p444 (by decide)
  · exact covered (j := 444) (by decide) (by decide) p447 p444 (by decide)
  · exact covered (j := 444) (by decide) (by decide) p448 p444 (by decide)
  · exact covered (j := 444) (by decide) (by decide) p449 p444 (by decide)
  · exact covered (j := 444) (by decide) (by decide) p450 p444 (by decide)
  · exact covered (j := 444) (by decide) (by decide) p451 p444 (by decide)

private theorem b18 (n : ℕ) (hl : 452 ≤ n) (hu : n ≤ 476) :
    claim n := by
  interval_cases n
  · exact covered (j := 444) (by decide) (by decide) p452 p444 (by decide)
  · exact covered (j := 444) (by decide) (by decide) p453 p444 (by decide)
  · intro _; norm_num
  · exact covered (j := 454) (by decide) (by decide) p455 p454 (by decide)
  · intro _; norm_num
  · exact covered (j := 454) (by decide) (by decide) p457 p454 (by decide)
  · exact covered (j := 454) (by decide) (by decide) p458 p454 (by decide)
  · exact covered (j := 454) (by decide) (by decide) p459 p454 (by decide)
  · intro _; norm_num
  · exact covered (j := 454) (by decide) (by decide) p461 p454 (by decide)
  · exact covered (j := 454) (by decide) (by decide) p462 p454 (by decide)
  · exact covered (j := 454) (by decide) (by decide) p463 p454 (by decide)
  · exact covered (j := 454) (by decide) (by decide) p464 p454 (by decide)
  · intro _; norm_num
  · exact covered (j := 454) (by decide) (by decide) p466 p454 (by decide)
  · exact covered (j := 454) (by decide) (by decide) p467 p454 (by decide)
  · exact covered (j := 454) (by decide) (by decide) p468 p454 (by decide)
  · intro _; norm_num
  · exact covered (j := 454) (by decide) (by decide) p470 p454 (by decide)
  · intro _; norm_num
  · exact covered (j := 471) (by decide) (by decide) p472 p471 (by decide)
  · exact covered (j := 471) (by decide) (by decide) p473 p471 (by decide)
  · intro _; norm_num
  · exact covered (j := 474) (by decide) (by decide) p475 p474 (by decide)
  · exact covered (j := 474) (by decide) (by decide) p476 p474 (by decide)

private theorem b19 (n : ℕ) (hl : 477 ≤ n) (hu : n ≤ 500) :
    claim n := by
  interval_cases n
  · intro _; norm_num
  · exact covered (j := 474) (by decide) (by decide) p478 p474 (by decide)
  · exact covered (j := 474) (by decide) (by decide) p479 p474 (by decide)
  · exact covered (j := 474) (by decide) (by decide) p480 p474 (by decide)
  · exact covered (j := 474) (by decide) (by decide) p481 p474 (by decide)
  · exact covered (j := 474) (by decide) (by decide) p482 p474 (by decide)
  · exact covered (j := 474) (by decide) (by decide) p483 p474 (by decide)
  · intro _; norm_num
  · exact covered (j := 484) (by decide) (by decide) p485 p484 (by decide)
  · intro _; norm_num
  · exact covered (j := 484) (by decide) (by decide) p487 p484 (by decide)
  · exact covered (j := 484) (by decide) (by decide) p488 p484 (by decide)
  · intro _; norm_num
  · exact covered (j := 484) (by decide) (by decide) p490 p484 (by decide)
  · exact covered (j := 484) (by decide) (by decide) p491 p484 (by decide)
  · intro _; norm_num
  · exact covered (j := 492) (by decide) (by decide) p493 p492 (by decide)
  · exact covered (j := 492) (by decide) (by decide) p494 p492 (by decide)
  · exact covered (j := 492) (by decide) (by decide) p495 p492 (by decide)
  · intro _; norm_num
  · exact covered (j := 496) (by decide) (by decide) p497 p496 (by decide)
  · exact covered (j := 496) (by decide) (by decide) p498 p496 (by decide)
  · intro _; norm_num
  · exact covered (j := 496) (by decide) (by decide) p500 p496 (by decide)

theorem OMA.solution : OMA.R_oeis_a179481_R1.H1 := by
  intro n hn hmax
  let b := (n - 2) / 25
  have hb : b < 20 := by dsimp [b]; omega
  have hl : 25 * b + 2 ≤ n := by dsimp [b]; omega
  have hu : n ≤ 25 * b + 26 := by dsimp [b]; omega
  change claim n
  clear_value b
  interval_cases b
  · exact b0 n (by omega) (by omega)
  · exact b1 n (by omega) (by omega)
  · exact b2 n (by omega) (by omega)
  · exact b3 n (by omega) (by omega)
  · exact b4 n (by omega) (by omega)
  · exact b5 n (by omega) (by omega)
  · exact b6 n (by omega) (by omega)
  · exact b7 n (by omega) (by omega)
  · exact b8 n (by omega) (by omega)
  · exact b9 n (by omega) (by omega)
  · exact b10 n (by omega) (by omega)
  · exact b11 n (by omega) (by omega)
  · exact b12 n (by omega) (by omega)
  · exact b13 n (by omega) (by omega)
  · exact b14 n (by omega) (by omega)
  · exact b15 n (by omega) (by omega)
  · exact b16 n (by omega) (by omega)
  · exact b17 n (by omega) (by omega)
  · exact b18 n (by omega) (by omega)
  · exact b19 n (by omega) (by omega)
