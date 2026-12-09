import OMAReductions.R_OeisA242775_conjecture_R1

open OeisA242775

open OMA

/-- `a n > 0` from the index of the prime `q` (a kernel prime count) and a prime concatenation. -/
theorem A242775.key (n q k : ℕ) (hq : q.Prime := by norm_num)
    (h : Nat.count Nat.Prime q = n - 1 := by decide +kernel)
    (hp : (concatThrees k q).Prime := by norm_num [concatThrees])
    (hk : 0 < k := by decide) (hn : n ≠ 0 := by decide) : 0 < OeisA242775.a n := by
  unfold OeisA242775.a
  rw [if_neg hn, ← h, Nat.nth_count hq]
  exact (Nat.sInf_mem
    (⟨k, hk, hp⟩ : {k | 0 < k ∧ (concatThrees k q).Prime}.Nonempty)).1

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_OeisA242775_conjecture_R1.H1 := by
  intro n _ _
  interval_cases n
  exacts [A242775.key 4 7 1,
    A242775.key 5 11 1,
    A242775.key 6 13 1,
    A242775.key 7 17 1,
    A242775.key 8 19 2,
    A242775.key 9 23 2,
    A242775.key 10 29 2,
    A242775.key 11 31 1,
    A242775.key 12 37 1,
    A242775.key 13 41 4,
    A242775.key 14 43 2,
    A242775.key 15 47 1,
    A242775.key 16 53 1,
    A242775.key 17 59 1,
    A242775.key 18 61 2,
    A242775.key 19 67 1,
    A242775.key 20 71 2,
    A242775.key 21 73 1,
    A242775.key 22 79 1,
    A242775.key 23 83 1,
    A242775.key 24 89 1,
    A242775.key 25 97 1,
    A242775.key 26 101 3,
    A242775.key 27 103 3,
    A242775.key 28 107 2,
    A242775.key 29 109 1,
    A242775.key 30 113 2]
