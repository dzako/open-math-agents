import OMAReductions.R_oeis_a131939_R1
import Mathlib.Tactic

open OMA.S_oeis_a131939

private lemma len_pfl_prime {p : ℕ} (hp : p.Prime) : (Nat.primeFactorsList p).length = 1 := by
  rw [Nat.primeFactorsList_prime hp]; rfl

private lemma len_pfl_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.primeFactorsList (a * b)).length = (Nat.primeFactorsList a).length + (Nat.primeFactorsList b).length := by
  rw [← List.length_append]
  exact (Nat.perm_primeFactorsList_mul ha hb).length_eq

private lemma three_of_3 (m p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hm : m = p * (q * r)) :
    IsThreeAlmostPrime m := by
  unfold IsThreeAlmostPrime
  rw [hm, len_pfl_mul hp.ne_zero (mul_ne_zero hq.ne_zero hr.ne_zero), len_pfl_mul hq.ne_zero hr.ne_zero,
    len_pfl_prime hp, len_pfl_prime hq, len_pfl_prime hr]

private lemma not_three_of_1 (m : ℕ) (hp : m.Prime) : ¬ IsThreeAlmostPrime m := by
  unfold IsThreeAlmostPrime; rw [len_pfl_prime hp]; omega

private lemma not_three_of_2 (m p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hm : m = p * q) :
    ¬ IsThreeAlmostPrime m := by
  unfold IsThreeAlmostPrime
  rw [hm, len_pfl_mul hp.ne_zero hq.ne_zero, len_pfl_prime hp, len_pfl_prime hq]; omega

private lemma not_three_of_ge4 (m a b c d : ℕ) (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : 1 < d)
    (hm : m = a * (b * (c * d))) : ¬ IsThreeAlmostPrime m := by
  unfold IsThreeAlmostPrime
  have hd0 : d ≠ 0 := by omega
  have hdl : 1 ≤ (Nat.primeFactorsList d).length := by
    have hne : Nat.primeFactorsList d ≠ [] := by
      intro h; have := Nat.prod_primeFactorsList hd0; rw [h] at this; simp at this; omega
    exact List.length_pos_of_ne_nil hne
  rw [hm, len_pfl_mul ha.ne_zero (mul_ne_zero hb.ne_zero (mul_ne_zero hc.ne_zero hd0)),
    len_pfl_mul hb.ne_zero (mul_ne_zero hc.ne_zero hd0),
    len_pfl_mul hc.ne_zero hd0, len_pfl_prime ha, len_pfl_prime hb, len_pfl_prime hc]
  omega

theorem OMA.solution : OMA.R_oeis_a131939_R1.H1 := by
  intro n h1 h20
  interval_cases n
  · refine ⟨27, three_of_3 27 3 3 3 (by norm_num) (by norm_num) (by norm_num) rfl, three_of_3 28 2 2 7 (by norm_num) (by norm_num) (by norm_num) rfl, fun j hj1 hj2 => ?_⟩
    omega
  · refine ⟨18, three_of_3 18 2 3 3 (by norm_num) (by norm_num) (by norm_num) rfl, three_of_3 20 2 2 5 (by norm_num) (by norm_num) (by norm_num) rfl, fun j hj1 hj2 => ?_⟩
    interval_cases j
    · exact not_three_of_1 19 (by norm_num)
  · refine ⟨63, three_of_3 63 3 3 7 (by norm_num) (by norm_num) (by norm_num) rfl, three_of_3 66 2 3 11 (by norm_num) (by norm_num) (by norm_num) rfl, fun j hj1 hj2 => ?_⟩
    interval_cases j
    · exact not_three_of_ge4 64 2 2 2 8 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 65 5 13 (by norm_num) (by norm_num) rfl
  · refine ⟨8, three_of_3 8 2 2 2 (by norm_num) (by norm_num) (by norm_num) rfl, three_of_3 12 2 2 3 (by norm_num) (by norm_num) (by norm_num) rfl, fun j hj1 hj2 => ?_⟩
    interval_cases j
    · exact not_three_of_2 9 3 3 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 10 2 5 (by norm_num) (by norm_num) rfl
    · exact not_three_of_1 11 (by norm_num)
  · refine ⟨45, three_of_3 45 3 3 5 (by norm_num) (by norm_num) (by norm_num) rfl, three_of_3 50 2 5 5 (by norm_num) (by norm_num) (by norm_num) rfl, fun j hj1 hj2 => ?_⟩
    interval_cases j
    · exact not_three_of_2 46 2 23 (by norm_num) (by norm_num) rfl
    · exact not_three_of_1 47 (by norm_num)
    · exact not_three_of_ge4 48 2 2 2 6 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 49 7 7 (by norm_num) (by norm_num) rfl
  · refine ⟨12, three_of_3 12 2 2 3 (by norm_num) (by norm_num) (by norm_num) rfl, three_of_3 18 2 3 3 (by norm_num) (by norm_num) (by norm_num) rfl, fun j hj1 hj2 => ?_⟩
    interval_cases j
    · exact not_three_of_1 13 (by norm_num)
    · exact not_three_of_2 14 2 7 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 15 3 5 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 16 2 2 2 2 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_1 17 (by norm_num)
  · refine ⟨20, three_of_3 20 2 2 5 (by norm_num) (by norm_num) (by norm_num) rfl, three_of_3 27 3 3 3 (by norm_num) (by norm_num) (by norm_num) rfl, fun j hj1 hj2 => ?_⟩
    interval_cases j
    · exact not_three_of_2 21 3 7 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 22 2 11 (by norm_num) (by norm_num) rfl
    · exact not_three_of_1 23 (by norm_num)
    · exact not_three_of_ge4 24 2 2 2 3 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 25 5 5 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 26 2 13 (by norm_num) (by norm_num) rfl
  · refine ⟨130, three_of_3 130 2 5 13 (by norm_num) (by norm_num) (by norm_num) rfl, three_of_3 138 2 3 23 (by norm_num) (by norm_num) (by norm_num) rfl, fun j hj1 hj2 => ?_⟩
    interval_cases j
    · exact not_three_of_1 131 (by norm_num)
    · exact not_three_of_ge4 132 2 2 3 11 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 133 7 19 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 134 2 67 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 135 3 3 3 5 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_ge4 136 2 2 2 17 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_1 137 (by norm_num)
  · refine ⟨138, three_of_3 138 2 3 23 (by norm_num) (by norm_num) (by norm_num) rfl, three_of_3 147 3 7 7 (by norm_num) (by norm_num) (by norm_num) rfl, fun j hj1 hj2 => ?_⟩
    interval_cases j
    · exact not_three_of_1 139 (by norm_num)
    · exact not_three_of_ge4 140 2 2 5 7 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 141 3 47 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 142 2 71 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 143 11 13 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 144 2 2 2 18 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 145 5 29 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 146 2 73 (by norm_num) (by norm_num) rfl
  · refine ⟨154, three_of_3 154 2 7 11 (by norm_num) (by norm_num) (by norm_num) rfl, three_of_3 164 2 2 41 (by norm_num) (by norm_num) (by norm_num) rfl, fun j hj1 hj2 => ?_⟩
    interval_cases j
    · exact not_three_of_2 155 5 31 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 156 2 2 3 13 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_1 157 (by norm_num)
    · exact not_three_of_2 158 2 79 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 159 3 53 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 160 2 2 2 20 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 161 7 23 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 162 2 3 3 9 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_1 163 (by norm_num)
  · refine ⟨52, three_of_3 52 2 2 13 (by norm_num) (by norm_num) (by norm_num) rfl, three_of_3 63 3 3 7 (by norm_num) (by norm_num) (by norm_num) rfl, fun j hj1 hj2 => ?_⟩
    interval_cases j
    · exact not_three_of_1 53 (by norm_num)
    · exact not_three_of_ge4 54 2 3 3 3 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 55 5 11 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 56 2 2 2 7 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 57 3 19 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 58 2 29 (by norm_num) (by norm_num) rfl
    · exact not_three_of_1 59 (by norm_num)
    · exact not_three_of_ge4 60 2 2 3 5 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_1 61 (by norm_num)
    · exact not_three_of_2 62 2 31 (by norm_num) (by norm_num) rfl
  · refine ⟨30, three_of_3 30 2 3 5 (by norm_num) (by norm_num) (by norm_num) rfl, three_of_3 42 2 3 7 (by norm_num) (by norm_num) (by norm_num) rfl, fun j hj1 hj2 => ?_⟩
    interval_cases j
    · exact not_three_of_1 31 (by norm_num)
    · exact not_three_of_ge4 32 2 2 2 4 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 33 3 11 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 34 2 17 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 35 5 7 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 36 2 2 3 3 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_1 37 (by norm_num)
    · exact not_three_of_2 38 2 19 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 39 3 13 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 40 2 2 2 5 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_1 41 (by norm_num)
  · refine ⟨561, three_of_3 561 3 11 17 (by norm_num) (by norm_num) (by norm_num) rfl, three_of_3 574 2 7 41 (by norm_num) (by norm_num) (by norm_num) rfl, fun j hj1 hj2 => ?_⟩
    interval_cases j
    · exact not_three_of_2 562 2 281 (by norm_num) (by norm_num) rfl
    · exact not_three_of_1 563 (by norm_num)
    · exact not_three_of_ge4 564 2 2 3 47 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 565 5 113 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 566 2 283 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 567 3 3 3 21 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_ge4 568 2 2 2 71 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_1 569 (by norm_num)
    · exact not_three_of_ge4 570 2 3 5 19 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_1 571 (by norm_num)
    · exact not_three_of_ge4 572 2 2 11 13 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 573 3 191 (by norm_num) (by norm_num) rfl
  · refine ⟨78, three_of_3 78 2 3 13 (by norm_num) (by norm_num) (by norm_num) rfl, three_of_3 92 2 2 23 (by norm_num) (by norm_num) (by norm_num) rfl, fun j hj1 hj2 => ?_⟩
    interval_cases j
    · exact not_three_of_1 79 (by norm_num)
    · exact not_three_of_ge4 80 2 2 2 10 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_ge4 81 3 3 3 3 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 82 2 41 (by norm_num) (by norm_num) rfl
    · exact not_three_of_1 83 (by norm_num)
    · exact not_three_of_ge4 84 2 2 3 7 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 85 5 17 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 86 2 43 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 87 3 29 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 88 2 2 2 11 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_1 89 (by norm_num)
    · exact not_three_of_ge4 90 2 3 3 5 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 91 7 13 (by norm_num) (by norm_num) rfl
  · refine ⟨1194, three_of_3 1194 2 3 199 (by norm_num) (by norm_num) (by norm_num) rfl, three_of_3 1209 3 13 31 (by norm_num) (by norm_num) (by norm_num) rfl, fun j hj1 hj2 => ?_⟩
    interval_cases j
    · exact not_three_of_2 1195 5 239 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 1196 2 2 13 23 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_ge4 1197 3 3 7 19 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 1198 2 599 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 1199 11 109 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 1200 2 2 2 150 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_1 1201 (by norm_num)
    · exact not_three_of_2 1202 2 601 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 1203 3 401 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 1204 2 2 7 43 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 1205 5 241 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 1206 2 3 3 67 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 1207 17 71 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 1208 2 2 2 151 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
  · refine ⟨1930, three_of_3 1930 2 5 193 (by norm_num) (by norm_num) (by norm_num) rfl, three_of_3 1946 2 7 139 (by norm_num) (by norm_num) (by norm_num) rfl, fun j hj1 hj2 => ?_⟩
    interval_cases j
    · exact not_three_of_1 1931 (by norm_num)
    · exact not_three_of_ge4 1932 2 2 3 161 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_1 1933 (by norm_num)
    · exact not_three_of_2 1934 2 967 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 1935 3 3 5 43 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_ge4 1936 2 2 2 242 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 1937 13 149 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 1938 2 3 17 19 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 1939 7 277 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 1940 2 2 5 97 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 1941 3 647 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 1942 2 971 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 1943 29 67 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 1944 2 2 2 243 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 1945 5 389 (by norm_num) (by norm_num) rfl
  · refine ⟨4277, three_of_3 4277 7 13 47 (by norm_num) (by norm_num) (by norm_num) rfl, three_of_3 4294 2 19 113 (by norm_num) (by norm_num) (by norm_num) rfl, fun j hj1 hj2 => ?_⟩
    interval_cases j
    · exact not_three_of_ge4 4278 2 3 23 31 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 4279 11 389 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 4280 2 2 2 535 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 4281 3 1427 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 4282 2 2141 (by norm_num) (by norm_num) rfl
    · exact not_three_of_1 4283 (by norm_num)
    · exact not_three_of_ge4 4284 2 2 3 357 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 4285 5 857 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 4286 2 2143 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 4287 3 1429 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 4288 2 2 2 536 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_1 4289 (by norm_num)
    · exact not_three_of_ge4 4290 2 3 5 143 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 4291 7 613 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 4292 2 2 29 37 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_ge4 4293 3 3 3 159 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
  · refine ⟨292, three_of_3 292 2 2 73 (by norm_num) (by norm_num) (by norm_num) rfl, three_of_3 310 2 5 31 (by norm_num) (by norm_num) (by norm_num) rfl, fun j hj1 hj2 => ?_⟩
    interval_cases j
    · exact not_three_of_1 293 (by norm_num)
    · exact not_three_of_ge4 294 2 3 7 7 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 295 5 59 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 296 2 2 2 37 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_ge4 297 3 3 3 11 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 298 2 149 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 299 13 23 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 300 2 2 3 25 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 301 7 43 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 302 2 151 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 303 3 101 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 304 2 2 2 38 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 305 5 61 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 306 2 3 3 17 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_1 307 (by norm_num)
    · exact not_three_of_ge4 308 2 2 7 11 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 309 3 103 (by norm_num) (by norm_num) rfl
  · refine ⟨5343, three_of_3 5343 3 13 137 (by norm_num) (by norm_num) (by norm_num) rfl, three_of_3 5362 2 7 383 (by norm_num) (by norm_num) (by norm_num) rfl, fun j hj1 hj2 => ?_⟩
    interval_cases j
    · exact not_three_of_ge4 5344 2 2 2 668 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 5345 5 1069 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 5346 2 3 3 297 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_1 5347 (by norm_num)
    · exact not_three_of_ge4 5348 2 2 7 191 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 5349 3 1783 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 5350 2 5 5 107 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_1 5351 (by norm_num)
    · exact not_three_of_ge4 5352 2 2 2 669 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 5353 53 101 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 5354 2 2677 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 5355 3 3 5 119 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_ge4 5356 2 2 13 103 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 5357 11 487 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 5358 2 3 19 47 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 5359 23 233 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 5360 2 2 2 670 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 5361 3 1787 (by norm_num) (by norm_num) rfl
  · refine ⟨26353, three_of_3 26353 19 19 73 (by norm_num) (by norm_num) (by norm_num) rfl, three_of_3 26373 3 59 149 (by norm_num) (by norm_num) (by norm_num) rfl, fun j hj1 hj2 => ?_⟩
    interval_cases j
    · exact not_three_of_2 26354 2 13177 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 26355 3 5 7 251 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_ge4 26356 2 2 11 599 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_1 26357 (by norm_num)
    · exact not_three_of_ge4 26358 2 3 23 191 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 26359 43 613 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 26360 2 2 2 3295 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_ge4 26361 3 3 29 101 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_ge4 26362 2 7 7 269 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 26363 41 643 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 26364 2 2 3 2197 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 26365 5 5273 (by norm_num) (by norm_num) rfl
    · exact not_three_of_2 26366 2 13183 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 26367 3 11 17 47 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_ge4 26368 2 2 2 3296 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_2 26369 7 3767 (by norm_num) (by norm_num) rfl
    · exact not_three_of_ge4 26370 2 3 3 1465 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
    · exact not_three_of_1 26371 (by norm_num)
    · exact not_three_of_ge4 26372 2 2 19 347 (by norm_num) (by norm_num) (by norm_num) (by omega) rfl
