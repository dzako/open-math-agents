import OMAReductions.R_oeis_a242748_R1
import Mathlib

/-!
Proof of `OMA.R_oeis_a242748_R1.H1` (`1 < n ≤ 3000` case of OEIS A242748).

We verify `isPrimeFast` equivalence with `Nat.Prime` up to `22200` via trial division by
primes `≤ 149` (`151^2 = 22801 > 22200`), certify the prefix prime-count table `getPref` at
multiples of `25` up to `20150`, certify `144` numbers `m` as primitive roots modulo
`pr m = Nat.nth Nat.Prime (m - 1)` via `modPow`, and cover every `2 ≤ n ≤ 3000` as `k + m`
with `k ≤ m` in this certified set.
-/

namespace OeisA242748H1

open OMA.S_oeis_a242748

private def sp0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]
private def sp1 : List ℕ := [29, 31, 37, 41, 43, 47, 53, 59, 61]
private def sp2 : List ℕ := [67, 71, 73, 79, 83, 89, 97, 101, 103]
private def sp3 : List ℕ := [107, 109, 113, 127, 131, 137, 139, 149]
private def smallPrimes : List ℕ := sp0 ++ sp1 ++ sp2 ++ sp3

private def firstDiv (ps : List ℕ) (m : ℕ) : Option ℕ :=
  match ps with
  | [] => none
  | p :: rest => if m % p = 0 then some p else firstDiv rest m

private def isPrimeFast (m : ℕ) : Bool :=
  if m ≤ 1 then false
  else
    match firstDiv smallPrimes m with
    | none => true
    | some p => p == m

private lemma sp0_prime : ∀ p ∈ sp0, Nat.Prime p := by decide
private lemma sp1_prime : ∀ p ∈ sp1, Nat.Prime p := by decide
private lemma sp2_prime : ∀ p ∈ sp2, Nat.Prime p := by decide
private lemma sp3_prime : ∀ p ∈ sp3, Nat.Prime p := by decide
private lemma smallPrimes_prime : ∀ p ∈ smallPrimes, Nat.Prime p := by
  intro p hp
  simp only [smallPrimes, List.mem_append] at hp
  rcases hp with ((h | h) | h) | h
  · exact sp0_prime p h
  · exact sp1_prime p h
  · exact sp2_prime p h
  · exact sp3_prime p h

private def checkSmallSpan (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    let d := lo + n
    (!(firstDiv [2, 3, 5, 7, 11] d).isNone || (d ∈ smallPrimes)) && checkSmallSpan lo n

private lemma smallSpan0 : checkSmallSpan 12 25 = true := by rfl
private lemma smallSpan1 : checkSmallSpan 37 25 = true := by rfl
private lemma smallSpan2 : checkSmallSpan 62 25 = true := by rfl
private lemma smallSpan3 : checkSmallSpan 87 25 = true := by rfl
private lemma smallSpan4 : checkSmallSpan 112 25 = true := by rfl
private lemma smallSpan5 : checkSmallSpan 137 14 = true := by rfl

private lemma firstDiv_none {ps : List ℕ} {m : ℕ} (h : firstDiv ps m = none) :
    ∀ p ∈ ps, ¬ p ∣ m := by
  induction ps with
  | nil => intro p hp; simp at hp
  | cons q rest ih =>
    by_cases hq : m % q = 0
    · simp [firstDiv, hq] at h
    · simp only [firstDiv, hq, ↓reduceIte] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp_rest
      · exact fun hd => hq (Nat.dvd_iff_mod_eq_zero.mp hd)
      · exact ih h p hp_rest

private lemma firstDiv_some {ps : List ℕ} {m p : ℕ} (h : firstDiv ps m = some p) :
    p ∈ ps ∧ p ∣ m := by
  induction ps with
  | nil => simp [firstDiv] at h
  | cons q rest ih =>
    by_cases hq : m % q = 0
    · simp only [firstDiv, hq, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self, Nat.dvd_of_mod_eq_zero hq⟩
    · simp only [firstDiv, hq, ↓reduceIte] at h
      obtain ⟨hm, hd⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ hm, hd⟩

private lemma checkSmallSpan_spec : ∀ lo n d : ℕ,
    checkSmallSpan lo n = true → lo ≤ d → d < lo + n →
    (firstDiv [2, 3, 5, 7, 11] d = none → d ∈ smallPrimes) := by
  intro lo n
  induction n with
  | zero => intro d _ h1 h2; omega
  | succ n ih =>
    intro d hchk h1 h2 hnone
    simp only [checkSmallSpan, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hchk
    by_cases hd : d = lo + n
    · subst hd
      rcases hchk.1 with hnot | hmem
      · simp [hnone] at hnot
      · exact hmem
    · exact ih d hchk.2 h1 (by omega) hnone

private lemma smallPrimes_le11 : ∀ d : ℕ, 2 ≤ d → d ≤ 11 → Nat.Prime d → d ∈ smallPrimes := by decide

private lemma smallPrimes_complete : ∀ d : ℕ, 2 ≤ d → d ≤ 150 → Nat.Prime d → d ∈ smallPrimes := by
  intro d hd2 hd150 hp
  by_cases h11 : d ≤ 11
  · exact smallPrimes_le11 d hd2 h11 hp
  · have hnone : firstDiv [2, 3, 5, 7, 11] d = none := by
      cases hfd : firstDiv [2, 3, 5, 7, 11] d with
      | none => rfl
      | some p =>
        obtain ⟨hmem, hdvd⟩ := firstDiv_some hfd
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hp.eq_one_or_self_of_dvd p hdvd with h1 | heq
        · rcases hmem with rfl | rfl | rfl | rfl | rfl <;> omega
        · rcases hmem with rfl | rfl | rfl | rfl | rfl <;> omega
    by_cases s0 : d < 37
    · exact checkSmallSpan_spec 12 25 d smallSpan0 (by omega) s0 hnone
    by_cases s1 : d < 62
    · exact checkSmallSpan_spec 37 25 d smallSpan1 (by omega) s1 hnone
    by_cases s2 : d < 87
    · exact checkSmallSpan_spec 62 25 d smallSpan2 (by omega) s2 hnone
    by_cases s3 : d < 112
    · exact checkSmallSpan_spec 87 25 d smallSpan3 (by omega) s3 hnone
    by_cases s4 : d < 137
    · exact checkSmallSpan_spec 112 25 d smallSpan4 (by omega) s4 hnone
    · exact checkSmallSpan_spec 137 14 d smallSpan5 (by omega) (by omega) hnone

private lemma isPrimeFast_iff {m : ℕ} (hm : m ≤ 22200) :
    isPrimeFast m = true ↔ m.Prime := by
  constructor
  · intro h
    by_cases hm1 : m ≤ 1
    · simp [isPrimeFast, hm1] at h
    · simp only [isPrimeFast, show ¬ m ≤ 1 by omega, ↓reduceIte] at h
      cases hfd : firstDiv smallPrimes m with
      | none =>
        have hno := firstDiv_none hfd
        by_contra hnp
        have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
        have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
        have hle : m.minFac ≤ 150 := by
          by_contra hgt
          have h151 : 151 ≤ m.minFac := by omega
          have : 151 ^ 2 ≤ m.minFac ^ 2 := Nat.pow_le_pow_left h151 2
          omega
        exact hno m.minFac (smallPrimes_complete m.minFac hp.two_le hle hp) (Nat.minFac_dvd m)
      | some p =>
        rw [hfd] at h
        simp only [beq_iff_eq] at h
        obtain ⟨hmem, _⟩ := firstDiv_some hfd
        rw [← h]
        exact smallPrimes_prime p hmem
  · intro hp
    have hm_nle : ¬ m ≤ 1 := by have := hp.two_le; omega
    simp only [isPrimeFast, hm_nle, ↓reduceIte]
    cases hfd : firstDiv smallPrimes m with
    | none => rfl
    | some p =>
      obtain ⟨hmem, hd⟩ := firstDiv_some hfd
      have hpp := smallPrimes_prime p hmem
      rcases hp.eq_one_or_self_of_dvd p hd with h1 | hself
      · exact absurd h1 hpp.ne_one
      · simp [hself]

private def countPrimesFast (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => countPrimesFast lo n + if isPrimeFast (lo + n) then 1 else 0

private lemma natCount_add (lo : ℕ) : ∀ n : ℕ, lo + n ≤ 22200 →
    Nat.count Nat.Prime (lo + n) = Nat.count Nat.Prime lo + countPrimesFast lo n
  | 0, _ => by simp [countPrimesFast]
  | n + 1, hle => by
    have ih := natCount_add lo n (by omega)
    have hiff := isPrimeFast_iff (by omega : lo + n ≤ 22200)
    rw [show lo + (n + 1) = (lo + n) + 1 by ring, Nat.count_succ, ih]
    simp only [countPrimesFast]
    by_cases hp : Nat.Prime (lo + n)
    · have hif : isPrimeFast (lo + n) = true := hiff.mpr hp
      simp [hp, hif, Nat.add_assoc]
    · have hif : isPrimeFast (lo + n) = false := Bool.eq_false_iff.mpr (fun ht => hp (hiff.mp ht))
      simp [hp, hif]

private def getPref (j : ℕ) : ℕ :=
  (if j < 403 then
    (if j < 201 then
      (if j < 100 then
        (if j < 50 then
          (if j < 25 then
            (if j < 12 then
              (if j < 6 then
                (if j < 3 then
                  (if j < 1 then
                    0
                  else
                    (if j < 2 then
                      9
                    else
                      15))
                else
                  (if j < 4 then
                    21
                  else
                    (if j < 5 then
                      25
                    else
                      30)))
              else
                (if j < 9 then
                  (if j < 7 then
                    35
                  else
                    (if j < 8 then
                      40
                    else
                      46))
                else
                  (if j < 10 then
                    48
                  else
                    (if j < 11 then
                      53
                    else
                      58))))
            else
              (if j < 18 then
                (if j < 15 then
                  (if j < 13 then
                    62
                  else
                    (if j < 14 then
                      66
                    else
                      70))
                else
                  (if j < 16 then
                    74
                  else
                    (if j < 17 then
                      78
                    else
                      82)))
              else
                (if j < 21 then
                  (if j < 19 then
                    87
                  else
                    (if j < 20 then
                      91
                    else
                      95))
                else
                  (if j < 23 then
                    (if j < 22 then
                      99
                    else
                      101)
                  else
                    (if j < 24 then
                      105
                    else
                      109)))))
          else
            (if j < 37 then
              (if j < 31 then
                (if j < 28 then
                  (if j < 26 then
                    114
                  else
                    (if j < 27 then
                      118
                    else
                      122))
                else
                  (if j < 29 then
                    125
                  else
                    (if j < 30 then
                      128
                    else
                      132)))
              else
                (if j < 34 then
                  (if j < 32 then
                    137
                  else
                    (if j < 33 then
                      139
                    else
                      143))
                else
                  (if j < 35 then
                    146
                  else
                    (if j < 36 then
                      150
                    else
                      154))))
            else
              (if j < 43 then
                (if j < 40 then
                  (if j < 38 then
                    157
                  else
                    (if j < 39 then
                      161
                    else
                      164))
                else
                  (if j < 41 then
                    168
                  else
                    (if j < 42 then
                      172
                    else
                      176)))
              else
                (if j < 46 then
                  (if j < 44 then
                    180
                  else
                    (if j < 45 then
                      184
                    else
                      188))
                else
                  (if j < 48 then
                    (if j < 47 then
                      189
                    else
                      193)
                  else
                    (if j < 49 then
                      196
                    else
                      200))))))
        else
          (if j < 75 then
            (if j < 62 then
              (if j < 56 then
                (if j < 53 then
                  (if j < 51 then
                    204
                  else
                    (if j < 52 then
                      205
                    else
                      211))
                else
                  (if j < 54 then
                    216
                  else
                    (if j < 55 then
                      217
                    else
                      220)))
              else
                (if j < 59 then
                  (if j < 57 then
                    222
                  else
                    (if j < 58 then
                      224
                    else
                      229))
                else
                  (if j < 60 then
                    233
                  else
                    (if j < 61 then
                      239
                    else
                      241))))
            else
              (if j < 68 then
                (if j < 65 then
                  (if j < 63 then
                    244
                  else
                    (if j < 64 then
                      248
                    else
                      251))
                else
                  (if j < 66 then
                    257
                  else
                    (if j < 67 then
                      259
                    else
                      263)))
              else
                (if j < 71 then
                  (if j < 69 then
                    266
                  else
                    (if j < 70 then
                      269
                    else
                      272))
                else
                  (if j < 73 then
                    (if j < 72 then
                      274
                    else
                      278)
                  else
                    (if j < 74 then
                      281
                    else
                      283)))))
          else
            (if j < 87 then
              (if j < 81 then
                (if j < 78 then
                  (if j < 76 then
                    287
                  else
                    (if j < 77 then
                      290
                    else
                      293))
                else
                  (if j < 79 then
                    296
                  else
                    (if j < 80 then
                      298
                    else
                      303)))
              else
                (if j < 84 then
                  (if j < 82 then
                    306
                  else
                    (if j < 83 then
                      309
                    else
                      312))
                else
                  (if j < 85 then
                    317
                  else
                    (if j < 86 then
                      319
                    else
                      324))))
            else
              (if j < 93 then
                (if j < 90 then
                  (if j < 88 then
                    326
                  else
                    (if j < 89 then
                      327
                    else
                      331))
                else
                  (if j < 91 then
                    334
                  else
                    (if j < 92 then
                      338
                    else
                      342)))
              else
                (if j < 96 then
                  (if j < 94 then
                    344
                  else
                    (if j < 95 then
                      348
                    else
                      351))
                else
                  (if j < 98 then
                    (if j < 97 then
                      357
                    else
                      360)
                  else
                    (if j < 99 then
                      363
                    else
                      366)))))))
      else
        (if j < 150 then
          (if j < 125 then
            (if j < 112 then
              (if j < 106 then
                (if j < 103 then
                  (if j < 101 then
                    367
                  else
                    (if j < 102 then
                      369
                    else
                      373))
                else
                  (if j < 104 then
                    375
                  else
                    (if j < 105 then
                      378
                    else
                      381)))
              else
                (if j < 109 then
                  (if j < 107 then
                    383
                  else
                    (if j < 108 then
                      387
                    else
                      393))
                else
                  (if j < 110 then
                    397
                  else
                    (if j < 111 then
                      401
                    else
                      403))))
            else
              (if j < 118 then
                (if j < 115 then
                  (if j < 113 then
                    407
                  else
                    (if j < 114 then
                      410
                    else
                      413))
                else
                  (if j < 116 then
                    416
                  else
                    (if j < 117 then
                      419
                    else
                      422)))
              else
                (if j < 121 then
                  (if j < 119 then
                    424
                  else
                    (if j < 120 then
                      429
                    else
                      430))
                else
                  (if j < 123 then
                    (if j < 122 then
                      434
                    else
                      437)
                  else
                    (if j < 124 then
                      439
                    else
                      442)))))
          else
            (if j < 137 then
              (if j < 131 then
                (if j < 128 then
                  (if j < 126 then
                    445
                  else
                    (if j < 127 then
                      446
                    else
                      449))
                else
                  (if j < 129 then
                    452
                  else
                    (if j < 130 then
                      456
                    else
                      457)))
              else
                (if j < 134 then
                  (if j < 132 then
                    462
                  else
                    (if j < 133 then
                      463
                    else
                      468))
                else
                  (if j < 135 then
                    472
                  else
                    (if j < 136 then
                      476
                    else
                      478))))
            else
              (if j < 143 then
                (if j < 140 then
                  (if j < 138 then
                    480
                  else
                    (if j < 139 then
                      482
                    else
                      487))
                else
                  (if j < 141 then
                    489
                  else
                    (if j < 142 then
                      491
                    else
                      497)))
              else
                (if j < 146 then
                  (if j < 144 then
                    500
                  else
                    (if j < 145 then
                      503
                    else
                      507))
                else
                  (if j < 148 then
                    (if j < 147 then
                      510
                    else
                      513)
                  else
                    (if j < 149 then
                      516
                    else
                      519))))))
        else
          (if j < 175 then
            (if j < 162 then
              (if j < 156 then
                (if j < 153 then
                  (if j < 151 then
                    522
                  else
                    (if j < 152 then
                      525
                    else
                      528))
                else
                  (if j < 154 then
                    531
                  else
                    (if j < 155 then
                      533
                    else
                      536)))
              else
                (if j < 159 then
                  (if j < 157 then
                    539
                  else
                    (if j < 158 then
                      544
                    else
                      548))
                else
                  (if j < 160 then
                    549
                  else
                    (if j < 161 then
                      550
                    else
                      556))))
            else
              (if j < 168 then
                (if j < 165 then
                  (if j < 163 then
                    558
                  else
                    (if j < 164 then
                      561
                    else
                      565))
                else
                  (if j < 166 then
                    566
                  else
                    (if j < 167 then
                      570
                    else
                      573)))
              else
                (if j < 171 then
                  (if j < 169 then
                    574
                  else
                    (if j < 170 then
                      578
                    else
                      582))
                else
                  (if j < 173 then
                    (if j < 172 then
                      587
                    else
                      590)
                  else
                    (if j < 174 then
                      590
                    else
                      594)))))
          else
            (if j < 188 then
              (if j < 181 then
                (if j < 178 then
                  (if j < 176 then
                    597
                  else
                    (if j < 177 then
                      599
                    else
                      602))
                else
                  (if j < 179 then
                    604
                  else
                    (if j < 180 then
                      607
                    else
                      610)))
              else
                (if j < 184 then
                  (if j < 182 then
                    615
                  else
                    (if j < 183 then
                      617
                    else
                      619))
                else
                  (if j < 186 then
                    (if j < 185 then
                      622
                    else
                      624)
                  else
                    (if j < 187 then
                      628
                    else
                      632))))
            else
              (if j < 194 then
                (if j < 191 then
                  (if j < 189 then
                    634
                  else
                    (if j < 190 then
                      637
                    else
                      639))
                else
                  (if j < 192 then
                    641
                  else
                    (if j < 193 then
                      646
                    else
                      649)))
              else
                (if j < 197 then
                  (if j < 195 then
                    650
                  else
                    (if j < 196 then
                      652
                    else
                      654))
                else
                  (if j < 199 then
                    (if j < 198 then
                      657
                    else
                      661)
                  else
                    (if j < 200 then
                      666
                    else
                      669))))))))
    else
      (if j < 302 then
        (if j < 251 then
          (if j < 226 then
            (if j < 213 then
              (if j < 207 then
                (if j < 204 then
                  (if j < 202 then
                    674
                  else
                    (if j < 203 then
                      675
                    else
                      677))
                else
                  (if j < 205 then
                    681
                  else
                    (if j < 206 then
                      685
                    else
                      686)))
              else
                (if j < 210 then
                  (if j < 208 then
                    689
                  else
                    (if j < 209 then
                      692
                    else
                      693))
                else
                  (if j < 211 then
                    697
                  else
                    (if j < 212 then
                      699
                    else
                      702))))
            else
              (if j < 219 then
                (if j < 216 then
                  (if j < 214 then
                    705
                  else
                    (if j < 215 then
                      707
                    else
                      708))
                else
                  (if j < 217 then
                    712
                  else
                    (if j < 218 then
                      716
                    else
                      721)))
              else
                (if j < 222 then
                  (if j < 220 then
                    722
                  else
                    (if j < 221 then
                      725
                    else
                      730))
                else
                  (if j < 224 then
                    (if j < 223 then
                      732
                    else
                      736)
                  else
                    (if j < 225 then
                      738
                    else
                      739)))))
          else
            (if j < 238 then
              (if j < 232 then
                (if j < 229 then
                  (if j < 227 then
                    742
                  else
                    (if j < 228 then
                      747
                    else
                      750))
                else
                  (if j < 230 then
                    753
                  else
                    (if j < 231 then
                      757
                    else
                      757)))
              else
                (if j < 235 then
                  (if j < 233 then
                    760
                  else
                    (if j < 234 then
                      764
                    else
                      768))
                else
                  (if j < 236 then
                    773
                  else
                    (if j < 237 then
                      776
                    else
                      778))))
            else
              (if j < 244 then
                (if j < 241 then
                  (if j < 239 then
                    780
                  else
                    (if j < 240 then
                      781
                    else
                      783))
                else
                  (if j < 242 then
                    785
                  else
                    (if j < 243 then
                      789
                    else
                      792)))
              else
                (if j < 247 then
                  (if j < 245 then
                    795
                  else
                    (if j < 246 then
                      798
                    else
                      801))
                else
                  (if j < 249 then
                    (if j < 248 then
                      804
                    else
                      806)
                  else
                    (if j < 250 then
                      810
                    else
                      812))))))
        else
          (if j < 276 then
            (if j < 263 then
              (if j < 257 then
                (if j < 254 then
                  (if j < 252 then
                    816
                  else
                    (if j < 253 then
                      819
                    else
                      823))
                else
                  (if j < 255 then
                    826
                  else
                    (if j < 256 then
                      831
                    else
                      834)))
              else
                (if j < 260 then
                  (if j < 258 then
                    835
                  else
                    (if j < 259 then
                      837
                    else
                      840))
                else
                  (if j < 261 then
                    842
                  else
                    (if j < 262 then
                      843
                    else
                      845))))
            else
              (if j < 269 then
                (if j < 266 then
                  (if j < 264 then
                    850
                  else
                    (if j < 265 then
                      853
                    else
                      855))
                else
                  (if j < 267 then
                    856
                  else
                    (if j < 268 then
                      860
                    else
                      863)))
              else
                (if j < 272 then
                  (if j < 270 then
                    867
                  else
                    (if j < 271 then
                      869
                    else
                      871))
                else
                  (if j < 274 then
                    (if j < 273 then
                      875
                    else
                      877)
                  else
                    (if j < 275 then
                      881
                    else
                      885)))))
          else
            (if j < 289 then
              (if j < 282 then
                (if j < 279 then
                  (if j < 277 then
                    887
                  else
                    (if j < 278 then
                      890
                    else
                      892))
                else
                  (if j < 280 then
                    896
                  else
                    (if j < 281 then
                      900
                    else
                      903)))
              else
                (if j < 285 then
                  (if j < 283 then
                    906
                  else
                    (if j < 284 then
                      908
                    else
                      909))
                else
                  (if j < 287 then
                    (if j < 286 then
                      912
                    else
                      914)
                  else
                    (if j < 288 then
                      916
                    else
                      919))))
            else
              (if j < 295 then
                (if j < 292 then
                  (if j < 290 then
                    923
                  else
                    (if j < 291 then
                      927
                    else
                      928))
                else
                  (if j < 293 then
                    930
                  else
                    (if j < 294 then
                      933
                    else
                      936)))
              else
                (if j < 298 then
                  (if j < 296 then
                    938
                  else
                    (if j < 297 then
                      939
                    else
                      941))
                else
                  (if j < 300 then
                    (if j < 299 then
                      942
                    else
                      945)
                  else
                    (if j < 301 then
                      950
                    else
                      953)))))))
      else
        (if j < 352 then
          (if j < 327 then
            (if j < 314 then
              (if j < 308 then
                (if j < 305 then
                  (if j < 303 then
                    958
                  else
                    (if j < 304 then
                      961
                    else
                      965))
                else
                  (if j < 306 then
                    968
                  else
                    (if j < 307 then
                      971
                    else
                      973)))
              else
                (if j < 311 then
                  (if j < 309 then
                    977
                  else
                    (if j < 310 then
                      980
                    else
                      982))
                else
                  (if j < 312 then
                    985
                  else
                    (if j < 313 then
                      987
                    else
                      989))))
            else
              (if j < 320 then
                (if j < 317 then
                  (if j < 315 then
                    991
                  else
                    (if j < 316 then
                      994
                    else
                      997))
                else
                  (if j < 318 then
                    1000
                  else
                    (if j < 319 then
                      1004
                    else
                      1006)))
              else
                (if j < 323 then
                  (if j < 321 then
                    1007
                  else
                    (if j < 322 then
                      1010
                    else
                      1011))
                else
                  (if j < 325 then
                    (if j < 324 then
                      1014
                    else
                      1018)
                  else
                    (if j < 326 then
                      1022
                    else
                      1023)))))
          else
            (if j < 339 then
              (if j < 333 then
                (if j < 330 then
                  (if j < 328 then
                    1026
                  else
                    (if j < 329 then
                      1028
                    else
                      1031))
                else
                  (if j < 331 then
                    1035
                  else
                    (if j < 332 then
                      1038
                    else
                      1042)))
              else
                (if j < 336 then
                  (if j < 334 then
                    1044
                  else
                    (if j < 335 then
                      1045
                    else
                      1048))
                else
                  (if j < 337 then
                    1051
                  else
                    (if j < 338 then
                      1053
                    else
                      1057))))
            else
              (if j < 345 then
                (if j < 342 then
                  (if j < 340 then
                    1059
                  else
                    (if j < 341 then
                      1059
                    else
                      1062))
                else
                  (if j < 343 then
                    1066
                  else
                    (if j < 344 then
                      1068
                    else
                      1071)))
              else
                (if j < 348 then
                  (if j < 346 then
                    1073
                  else
                    (if j < 347 then
                      1077
                    else
                      1079))
                else
                  (if j < 350 then
                    (if j < 349 then
                      1084
                    else
                      1087)
                  else
                    (if j < 351 then
                      1091
                    else
                      1093))))))
        else
          (if j < 377 then
            (if j < 364 then
              (if j < 358 then
                (if j < 355 then
                  (if j < 353 then
                    1095
                  else
                    (if j < 354 then
                      1099
                    else
                      1103))
                else
                  (if j < 356 then
                    1106
                  else
                    (if j < 357 then
                      1108
                    else
                      1109)))
              else
                (if j < 361 then
                  (if j < 359 then
                    1112
                  else
                    (if j < 360 then
                      1116
                    else
                      1117))
                else
                  (if j < 362 then
                    1121
                  else
                    (if j < 363 then
                      1125
                    else
                      1127))))
            else
              (if j < 370 then
                (if j < 367 then
                  (if j < 365 then
                    1128
                  else
                    (if j < 366 then
                      1130
                    else
                      1133))
                else
                  (if j < 368 then
                    1137
                  else
                    (if j < 369 then
                      1140
                    else
                      1143)))
              else
                (if j < 373 then
                  (if j < 371 then
                    1146
                  else
                    (if j < 372 then
                      1147
                    else
                      1151))
                else
                  (if j < 375 then
                    (if j < 374 then
                      1154
                    else
                      1158)
                  else
                    (if j < 376 then
                      1159
                    else
                      1162)))))
          else
            (if j < 390 then
              (if j < 383 then
                (if j < 380 then
                  (if j < 378 then
                    1166
                  else
                    (if j < 379 then
                      1170
                    else
                      1174))
                else
                  (if j < 381 then
                    1177
                  else
                    (if j < 382 then
                      1179
                    else
                      1182)))
              else
                (if j < 386 then
                  (if j < 384 then
                    1183
                  else
                    (if j < 385 then
                      1184
                    else
                      1188))
                else
                  (if j < 388 then
                    (if j < 387 then
                      1192
                    else
                      1193)
                  else
                    (if j < 389 then
                      1197
                    else
                      1199))))
            else
              (if j < 396 then
                (if j < 393 then
                  (if j < 391 then
                    1203
                  else
                    (if j < 392 then
                      1205
                    else
                      1208))
                else
                  (if j < 394 then
                    1211
                  else
                    (if j < 395 then
                      1214
                    else
                      1218)))
              else
                (if j < 399 then
                  (if j < 397 then
                    1220
                  else
                    (if j < 398 then
                      1223
                    else
                      1227))
                else
                  (if j < 401 then
                    (if j < 400 then
                      1229
                    else
                      1229)
                  else
                    (if j < 402 then
                      1231
                    else
                      1233)))))))))
  else
    (if j < 605 then
      (if j < 504 then
        (if j < 453 then
          (if j < 428 then
            (if j < 415 then
              (if j < 409 then
                (if j < 406 then
                  (if j < 404 then
                    1236
                  else
                    (if j < 405 then
                      1240
                    else
                      1242))
                else
                  (if j < 407 then
                    1245
                  else
                    (if j < 408 then
                      1249
                    else
                      1252)))
              else
                (if j < 412 then
                  (if j < 410 then
                    1254
                  else
                    (if j < 411 then
                      1256
                    else
                      1261))
                else
                  (if j < 413 then
                    1262
                  else
                    (if j < 414 then
                      1266
                    else
                      1270))))
            else
              (if j < 421 then
                (if j < 418 then
                  (if j < 416 then
                    1272
                  else
                    (if j < 417 then
                      1274
                    else
                      1274))
                else
                  (if j < 419 then
                    1277
                  else
                    (if j < 420 then
                      1281
                    else
                      1284)))
              else
                (if j < 424 then
                  (if j < 422 then
                    1286
                  else
                    (if j < 423 then
                      1288
                    else
                      1290))
                else
                  (if j < 426 then
                    (if j < 425 then
                      1292
                    else
                      1295)
                  else
                    (if j < 427 then
                      1298
                    else
                      1302)))))
          else
            (if j < 440 then
              (if j < 434 then
                (if j < 431 then
                  (if j < 429 then
                    1304
                  else
                    (if j < 430 then
                      1307
                    else
                      1310))
                else
                  (if j < 432 then
                    1312
                  else
                    (if j < 433 then
                      1315
                    else
                      1315)))
              else
                (if j < 437 then
                  (if j < 435 then
                    1318
                  else
                    (if j < 436 then
                      1322
                    else
                      1325))
                else
                  (if j < 438 then
                    1327
                  else
                    (if j < 439 then
                      1330
                    else
                      1332))))
            else
              (if j < 446 then
                (if j < 443 then
                  (if j < 441 then
                    1335
                  else
                    (if j < 442 then
                      1336
                    else
                      1338))
                else
                  (if j < 444 then
                    1342
                  else
                    (if j < 445 then
                      1345
                    else
                      1348)))
              else
                (if j < 449 then
                  (if j < 447 then
                    1350
                  else
                    (if j < 448 then
                      1354
                    else
                      1356))
                else
                  (if j < 451 then
                    (if j < 450 then
                      1357
                    else
                      1359)
                  else
                    (if j < 452 then
                      1363
                    else
                      1366))))))
        else
          (if j < 478 then
            (if j < 465 then
              (if j < 459 then
                (if j < 456 then
                  (if j < 454 then
                    1369
                  else
                    (if j < 455 then
                      1370
                    else
                      1373))
                else
                  (if j < 457 then
                    1376
                  else
                    (if j < 458 then
                      1378
                    else
                      1381)))
              else
                (if j < 462 then
                  (if j < 460 then
                    1383
                  else
                    (if j < 461 then
                      1387
                    else
                      1389))
                else
                  (if j < 463 then
                    1391
                  else
                    (if j < 464 then
                      1392
                    else
                      1396))))
            else
              (if j < 471 then
                (if j < 468 then
                  (if j < 466 then
                    1398
                  else
                    (if j < 467 then
                      1399
                    else
                      1400))
                else
                  (if j < 469 then
                    1404
                  else
                    (if j < 470 then
                      1407
                    else
                      1409)))
              else
                (if j < 474 then
                  (if j < 472 then
                    1409
                  else
                    (if j < 473 then
                      1413
                    else
                      1417))
                else
                  (if j < 476 then
                    (if j < 475 then
                      1421
                    else
                      1423)
                  else
                    (if j < 477 then
                      1425
                    else
                      1428)))))
          else
            (if j < 491 then
              (if j < 484 then
                (if j < 481 then
                  (if j < 479 then
                    1432
                  else
                    (if j < 480 then
                      1436
                    else
                      1438))
                else
                  (if j < 482 then
                    1440
                  else
                    (if j < 483 then
                      1444
                    else
                      1446)))
              else
                (if j < 487 then
                  (if j < 485 then
                    1447
                  else
                    (if j < 486 then
                      1452
                    else
                      1454))
                else
                  (if j < 489 then
                    (if j < 488 then
                      1457
                    else
                      1458)
                  else
                    (if j < 490 then
                      1460
                    else
                      1463))))
            else
              (if j < 497 then
                (if j < 494 then
                  (if j < 492 then
                    1467
                  else
                    (if j < 493 then
                      1470
                    else
                      1472))
                else
                  (if j < 495 then
                    1475
                  else
                    (if j < 496 then
                      1476
                    else
                      1479)))
              else
                (if j < 500 then
                  (if j < 498 then
                    1483
                  else
                    (if j < 499 then
                      1485
                    else
                      1488))
                else
                  (if j < 502 then
                    (if j < 501 then
                      1492
                    else
                      1495)
                  else
                    (if j < 503 then
                      1499
                    else
                      1501)))))))
      else
        (if j < 554 then
          (if j < 529 then
            (if j < 516 then
              (if j < 510 then
                (if j < 507 then
                  (if j < 505 then
                    1504
                  else
                    (if j < 506 then
                      1508
                    else
                      1511))
                else
                  (if j < 508 then
                    1514
                  else
                    (if j < 509 then
                      1516
                    else
                      1519)))
              else
                (if j < 513 then
                  (if j < 511 then
                    1521
                  else
                    (if j < 512 then
                      1523
                    else
                      1526))
                else
                  (if j < 514 then
                    1529
                  else
                    (if j < 515 then
                      1531
                    else
                      1532))))
            else
              (if j < 522 then
                (if j < 519 then
                  (if j < 517 then
                    1535
                  else
                    (if j < 518 then
                      1540
                    else
                      1541))
                else
                  (if j < 520 then
                    1545
                  else
                    (if j < 521 then
                      1547
                    else
                      1551)))
              else
                (if j < 525 then
                  (if j < 523 then
                    1555
                  else
                    (if j < 524 then
                      1556
                    else
                      1558))
                else
                  (if j < 527 then
                    (if j < 526 then
                      1561
                    else
                      1563)
                  else
                    (if j < 528 then
                      1567
                    else
                      1570)))))
          else
            (if j < 541 then
              (if j < 535 then
                (if j < 532 then
                  (if j < 530 then
                    1572
                  else
                    (if j < 531 then
                      1575
                    else
                      1577))
                else
                  (if j < 533 then
                    1579
                  else
                    (if j < 534 then
                      1581
                    else
                      1585)))
              else
                (if j < 538 then
                  (if j < 536 then
                    1586
                  else
                    (if j < 537 then
                      1589
                    else
                      1592))
                else
                  (if j < 539 then
                    1593
                  else
                    (if j < 540 then
                      1597
                    else
                      1600))))
            else
              (if j < 547 then
                (if j < 544 then
                  (if j < 542 then
                    1602
                  else
                    (if j < 543 then
                      1603
                    else
                      1605))
                else
                  (if j < 545 then
                    1608
                  else
                    (if j < 546 then
                      1610
                    else
                      1613)))
              else
                (if j < 550 then
                  (if j < 548 then
                    1614
                  else
                    (if j < 549 then
                      1620
                    else
                      1624))
                else
                  (if j < 552 then
                    (if j < 551 then
                      1625
                    else
                      1629)
                  else
                    (if j < 553 then
                      1632
                    else
                      1633))))))
        else
          (if j < 579 then
            (if j < 566 then
              (if j < 560 then
                (if j < 557 then
                  (if j < 555 then
                    1636
                  else
                    (if j < 556 then
                      1638
                    else
                      1641))
                else
                  (if j < 558 then
                    1646
                  else
                    (if j < 559 then
                      1648
                    else
                      1650)))
              else
                (if j < 563 then
                  (if j < 561 then
                    1652
                  else
                    (if j < 562 then
                      1654
                    else
                      1656))
                else
                  (if j < 564 then
                    1659
                  else
                    (if j < 565 then
                      1662
                    else
                      1663))))
            else
              (if j < 572 then
                (if j < 569 then
                  (if j < 567 then
                    1665
                  else
                    (if j < 568 then
                      1668
                    else
                      1670))
                else
                  (if j < 570 then
                    1672
                  else
                    (if j < 571 then
                      1674
                    else
                      1675)))
              else
                (if j < 575 then
                  (if j < 573 then
                    1677
                  else
                    (if j < 574 then
                      1680
                    else
                      1683))
                else
                  (if j < 577 then
                    (if j < 576 then
                      1684
                    else
                      1686)
                  else
                    (if j < 578 then
                      1691
                    else
                      1695)))))
          else
            (if j < 592 then
              (if j < 585 then
                (if j < 582 then
                  (if j < 580 then
                    1696
                  else
                    (if j < 581 then
                      1698
                    else
                      1700))
                else
                  (if j < 583 then
                    1704
                  else
                    (if j < 584 then
                      1708
                    else
                      1710)))
              else
                (if j < 588 then
                  (if j < 586 then
                    1711
                  else
                    (if j < 587 then
                      1715
                    else
                      1718))
                else
                  (if j < 590 then
                    (if j < 589 then
                      1720
                    else
                      1723)
                  else
                    (if j < 591 then
                      1727
                    else
                      1731))))
            else
              (if j < 598 then
                (if j < 595 then
                  (if j < 593 then
                    1734
                  else
                    (if j < 594 then
                      1736
                    else
                      1739))
                else
                  (if j < 596 then
                    1742
                  else
                    (if j < 597 then
                      1746
                    else
                      1747)))
              else
                (if j < 601 then
                  (if j < 599 then
                    1750
                  else
                    (if j < 600 then
                      1753
                    else
                      1754))
                else
                  (if j < 603 then
                    (if j < 602 then
                      1756
                    else
                      1757)
                  else
                    (if j < 604 then
                      1760
                    else
                      1763))))))))
    else
      (if j < 706 then
        (if j < 655 then
          (if j < 630 then
            (if j < 617 then
              (if j < 611 then
                (if j < 608 then
                  (if j < 606 then
                    1766
                  else
                    (if j < 607 then
                      1770
                    else
                      1772))
                else
                  (if j < 609 then
                    1775
                  else
                    (if j < 610 then
                      1776
                    else
                      1779)))
              else
                (if j < 614 then
                  (if j < 612 then
                    1783
                  else
                    (if j < 613 then
                      1787
                    else
                      1790))
                else
                  (if j < 615 then
                    1793
                  else
                    (if j < 616 then
                      1796
                    else
                      1799))))
            else
              (if j < 623 then
                (if j < 620 then
                  (if j < 618 then
                    1801
                  else
                    (if j < 619 then
                      1804
                    else
                      1808))
                else
                  (if j < 621 then
                    1810
                  else
                    (if j < 622 then
                      1811
                    else
                      1813)))
              else
                (if j < 626 then
                  (if j < 624 then
                    1816
                  else
                    (if j < 625 then
                      1818
                    else
                      1821))
                else
                  (if j < 628 then
                    (if j < 627 then
                      1826
                    else
                      1829)
                  else
                    (if j < 629 then
                      1831
                    else
                      1831)))))
          else
            (if j < 642 then
              (if j < 636 then
                (if j < 633 then
                  (if j < 631 then
                    1837
                  else
                    (if j < 632 then
                      1840
                    else
                      1843))
                else
                  (if j < 634 then
                    1847
                  else
                    (if j < 635 then
                      1847
                    else
                      1848)))
              else
                (if j < 639 then
                  (if j < 637 then
                    1852
                  else
                    (if j < 638 then
                      1857
                    else
                      1858))
                else
                  (if j < 640 then
                    1861
                  else
                    (if j < 641 then
                      1862
                    else
                      1864))))
            else
              (if j < 648 then
                (if j < 645 then
                  (if j < 643 then
                    1865
                  else
                    (if j < 644 then
                      1871
                    else
                      1874))
                else
                  (if j < 646 then
                    1876
                  else
                    (if j < 647 then
                      1879
                    else
                      1879)))
              else
                (if j < 651 then
                  (if j < 649 then
                    1883
                  else
                    (if j < 650 then
                      1885
                    else
                      1888))
                else
                  (if j < 653 then
                    (if j < 652 then
                      1891
                    else
                      1891)
                  else
                    (if j < 654 then
                      1893
                    else
                      1896))))))
        else
          (if j < 680 then
            (if j < 667 then
              (if j < 661 then
                (if j < 658 then
                  (if j < 656 then
                    1899
                  else
                    (if j < 657 then
                      1900
                    else
                      1903))
                else
                  (if j < 659 then
                    1906
                  else
                    (if j < 660 then
                      1908
                    else
                      1912)))
              else
                (if j < 664 then
                  (if j < 662 then
                    1913
                  else
                    (if j < 663 then
                      1915
                    else
                      1919))
                else
                  (if j < 665 then
                    1919
                  else
                    (if j < 666 then
                      1922
                    else
                      1925))))
            else
              (if j < 673 then
                (if j < 670 then
                  (if j < 668 then
                    1929
                  else
                    (if j < 669 then
                      1932
                    else
                      1933))
                else
                  (if j < 671 then
                    1936
                  else
                    (if j < 672 then
                      1938
                    else
                      1939)))
              else
                (if j < 676 then
                  (if j < 674 then
                    1941
                  else
                    (if j < 675 then
                      1944
                    else
                      1945))
                else
                  (if j < 678 then
                    (if j < 677 then
                      1948
                    else
                      1951)
                  else
                    (if j < 679 then
                      1955
                    else
                      1956)))))
          else
            (if j < 693 then
              (if j < 686 then
                (if j < 683 then
                  (if j < 681 then
                    1960
                  else
                    (if j < 682 then
                      1962
                    else
                      1967))
                else
                  (if j < 684 then
                    1968
                  else
                    (if j < 685 then
                      1971
                    else
                      1974)))
              else
                (if j < 689 then
                  (if j < 687 then
                    1975
                  else
                    (if j < 688 then
                      1977
                    else
                      1980))
                else
                  (if j < 691 then
                    (if j < 690 then
                      1983
                    else
                      1985)
                  else
                    (if j < 692 then
                      1986
                    else
                      1989))))
            else
              (if j < 699 then
                (if j < 696 then
                  (if j < 694 then
                    1991
                  else
                    (if j < 695 then
                      1994
                    else
                      1996))
                else
                  (if j < 697 then
                    2001
                  else
                    (if j < 698 then
                      2004
                    else
                      2007)))
              else
                (if j < 702 then
                  (if j < 700 then
                    2009
                  else
                    (if j < 701 then
                      2014
                    else
                      2016))
                else
                  (if j < 704 then
                    (if j < 703 then
                      2017
                    else
                      2020)
                  else
                    (if j < 705 then
                      2024
                    else
                      2026)))))))
      else
        (if j < 756 then
          (if j < 731 then
            (if j < 718 then
              (if j < 712 then
                (if j < 709 then
                  (if j < 707 then
                    2027
                  else
                    (if j < 708 then
                      2030
                    else
                      2032))
                else
                  (if j < 710 then
                    2034
                  else
                    (if j < 711 then
                      2038
                    else
                      2039)))
              else
                (if j < 715 then
                  (if j < 713 then
                    2042
                  else
                    (if j < 714 then
                      2043
                    else
                      2046))
                else
                  (if j < 716 then
                    2048
                  else
                    (if j < 717 then
                      2050
                    else
                      2055))))
            else
              (if j < 724 then
                (if j < 721 then
                  (if j < 719 then
                    2057
                  else
                    (if j < 720 then
                      2060
                    else
                      2064))
                else
                  (if j < 722 then
                    2065
                  else
                    (if j < 723 then
                      2069
                    else
                      2071)))
              else
                (if j < 727 then
                  (if j < 725 then
                    2074
                  else
                    (if j < 726 then
                      2076
                    else
                      2081))
                else
                  (if j < 729 then
                    (if j < 728 then
                      2082
                    else
                      2085)
                  else
                    (if j < 730 then
                      2088
                    else
                      2090)))))
          else
            (if j < 743 then
              (if j < 737 then
                (if j < 734 then
                  (if j < 732 then
                    2094
                  else
                    (if j < 733 then
                      2096
                    else
                      2100))
                else
                  (if j < 735 then
                    2102
                  else
                    (if j < 736 then
                      2105
                    else
                      2107)))
              else
                (if j < 740 then
                  (if j < 738 then
                    2109
                  else
                    (if j < 739 then
                      2113
                    else
                      2116))
                else
                  (if j < 741 then
                    2118
                  else
                    (if j < 742 then
                      2122
                    else
                      2124))))
            else
              (if j < 749 then
                (if j < 746 then
                  (if j < 744 then
                    2125
                  else
                    (if j < 745 then
                      2128
                    else
                      2129))
                else
                  (if j < 747 then
                    2130
                  else
                    (if j < 748 then
                      2132
                    else
                      2134)))
              else
                (if j < 752 then
                  (if j < 750 then
                    2137
                  else
                    (if j < 751 then
                      2140
                    else
                      2142))
                else
                  (if j < 754 then
                    (if j < 753 then
                      2145
                    else
                      2146)
                  else
                    (if j < 755 then
                      2147
                    else
                      2149))))))
        else
          (if j < 781 then
            (if j < 768 then
              (if j < 762 then
                (if j < 759 then
                  (if j < 757 then
                    2150
                  else
                    (if j < 758 then
                      2154
                    else
                      2155))
                else
                  (if j < 760 then
                    2157
                  else
                    (if j < 761 then
                      2158
                    else
                      2161)))
              else
                (if j < 765 then
                  (if j < 763 then
                    2163
                  else
                    (if j < 764 then
                      2166
                    else
                      2169))
                else
                  (if j < 766 then
                    2170
                  else
                    (if j < 767 then
                      2172
                    else
                      2174))))
            else
              (if j < 774 then
                (if j < 771 then
                  (if j < 769 then
                    2176
                  else
                    (if j < 770 then
                      2180
                    else
                      2183))
                else
                  (if j < 772 then
                    2186
                  else
                    (if j < 773 then
                      2187
                    else
                      2190)))
              else
                (if j < 777 then
                  (if j < 775 then
                    2191
                  else
                    (if j < 776 then
                      2192
                    else
                      2196))
                else
                  (if j < 779 then
                    (if j < 778 then
                      2200
                    else
                      2205)
                  else
                    (if j < 780 then
                      2209
                    else
                      2212)))))
          else
            (if j < 794 then
              (if j < 787 then
                (if j < 784 then
                  (if j < 782 then
                    2214
                  else
                    (if j < 783 then
                      2217
                    else
                      2220))
                else
                  (if j < 785 then
                    2223
                  else
                    (if j < 786 then
                      2225
                    else
                      2225)))
              else
                (if j < 790 then
                  (if j < 788 then
                    2226
                  else
                    (if j < 789 then
                      2230
                    else
                      2232))
                else
                  (if j < 792 then
                    (if j < 791 then
                      2234
                    else
                      2238)
                  else
                    (if j < 793 then
                      2240
                    else
                      2243))))
            else
              (if j < 800 then
                (if j < 797 then
                  (if j < 795 then
                    2245
                  else
                    (if j < 796 then
                      2248
                    else
                      2250))
                else
                  (if j < 798 then
                    2252
                  else
                    (if j < 799 then
                      2255
                    else
                      2258)))
              else
                (if j < 803 then
                  (if j < 801 then
                    2262
                  else
                    (if j < 802 then
                      2265
                    else
                      2267))
                else
                  (if j < 805 then
                    (if j < 804 then
                      2270
                    else
                      2271)
                  else
                    (if j < 806 then
                      2276
                    else
                      2280))))))))))

private def checkPrefMulti (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 =>
    let j := lo + n
    (getPref j + countPrimesFast (25 * j) 25 == getPref (j + 1)) && checkPrefMulti lo n

private lemma prefOk0 : checkPrefMulti 0 20 = true := by rfl
private lemma prefOk1 : checkPrefMulti 20 20 = true := by rfl
private lemma prefOk2 : checkPrefMulti 40 20 = true := by rfl
private lemma prefOk3 : checkPrefMulti 60 20 = true := by rfl
private lemma prefOk4 : checkPrefMulti 80 20 = true := by rfl
private lemma prefOk5 : checkPrefMulti 100 20 = true := by rfl
private lemma prefOk6 : checkPrefMulti 120 20 = true := by rfl
private lemma prefOk7 : checkPrefMulti 140 20 = true := by rfl
private lemma prefOk8 : checkPrefMulti 160 20 = true := by rfl
private lemma prefOk9 : checkPrefMulti 180 20 = true := by rfl
private lemma prefOk10 : checkPrefMulti 200 20 = true := by rfl
private lemma prefOk11 : checkPrefMulti 220 20 = true := by rfl
private lemma prefOk12 : checkPrefMulti 240 20 = true := by rfl
private lemma prefOk13 : checkPrefMulti 260 20 = true := by rfl
private lemma prefOk14 : checkPrefMulti 280 20 = true := by rfl
private lemma prefOk15 : checkPrefMulti 300 20 = true := by rfl
private lemma prefOk16 : checkPrefMulti 320 20 = true := by rfl
private lemma prefOk17 : checkPrefMulti 340 20 = true := by rfl
private lemma prefOk18 : checkPrefMulti 360 20 = true := by rfl
private lemma prefOk19 : checkPrefMulti 380 20 = true := by rfl
private lemma prefOk20 : checkPrefMulti 400 20 = true := by rfl
private lemma prefOk21 : checkPrefMulti 420 20 = true := by rfl
private lemma prefOk22 : checkPrefMulti 440 20 = true := by rfl
private lemma prefOk23 : checkPrefMulti 460 20 = true := by rfl
private lemma prefOk24 : checkPrefMulti 480 20 = true := by rfl
private lemma prefOk25 : checkPrefMulti 500 20 = true := by rfl
private lemma prefOk26 : checkPrefMulti 520 20 = true := by rfl
private lemma prefOk27 : checkPrefMulti 540 20 = true := by rfl
private lemma prefOk28 : checkPrefMulti 560 20 = true := by rfl
private lemma prefOk29 : checkPrefMulti 580 20 = true := by rfl
private lemma prefOk30 : checkPrefMulti 600 20 = true := by rfl
private lemma prefOk31 : checkPrefMulti 620 20 = true := by rfl
private lemma prefOk32 : checkPrefMulti 640 20 = true := by rfl
private lemma prefOk33 : checkPrefMulti 660 20 = true := by rfl
private lemma prefOk34 : checkPrefMulti 680 20 = true := by rfl
private lemma prefOk35 : checkPrefMulti 700 20 = true := by rfl
private lemma prefOk36 : checkPrefMulti 720 20 = true := by rfl
private lemma prefOk37 : checkPrefMulti 740 20 = true := by rfl
private lemma prefOk38 : checkPrefMulti 760 20 = true := by rfl
private lemma prefOk39 : checkPrefMulti 780 20 = true := by rfl
private lemma prefOk40 : checkPrefMulti 800 6 = true := by rfl

private lemma checkPrefMulti_spec : ∀ lo n j : ℕ,
    checkPrefMulti lo n = true → lo ≤ j → j < lo + n →
    getPref j + countPrimesFast (25 * j) 25 = getPref (j + 1) := by
  intro lo n
  induction n with
  | zero => intro j _ h1 h2; omega
  | succ n ih =>
    intro j hchk h1 h2
    simp only [checkPrefMulti, Bool.and_eq_true, beq_iff_eq] at hchk
    by_cases hj : j = lo + n
    · subst hj; exact hchk.1
    · exact ih j hchk.2 h1 (by omega)

private lemma getPref_step_g0 {j : ℕ} (hlo : 0 ≤ j) (hhi : j < 200) :
    getPref j + countPrimesFast (25 * j) 25 = getPref (j + 1) := by
  by_cases h0 : j < 20
  · exact checkPrefMulti_spec 0 20 j prefOk0 (by omega) h0
  by_cases h1 : j < 40
  · exact checkPrefMulti_spec 20 20 j prefOk1 (by omega) h1
  by_cases h2 : j < 60
  · exact checkPrefMulti_spec 40 20 j prefOk2 (by omega) h2
  by_cases h3 : j < 80
  · exact checkPrefMulti_spec 60 20 j prefOk3 (by omega) h3
  by_cases h4 : j < 100
  · exact checkPrefMulti_spec 80 20 j prefOk4 (by omega) h4
  by_cases h5 : j < 120
  · exact checkPrefMulti_spec 100 20 j prefOk5 (by omega) h5
  by_cases h6 : j < 140
  · exact checkPrefMulti_spec 120 20 j prefOk6 (by omega) h6
  by_cases h7 : j < 160
  · exact checkPrefMulti_spec 140 20 j prefOk7 (by omega) h7
  by_cases h8 : j < 180
  · exact checkPrefMulti_spec 160 20 j prefOk8 (by omega) h8
  exact checkPrefMulti_spec 180 20 j prefOk9 (by omega) hhi

private lemma getPref_step_g1 {j : ℕ} (hlo : 200 ≤ j) (hhi : j < 400) :
    getPref j + countPrimesFast (25 * j) 25 = getPref (j + 1) := by
  by_cases h0 : j < 220
  · exact checkPrefMulti_spec 200 20 j prefOk10 (by omega) h0
  by_cases h1 : j < 240
  · exact checkPrefMulti_spec 220 20 j prefOk11 (by omega) h1
  by_cases h2 : j < 260
  · exact checkPrefMulti_spec 240 20 j prefOk12 (by omega) h2
  by_cases h3 : j < 280
  · exact checkPrefMulti_spec 260 20 j prefOk13 (by omega) h3
  by_cases h4 : j < 300
  · exact checkPrefMulti_spec 280 20 j prefOk14 (by omega) h4
  by_cases h5 : j < 320
  · exact checkPrefMulti_spec 300 20 j prefOk15 (by omega) h5
  by_cases h6 : j < 340
  · exact checkPrefMulti_spec 320 20 j prefOk16 (by omega) h6
  by_cases h7 : j < 360
  · exact checkPrefMulti_spec 340 20 j prefOk17 (by omega) h7
  by_cases h8 : j < 380
  · exact checkPrefMulti_spec 360 20 j prefOk18 (by omega) h8
  exact checkPrefMulti_spec 380 20 j prefOk19 (by omega) hhi

private lemma getPref_step_g2 {j : ℕ} (hlo : 400 ≤ j) (hhi : j < 600) :
    getPref j + countPrimesFast (25 * j) 25 = getPref (j + 1) := by
  by_cases h0 : j < 420
  · exact checkPrefMulti_spec 400 20 j prefOk20 (by omega) h0
  by_cases h1 : j < 440
  · exact checkPrefMulti_spec 420 20 j prefOk21 (by omega) h1
  by_cases h2 : j < 460
  · exact checkPrefMulti_spec 440 20 j prefOk22 (by omega) h2
  by_cases h3 : j < 480
  · exact checkPrefMulti_spec 460 20 j prefOk23 (by omega) h3
  by_cases h4 : j < 500
  · exact checkPrefMulti_spec 480 20 j prefOk24 (by omega) h4
  by_cases h5 : j < 520
  · exact checkPrefMulti_spec 500 20 j prefOk25 (by omega) h5
  by_cases h6 : j < 540
  · exact checkPrefMulti_spec 520 20 j prefOk26 (by omega) h6
  by_cases h7 : j < 560
  · exact checkPrefMulti_spec 540 20 j prefOk27 (by omega) h7
  by_cases h8 : j < 580
  · exact checkPrefMulti_spec 560 20 j prefOk28 (by omega) h8
  exact checkPrefMulti_spec 580 20 j prefOk29 (by omega) hhi

private lemma getPref_step_g3 {j : ℕ} (hlo : 600 ≤ j) (hhi : j < 800) :
    getPref j + countPrimesFast (25 * j) 25 = getPref (j + 1) := by
  by_cases h0 : j < 620
  · exact checkPrefMulti_spec 600 20 j prefOk30 (by omega) h0
  by_cases h1 : j < 640
  · exact checkPrefMulti_spec 620 20 j prefOk31 (by omega) h1
  by_cases h2 : j < 660
  · exact checkPrefMulti_spec 640 20 j prefOk32 (by omega) h2
  by_cases h3 : j < 680
  · exact checkPrefMulti_spec 660 20 j prefOk33 (by omega) h3
  by_cases h4 : j < 700
  · exact checkPrefMulti_spec 680 20 j prefOk34 (by omega) h4
  by_cases h5 : j < 720
  · exact checkPrefMulti_spec 700 20 j prefOk35 (by omega) h5
  by_cases h6 : j < 740
  · exact checkPrefMulti_spec 720 20 j prefOk36 (by omega) h6
  by_cases h7 : j < 760
  · exact checkPrefMulti_spec 740 20 j prefOk37 (by omega) h7
  by_cases h8 : j < 780
  · exact checkPrefMulti_spec 760 20 j prefOk38 (by omega) h8
  exact checkPrefMulti_spec 780 20 j prefOk39 (by omega) hhi

private lemma getPref_step_g4 {j : ℕ} (hlo : 800 ≤ j) (hhi : j < 806) :
    getPref j + countPrimesFast (25 * j) 25 = getPref (j + 1) := by
  exact checkPrefMulti_spec 800 6 j prefOk40 (by omega) hhi

private lemma getPref_step {j : ℕ} (hj : j < 806) :
    getPref j + countPrimesFast (25 * j) 25 = getPref (j + 1) := by
  by_cases hg0 : j < 200
  · exact getPref_step_g0 (by omega) hg0
  by_cases hg1 : j < 400
  · exact getPref_step_g1 (by omega) hg1
  by_cases hg2 : j < 600
  · exact getPref_step_g2 (by omega) hg2
  by_cases hg3 : j < 800
  · exact getPref_step_g3 (by omega) hg3
  exact getPref_step_g4 (by omega) hj


private lemma natCount_25 : ∀ j : ℕ, j ≤ 806 →
    Nat.count Nat.Prime (25 * j) = getPref j
  | 0, _ => by simp [getPref]
  | j + 1, hj => by
    have ih := natCount_25 j (by omega)
    have hstep := getPref_step (by omega : j < 806)
    rw [show 25 * (j + 1) = 25 * j + 25 by ring, natCount_add (25 * j) 25 (by omega), ih, hstep]

private lemma natCount_eq_pref {q : ℕ} (hq : q ≤ 20150) :
    Nat.count Nat.Prime q =
      getPref (q / 25) + countPrimesFast (25 * (q / 25)) (q % 25) := by
  have hj : q / 25 ≤ 806 := by omega
  have h25 := natCount_25 (q / 25) hj
  have hq_eq : 25 * (q / 25) + q % 25 = q := by omega
  calc Nat.count Nat.Prime q
      = Nat.count Nat.Prime (25 * (q / 25) + q % 25) := by rw [hq_eq]
    _ = Nat.count Nat.Prime (25 * (q / 25)) + countPrimesFast (25 * (q / 25)) (q % 25) :=
        natCount_add (25 * (q / 25)) (q % 25) (by omega)
    _ = getPref (q / 25) + countPrimesFast (25 * (q / 25)) (q % 25) := by rw [h25]

private def modPowAux : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc, _ => acc
  | fuel + 1, b, e, acc, m =>
    if e = 0 then acc
    else
      let acc' := if e % 2 = 1 then (acc * b) % m else acc
      modPowAux fuel ((b * b) % m) (e / 2) acc' m

private lemma modPowAux_spec :
    ∀ fuel b e acc m : ℕ, 0 < m → e < 2 ^ fuel →
      modPowAux fuel (b % m) e (acc % m) m = (acc * b ^ e) % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc m hm he
    have he0 : e = 0 := by omega
    subst he0
    simp [modPowAux]
  | succ fuel ih =>
    intro b e acc m hm he
    rw [modPowAux]
    by_cases he0 : e = 0
    · subst he0
      simp
    · simp only [he0, ↓reduceIte]
      have he_lt : e / 2 < 2 ^ fuel := by
        rw [pow_succ'] at he
        omega
      have hdm : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      have ih_app := ih (b * b) (e / 2) (if e % 2 = 1 then (acc * b) % m else acc) m hm he_lt
      have hmod1 : (b % m * (b % m)) % m = (b * b) % m := by simp [Nat.mul_mod]
      have hmod_acc : (acc % m * (b % m)) % m = (acc * b) % m := by simp [Nat.mul_mod]
      have he_mod : e % 2 = 0 ∨ e % 2 = 1 := by omega
      rcases he_mod with h0 | h1
      · simp only [h0, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte] at ih_app ⊢
        rw [hmod1]
        simpa [h0] using ih_app.trans (by
          have hexp : b ^ e = (b * b) ^ (e / 2) := by
            conv_lhs => rw [hdm, h0, add_zero, pow_mul]
            ring_nf
          rw [hexp])
      · simp only [h1, ↓reduceIte, hmod_acc] at ih_app ⊢
        rw [Nat.mod_mod] at ih_app
        rw [hmod1, ih_app]
        have hexp : acc * b ^ e = acc * b * (b * b) ^ (e / 2) := by
          conv_lhs => rw [hdm, h1, pow_add, pow_one, pow_mul]
          ring
        rw [hexp, Nat.mul_mod ((acc * b) % m), Nat.mod_mod, ← Nat.mul_mod]

private def modPow (a e m : ℕ) : ℕ :=
  if m = 0 then 0 else modPowAux 15 (a % m) e (1 % m) m

private lemma modPow_eq (a e m : ℕ) (hm : 0 < m) (he : e < 2 ^ 15) :
    modPow a e m = (a ^ e) % m := by
  simp only [modPow, hm.ne', ↓reduceIte]
  rw [modPowAux_spec 15 a e 1 m hm he, one_mul]

private lemma prime_dvd_list_prod :
    ∀ {r : ℕ} {rs : List ℕ}, r.Prime → (∀ x ∈ rs, x.Prime) → r ∣ rs.prod → r ∈ rs
  | _, [], hr, _, hd => by
    simp only [List.prod_nil] at hd
    exact absurd (Nat.dvd_one.mp hd) hr.ne_one
  | r, x :: xs, hr, hxs, hd => by
    simp only [List.prod_cons] at hd
    rcases hr.dvd_mul.mp hd with hrx | hrxs
    · have hx : x.Prime := hxs x List.mem_cons_self
      exact ((Nat.prime_dvd_prime_iff_eq hr hx).mp hrx) ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (prime_dvd_list_prod hr (fun y hy => hxs y (List.mem_cons_of_mem _ hy)) hrxs)

private lemma prim_root_of_modPow (q g : ℕ) (rs : List ℕ)
    (hq : 3 ≤ q) (hq_bd : q < 2 ^ 15)
    (hprod : rs.prod = q - 1) (hrs : ∀ r ∈ rs, r.Prime)
    (hpow1 : modPow g (q - 1) q = 1)
    (hpow2 : ∀ r ∈ rs, modPow g ((q - 1) / r) q ≠ 1) :
    orderOf (g : ZMod q) = q - 1 := by
  have hq0 : 0 < q := by omega
  have : NeZero q := ⟨hq0.ne'⟩
  have hq_exp : q - 1 < 2 ^ 15 := by omega
  have hpow_mod : g ^ (q - 1) % q = 1 := by
    rw [← modPow_eq g (q - 1) q hq0 hq_exp]; exact hpow1
  have hpow_zmod : (g : ZMod q) ^ (q - 1) = 1 := by
    have hme : g ^ (q - 1) ≡ 1 [MOD q] := by
      simp [Nat.ModEq, hpow_mod, Nat.mod_eq_of_lt (by omega : 1 < q)]
    exact_mod_cast (ZMod.natCast_eq_natCast_iff (g ^ (q - 1)) 1 q).mpr hme
  have hfin : IsOfFinOrder (g : ZMod q) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨q - 1, by omega, hpow_zmod⟩
  have hpos : 0 < orderOf (g : ZMod q) := hfin.orderOf_pos
  have hdvd : orderOf (g : ZMod q) ∣ q - 1 := orderOf_dvd_of_pow_eq_one hpow_zmod
  by_contra hne
  have hlt : orderOf (g : ZMod q) < q - 1 := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdvd) hne
  have hquot_gt : 1 < (q - 1) / orderOf (g : ZMod q) := by
    rcases hdvd with ⟨k, hk⟩
    rw [hk, Nat.mul_div_cancel_left _ hpos]
    nlinarith
  obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : (q - 1) / orderOf (g : ZMod q) ≠ 1)
  have hmul_dvd : orderOf (g : ZMod q) * r ∣ q - 1 := by
    rcases hdvd with ⟨k, hk⟩
    rw [hk, Nat.mul_div_cancel_left _ hpos] at hr_dvd
    rcases hr_dvd with ⟨t, ht⟩
    exact ⟨t, by rw [hk, ht]; ring⟩
  have hr_mem : r ∈ rs :=
    prime_dvd_list_prod hr_prime hrs (hprod ▸ dvd_trans (dvd_mul_left r (orderOf (g : ZMod q))) hmul_dvd)
  have hord_dvd_div : orderOf (g : ZMod q) ∣ (q - 1) / r := by
    rcases hmul_dvd with ⟨t, ht⟩
    rw [ht]
    have : orderOf (g : ZMod q) * r * t = (orderOf (g : ZMod q) * t) * r := by ring
    rw [this, Nat.mul_div_cancel _ hr_prime.pos]
    exact dvd_mul_right _ _
  have hsub : (g : ZMod q) ^ ((q - 1) / r) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_dvd_div
  have hsub_mod : g ^ ((q - 1) / r) % q = 1 := by
    have hme : g ^ ((q - 1) / r) ≡ 1 [MOD q] :=
      (ZMod.natCast_eq_natCast_iff (g ^ ((q - 1) / r)) 1 q).mp (by simpa using hsub)
    simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < q)] using hme
  have hlt_exp : (q - 1) / r < 2 ^ 15 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  exact hpow2 r hr_mem (by rw [modPow_eq g ((q - 1) / r) q hq0 hlt_exp, hsub_mod])

private def checkCert (c : ℕ × ℕ × List ℕ) : Bool :=
  let m := c.1
  let q := c.2.1
  let rs := c.2.2
  Nat.ble 1 m && Nat.ble 2 q && Nat.ble q 20150 &&
  isPrimeFast q &&
  (getPref (q / 25) + countPrimesFast (25 * (q / 25)) (q % 25) == m - 1) &&
  if q == 2 then m == 1
  else (rs.prod == q - 1) && (rs.all fun r => Nat.ble r 22200 && isPrimeFast r) &&
    (modPow m (q - 1) q == 1) && (rs.all fun r => modPow m ((q - 1) / r) q != 1)

private lemma checkCert_sound (c : ℕ × ℕ × List ℕ) (h : checkCert c = true) :
    0 < c.1 ∧ orderOf (c.1 : ZMod (pr c.1)) = pr c.1 - 1 := by
  rcases c with ⟨m, q, rs⟩
  simp only [checkCert, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hm1, hq2⟩, hqmax⟩, hqf⟩, hcnt⟩, hrest⟩
  have hq_pr : q.Prime := (isPrimeFast_iff (by omega)).mp hqf
  have hcnt_eq : Nat.count Nat.Prime q = m - 1 := by
    rw [natCount_eq_pref hqmax]; exact hcnt
  have hnth : pr m = q := by
    dsimp [pr]
    rw [← hcnt_eq]
    exact Nat.nth_count hq_pr
  refine ⟨hm1, ?_⟩
  rw [hnth]
  by_cases hq_two : q = 2
  · subst hq_two
    simp only [↓reduceIte, beq_iff_eq] at hrest
    subst hrest
    simp
  · simp only [hq_two, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
      Nat.ble_eq, bne_iff_ne, ne_eq] at hrest
    rcases hrest with ⟨⟨⟨hprod, hrs⟩, hp1⟩, hp2⟩
    refine prim_root_of_modPow q m rs (by omega) (by omega) hprod ?_ hp1 hp2
    intro r hr
    obtain ⟨hrbd, hrf⟩ := hrs r hr
    exact (isPrimeFast_iff hrbd).mp hrf

private def certs0 : List (ℕ × ℕ × List ℕ) := [
  (1, 2, []),
  (2, 3, [2]),
  (3, 5, [2, 2]),
  (6, 13, [2, 2, 3]),
  (7, 17, [2, 2, 2, 2]),
  (10, 29, [2, 2, 7]),
  (11, 31, [2, 3, 5]),
  (13, 41, [2, 2, 2, 5]),
  (15, 47, [2, 23]),
  (18, 61, [2, 2, 3, 5]),
  (26, 101, [2, 2, 5, 5]),
  (28, 107, [2, 53]),
  (33, 137, [2, 2, 2, 17]),
  (39, 167, [2, 83]),
  (41, 179, [2, 89])
]

private lemma certs0_ok : certs0.all checkCert = true := by rfl

private def certs1 : List (ℕ × ℕ × List ℕ) := [
  (44, 193, [2, 2, 2, 2, 2, 2, 3]),
  (48, 223, [2, 3, 37]),
  (50, 229, [2, 2, 3, 19]),
  (54, 251, [2, 5, 5, 5]),
  (62, 293, [2, 2, 73]),
  (69, 347, [2, 173]),
  (71, 353, [2, 2, 2, 2, 2, 11]),
  (79, 401, [2, 2, 2, 2, 5, 5]),
  (85, 439, [2, 3, 73]),
  (95, 499, [2, 3, 83]),
  (108, 593, [2, 2, 2, 2, 37]),
  (109, 599, [2, 13, 23]),
  (123, 677, [2, 2, 13, 13]),
  (129, 727, [2, 3, 11, 11]),
  (130, 733, [2, 2, 3, 61])
]

private lemma certs1_ok : certs1.all checkCert = true := by rfl

private def certs2 : List (ℕ × ℕ × List ℕ) := [
  (131, 739, [2, 3, 3, 41]),
  (133, 751, [2, 3, 5, 5, 5]),
  (148, 857, [2, 2, 2, 107]),
  (158, 929, [2, 2, 2, 2, 2, 29]),
  (164, 971, [2, 5, 97]),
  (172, 1021, [2, 2, 3, 5, 17]),
  (173, 1031, [2, 5, 103]),
  (182, 1091, [2, 5, 109]),
  (198, 1213, [2, 2, 3, 101]),
  (206, 1277, [2, 2, 11, 29]),
  (222, 1399, [2, 3, 233]),
  (232, 1459, [2, 3, 3, 3, 3, 3, 3]),
  (261, 1663, [2, 3, 277]),
  (277, 1787, [2, 19, 47]),
  (280, 1811, [2, 5, 181])
]

private lemma certs2_ok : certs2.all checkCert = true := by rfl

private def certs3 : List (ℕ × ℕ × List ℕ) := [
  (286, 1871, [2, 5, 11, 17]),
  (296, 1949, [2, 2, 487]),
  (312, 2069, [2, 2, 11, 47]),
  (321, 2131, [2, 3, 5, 71]),
  (325, 2153, [2, 2, 2, 269]),
  (327, 2179, [2, 3, 3, 11, 11]),
  (329, 2207, [2, 1103]),
  (353, 2381, [2, 2, 5, 7, 17]),
  (372, 2543, [2, 31, 41]),
  (373, 2549, [2, 2, 7, 7, 13]),
  (376, 2579, [2, 1289]),
  (392, 2693, [2, 2, 673]),
  (404, 2777, [2, 2, 2, 347]),
  (426, 2957, [2, 2, 739]),
  (459, 3253, [2, 2, 3, 271])
]

private lemma certs3_ok : certs3.all checkCert = true := by rfl

private def certs4 : List (ℕ × ℕ × List ℕ) := [
  (488, 3491, [2, 5, 349]),
  (502, 3583, [2, 3, 3, 199]),
  (521, 3733, [2, 2, 3, 311]),
  (524, 3767, [2, 7, 269]),
  (578, 4219, [2, 3, 19, 37]),
  (583, 4253, [2, 2, 1063]),
  (610, 4493, [2, 2, 1123]),
  (628, 4649, [2, 2, 2, 7, 83]),
  (633, 4679, [2, 2339]),
  (661, 4943, [2, 7, 353]),
  (664, 4967, [2, 13, 191]),
  (682, 5101, [2, 2, 3, 5, 5, 17]),
  (727, 5503, [2, 3, 7, 131]),
  (753, 5717, [2, 2, 1429]),
  (768, 5849, [2, 2, 2, 17, 43])
]

private lemma certs4_ok : certs4.all checkCert = true := by rfl

private def certs5 : List (ℕ × ℕ × List ℕ) := [
  (815, 6269, [2, 2, 1567]),
  (833, 6389, [2, 2, 1597]),
  (837, 6449, [2, 2, 2, 2, 13, 31]),
  (855, 6619, [2, 3, 1103]),
  (914, 7129, [2, 2, 2, 3, 3, 3, 3, 11]),
  (919, 7193, [2, 2, 2, 29, 31]),
  (923, 7219, [2, 3, 3, 401]),
  (924, 7229, [2, 2, 13, 139]),
  (936, 7349, [2, 2, 11, 167]),
  (937, 7351, [2, 3, 5, 5, 7, 7]),
  (952, 7517, [2, 2, 1879]),
  (970, 7643, [2, 3821]),
  (1019, 8101, [2, 2, 3, 3, 3, 3, 5, 5]),
  (1023, 8147, [2, 4073]),
  (1034, 8237, [2, 2, 29, 71])
]

private lemma certs5_ok : certs5.all checkCert = true := by rfl

private def certs6 : List (ℕ × ℕ × List ℕ) := [
  (1038, 8273, [2, 2, 2, 2, 11, 47]),
  (1063, 8527, [2, 3, 7, 7, 29]),
  (1109, 8923, [2, 3, 1487]),
  (1112, 8941, [2, 2, 3, 5, 149]),
  (1124, 9043, [2, 3, 11, 137]),
  (1145, 9239, [2, 31, 149]),
  (1175, 9479, [2, 7, 677]),
  (1189, 9629, [2, 2, 29, 83]),
  (1198, 9719, [2, 43, 113]),
  (1219, 9883, [2, 3, 3, 3, 3, 61]),
  (1220, 9887, [2, 4943]),
  (1223, 9923, [2, 11, 11, 41]),
  (1246, 10151, [2, 5, 5, 7, 29]),
  (1262, 10289, [2, 2, 2, 2, 643]),
  (1281, 10463, [2, 5231])
]

private lemma certs6_ok : certs6.all checkCert = true := by rfl

private def certs7 : List (ℕ × ℕ × List ℕ) := [
  (1283, 10487, [2, 7, 7, 107]),
  (1291, 10589, [2, 2, 2647]),
  (1322, 10867, [2, 3, 1811]),
  (1325, 10891, [2, 3, 3, 5, 11, 11]),
  (1337, 11027, [2, 37, 149]),
  (1341, 11069, [2, 2, 2767]),
  (1350, 11149, [2, 2, 3, 929]),
  (1353, 11171, [2, 5, 1117]),
  (1359, 11243, [2, 7, 11, 73]),
  (1364, 11279, [2, 5639]),
  (1366, 11299, [2, 3, 7, 269]),
  (1373, 11369, [2, 2, 2, 7, 7, 29]),
  (1401, 11677, [2, 2, 3, 7, 139]),
  (1423, 11867, [2, 17, 349]),
  (1429, 11927, [2, 67, 89])
]

private lemma certs7_ok : certs7.all checkCert = true := by rfl

private def certs8 : List (ℕ × ℕ × List ℕ) := [
  (1438, 11987, [2, 13, 461]),
  (1440, 12011, [2, 5, 1201]),
  (1446, 12073, [2, 2, 2, 3, 503]),
  (1453, 12143, [2, 13, 467]),
  (1457, 12163, [2, 3, 2027]),
  (1458, 12197, [2, 2, 3049]),
  (1459, 12203, [2, 6101]),
  (1471, 12301, [2, 2, 3, 5, 5, 41]),
  (1472, 12323, [2, 61, 101]),
  (1478, 12379, [2, 3, 2063]),
  (1484, 12433, [2, 2, 2, 2, 3, 7, 37]),
  (1485, 12437, [2, 2, 3109]),
  (1492, 12497, [2, 2, 2, 2, 11, 71]),
  (1494, 12511, [2, 3, 3, 5, 139]),
  (1495, 12517, [2, 2, 3, 7, 149])
]

private lemma certs8_ok : certs8.all checkCert = true := by rfl

private def certs9 : List (ℕ × ℕ × List ℕ) := [
  (1497, 12539, [2, 6269]),
  (1500, 12553, [2, 2, 2, 3, 523]),
  (1501, 12569, [2, 2, 2, 1571]),
  (1502, 12577, [2, 2, 2, 2, 2, 3, 131]),
  (1518, 12713, [2, 2, 2, 7, 227]),
  (1537, 12911, [2, 5, 1291]),
  (1602, 13523, [2, 6761]),
  (1835, 15737, [2, 2, 2, 7, 281]),
  (2279, 20147, [2, 7, 1439])
]

private lemma certs9_ok : certs9.all checkCert = true := by rfl

private def goodSet : List ℕ := [1, 2, 3, 6, 7, 10, 11, 13, 15, 18, 26, 28, 33, 39, 41, 44, 48, 50, 54, 62, 69, 71, 79, 85, 95, 108, 109, 123, 129, 130, 131, 133, 148, 158, 164, 172, 173, 182, 198, 206, 222, 232, 261, 277, 280, 286, 296, 312, 321, 325, 327, 329, 353, 372, 373, 376, 392, 404, 426, 459, 488, 502, 521, 524, 578, 583, 610, 628, 633, 661, 664, 682, 727, 753, 768, 815, 833, 837, 855, 914, 919, 923, 924, 936, 937, 952, 970, 1019, 1023, 1034, 1038, 1063, 1109, 1112, 1124, 1145, 1175, 1189, 1198, 1219, 1220, 1223, 1246, 1262, 1281, 1283, 1291, 1322, 1325, 1337, 1341, 1350, 1353, 1359, 1364, 1366, 1373, 1401, 1423, 1429, 1438, 1440, 1446, 1453, 1457, 1458, 1459, 1471, 1472, 1478, 1484, 1485, 1492, 1494, 1495, 1497, 1500, 1501, 1502, 1518, 1537, 1602, 1835, 2279]

private def allCerts : List (ℕ × ℕ × List ℕ) :=
  certs0 ++ certs1 ++ certs2 ++ certs3 ++ certs4 ++ certs5 ++ certs6 ++ certs7 ++ certs8 ++ certs9

private lemma allCerts_ok : allCerts.all checkCert = true := by
  simp only [allCerts, List.all_append, certs0_ok, certs1_ok, certs2_ok, certs3_ok, certs4_ok,
    certs5_ok, certs6_ok, certs7_ok, certs8_ok, certs9_ok, Bool.and_self]

private lemma goodSet_spec : ∀ m ∈ goodSet, 0 < m ∧ orderOf (m : ZMod (pr m)) = pr m - 1 := by
  intro m hm
  have heq : goodSet = allCerts.map Prod.fst := by rfl
  rw [heq, List.mem_map] at hm
  obtain ⟨c, hmem, rfl⟩ := hm
  exact checkCert_sound c (List.all_eq_true.mp allCerts_ok c hmem)


private def checkWitSpan (lo : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (k, m) :: ws =>
    Nat.ble k m && (k + m == lo) && (k ∈ goodSet) && (m ∈ goodSet) && checkWitSpan (lo + 1) ws

private lemma checkWitSpan_sound (lo : ℕ) (ws : List (ℕ × ℕ)) (h : checkWitSpan lo ws = true) :
    ∀ n, lo ≤ n → n < lo + ws.length → 0 < a n := by
  induction ws generalizing lo with
  | nil => intro n h1 h2; simp at h2; omega
  | cons km ws ih =>
    rcases km with ⟨k, m⟩
    intro n h1 h2
    simp only [checkWitSpan, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, decide_eq_true_eq] at h
    simp only [List.length_cons] at h2
    by_cases hcur : n = lo
    · subst hcur
      rcases h.1 with ⟨⟨⟨hkm, hsum⟩, hkmem⟩, hmmem⟩
      obtain ⟨hkpos, hkord⟩ := goodSet_spec k hkmem
      obtain ⟨_, hmord⟩ := goodSet_spec m hmmem
      have hP : P n k m := ⟨hkpos, hkm, hsum, hkord, hmord⟩
      have hfin : ({t : ℕ × ℕ | P n t.1 t.2} : Set (ℕ × ℕ)).Finite := by
        refine (Finset.finite_toSet (Finset.range (n + 1) ×ˢ Finset.range (n + 1))).subset ?_
        rintro ⟨x, y⟩ ⟨_, _, hxy, _⟩
        simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
        exact ⟨by omega, by omega⟩
      exact (Set.ncard_pos hfin).mpr ⟨(k, m), hP⟩
    · exact ih (lo + 1) h.2 n (by omega) (by omega)

private def wits0 : List (ℕ × ℕ) := [(1, 1), (1, 2), (1, 3), (2, 3), (3, 3), (1, 6), (1, 7), (2, 7), (3, 7), (1, 10), (1, 11), (2, 11), (1, 13), (2, 13), (1, 15), (2, 15), (3, 15), (1, 18), (2, 18), (3, 18), (7, 15), (10, 13), (6, 18), (7, 18), (11, 15), (1, 26), (2, 26), (1, 28), (2, 28), (3, 28), (6, 26), (7, 26), (1, 33), (2, 33), (3, 33), (11, 26), (10, 28), (6, 33), (1, 39), (2, 39), (1, 41), (2, 41), (3, 41), (1, 44), (2, 44), (3, 44), (7, 41), (1, 48), (2, 48), (1, 50)]

private lemma wits0_ok : checkWitSpan 2 wits0 = true := by rfl

private lemma wits0_len : wits0.length = 50 := by rfl

private def wits1 : List (ℕ × ℕ) := [(2, 50), (3, 50), (6, 48), (1, 54), (2, 54), (3, 54), (10, 48), (11, 48), (6, 54), (7, 54), (18, 44), (1, 62), (2, 62), (3, 62), (18, 48), (13, 54), (6, 62), (7, 62), (1, 69), (2, 69), (1, 71), (2, 71), (3, 71), (6, 69), (7, 69), (6, 71), (7, 71), (10, 69), (1, 79), (2, 79), (3, 79), (33, 50), (13, 71), (6, 79), (1, 85), (2, 85), (3, 85), (10, 79), (11, 79), (6, 85), (7, 85), (39, 54), (15, 79), (10, 85), (1, 95), (2, 95), (3, 95), (28, 71), (15, 85), (6, 95)]

private lemma wits1_ok : checkWitSpan 52 wits1 = true := by rfl

private lemma wits1_len : wits1.length = 50 := by rfl

private def wits2 : List (ℕ × ℕ) := [(7, 95), (18, 85), (33, 71), (10, 95), (11, 95), (28, 79), (13, 95), (1, 108), (1, 109), (2, 109), (3, 109), (18, 95), (6, 108), (6, 109), (7, 109), (48, 69), (10, 108), (10, 109), (11, 109), (13, 108), (13, 109), (15, 108), (1, 123), (2, 123), (3, 123), (18, 109), (33, 95), (6, 123), (1, 129), (1, 130), (1, 131), (2, 131), (1, 133), (2, 133), (3, 133), (6, 131), (7, 131), (6, 133), (7, 133), (10, 131), (11, 131), (10, 133), (11, 133), (15, 130), (13, 133), (18, 129), (15, 133), (1, 148), (2, 148), (3, 148)]

private lemma wits2_ok : checkWitSpan 102 wits2 = true := by rfl

private lemma wits2_len : wits2.length = 50 := by rfl

private def wits3 : List (ℕ × ℕ) := [(44, 108), (44, 109), (6, 148), (7, 148), (26, 130), (26, 131), (10, 148), (1, 158), (2, 158), (3, 158), (33, 129), (15, 148), (6, 158), (1, 164), (2, 164), (3, 164), (10, 158), (11, 158), (6, 164), (7, 164), (39, 133), (1, 172), (1, 173), (2, 173), (3, 173), (13, 164), (6, 172), (6, 173), (7, 173), (33, 148), (10, 172), (1, 182), (2, 182), (3, 182), (13, 173), (15, 172), (6, 182), (7, 182), (18, 172), (18, 173), (10, 182), (11, 182), (71, 123), (13, 182), (48, 148), (15, 182), (26, 172), (1, 198), (2, 198), (3, 198)]

private lemma wits3_ok : checkWitSpan 152 wits3 = true := by rfl

private lemma wits3_len : wits3.length = 50 := by rfl

private def wits4 : List (ℕ × ℕ) := [(44, 158), (39, 164), (6, 198), (7, 198), (33, 173), (1, 206), (2, 206), (3, 206), (28, 182), (13, 198), (6, 206), (7, 206), (41, 173), (33, 182), (10, 206), (11, 206), (54, 164), (13, 206), (48, 172), (15, 206), (50, 172), (1, 222), (2, 222), (3, 222), (28, 198), (54, 173), (6, 222), (7, 222), (48, 182), (33, 198), (10, 222), (1, 232), (2, 232), (3, 232), (54, 182), (15, 222), (6, 232), (7, 232), (18, 222), (69, 172), (10, 232), (11, 232), (62, 182), (13, 232), (48, 198), (15, 232), (26, 222), (85, 164), (18, 232), (69, 182)]

private lemma wits4_ok : checkWitSpan 202 wits4 = true := by rfl

private lemma wits4_len : wits4.length = 50 := by rfl

private def wits5 : List (ℕ × ℕ) := [(54, 198), (71, 182), (48, 206), (33, 222), (50, 206), (85, 172), (26, 232), (95, 164), (28, 232), (39, 222), (1, 261), (2, 261), (3, 261), (33, 232), (44, 222), (6, 261), (7, 261), (71, 198), (48, 222), (10, 261), (11, 261), (41, 232), (13, 261), (69, 206), (15, 261), (71, 206), (1, 277), (2, 277), (3, 277), (1, 280), (2, 280), (3, 280), (7, 277), (79, 206), (6, 280), (1, 286), (2, 286), (3, 286), (10, 280), (11, 280), (6, 286), (7, 286), (33, 261), (15, 280), (10, 286), (1, 296), (2, 296), (3, 296), (39, 261), (15, 286)]

private lemma wits5_ok : checkWitSpan 252 wits5 = true := by rfl

private lemma wits5_len : wits5.length = 50 := by rfl

private def wits6 : List (ℕ × ℕ) := [(6, 296), (7, 296), (18, 286), (28, 277), (10, 296), (11, 296), (28, 280), (13, 296), (33, 277), (15, 296), (26, 286), (1, 312), (2, 312), (3, 312), (39, 277), (85, 232), (6, 312), (7, 312), (148, 172), (41, 280), (1, 321), (2, 321), (3, 321), (13, 312), (1, 325), (2, 325), (1, 327), (2, 327), (1, 329), (2, 329), (3, 329), (6, 327), (7, 327), (6, 329), (7, 329), (10, 327), (11, 327), (10, 329), (11, 329), (109, 232), (13, 329), (18, 325), (15, 329), (18, 327), (50, 296), (18, 329), (62, 286), (28, 321), (54, 296), (26, 325)]

private lemma wits6_ok : checkWitSpan 302 wits6 = true := by rfl

private lemma wits6_len : wits6.length = 50 := by rfl

private def wits7 : List (ℕ × ℕ) := [(130, 222), (26, 327), (1, 353), (2, 353), (3, 353), (28, 329), (33, 325), (6, 353), (7, 353), (129, 232), (33, 329), (10, 353), (11, 353), (44, 321), (13, 353), (71, 296), (15, 353), (44, 325), (41, 329), (18, 353), (95, 277), (1, 372), (1, 373), (2, 373), (3, 373), (1, 376), (2, 376), (3, 376), (7, 373), (28, 353), (6, 376), (7, 376), (11, 373), (13, 372), (10, 376), (11, 376), (15, 373), (13, 376), (18, 372), (15, 376), (39, 353), (1, 392), (2, 392), (3, 392), (69, 327), (44, 353), (6, 392), (7, 392), (28, 372), (28, 373)]

private lemma wits7_ok : checkWitSpan 352 wits7 = true := by rfl

private lemma wits7_len : wits7.length = 50 := by rfl

private def wits8 : List (ℕ × ℕ) := [(10, 392), (11, 392), (28, 376), (1, 404), (2, 404), (3, 404), (79, 329), (33, 376), (6, 404), (7, 404), (39, 373), (41, 372), (10, 404), (11, 404), (44, 372), (13, 404), (26, 392), (15, 404), (28, 392), (48, 373), (18, 404), (50, 373), (48, 376), (33, 392), (50, 376), (1, 426), (2, 426), (3, 426), (26, 404), (39, 392), (6, 426), (7, 426), (62, 372), (62, 373), (10, 426), (11, 426), (62, 376), (13, 426), (48, 392), (15, 426), (50, 392), (39, 404), (18, 426), (41, 404), (54, 392), (71, 376), (44, 404), (172, 277), (123, 327), (79, 372)]

private lemma wits8_ok : checkWitSpan 402 wits8 = true := by rfl

private lemma wits8_len : wits8.length = 50 := by rfl

private def wits9 : List (ℕ × ℕ) := [(26, 426), (173, 280), (28, 426), (79, 376), (129, 327), (85, 372), (54, 404), (33, 426), (1, 459), (2, 459), (3, 459), (71, 392), (232, 232), (6, 459), (7, 459), (41, 426), (95, 373), (10, 459), (11, 459), (79, 392), (13, 459), (69, 404), (15, 459), (71, 404), (50, 426), (18, 459), (182, 296), (158, 321), (54, 426), (108, 373), (109, 373), (79, 404), (108, 376), (26, 459), (133, 353), (28, 459), (62, 426), (1, 488), (2, 488), (3, 488), (33, 459), (164, 329), (6, 488), (7, 488), (123, 373), (71, 426), (10, 488), (11, 488), (41, 459), (13, 488)]

private lemma wits9_ok : checkWitSpan 452 wits9 = true := by rfl

private lemma wits9_len : wits9.length = 50 := by rfl

private def wits10 : List (ℕ × ℕ) := [(129, 373), (1, 502), (2, 502), (3, 502), (18, 488), (48, 459), (6, 502), (7, 502), (198, 312), (85, 426), (10, 502), (11, 502), (26, 488), (13, 502), (28, 488), (15, 502), (206, 312), (198, 321), (18, 502), (33, 488), (1, 521), (2, 521), (3, 521), (1, 524), (2, 524), (3, 524), (7, 521), (41, 488), (6, 524), (7, 524), (11, 521), (129, 404), (10, 524), (11, 524), (15, 521), (13, 524), (50, 488), (15, 524), (148, 392), (39, 502), (18, 524), (41, 502), (85, 459), (172, 373), (44, 502), (26, 521), (172, 376), (28, 521), (26, 524), (198, 353)]

private lemma wits10_ok : checkWitSpan 502 wits10 = true := by rfl

private lemma wits10_len : wits10.length = 50 := by rfl

private def wits11 : List (ℕ × ℕ) := [(28, 524), (232, 321), (33, 521), (129, 426), (54, 502), (33, 524), (182, 376), (71, 488), (39, 521), (232, 329), (41, 521), (39, 524), (62, 502), (41, 524), (280, 286), (79, 488), (44, 524), (48, 521), (198, 372), (50, 521), (48, 524), (71, 502), (50, 524), (54, 521), (172, 404), (173, 404), (54, 524), (1, 578), (2, 578), (3, 578), (123, 459), (62, 521), (1, 583), (2, 583), (3, 583), (85, 502), (10, 578), (6, 583), (7, 583), (13, 578), (71, 521), (10, 583), (11, 583), (71, 524), (13, 583), (95, 502), (15, 583), (173, 426), (79, 521), (18, 583)]

private lemma wits11_ok : checkWitSpan 552 wits11 = true := by rfl

private lemma wits11_len : wits11.length = 50 := by rfl

private def wits12 : List (ℕ × ℕ) := [(198, 404), (79, 524), (26, 578), (232, 373), (28, 578), (148, 459), (182, 426), (26, 583), (108, 502), (1, 610), (2, 610), (3, 610), (222, 392), (286, 329), (6, 610), (7, 610), (130, 488), (41, 578), (10, 610), (11, 610), (39, 583), (13, 610), (41, 583), (15, 610), (48, 578), (44, 583), (18, 610), (1, 628), (2, 628), (3, 628), (54, 578), (50, 583), (1, 633), (2, 633), (3, 633), (54, 583), (10, 628), (6, 633), (7, 633), (13, 628), (321, 321), (10, 633), (11, 633), (62, 583), (13, 633), (69, 578), (15, 633), (39, 610), (129, 521), (18, 633)]

private lemma wits12_ok : checkWitSpan 602 wits12 = true := by rfl

private lemma wits12_len : wits12.length = 50 := by rfl

private def wits13 : List (ℕ × ℕ) := [(69, 583), (129, 524), (26, 628), (131, 524), (28, 628), (79, 578), (48, 610), (26, 633), (50, 610), (28, 633), (1, 661), (2, 661), (3, 661), (1, 664), (2, 664), (3, 664), (7, 661), (41, 628), (6, 664), (7, 664), (11, 661), (95, 578), (10, 664), (11, 664), (15, 661), (13, 664), (50, 628), (15, 664), (327, 353), (48, 633), (18, 664), (1, 682), (2, 682), (3, 682), (108, 578), (26, 661), (6, 682), (7, 682), (26, 664), (108, 583), (10, 682), (11, 682), (33, 661), (13, 682), (172, 524), (15, 682), (325, 373), (71, 628), (18, 682), (123, 578)]

private lemma wits13_ok : checkWitSpan 652 wits13 = true := by rfl

private lemma wits13_len : wits13.length = 50 := by rfl

private def wits14 : List (ℕ × ℕ) := [(41, 661), (39, 664), (71, 633), (41, 664), (123, 583), (79, 628), (26, 682), (48, 661), (28, 682), (50, 661), (48, 664), (85, 628), (50, 664), (33, 682), (133, 583), (325, 392), (54, 664), (109, 610), (232, 488), (39, 682), (198, 524), (41, 682), (222, 502), (321, 404), (44, 682), (206, 521), (1, 727), (2, 727), (3, 727), (148, 583), (50, 682), (6, 727), (7, 727), (71, 664), (54, 682), (10, 727), (11, 727), (129, 610), (13, 727), (108, 633), (15, 727), (79, 664), (62, 682), (18, 727), (85, 661), (164, 583), (372, 376), (85, 664), (172, 578), (69, 682)]

private lemma wits14_ok : checkWitSpan 702 wits14 = true := by rfl

private lemma wits14_len : wits14.length = 50 := by rfl

private def wits15 : List (ℕ × ℕ) := [(376, 376), (26, 727), (1, 753), (2, 753), (3, 753), (129, 628), (130, 628), (6, 753), (7, 753), (79, 682), (129, 633), (10, 753), (11, 753), (182, 583), (13, 753), (85, 682), (15, 753), (1, 768), (2, 768), (3, 768), (108, 664), (109, 664), (6, 768), (7, 768), (148, 628), (50, 727), (10, 768), (11, 768), (321, 459), (13, 768), (172, 610), (15, 768), (123, 661), (261, 524), (18, 768), (123, 664), (286, 502), (62, 727), (108, 682), (109, 682), (39, 753), (129, 664), (26, 768), (131, 664), (28, 768), (44, 753), (71, 727), (373, 426), (172, 628), (33, 768)]

private lemma wits15_ok : checkWitSpan 752 wits15 = true := by rfl

private lemma wits15_len : wits15.length = 50 := by rfl

private def wits16 : List (ℕ × ℕ) := [(376, 426), (50, 753), (280, 524), (123, 682), (79, 727), (39, 768), (198, 610), (41, 768), (182, 628), (129, 682), (44, 768), (131, 682), (312, 502), (62, 753), (1, 815), (2, 815), (3, 815), (158, 661), (296, 524), (6, 815), (7, 815), (321, 502), (71, 753), (10, 815), (11, 815), (325, 502), (13, 815), (327, 502), (15, 815), (198, 633), (79, 753), (18, 815), (1, 833), (2, 833), (3, 833), (69, 768), (1, 837), (2, 837), (3, 837), (26, 815), (232, 610), (6, 837), (7, 837), (321, 524), (13, 833), (10, 837), (11, 837), (325, 524), (13, 837), (18, 833)]

private lemma wits16_ok : checkWitSpan 802 wits16 = true := by rfl

private lemma wits16_len : wits16.length = 50 := by rfl

private def wits17 : List (ℕ × ℕ) := [(15, 837), (85, 768), (39, 815), (18, 837), (1, 855), (2, 855), (3, 855), (26, 833), (133, 727), (6, 855), (7, 855), (26, 837), (182, 682), (10, 855), (11, 855), (206, 661), (13, 855), (54, 815), (15, 855), (261, 610), (39, 833), (18, 855), (41, 833), (148, 727), (39, 837), (44, 833), (41, 837), (296, 583), (198, 682), (26, 855), (129, 753), (28, 855), (69, 815), (48, 837), (71, 815), (50, 837), (33, 855), (261, 628), (280, 610), (54, 837), (404, 488), (232, 661), (39, 855), (62, 833), (41, 855), (129, 768), (130, 768), (44, 855), (85, 815), (133, 768)]

private lemma wits17_ok : checkWitSpan 852 wits17 = true := by rfl

private lemma wits17_len : wits17.length = 50 := by rfl

private def wits18 : List (ℕ × ℕ) := [(69, 833), (48, 855), (71, 833), (50, 855), (69, 837), (329, 578), (71, 837), (54, 855), (95, 815), (158, 753), (79, 833), (280, 633), (232, 682), (1, 914), (2, 914), (3, 914), (85, 833), (286, 633), (1, 919), (2, 919), (3, 919), (108, 815), (1, 923), (1, 924), (2, 924), (3, 924), (95, 833), (6, 923), (6, 924), (7, 924), (13, 919), (10, 923), (10, 924), (11, 924), (13, 923), (1, 936), (1, 937), (2, 937), (3, 937), (18, 923), (6, 936), (6, 937), (7, 937), (26, 919), (10, 936), (10, 937), (11, 937), (13, 936), (13, 937), (15, 936)]

private lemma wits18_ok : checkWitSpan 902 wits18 = true := by rfl

private lemma wits18_len : wits18.length = 50 := by rfl

private def wits19 : List (ℕ × ℕ) := [(15, 937), (1, 952), (2, 952), (3, 952), (33, 923), (33, 924), (6, 952), (7, 952), (41, 919), (459, 502), (10, 952), (11, 952), (28, 936), (13, 952), (129, 837), (15, 952), (44, 924), (33, 936), (18, 952), (1, 970), (2, 970), (3, 970), (50, 924), (39, 936), (6, 970), (7, 970), (26, 952), (164, 815), (10, 970), (11, 970), (321, 661), (13, 970), (48, 936), (15, 970), (50, 936), (50, 937), (18, 970), (325, 664), (54, 936), (39, 952), (69, 923), (41, 952), (71, 923), (71, 924), (26, 970), (164, 833), (28, 970), (62, 937), (48, 952), (164, 837)]

private lemma wits19_ok : checkWitSpan 952 wits19 = true := by rfl

private lemma wits19_len : wits19.length = 50 := by rfl

private def wits20 : List (ℕ × ℕ) := [(50, 952), (33, 970), (85, 919), (69, 936), (54, 952), (71, 936), (71, 937), (39, 970), (173, 837), (41, 970), (488, 524), (158, 855), (44, 970), (79, 936), (79, 937), (353, 664), (48, 970), (95, 924), (1, 1019), (2, 1019), (3, 1019), (71, 952), (1, 1023), (2, 1023), (3, 1023), (108, 919), (109, 919), (6, 1023), (7, 1023), (79, 952), (13, 1019), (10, 1023), (11, 1023), (1, 1034), (2, 1034), (3, 1034), (15, 1023), (1, 1038), (2, 1038), (3, 1038), (123, 919), (129, 914), (6, 1038), (7, 1038), (109, 937), (13, 1034), (10, 1038), (11, 1038), (131, 919), (13, 1038)]

private lemma wits20_ok : checkWitSpan 1002 wits20 = true := by rfl

private lemma wits20_len : wits20.length = 50 := by rfl

private def wits21 : List (ℕ × ℕ) := [(18, 1034), (15, 1038), (130, 924), (85, 970), (18, 1038), (133, 924), (39, 1019), (123, 936), (26, 1034), (109, 952), (28, 1034), (44, 1019), (1, 1063), (2, 1063), (3, 1063), (33, 1034), (131, 937), (6, 1063), (7, 1063), (33, 1038), (148, 924), (10, 1063), (11, 1063), (41, 1034), (13, 1063), (39, 1038), (15, 1063), (41, 1038), (312, 768), (18, 1063), (44, 1038), (131, 952), (50, 1034), (62, 1023), (48, 1038), (164, 923), (50, 1038), (26, 1063), (71, 1019), (28, 1063), (54, 1038), (123, 970), (71, 1023), (158, 937), (33, 1063), (173, 924), (79, 1019), (129, 970), (62, 1038), (131, 970)]

private lemma wits21_ok : checkWitSpan 1052 wits21 = true := by rfl

private lemma wits21_len : wits21.length = 50 := by rfl

private def wits22 : List (ℕ × ℕ) := [(39, 1063), (69, 1034), (41, 1063), (71, 1034), (182, 924), (44, 1063), (85, 1023), (71, 1038), (1, 1109), (2, 1109), (3, 1109), (1, 1112), (2, 1112), (3, 1112), (7, 1109), (54, 1063), (6, 1112), (7, 1112), (11, 1109), (198, 923), (10, 1112), (11, 1112), (15, 1109), (1, 1124), (2, 1124), (3, 1124), (109, 1019), (95, 1034), (6, 1124), (7, 1124), (69, 1063), (95, 1038), (10, 1124), (11, 1124), (222, 914), (13, 1124), (26, 1112), (15, 1124), (28, 1112), (222, 919), (18, 1124), (109, 1034), (329, 815), (33, 1112), (1, 1145), (2, 1145), (3, 1145), (130, 1019), (26, 1124), (6, 1145)]

private lemma wits22_ok : checkWitSpan 1102 wits22 = true := by rfl

private lemma wits22_len : wits22.length = 50 := by rfl

private def wits23 : List (ℕ × ℕ) := [(7, 1145), (41, 1112), (131, 1023), (10, 1145), (11, 1145), (33, 1124), (13, 1145), (50, 1109), (15, 1145), (123, 1038), (50, 1112), (18, 1145), (130, 1034), (41, 1124), (54, 1112), (129, 1038), (44, 1124), (131, 1038), (488, 682), (26, 1145), (48, 1124), (28, 1145), (50, 1124), (261, 914), (1, 1175), (2, 1175), (3, 1175), (426, 753), (71, 1109), (6, 1175), (7, 1175), (71, 1112), (39, 1145), (10, 1175), (11, 1175), (164, 1023), (13, 1175), (44, 1145), (1, 1189), (2, 1189), (3, 1189), (18, 1175), (85, 1109), (6, 1189), (7, 1189), (85, 1112), (164, 1034), (1, 1198), (2, 1198), (3, 1198)]

private lemma wits23_ok : checkWitSpan 1152 wits23 = true := by rfl

private lemma wits23_len : wits23.length = 50 := by rfl

private def wits24 : List (ℕ × ℕ) := [(13, 1189), (28, 1175), (6, 1198), (7, 1198), (172, 1034), (18, 1189), (10, 1198), (11, 1198), (172, 1038), (13, 1198), (459, 753), (15, 1198), (39, 1175), (26, 1189), (18, 1198), (28, 1189), (109, 1109), (44, 1175), (1, 1219), (1, 1220), (2, 1220), (3, 1220), (1, 1223), (2, 1223), (3, 1223), (7, 1220), (39, 1189), (6, 1223), (7, 1223), (11, 1220), (13, 1219), (10, 1223), (11, 1223), (15, 1220), (13, 1223), (18, 1219), (15, 1223), (41, 1198), (95, 1145), (18, 1223), (44, 1198), (54, 1189), (69, 1175), (26, 1219), (26, 1220), (1, 1246), (2, 1246), (3, 1246), (280, 970), (28, 1223)]

private lemma wits24_ok : checkWitSpan 1202 wits24 = true := by rfl

private lemma wits24_len : wits24.length = 50 := by rfl

private def wits25 : List (ℕ × ℕ) := [(6, 1246), (7, 1246), (79, 1175), (131, 1124), (10, 1246), (11, 1246), (39, 1219), (13, 1246), (41, 1219), (15, 1246), (39, 1223), (1, 1262), (2, 1262), (3, 1262), (232, 1034), (44, 1223), (6, 1262), (7, 1262), (50, 1220), (48, 1223), (10, 1262), (11, 1262), (28, 1246), (13, 1262), (131, 1145), (15, 1262), (133, 1145), (33, 1246), (18, 1262), (62, 1219), (1, 1281), (2, 1281), (1, 1283), (2, 1283), (3, 1283), (6, 1281), (7, 1281), (6, 1283), (7, 1283), (10, 1281), (1, 1291), (2, 1291), (3, 1291), (33, 1262), (13, 1283), (6, 1291), (7, 1291), (18, 1281), (54, 1246), (10, 1291)]

private lemma wits25_ok : checkWitSpan 1252 wits25 = true := by rfl

private lemma wits25_len : wits25.length = 50 := by rfl

private def wits26 : List (ℕ × ℕ) := [(11, 1291), (41, 1262), (13, 1291), (85, 1220), (15, 1291), (26, 1281), (62, 1246), (18, 1291), (48, 1262), (28, 1283), (50, 1262), (376, 937), (33, 1281), (69, 1246), (33, 1283), (26, 1291), (95, 1223), (28, 1291), (39, 1281), (123, 1198), (39, 1283), (1, 1322), (2, 1322), (3, 1322), (1, 1325), (2, 1325), (3, 1325), (7, 1322), (39, 1291), (6, 1325), (7, 1325), (11, 1322), (222, 1112), (10, 1325), (11, 1325), (15, 1322), (1, 1337), (2, 1337), (3, 1337), (50, 1291), (1, 1341), (2, 1341), (3, 1341), (54, 1291), (123, 1223), (6, 1341), (7, 1341), (129, 1220), (13, 1337), (1, 1350)]

private lemma wits26_ok : checkWitSpan 1302 wits26 = true := by rfl

private lemma wits26_len : wits26.length = 50 := by rfl

private def wits27 : List (ℕ × ℕ) := [(2, 1350), (3, 1350), (1, 1353), (2, 1353), (3, 1353), (7, 1350), (33, 1325), (6, 1353), (1, 1359), (2, 1359), (3, 1359), (10, 1353), (11, 1353), (1, 1364), (2, 1364), (1, 1366), (2, 1366), (3, 1366), (6, 1364), (7, 1364), (6, 1366), (7, 1366), (1, 1373), (2, 1373), (3, 1373), (11, 1366), (28, 1350), (6, 1373), (7, 1373), (15, 1366), (18, 1364), (10, 1373), (11, 1373), (26, 1359), (13, 1373), (28, 1359), (15, 1373), (39, 1350), (26, 1364), (18, 1373), (26, 1366), (71, 1322), (28, 1366), (54, 1341), (71, 1325), (33, 1364), (39, 1359), (26, 1373), (41, 1359), (28, 1373)]

private lemma wits27_ok : checkWitSpan 1352 wits27 = true := by rfl

private lemma wits27_len : wits27.length = 50 := by rfl

private def wits28 : List (ℕ × ℕ) := [(1, 1401), (2, 1401), (3, 1401), (39, 1366), (33, 1373), (6, 1401), (7, 1401), (50, 1359), (44, 1366), (10, 1401), (11, 1401), (54, 1359), (13, 1401), (62, 1353), (15, 1401), (44, 1373), (54, 1364), (18, 1401), (54, 1366), (48, 1373), (69, 1353), (50, 1373), (1, 1423), (2, 1423), (3, 1423), (26, 1401), (62, 1366), (6, 1423), (1, 1429), (2, 1429), (3, 1429), (10, 1423), (11, 1423), (6, 1429), (7, 1429), (71, 1366), (15, 1423), (1, 1438), (2, 1438), (1, 1440), (2, 1440), (3, 1440), (6, 1438), (7, 1438), (6, 1440), (1, 1446), (2, 1446), (3, 1446), (10, 1440), (11, 1440)]

private lemma wits28_ok : checkWitSpan 1402 wits28 = true := by rfl

private lemma wits28_len : wits28.length = 50 := by rfl

private def wits29 : List (ℕ × ℕ) := [(6, 1446), (7, 1446), (1, 1453), (2, 1453), (3, 1453), (11, 1446), (1, 1457), (1, 1458), (1, 1459), (2, 1459), (3, 1459), (6, 1457), (6, 1458), (6, 1459), (7, 1459), (10, 1457), (10, 1458), (10, 1459), (11, 1459), (13, 1458), (1, 1471), (1, 1472), (2, 1472), (3, 1472), (18, 1458), (6, 1471), (6, 1472), (1, 1478), (2, 1478), (3, 1478), (10, 1472), (11, 1472), (6, 1478), (1, 1484), (1, 1485), (2, 1485), (3, 1485), (11, 1478), (6, 1484), (6, 1485), (7, 1485), (1, 1492), (2, 1492), (1, 1494), (1, 1495), (2, 1495), (1, 1497), (2, 1497), (3, 1497), (1, 1500)]

private lemma wits29_ok : checkWitSpan 1452 wits29 = true := by rfl

private lemma wits29_len : wits29.length = 50 := by rfl

private def wits30 : List (ℕ × ℕ) := [(1, 1501), (1, 1502), (2, 1502), (3, 1502), (6, 1500), (6, 1501), (6, 1502), (7, 1502), (10, 1500), (10, 1501), (10, 1502), (11, 1502), (13, 1501), (13, 1502), (15, 1501), (15, 1502), (18, 1500), (1, 1518), (2, 1518), (3, 1518), (28, 1494), (26, 1497), (6, 1518), (7, 1518), (26, 1500), (26, 1501), (10, 1518), (11, 1518), (28, 1502), (13, 1518), (48, 1484), (15, 1518), (33, 1501), (33, 1502), (18, 1518), (79, 1458), (1, 1537), (2, 1537), (3, 1537), (39, 1502), (41, 1501), (6, 1537), (7, 1537), (44, 1501), (28, 1518), (10, 1537), (11, 1537), (48, 1501), (13, 1537), (33, 1518)]

private lemma wits30_ok : checkWitSpan 1502 wits30 = true := by rfl

private lemma wits30_len : wits30.length = 50 := by rfl

private def wits31 : List (ℕ × ℕ) := [(15, 1537), (69, 1484), (54, 1500), (18, 1537), (54, 1502), (39, 1518), (129, 1429), (41, 1518), (131, 1429), (69, 1492), (44, 1518), (26, 1537), (62, 1502), (28, 1537), (48, 1518), (95, 1472), (50, 1518), (69, 1500), (33, 1537), (69, 1502), (54, 1518), (71, 1502), (79, 1495), (129, 1446), (39, 1537), (85, 1492), (41, 1537), (79, 1500), (62, 1518), (44, 1537), (85, 1497), (130, 1453), (131, 1453), (48, 1537), (85, 1501), (50, 1537), (129, 1459), (71, 1518), (95, 1495), (54, 1537), (95, 1497), (108, 1485), (109, 1485), (95, 1500), (95, 1501), (79, 1518), (158, 1440), (62, 1537), (108, 1492), (109, 1492)]

private lemma wits31_ok : checkWitSpan 1552 wits31 = true := by rfl

private lemma wits31_len : wits31.length = 50 := by rfl

private def wits32 : List (ℕ × ℕ) := [(108, 1494), (1, 1602), (2, 1602), (3, 1602), (69, 1537), (123, 1484), (6, 1602), (7, 1602), (108, 1502), (109, 1502), (10, 1602), (11, 1602), (129, 1485), (13, 1602), (79, 1537), (15, 1602), (123, 1495), (148, 1471), (18, 1602), (129, 1492), (85, 1537), (123, 1500), (123, 1501), (123, 1502), (108, 1518), (109, 1518), (26, 1602), (129, 1500), (28, 1602), (129, 1502), (95, 1537), (131, 1502), (133, 1501), (33, 1602), (158, 1478), (296, 1341), (198, 1440), (182, 1457), (148, 1492), (39, 1602), (148, 1494), (41, 1602), (172, 1472), (108, 1537), (44, 1602), (129, 1518), (130, 1518), (131, 1518), (48, 1602), (133, 1518)]

private lemma wits32_ok : checkWitSpan 1602 wits32 = true := by rfl

private lemma wits32_len : wits32.length = 50 := by rfl

private def wits33 : List (ℕ × ℕ) := [(50, 1602), (158, 1495), (182, 1472), (158, 1497), (54, 1602), (172, 1485), (158, 1500), (158, 1501), (123, 1537), (164, 1497), (222, 1440), (206, 1457), (62, 1602), (164, 1501), (129, 1537), (130, 1537), (131, 1537), (172, 1497), (133, 1537), (69, 1602), (172, 1500), (71, 1602), (172, 1502), (173, 1502), (158, 1518), (182, 1495), (206, 1472), (182, 1497), (222, 1458), (79, 1602), (164, 1518), (182, 1501), (182, 1502), (148, 1537), (327, 1359), (85, 1602), (329, 1359), (232, 1457), (172, 1518), (173, 1518), (198, 1494), (198, 1495), (222, 1472), (158, 1537), (521, 1175), (95, 1602), (198, 1500), (198, 1501), (182, 1518), (164, 1537)]

private lemma wits33_ok : checkWitSpan 1652 wits33 = true := by rfl

private lemma wits33_len : wits33.length = 50 := by rfl

private def wits34 : List (ℕ × ℕ) := [(329, 1373), (206, 1497), (232, 1472), (459, 1246), (206, 1500), (206, 1501), (206, 1502), (172, 1537), (108, 1602), (109, 1602), (353, 1359), (312, 1401), (222, 1492), (277, 1438), (198, 1518), (222, 1495), (261, 1457), (182, 1537), (261, 1459), (459, 1262), (222, 1500), (222, 1501), (206, 1518), (123, 1602), (232, 1494), (232, 1495), (327, 1401), (232, 1497), (277, 1453), (129, 1602), (130, 1602), (131, 1602), (232, 1502), (133, 1602), (277, 1459), (280, 1457), (280, 1458), (261, 1478), (222, 1518), (312, 1429), (296, 1446), (206, 1537), (286, 1458), (261, 1484), (261, 1485), (524, 1223), (277, 1471), (277, 1472), (148, 1602), (280, 1471)]

private lemma wits34_ok : checkWitSpan 1702 wits34 = true := by rfl

private lemma wits34_len : wits34.length = 50 := by rfl

private def wits35 : List (ℕ × ℕ) := [(280, 1472), (261, 1492), (296, 1458), (261, 1494), (261, 1495), (286, 1471), (261, 1497), (222, 1537), (158, 1602), (261, 1500), (261, 1501), (261, 1502), (280, 1484), (280, 1485), (164, 1602), (296, 1471), (296, 1472), (232, 1537), (286, 1484), (277, 1494), (277, 1495), (327, 1446), (172, 1602), (173, 1602), (353, 1423), (277, 1500), (277, 1501), (261, 1518), (280, 1500), (280, 1501), (280, 1502), (286, 1497), (182, 1602), (327, 1458), (286, 1500), (286, 1501), (286, 1502), (837, 952), (296, 1494), (296, 1495), (321, 1471), (296, 1497), (682, 1112), (277, 1518), (296, 1500), (296, 1501), (261, 1537), (321, 1478), (198, 1602), (329, 1472)]

private lemma wits35_ok : checkWitSpan 1752 wits35 = true := by rfl

private lemma wits35_len : wits35.length = 50 := by rfl

private def wits36 : List (ℕ × ℕ) := [(373, 1429), (325, 1478), (286, 1518), (321, 1484), (312, 1494), (312, 1495), (206, 1602), (312, 1497), (325, 1485), (327, 1484), (312, 1500), (312, 1501), (277, 1537), (321, 1494), (321, 1495), (280, 1537), (321, 1497), (325, 1494), (325, 1495), (321, 1500), (321, 1501), (286, 1537), (222, 1602), (325, 1500), (325, 1501), (325, 1502), (327, 1501), (327, 1502), (312, 1518), (329, 1502), (373, 1459), (296, 1537), (232, 1602), (376, 1459), (1, 1835), (2, 1835), (3, 1835), (321, 1518), (578, 1262), (6, 1835), (7, 1835), (325, 1518), (372, 1472), (10, 1835), (11, 1835), (329, 1518), (13, 1835), (312, 1537), (15, 1835), (373, 1478)]

private lemma wits36_ok : checkWitSpan 1802 wits36 = true := by rfl

private lemma wits36_len : wits36.length = 50 := by rfl

private def wits37 : List (ℕ × ℕ) := [(488, 1364), (18, 1835), (353, 1501), (353, 1502), (372, 1484), (372, 1485), (321, 1537), (578, 1281), (376, 1484), (26, 1835), (325, 1537), (28, 1835), (327, 1537), (373, 1492), (329, 1537), (372, 1495), (33, 1835), (372, 1497), (373, 1497), (353, 1518), (372, 1500), (372, 1501), (39, 1835), (373, 1502), (41, 1835), (376, 1501), (376, 1502), (44, 1835), (521, 1359), (661, 1220), (280, 1602), (48, 1835), (392, 1492), (50, 1835), (392, 1494), (392, 1495), (286, 1602), (54, 1835), (353, 1537), (373, 1518), (392, 1500), (392, 1501), (376, 1518), (633, 1262), (404, 1492), (62, 1835), (296, 1602), (404, 1495), (578, 1322), (404, 1497)]

private lemma wits37_ok : checkWitSpan 1852 wits37 = true := by rfl

private lemma wits37_len : wits37.length = 50 := by rfl

private def wits38 : List (ℕ × ℕ) := [(682, 1220), (502, 1401), (69, 1835), (404, 1501), (71, 1835), (661, 1246), (583, 1325), (372, 1537), (373, 1537), (426, 1485), (459, 1453), (376, 1537), (79, 1835), (578, 1337), (459, 1457), (459, 1458), (426, 1492), (578, 1341), (85, 1835), (426, 1495), (404, 1518), (321, 1602), (583, 1341), (502, 1423), (426, 1500), (325, 1602), (426, 1502), (327, 1602), (95, 1835), (329, 1602), (610, 1322), (583, 1350), (488, 1446), (610, 1325), (583, 1353), (459, 1478), (919, 1019), (815, 1124), (502, 1438), (404, 1537), (502, 1440), (108, 1835), (109, 1835), (488, 1457), (488, 1458), (488, 1459), (502, 1446), (583, 1366), (521, 1429), (459, 1492)]

private lemma wits38_ok : checkWitSpan 1902 wits38 = true := by rfl

private lemma wits38_len : wits38.length = 50 := by rfl

private def wits39 : List (ℕ × ℕ) := [(661, 1291), (459, 1494), (459, 1495), (353, 1602), (459, 1497), (768, 1189), (123, 1835), (459, 1500), (459, 1501), (459, 1502), (524, 1438), (426, 1537), (129, 1835), (130, 1835), (131, 1835), (521, 1446), (133, 1835), (610, 1359), (524, 1446), (937, 1034), (488, 1484), (488, 1485), (372, 1602), (373, 1602), (610, 1366), (459, 1518), (376, 1602), (521, 1458), (488, 1492), (524, 1457), (488, 1494), (148, 1835), (583, 1401), (488, 1497), (502, 1484), (502, 1485), (488, 1500), (488, 1501), (488, 1502), (768, 1223), (521, 1471), (158, 1835), (392, 1602), (524, 1471), (459, 1537), (502, 1495), (661, 1337), (164, 1835), (855, 1145), (578, 1423)]

private lemma wits39_ok : checkWitSpan 1952 wits39 = true := by rfl

private lemma wits39_len : wits39.length = 50 := by rfl

private def wits40 : List (ℕ × ℕ) := [(502, 1500), (502, 1501), (502, 1502), (521, 1484), (404, 1602), (172, 1835), (173, 1835), (524, 1485), (727, 1283), (610, 1401), (583, 1429), (521, 1492), (661, 1353), (521, 1494), (521, 1495), (182, 1835), (521, 1497), (524, 1495), (502, 1518), (521, 1500), (521, 1501), (521, 1502), (524, 1500), (488, 1537), (524, 1502), (661, 1366), (426, 1602), (583, 1446), (664, 1366), (578, 1453), (682, 1350), (198, 1835), (633, 1401), (578, 1457), (578, 1458), (578, 1459), (815, 1223), (502, 1537), (583, 1457), (206, 1835), (524, 1518), (919, 1124), (753, 1291), (936, 1109), (682, 1364), (923, 1124), (610, 1438), (578, 1471), (578, 1472), (628, 1423)]

private lemma wits40_ok : checkWitSpan 2002 wits40 = true := by rfl

private lemma wits40_len : wits40.length = 50 := by rfl

private def wits41 : List (ℕ × ℕ) := [(727, 1325), (833, 1220), (583, 1471), (583, 1472), (578, 1478), (222, 1835), (521, 1537), (768, 1291), (837, 1223), (459, 1602), (578, 1484), (578, 1485), (727, 1337), (664, 1401), (628, 1438), (232, 1835), (583, 1485), (610, 1459), (578, 1492), (633, 1438), (578, 1494), (578, 1495), (628, 1446), (578, 1497), (952, 1124), (583, 1494), (578, 1500), (578, 1501), (578, 1502), (610, 1471), (610, 1472), (583, 1500), (583, 1501), (583, 1502), (628, 1458), (628, 1459), (610, 1478), (914, 1175), (488, 1602), (633, 1458), (633, 1459), (664, 1429), (610, 1484), (610, 1485), (261, 1835), (952, 1145), (815, 1283), (628, 1471), (628, 1472), (583, 1518)]

private lemma wits41_ok : checkWitSpan 2052 wits41 = true := by rfl

private lemma wits41_len : wits41.length = 50 := by rfl

private def wits42 : List (ℕ × ℕ) := [(610, 1492), (753, 1350), (502, 1602), (610, 1495), (628, 1478), (610, 1497), (919, 1189), (768, 1341), (610, 1500), (610, 1501), (277, 1835), (628, 1485), (661, 1453), (280, 1835), (833, 1283), (633, 1484), (633, 1485), (661, 1458), (583, 1537), (286, 1835), (628, 1494), (521, 1602), (833, 1291), (628, 1497), (524, 1602), (633, 1494), (610, 1518), (628, 1501), (628, 1502), (296, 1835), (661, 1471), (633, 1500), (633, 1501), (633, 1502), (664, 1472), (815, 1322), (855, 1283), (661, 1478), (682, 1458), (682, 1459), (664, 1478), (923, 1220), (924, 1220), (661, 1484), (628, 1518), (312, 1835), (664, 1484), (664, 1485), (727, 1423), (633, 1518)]

private lemma wits42_ok : checkWitSpan 2102 wits42 = true := by rfl

private lemma wits42_len : wits42.length = 50 := by rfl

private def wits43 : List (ℕ × ℕ) := [(815, 1337), (661, 1492), (682, 1472), (661, 1494), (321, 1835), (937, 1220), (661, 1497), (664, 1495), (325, 1835), (661, 1500), (327, 1835), (661, 1502), (329, 1835), (628, 1537), (664, 1502), (682, 1485), (815, 1353), (768, 1401), (633, 1537), (952, 1219), (952, 1220), (727, 1446), (682, 1492), (952, 1223), (682, 1494), (682, 1495), (837, 1341), (661, 1518), (578, 1602), (815, 1366), (664, 1518), (682, 1501), (682, 1502), (583, 1602), (727, 1459), (837, 1350), (353, 1835), (970, 1219), (837, 1353), (753, 1438), (833, 1359), (753, 1440), (1019, 1175), (914, 1281), (837, 1359), (768, 1429), (661, 1537), (727, 1472), (682, 1518), (664, 1537)]

private lemma wits43_ok : checkWitSpan 2152 wits43 = true := by rfl

private lemma wits43_len : wits43.length = 50 := by rfl

private def wits44 : List (ℕ × ℕ) := [(919, 1283), (837, 1366), (923, 1281), (727, 1478), (753, 1453), (372, 1835), (373, 1835), (1034, 1175), (753, 1457), (376, 1835), (610, 1602), (1038, 1175), (768, 1446), (924, 1291), (815, 1401), (936, 1281), (937, 1281), (682, 1537), (937, 1283), (727, 1494), (727, 1495), (1034, 1189), (727, 1497), (753, 1472), (768, 1458), (392, 1835), (727, 1501), (727, 1502), (628, 1602), (753, 1478), (970, 1262), (952, 1281), (833, 1401), (633, 1602), (914, 1322), (753, 1484), (753, 1485), (404, 1835), (768, 1472), (919, 1322), (1019, 1223), (952, 1291), (815, 1429), (727, 1518), (768, 1478), (753, 1494), (753, 1495), (924, 1325), (753, 1497), (914, 1337)]

private lemma wits44_ok : checkWitSpan 2202 wits44 = true := by rfl

private lemma wits44_len : wits44.length = 50 := by rfl

private def wits45 : List (ℕ × ℕ) := [(768, 1484), (753, 1500), (753, 1501), (753, 1502), (833, 1423), (1034, 1223), (936, 1322), (937, 1322), (768, 1492), (426, 1835), (768, 1494), (661, 1602), (727, 1537), (768, 1497), (664, 1602), (914, 1353), (768, 1500), (768, 1501), (768, 1502), (753, 1518), (815, 1457), (815, 1458), (815, 1459), (837, 1438), (923, 1353), (837, 1440), (855, 1423), (833, 1446), (1, 2279), (2, 2279), (3, 2279), (837, 1446), (682, 1602), (6, 2279), (7, 2279), (815, 1472), (924, 1364), (10, 2279), (11, 2279), (833, 1458), (13, 2279), (815, 1478), (15, 2279), (837, 1458), (837, 1459), (18, 2279), (1109, 1189), (815, 1484), (815, 1485), (855, 1446)]

private lemma wits45_ok : checkWitSpan 2252 wits45 = true := by rfl

private lemma wits45_len : wits45.length = 50 := by rfl

private def wits46 : List (ℕ × ℕ) := [(936, 1366), (937, 1366), (833, 1471), (26, 2279), (1023, 1283), (28, 2279), (837, 1471), (815, 1494), (815, 1495), (833, 1478), (33, 2279), (855, 1458), (855, 1459), (815, 1500), (815, 1501), (815, 1502), (39, 2279), (1038, 1281), (41, 2279), (837, 1484), (837, 1485), (44, 2279), (923, 1401), (833, 1492), (855, 1471), (48, 2279), (833, 1495), (50, 2279), (833, 1497), (837, 1494), (837, 1495), (54, 2279), (833, 1501), (833, 1502), (970, 1366), (502, 1835), (837, 1501), (837, 1502), (855, 1485), (62, 2279), (919, 1423), (914, 1429), (1019, 1325), (1023, 1322), (923, 1423), (855, 1492), (69, 2279), (855, 1494), (71, 2279), (833, 1518)]

private lemma wits46_ok : checkWitSpan 2302 wits46 = true := by rfl

private lemma wits46_len : wits46.length = 50 := by rfl

private def wits47 : List (ℕ × ℕ) := [(815, 1537), (924, 1429), (914, 1440), (753, 1602), (521, 1835), (855, 1502), (79, 2279), (524, 1835), (914, 1446), (923, 1438), (924, 1438), (923, 1440), (85, 2279), (919, 1446), (937, 1429), (914, 1453), (1145, 1223), (923, 1446), (768, 1602), (914, 1457), (914, 1458), (855, 1518), (95, 2279), (937, 1438), (919, 1457), (919, 1458), (919, 1459), (1038, 1341), (923, 1457), (923, 1458), (923, 1459), (924, 1459), (1034, 1350), (914, 1471), (914, 1472), (108, 2279), (109, 2279), (936, 1453), (919, 1471), (919, 1472), (855, 1537), (936, 1457), (923, 1471), (923, 1472), (924, 1472), (919, 1478), (914, 1484), (914, 1485), (1034, 1366), (923, 1478)]

private lemma wits47_ok : checkWitSpan 2352 wits47 = true := by rfl

private lemma wits47_len : wits47.length = 50 := by rfl

private def wits48 : List (ℕ × ℕ) := [(123, 2279), (919, 1484), (919, 1485), (952, 1453), (914, 1492), (923, 1484), (129, 2279), (130, 2279), (131, 2279), (914, 1497), (133, 2279), (578, 1835), (914, 1500), (914, 1501), (914, 1502), (815, 1602), (583, 1835), (919, 1500), (919, 1501), (919, 1502), (937, 1485), (923, 1500), (923, 1501), (923, 1502), (924, 1502), (148, 2279), (936, 1492), (937, 1492), (936, 1494), (936, 1495), (914, 1518), (936, 1497), (937, 1497), (833, 1602), (936, 1500), (158, 2279), (936, 1502), (837, 1602), (1220, 1220), (923, 1518), (924, 1518), (164, 2279), (952, 1492), (610, 1835), (952, 1494), (952, 1495), (970, 1478), (952, 1497), (1109, 1341), (172, 2279)]

private lemma wits48_ok : checkWitSpan 2402 wits48 = true := by rfl

private lemma wits48_len : wits48.length = 50 := by rfl

private def wits49 : List (ℕ × ℕ) := [(173, 2279), (952, 1501), (936, 1518), (937, 1518), (919, 1537), (855, 1602), (1175, 1283), (1019, 1440), (923, 1537), (182, 2279), (970, 1492), (628, 1835), (970, 1494), (970, 1495), (1175, 1291), (970, 1497), (633, 1835), (1023, 1446), (952, 1518), (970, 1501), (970, 1502), (936, 1537), (937, 1537), (1109, 1366), (1019, 1457), (198, 2279), (1019, 1459), (1198, 1281), (1023, 1457), (1023, 1458), (1023, 1459), (1124, 1359), (1038, 1446), (206, 2279), (1063, 1423), (1034, 1453), (970, 1518), (952, 1537), (1019, 1471), (1019, 1472), (1034, 1458), (1034, 1459), (1023, 1471), (1023, 1472), (661, 1835), (1019, 1478), (1145, 1353), (664, 1835), (1175, 1325), (222, 2279)]

private lemma wits49_ok : checkWitSpan 2452 wits49 = true := by rfl

private lemma wits49_len : wits49.length = 50 := by rfl

private def wits50 : List (ℕ × ℕ) := [(1219, 1283), (1019, 1484), (1019, 1485), (1034, 1471), (1034, 1472), (970, 1537), (1023, 1485), (1038, 1471), (1038, 1472), (232, 2279), (1034, 1478), (1019, 1494), (1019, 1495), (1023, 1492), (914, 1602), (682, 1835), (1023, 1495), (1019, 1500), (1019, 1501), (919, 1602), (1038, 1484), (1023, 1500), (1023, 1501), (923, 1602), (924, 1602), (1246, 1281), (1034, 1494), (1034, 1495), (1038, 1492), (1034, 1497), (1038, 1494), (1038, 1495), (1034, 1500), (1034, 1501), (1034, 1502), (1019, 1518), (936, 1602), (937, 1602), (261, 2279), (1023, 1518), (1189, 1353), (1262, 1281), (1219, 1325), (1220, 1325), (1145, 1401), (1063, 1484), (1063, 1485), (1109, 1440), (1112, 1438), (1198, 1353)]

private lemma wits50_ok : checkWitSpan 2502 wits50 = true := by rfl

private lemma wits50_len : wits50.length = 50 := by rfl

private def wits51 : List (ℕ × ℕ) := [(1034, 1518), (1124, 1429), (952, 1602), (1063, 1492), (277, 2279), (1063, 1494), (1063, 1495), (280, 2279), (1023, 1537), (1220, 1341), (727, 1835), (1063, 1500), (1063, 1501), (286, 2279), (1109, 1457), (1109, 1458), (1109, 1459), (1112, 1457), (1112, 1458), (1034, 1537), (970, 1602), (1220, 1353), (1145, 1429), (296, 2279), (1175, 1401), (1124, 1453), (1219, 1359), (1220, 1359), (1109, 1471), (1063, 1518), (1124, 1458), (1112, 1471), (1112, 1472), (1145, 1440), (1220, 1366), (1109, 1478), (753, 1835), (1223, 1366), (1112, 1478), (312, 2279), (1219, 1373), (1109, 1484), (1109, 1485), (1124, 1471), (1112, 1484), (1112, 1485), (1145, 1453), (1198, 1401), (321, 2279), (1109, 1492)]

private lemma wits51_ok : checkWitSpan 2552 wits51 = true := by rfl

private lemma wits51_len : wits51.length = 50 := by rfl

private def wits52 : List (ℕ × ℕ) := [(1124, 1478), (768, 1835), (325, 2279), (1246, 1359), (327, 2279), (1112, 1495), (329, 2279), (1109, 1500), (1109, 1501), (1109, 1502), (1112, 1500), (1112, 1501), (1112, 1502), (1175, 1440), (1124, 1492), (1145, 1472), (1124, 1494), (1124, 1495), (1219, 1401), (1019, 1602), (1281, 1341), (1145, 1478), (1124, 1500), (1023, 1602), (1124, 1502), (1109, 1518), (1175, 1453), (1145, 1484), (1112, 1518), (1281, 1350), (353, 2279), (1175, 1458), (1175, 1459), (1189, 1446), (1034, 1602), (1145, 1492), (1198, 1440), (1145, 1494), (1038, 1602), (1291, 1350), (1124, 1518), (1220, 1423), (1198, 1446), (1145, 1500), (1109, 1537), (1145, 1502), (1189, 1459), (1112, 1537), (815, 1835), (372, 2279)]

private lemma wits52_ok : checkWitSpan 2602 wits52 = true := by rfl

private lemma wits52_len : wits52.length = 50 := by rfl

private def wits53 : List (ℕ × ℕ) := [(373, 2279), (1175, 1478), (1281, 1373), (376, 2279), (1198, 1458), (1198, 1459), (1220, 1438), (1175, 1484), (1175, 1485), (1124, 1537), (1325, 1337), (1145, 1518), (1291, 1373), (1063, 1602), (1220, 1446), (1175, 1492), (833, 1835), (1175, 1494), (1175, 1495), (392, 2279), (837, 1835), (1189, 1484), (1189, 1485), (1175, 1500), (1175, 1501), (1175, 1502), (1219, 1459), (1220, 1459), (1223, 1457), (1189, 1492), (1145, 1537), (404, 2279), (1189, 1495), (1262, 1423), (1189, 1497), (1337, 1350), (1322, 1366), (1189, 1500), (855, 1835), (1189, 1502), (1198, 1494), (1175, 1518), (1223, 1471), (1198, 1497), (1337, 1359), (1219, 1478), (1198, 1500), (1198, 1501), (1198, 1502), (1223, 1478)]

private lemma wits53_ok : checkWitSpan 2652 wits53 = true := by rfl

private lemma wits53_len : wits53.length = 50 := by rfl

private def wits54 : List (ℕ × ℕ) := [(1262, 1440), (1219, 1484), (1219, 1485), (426, 2279), (1283, 1423), (1189, 1518), (1223, 1485), (1350, 1359), (1281, 1429), (1109, 1602), (1175, 1537), (1219, 1494), (1112, 1602), (1220, 1495), (1198, 1518), (1220, 1497), (1223, 1495), (1219, 1500), (1219, 1501), (1219, 1502), (1220, 1502), (1223, 1500), (1223, 1501), (1223, 1502), (1124, 1602), (1281, 1446), (1364, 1364), (1283, 1446), (1246, 1484), (1246, 1485), (1359, 1373), (1262, 1471), (1262, 1472), (1198, 1537), (1283, 1453), (1219, 1518), (459, 2279), (1281, 1458), (1246, 1494), (1223, 1518), (1283, 1459), (1246, 1497), (1291, 1453), (1322, 1423), (1246, 1500), (1145, 1602), (1246, 1502), (914, 1835), (1291, 1459), (1322, 1429)]

private lemma wits54_ok : checkWitSpan 2702 wits54 = true := by rfl

private lemma wits54_len : wits54.length = 50 := by rfl

private def wits55 : List (ℕ × ℕ) := [(1281, 1471), (1281, 1472), (919, 1835), (1283, 1472), (1219, 1537), (1220, 1537), (923, 1835), (924, 1835), (1223, 1537), (1283, 1478), (1262, 1500), (1262, 1501), (1246, 1518), (1281, 1484), (1281, 1485), (488, 2279), (1283, 1485), (1291, 1478), (1341, 1429), (936, 1835), (937, 1835), (1281, 1492), (1373, 1401), (1281, 1494), (1281, 1495), (1175, 1602), (1281, 1497), (1322, 1457), (1262, 1518), (502, 2279), (1281, 1501), (1246, 1537), (1283, 1501), (1283, 1502), (1291, 1495), (952, 1835), (1291, 1497), (1366, 1423), (1337, 1453), (1189, 1602), (1291, 1501), (1291, 1502), (1322, 1472), (1337, 1458), (1325, 1471), (1325, 1472), (1341, 1457), (1262, 1537), (521, 2279), (1283, 1518)]

private lemma wits55_ok : checkWitSpan 2752 wits55 = true := by rfl

private lemma wits55_len : wits55.length = 50 := by rfl

private def wits56 : List (ℕ × ℕ) := [(1364, 1438), (524, 2279), (1364, 1440), (970, 1835), (1322, 1484), (1322, 1485), (1337, 1471), (1291, 1518), (1325, 1485), (1353, 1458), (1341, 1471), (1341, 1472), (1322, 1492), (1337, 1478), (1322, 1494), (1322, 1495), (1281, 1537), (1322, 1497), (1283, 1537), (1219, 1602), (1220, 1602), (1322, 1501), (1322, 1502), (1223, 1602), (1325, 1501), (1325, 1502), (1291, 1537), (1337, 1492), (1359, 1471), (1337, 1494), (1337, 1495), (1341, 1492), (1337, 1497), (1341, 1494), (1341, 1495), (1337, 1500), (1337, 1501), (1337, 1502), (1322, 1518), (1341, 1500), (1341, 1501), (1325, 1518), (1350, 1494), (1350, 1495), (1423, 1423), (1350, 1497), (1246, 1602), (1364, 1485), (1350, 1500), (1350, 1501)]

private lemma wits56_ok : checkWitSpan 2802 wits56 = true := by rfl

private lemma wits56_len : wits56.length = 50 := by rfl

private def wits57 : List (ℕ × ℕ) := [(1350, 1502), (1353, 1500), (1019, 1835), (1337, 1518), (1359, 1497), (578, 2279), (1023, 1835), (1322, 1537), (1359, 1501), (1359, 1502), (583, 2279), (1366, 1497), (1262, 1602), (1364, 1501), (1364, 1502), (1366, 1501), (1350, 1518), (1034, 1835), (1373, 1497), (1353, 1518), (1401, 1471), (1038, 1835), (1337, 1537), (1373, 1502), (1423, 1453), (1359, 1518), (1341, 1537), (1401, 1478), (1423, 1457), (1423, 1458), (1364, 1518), (1281, 1602), (1366, 1518), (1283, 1602), (1401, 1485), (1350, 1537), (1429, 1459), (610, 2279), (1353, 1537), (1373, 1518), (1446, 1446), (1291, 1602), (1423, 1471), (1401, 1494), (1359, 1537), (1438, 1459), (1063, 1835), (1440, 1459), (1429, 1471), (1364, 1537)]

private lemma wits57_ok : checkWitSpan 2852 wits57 = true := by rfl

private lemma wits57_len : wits57.length = 50 := by rfl

private def wits58 : List (ℕ × ℕ) := [(1401, 1501), (1366, 1537), (1446, 1458), (1446, 1459), (1453, 1453), (628, 2279), (1423, 1485), (1438, 1471), (1373, 1537), (1440, 1471), (633, 2279), (1429, 1484), (1429, 1485), (1423, 1492), (1438, 1478), (1423, 1494), (1423, 1495), (1401, 1518), (1423, 1497), (1429, 1492), (1438, 1484), (1423, 1500), (1322, 1602), (1423, 1502), (1429, 1497), (1325, 1602), (1457, 1471), (1429, 1500), (1429, 1501), (1429, 1502), (1438, 1494), (1438, 1495), (1440, 1494), (1438, 1497), (1458, 1478), (1440, 1497), (1401, 1537), (1337, 1602), (661, 2279), (1423, 1518), (1440, 1502), (664, 2279), (1109, 1835), (1453, 1492), (1446, 1500), (1112, 1835), (1446, 1502), (1457, 1492), (1453, 1497), (1457, 1494)]

private lemma wits58_ok : checkWitSpan 2902 wits58 = true := by rfl

private lemma wits58_len : wits58.length = 50 := by rfl

private def wits59 : List (ℕ × ℕ) := [(1350, 1602), (1453, 1500), (1453, 1501), (1353, 1602), (1438, 1518), (1457, 1500), (1440, 1518), (1124, 1835), (1423, 1537), (682, 2279), (1478, 1484), (1471, 1492), (1446, 1518), (1471, 1494), (1364, 1602), (1472, 1495), (1366, 1602), (1472, 1497), (1478, 1492), (1453, 1518), (1471, 1501), (1471, 1502), (1472, 1502), (1373, 1602), (1458, 1518), (1440, 1537), (1478, 1500), (1478, 1501), (1145, 1835), (1484, 1497), (1485, 1497), (1446, 1537), (1484, 1500), (1484, 1501), (1484, 1502), (1485, 1502), (1494, 1494), (1471, 1518), (1453, 1537), (1494, 1497), (1492, 1500), (1492, 1501), (1457, 1537), (1458, 1537), (1459, 1537), (1495, 1502), (1497, 1501), (1497, 1502), (1500, 1500)]

private lemma wits59_ok : checkWitSpan 2952 wits59 = true := by rfl

private lemma wits59_len : wits59.length = 49 := by rfl

private lemma group0_ok : ∀ n : ℕ, 2 ≤ n → n < 502 → 0 < a n := by
  intro n hlo hhi
  by_cases h0 : n < 52
  · exact checkWitSpan_sound 2 wits0 wits0_ok n (by omega) (by rw [wits0_len]; omega)
  by_cases h1 : n < 102
  · exact checkWitSpan_sound 52 wits1 wits1_ok n (by omega) (by rw [wits1_len]; omega)
  by_cases h2 : n < 152
  · exact checkWitSpan_sound 102 wits2 wits2_ok n (by omega) (by rw [wits2_len]; omega)
  by_cases h3 : n < 202
  · exact checkWitSpan_sound 152 wits3 wits3_ok n (by omega) (by rw [wits3_len]; omega)
  by_cases h4 : n < 252
  · exact checkWitSpan_sound 202 wits4 wits4_ok n (by omega) (by rw [wits4_len]; omega)
  by_cases h5 : n < 302
  · exact checkWitSpan_sound 252 wits5 wits5_ok n (by omega) (by rw [wits5_len]; omega)
  by_cases h6 : n < 352
  · exact checkWitSpan_sound 302 wits6 wits6_ok n (by omega) (by rw [wits6_len]; omega)
  by_cases h7 : n < 402
  · exact checkWitSpan_sound 352 wits7 wits7_ok n (by omega) (by rw [wits7_len]; omega)
  by_cases h8 : n < 452
  · exact checkWitSpan_sound 402 wits8 wits8_ok n (by omega) (by rw [wits8_len]; omega)
  exact checkWitSpan_sound 452 wits9 wits9_ok n (by omega) (by rw [wits9_len]; omega)

private lemma group1_ok : ∀ n : ℕ, 502 ≤ n → n < 1002 → 0 < a n := by
  intro n hlo hhi
  by_cases h0 : n < 552
  · exact checkWitSpan_sound 502 wits10 wits10_ok n (by omega) (by rw [wits10_len]; omega)
  by_cases h1 : n < 602
  · exact checkWitSpan_sound 552 wits11 wits11_ok n (by omega) (by rw [wits11_len]; omega)
  by_cases h2 : n < 652
  · exact checkWitSpan_sound 602 wits12 wits12_ok n (by omega) (by rw [wits12_len]; omega)
  by_cases h3 : n < 702
  · exact checkWitSpan_sound 652 wits13 wits13_ok n (by omega) (by rw [wits13_len]; omega)
  by_cases h4 : n < 752
  · exact checkWitSpan_sound 702 wits14 wits14_ok n (by omega) (by rw [wits14_len]; omega)
  by_cases h5 : n < 802
  · exact checkWitSpan_sound 752 wits15 wits15_ok n (by omega) (by rw [wits15_len]; omega)
  by_cases h6 : n < 852
  · exact checkWitSpan_sound 802 wits16 wits16_ok n (by omega) (by rw [wits16_len]; omega)
  by_cases h7 : n < 902
  · exact checkWitSpan_sound 852 wits17 wits17_ok n (by omega) (by rw [wits17_len]; omega)
  by_cases h8 : n < 952
  · exact checkWitSpan_sound 902 wits18 wits18_ok n (by omega) (by rw [wits18_len]; omega)
  exact checkWitSpan_sound 952 wits19 wits19_ok n (by omega) (by rw [wits19_len]; omega)

private lemma group2_ok : ∀ n : ℕ, 1002 ≤ n → n < 1502 → 0 < a n := by
  intro n hlo hhi
  by_cases h0 : n < 1052
  · exact checkWitSpan_sound 1002 wits20 wits20_ok n (by omega) (by rw [wits20_len]; omega)
  by_cases h1 : n < 1102
  · exact checkWitSpan_sound 1052 wits21 wits21_ok n (by omega) (by rw [wits21_len]; omega)
  by_cases h2 : n < 1152
  · exact checkWitSpan_sound 1102 wits22 wits22_ok n (by omega) (by rw [wits22_len]; omega)
  by_cases h3 : n < 1202
  · exact checkWitSpan_sound 1152 wits23 wits23_ok n (by omega) (by rw [wits23_len]; omega)
  by_cases h4 : n < 1252
  · exact checkWitSpan_sound 1202 wits24 wits24_ok n (by omega) (by rw [wits24_len]; omega)
  by_cases h5 : n < 1302
  · exact checkWitSpan_sound 1252 wits25 wits25_ok n (by omega) (by rw [wits25_len]; omega)
  by_cases h6 : n < 1352
  · exact checkWitSpan_sound 1302 wits26 wits26_ok n (by omega) (by rw [wits26_len]; omega)
  by_cases h7 : n < 1402
  · exact checkWitSpan_sound 1352 wits27 wits27_ok n (by omega) (by rw [wits27_len]; omega)
  by_cases h8 : n < 1452
  · exact checkWitSpan_sound 1402 wits28 wits28_ok n (by omega) (by rw [wits28_len]; omega)
  exact checkWitSpan_sound 1452 wits29 wits29_ok n (by omega) (by rw [wits29_len]; omega)

private lemma group3_ok : ∀ n : ℕ, 1502 ≤ n → n < 2002 → 0 < a n := by
  intro n hlo hhi
  by_cases h0 : n < 1552
  · exact checkWitSpan_sound 1502 wits30 wits30_ok n (by omega) (by rw [wits30_len]; omega)
  by_cases h1 : n < 1602
  · exact checkWitSpan_sound 1552 wits31 wits31_ok n (by omega) (by rw [wits31_len]; omega)
  by_cases h2 : n < 1652
  · exact checkWitSpan_sound 1602 wits32 wits32_ok n (by omega) (by rw [wits32_len]; omega)
  by_cases h3 : n < 1702
  · exact checkWitSpan_sound 1652 wits33 wits33_ok n (by omega) (by rw [wits33_len]; omega)
  by_cases h4 : n < 1752
  · exact checkWitSpan_sound 1702 wits34 wits34_ok n (by omega) (by rw [wits34_len]; omega)
  by_cases h5 : n < 1802
  · exact checkWitSpan_sound 1752 wits35 wits35_ok n (by omega) (by rw [wits35_len]; omega)
  by_cases h6 : n < 1852
  · exact checkWitSpan_sound 1802 wits36 wits36_ok n (by omega) (by rw [wits36_len]; omega)
  by_cases h7 : n < 1902
  · exact checkWitSpan_sound 1852 wits37 wits37_ok n (by omega) (by rw [wits37_len]; omega)
  by_cases h8 : n < 1952
  · exact checkWitSpan_sound 1902 wits38 wits38_ok n (by omega) (by rw [wits38_len]; omega)
  exact checkWitSpan_sound 1952 wits39 wits39_ok n (by omega) (by rw [wits39_len]; omega)

private lemma group4_ok : ∀ n : ℕ, 2002 ≤ n → n < 2502 → 0 < a n := by
  intro n hlo hhi
  by_cases h0 : n < 2052
  · exact checkWitSpan_sound 2002 wits40 wits40_ok n (by omega) (by rw [wits40_len]; omega)
  by_cases h1 : n < 2102
  · exact checkWitSpan_sound 2052 wits41 wits41_ok n (by omega) (by rw [wits41_len]; omega)
  by_cases h2 : n < 2152
  · exact checkWitSpan_sound 2102 wits42 wits42_ok n (by omega) (by rw [wits42_len]; omega)
  by_cases h3 : n < 2202
  · exact checkWitSpan_sound 2152 wits43 wits43_ok n (by omega) (by rw [wits43_len]; omega)
  by_cases h4 : n < 2252
  · exact checkWitSpan_sound 2202 wits44 wits44_ok n (by omega) (by rw [wits44_len]; omega)
  by_cases h5 : n < 2302
  · exact checkWitSpan_sound 2252 wits45 wits45_ok n (by omega) (by rw [wits45_len]; omega)
  by_cases h6 : n < 2352
  · exact checkWitSpan_sound 2302 wits46 wits46_ok n (by omega) (by rw [wits46_len]; omega)
  by_cases h7 : n < 2402
  · exact checkWitSpan_sound 2352 wits47 wits47_ok n (by omega) (by rw [wits47_len]; omega)
  by_cases h8 : n < 2452
  · exact checkWitSpan_sound 2402 wits48 wits48_ok n (by omega) (by rw [wits48_len]; omega)
  exact checkWitSpan_sound 2452 wits49 wits49_ok n (by omega) (by rw [wits49_len]; omega)

private lemma group5_ok : ∀ n : ℕ, 2502 ≤ n → n < 3001 → 0 < a n := by
  intro n hlo hhi
  by_cases h0 : n < 2552
  · exact checkWitSpan_sound 2502 wits50 wits50_ok n (by omega) (by rw [wits50_len]; omega)
  by_cases h1 : n < 2602
  · exact checkWitSpan_sound 2552 wits51 wits51_ok n (by omega) (by rw [wits51_len]; omega)
  by_cases h2 : n < 2652
  · exact checkWitSpan_sound 2602 wits52 wits52_ok n (by omega) (by rw [wits52_len]; omega)
  by_cases h3 : n < 2702
  · exact checkWitSpan_sound 2652 wits53 wits53_ok n (by omega) (by rw [wits53_len]; omega)
  by_cases h4 : n < 2752
  · exact checkWitSpan_sound 2702 wits54 wits54_ok n (by omega) (by rw [wits54_len]; omega)
  by_cases h5 : n < 2802
  · exact checkWitSpan_sound 2752 wits55 wits55_ok n (by omega) (by rw [wits55_len]; omega)
  by_cases h6 : n < 2852
  · exact checkWitSpan_sound 2802 wits56 wits56_ok n (by omega) (by rw [wits56_len]; omega)
  by_cases h7 : n < 2902
  · exact checkWitSpan_sound 2852 wits57 wits57_ok n (by omega) (by rw [wits57_len]; omega)
  by_cases h8 : n < 2952
  · exact checkWitSpan_sound 2902 wits58 wits58_ok n (by omega) (by rw [wits58_len]; omega)
  exact checkWitSpan_sound 2952 wits59 wits59_ok n (by omega) (by rw [wits59_len]; omega)

end OeisA242748H1

open OeisA242748H1 OMA.S_oeis_a242748 in
/-- Certified proof of `OMA.R_oeis_a242748_R1.H1` (`1 < n ≤ 3000`). -/
theorem OMA.solution : OMA.R_oeis_a242748_R1.H1 := by
  intro n hn1 hn3000
  by_cases hg0 : n < 502
  · exact group0_ok n (by omega) hg0
  by_cases hg1 : n < 1002
  · exact group1_ok n (by omega) hg1
  by_cases hg2 : n < 1502
  · exact group2_ok n (by omega) hg2
  by_cases hg3 : n < 2002
  · exact group3_ok n (by omega) hg3
  by_cases hg4 : n < 2502
  · exact group4_ok n (by omega) hg4
  exact group5_ok n (by omega) (by omega)
