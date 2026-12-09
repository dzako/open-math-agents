import OMAReductions.R_oeis_a236569_R1
import Mathlib

/-!
Proof of `OMA.R_oeis_a236569_R1.H1` (`2 < n ≤ 3000` case of OEIS A236569).

We verify `isPrimeFast` equivalence with `Nat.Prime` up to `14000` via trial division by
primes `≤ 127` (`128^2 > 14000`), certify the prefix prime-count table `getPref` at multiples
of `25` up to `13800` to evaluate `Nat.nth Nat.Prime (p + 1)` via `Nat.nth_count` for 27
witnesses `p ∈ A236568` (`p ≤ 1621`), and certify `(2 * n - p_n).Prime` for `3 ≤ n ≤ 3000`.
-/

namespace OeisA236569H1

open OMA.S_oeis_a236569

private def sp0 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]
private def sp1 : List ℕ := [23, 29, 31, 37, 41, 43, 47, 53]
private def sp2 : List ℕ := [59, 61, 67, 71, 73, 79, 83, 89]
private def sp3 : List ℕ := [97, 101, 103, 107, 109, 113, 127]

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
private lemma smallSpan4 : checkSmallSpan 112 16 = true := by rfl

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

private lemma smallPrimes_complete : ∀ d : ℕ, 2 ≤ d → d ≤ 127 → Nat.Prime d → d ∈ smallPrimes := by
  intro d hd2 hd127 hp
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
    exact checkSmallSpan_spec 112 16 d smallSpan4 (by omega) (by omega) hnone

private lemma isPrimeFast_iff {m : ℕ} (hm : m ≤ 14000) :
    isPrimeFast m = true ↔ m.Prime := by
  constructor
  · intro h
    by_cases hm1 : m ≤ 1
    · simp [isPrimeFast, hm1] at h
    · have hm_gt1 : 1 < m := by omega
      simp only [isPrimeFast, show ¬ m ≤ 1 by omega, ↓reduceIte] at h
      cases hfd : firstDiv smallPrimes m with
      | none =>
        have hno := firstDiv_none hfd
        by_contra hnp
        have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
        have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
        have hle : m.minFac ≤ 127 := by
          by_contra hgt
          have h128 : 128 ≤ m.minFac := by omega
          have : 128 ^ 2 ≤ m.minFac ^ 2 := Nat.pow_le_pow_left h128 2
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

private lemma natCount_add (lo : ℕ) : ∀ n : ℕ, lo + n ≤ 14000 →
    Nat.count Nat.Prime (lo + n) = Nat.count Nat.Prime lo + countPrimesFast lo n
  | 0, _ => by simp [countPrimesFast]
  | n + 1, hle => by
    have ih := natCount_add lo n (by omega)
    have hiff := isPrimeFast_iff (by omega : lo + n ≤ 14000)
    rw [show lo + (n + 1) = (lo + n) + 1 by ring, Nat.count_succ, ih]
    simp only [countPrimesFast]
    by_cases hp : Nat.Prime (lo + n)
    · have hif : isPrimeFast (lo + n) = true := hiff.mpr hp
      simp [hp, hif, Nat.add_assoc]
    · have hif : isPrimeFast (lo + n) = false := Bool.eq_false_iff.mpr (fun ht => hp (hiff.mp ht))
      simp [hp, hif]

private def getPref (j : ℕ) : ℕ :=
  if j < 553 then
  (if j < 276 then
    (if j < 138 then
      (if j < 69 then
        (if j < 34 then
          (if j < 17 then
            (if j < 8 then
              (if j < 4 then
                (if j < 2 then
                  (if j < 1 then
                    0
                  else
                    9)
                else
                  (if j < 3 then
                    15
                  else
                    21))
              else
                (if j < 6 then
                  (if j < 5 then
                    25
                  else
                    30)
                else
                  (if j < 7 then
                    35
                  else
                    40)))
            else
              (if j < 12 then
                (if j < 10 then
                  (if j < 9 then
                    46
                  else
                    48)
                else
                  (if j < 11 then
                    53
                  else
                    58))
              else
                (if j < 14 then
                  (if j < 13 then
                    62
                  else
                    66)
                else
                  (if j < 15 then
                    70
                  else
                    (if j < 16 then
                      74
                    else
                      78)))))
          else
            (if j < 25 then
              (if j < 21 then
                (if j < 19 then
                  (if j < 18 then
                    82
                  else
                    87)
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
                    109)))
            else
              (if j < 29 then
                (if j < 27 then
                  (if j < 26 then
                    114
                  else
                    118)
                else
                  (if j < 28 then
                    122
                  else
                    125))
              else
                (if j < 31 then
                  (if j < 30 then
                    128
                  else
                    132)
                else
                  (if j < 32 then
                    137
                  else
                    (if j < 33 then
                      139
                    else
                      143))))))
        else
          (if j < 51 then
            (if j < 42 then
              (if j < 38 then
                (if j < 36 then
                  (if j < 35 then
                    146
                  else
                    150)
                else
                  (if j < 37 then
                    154
                  else
                    157))
              else
                (if j < 40 then
                  (if j < 39 then
                    161
                  else
                    164)
                else
                  (if j < 41 then
                    168
                  else
                    172)))
            else
              (if j < 46 then
                (if j < 44 then
                  (if j < 43 then
                    176
                  else
                    180)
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
                    (if j < 50 then
                      200
                    else
                      204)))))
          else
            (if j < 60 then
              (if j < 55 then
                (if j < 53 then
                  (if j < 52 then
                    205
                  else
                    211)
                else
                  (if j < 54 then
                    216
                  else
                    217))
              else
                (if j < 57 then
                  (if j < 56 then
                    220
                  else
                    222)
                else
                  (if j < 58 then
                    224
                  else
                    (if j < 59 then
                      229
                    else
                      233))))
            else
              (if j < 64 then
                (if j < 62 then
                  (if j < 61 then
                    239
                  else
                    241)
                else
                  (if j < 63 then
                    244
                  else
                    248))
              else
                (if j < 66 then
                  (if j < 65 then
                    251
                  else
                    257)
                else
                  (if j < 67 then
                    259
                  else
                    (if j < 68 then
                      263
                    else
                      266)))))))
      else
        (if j < 103 then
          (if j < 86 then
            (if j < 77 then
              (if j < 73 then
                (if j < 71 then
                  (if j < 70 then
                    269
                  else
                    272)
                else
                  (if j < 72 then
                    274
                  else
                    278))
              else
                (if j < 75 then
                  (if j < 74 then
                    281
                  else
                    283)
                else
                  (if j < 76 then
                    287
                  else
                    290)))
            else
              (if j < 81 then
                (if j < 79 then
                  (if j < 78 then
                    293
                  else
                    296)
                else
                  (if j < 80 then
                    298
                  else
                    303))
              else
                (if j < 83 then
                  (if j < 82 then
                    306
                  else
                    309)
                else
                  (if j < 84 then
                    312
                  else
                    (if j < 85 then
                      317
                    else
                      319)))))
          else
            (if j < 94 then
              (if j < 90 then
                (if j < 88 then
                  (if j < 87 then
                    324
                  else
                    326)
                else
                  (if j < 89 then
                    327
                  else
                    331))
              else
                (if j < 92 then
                  (if j < 91 then
                    334
                  else
                    338)
                else
                  (if j < 93 then
                    342
                  else
                    344)))
            else
              (if j < 98 then
                (if j < 96 then
                  (if j < 95 then
                    348
                  else
                    351)
                else
                  (if j < 97 then
                    357
                  else
                    360))
              else
                (if j < 100 then
                  (if j < 99 then
                    363
                  else
                    366)
                else
                  (if j < 101 then
                    367
                  else
                    (if j < 102 then
                      369
                    else
                      373))))))
        else
          (if j < 120 then
            (if j < 111 then
              (if j < 107 then
                (if j < 105 then
                  (if j < 104 then
                    375
                  else
                    378)
                else
                  (if j < 106 then
                    381
                  else
                    383))
              else
                (if j < 109 then
                  (if j < 108 then
                    387
                  else
                    393)
                else
                  (if j < 110 then
                    397
                  else
                    401)))
            else
              (if j < 115 then
                (if j < 113 then
                  (if j < 112 then
                    403
                  else
                    407)
                else
                  (if j < 114 then
                    410
                  else
                    413))
              else
                (if j < 117 then
                  (if j < 116 then
                    416
                  else
                    419)
                else
                  (if j < 118 then
                    422
                  else
                    (if j < 119 then
                      424
                    else
                      429)))))
          else
            (if j < 129 then
              (if j < 124 then
                (if j < 122 then
                  (if j < 121 then
                    430
                  else
                    434)
                else
                  (if j < 123 then
                    437
                  else
                    439))
              else
                (if j < 126 then
                  (if j < 125 then
                    442
                  else
                    445)
                else
                  (if j < 127 then
                    446
                  else
                    (if j < 128 then
                      449
                    else
                      452))))
            else
              (if j < 133 then
                (if j < 131 then
                  (if j < 130 then
                    456
                  else
                    457)
                else
                  (if j < 132 then
                    462
                  else
                    463))
              else
                (if j < 135 then
                  (if j < 134 then
                    468
                  else
                    472)
                else
                  (if j < 136 then
                    476
                  else
                    (if j < 137 then
                      478
                    else
                      480))))))))
    else
      (if j < 207 then
        (if j < 172 then
          (if j < 155 then
            (if j < 146 then
              (if j < 142 then
                (if j < 140 then
                  (if j < 139 then
                    482
                  else
                    487)
                else
                  (if j < 141 then
                    489
                  else
                    491))
              else
                (if j < 144 then
                  (if j < 143 then
                    497
                  else
                    500)
                else
                  (if j < 145 then
                    503
                  else
                    507)))
            else
              (if j < 150 then
                (if j < 148 then
                  (if j < 147 then
                    510
                  else
                    513)
                else
                  (if j < 149 then
                    516
                  else
                    519))
              else
                (if j < 152 then
                  (if j < 151 then
                    522
                  else
                    525)
                else
                  (if j < 153 then
                    528
                  else
                    (if j < 154 then
                      531
                    else
                      533)))))
          else
            (if j < 163 then
              (if j < 159 then
                (if j < 157 then
                  (if j < 156 then
                    536
                  else
                    539)
                else
                  (if j < 158 then
                    544
                  else
                    548))
              else
                (if j < 161 then
                  (if j < 160 then
                    549
                  else
                    550)
                else
                  (if j < 162 then
                    556
                  else
                    558)))
            else
              (if j < 167 then
                (if j < 165 then
                  (if j < 164 then
                    561
                  else
                    565)
                else
                  (if j < 166 then
                    566
                  else
                    570))
              else
                (if j < 169 then
                  (if j < 168 then
                    573
                  else
                    574)
                else
                  (if j < 170 then
                    578
                  else
                    (if j < 171 then
                      582
                    else
                      587))))))
        else
          (if j < 189 then
            (if j < 180 then
              (if j < 176 then
                (if j < 174 then
                  (if j < 173 then
                    590
                  else
                    590)
                else
                  (if j < 175 then
                    594
                  else
                    597))
              else
                (if j < 178 then
                  (if j < 177 then
                    599
                  else
                    602)
                else
                  (if j < 179 then
                    604
                  else
                    607)))
            else
              (if j < 184 then
                (if j < 182 then
                  (if j < 181 then
                    610
                  else
                    615)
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
                    (if j < 188 then
                      632
                    else
                      634)))))
          else
            (if j < 198 then
              (if j < 193 then
                (if j < 191 then
                  (if j < 190 then
                    637
                  else
                    639)
                else
                  (if j < 192 then
                    641
                  else
                    646))
              else
                (if j < 195 then
                  (if j < 194 then
                    649
                  else
                    650)
                else
                  (if j < 196 then
                    652
                  else
                    (if j < 197 then
                      654
                    else
                      657))))
            else
              (if j < 202 then
                (if j < 200 then
                  (if j < 199 then
                    661
                  else
                    666)
                else
                  (if j < 201 then
                    669
                  else
                    674))
              else
                (if j < 204 then
                  (if j < 203 then
                    675
                  else
                    677)
                else
                  (if j < 205 then
                    681
                  else
                    (if j < 206 then
                      685
                    else
                      686)))))))
      else
        (if j < 241 then
          (if j < 224 then
            (if j < 215 then
              (if j < 211 then
                (if j < 209 then
                  (if j < 208 then
                    689
                  else
                    692)
                else
                  (if j < 210 then
                    693
                  else
                    697))
              else
                (if j < 213 then
                  (if j < 212 then
                    699
                  else
                    702)
                else
                  (if j < 214 then
                    705
                  else
                    707)))
            else
              (if j < 219 then
                (if j < 217 then
                  (if j < 216 then
                    708
                  else
                    712)
                else
                  (if j < 218 then
                    716
                  else
                    721))
              else
                (if j < 221 then
                  (if j < 220 then
                    722
                  else
                    725)
                else
                  (if j < 222 then
                    730
                  else
                    (if j < 223 then
                      732
                    else
                      736)))))
          else
            (if j < 232 then
              (if j < 228 then
                (if j < 226 then
                  (if j < 225 then
                    738
                  else
                    739)
                else
                  (if j < 227 then
                    742
                  else
                    747))
              else
                (if j < 230 then
                  (if j < 229 then
                    750
                  else
                    753)
                else
                  (if j < 231 then
                    757
                  else
                    757)))
            else
              (if j < 236 then
                (if j < 234 then
                  (if j < 233 then
                    760
                  else
                    764)
                else
                  (if j < 235 then
                    768
                  else
                    773))
              else
                (if j < 238 then
                  (if j < 237 then
                    776
                  else
                    778)
                else
                  (if j < 239 then
                    780
                  else
                    (if j < 240 then
                      781
                    else
                      783))))))
        else
          (if j < 258 then
            (if j < 249 then
              (if j < 245 then
                (if j < 243 then
                  (if j < 242 then
                    785
                  else
                    789)
                else
                  (if j < 244 then
                    792
                  else
                    795))
              else
                (if j < 247 then
                  (if j < 246 then
                    798
                  else
                    801)
                else
                  (if j < 248 then
                    804
                  else
                    806)))
            else
              (if j < 253 then
                (if j < 251 then
                  (if j < 250 then
                    810
                  else
                    812)
                else
                  (if j < 252 then
                    816
                  else
                    819))
              else
                (if j < 255 then
                  (if j < 254 then
                    823
                  else
                    826)
                else
                  (if j < 256 then
                    831
                  else
                    (if j < 257 then
                      834
                    else
                      835)))))
          else
            (if j < 267 then
              (if j < 262 then
                (if j < 260 then
                  (if j < 259 then
                    837
                  else
                    840)
                else
                  (if j < 261 then
                    842
                  else
                    843))
              else
                (if j < 264 then
                  (if j < 263 then
                    845
                  else
                    850)
                else
                  (if j < 265 then
                    853
                  else
                    (if j < 266 then
                      855
                    else
                      856))))
            else
              (if j < 271 then
                (if j < 269 then
                  (if j < 268 then
                    860
                  else
                    863)
                else
                  (if j < 270 then
                    867
                  else
                    869))
              else
                (if j < 273 then
                  (if j < 272 then
                    871
                  else
                    875)
                else
                  (if j < 274 then
                    877
                  else
                    (if j < 275 then
                      881
                    else
                      885)))))))))
  else
    (if j < 414 then
      (if j < 345 then
        (if j < 310 then
          (if j < 293 then
            (if j < 284 then
              (if j < 280 then
                (if j < 278 then
                  (if j < 277 then
                    887
                  else
                    890)
                else
                  (if j < 279 then
                    892
                  else
                    896))
              else
                (if j < 282 then
                  (if j < 281 then
                    900
                  else
                    903)
                else
                  (if j < 283 then
                    906
                  else
                    908)))
            else
              (if j < 288 then
                (if j < 286 then
                  (if j < 285 then
                    909
                  else
                    912)
                else
                  (if j < 287 then
                    914
                  else
                    916))
              else
                (if j < 290 then
                  (if j < 289 then
                    919
                  else
                    923)
                else
                  (if j < 291 then
                    927
                  else
                    (if j < 292 then
                      928
                    else
                      930)))))
          else
            (if j < 301 then
              (if j < 297 then
                (if j < 295 then
                  (if j < 294 then
                    933
                  else
                    936)
                else
                  (if j < 296 then
                    938
                  else
                    939))
              else
                (if j < 299 then
                  (if j < 298 then
                    941
                  else
                    942)
                else
                  (if j < 300 then
                    945
                  else
                    950)))
            else
              (if j < 305 then
                (if j < 303 then
                  (if j < 302 then
                    953
                  else
                    958)
                else
                  (if j < 304 then
                    961
                  else
                    965))
              else
                (if j < 307 then
                  (if j < 306 then
                    968
                  else
                    971)
                else
                  (if j < 308 then
                    973
                  else
                    (if j < 309 then
                      977
                    else
                      980))))))
        else
          (if j < 327 then
            (if j < 318 then
              (if j < 314 then
                (if j < 312 then
                  (if j < 311 then
                    982
                  else
                    985)
                else
                  (if j < 313 then
                    987
                  else
                    989))
              else
                (if j < 316 then
                  (if j < 315 then
                    991
                  else
                    994)
                else
                  (if j < 317 then
                    997
                  else
                    1000)))
            else
              (if j < 322 then
                (if j < 320 then
                  (if j < 319 then
                    1004
                  else
                    1006)
                else
                  (if j < 321 then
                    1007
                  else
                    1010))
              else
                (if j < 324 then
                  (if j < 323 then
                    1011
                  else
                    1014)
                else
                  (if j < 325 then
                    1018
                  else
                    (if j < 326 then
                      1022
                    else
                      1023)))))
          else
            (if j < 336 then
              (if j < 331 then
                (if j < 329 then
                  (if j < 328 then
                    1026
                  else
                    1028)
                else
                  (if j < 330 then
                    1031
                  else
                    1035))
              else
                (if j < 333 then
                  (if j < 332 then
                    1038
                  else
                    1042)
                else
                  (if j < 334 then
                    1044
                  else
                    (if j < 335 then
                      1045
                    else
                      1048))))
            else
              (if j < 340 then
                (if j < 338 then
                  (if j < 337 then
                    1051
                  else
                    1053)
                else
                  (if j < 339 then
                    1057
                  else
                    1059))
              else
                (if j < 342 then
                  (if j < 341 then
                    1059
                  else
                    1062)
                else
                  (if j < 343 then
                    1066
                  else
                    (if j < 344 then
                      1068
                    else
                      1071)))))))
      else
        (if j < 379 then
          (if j < 362 then
            (if j < 353 then
              (if j < 349 then
                (if j < 347 then
                  (if j < 346 then
                    1073
                  else
                    1077)
                else
                  (if j < 348 then
                    1079
                  else
                    1084))
              else
                (if j < 351 then
                  (if j < 350 then
                    1087
                  else
                    1091)
                else
                  (if j < 352 then
                    1093
                  else
                    1095)))
            else
              (if j < 357 then
                (if j < 355 then
                  (if j < 354 then
                    1099
                  else
                    1103)
                else
                  (if j < 356 then
                    1106
                  else
                    1108))
              else
                (if j < 359 then
                  (if j < 358 then
                    1109
                  else
                    1112)
                else
                  (if j < 360 then
                    1116
                  else
                    (if j < 361 then
                      1117
                    else
                      1121)))))
          else
            (if j < 370 then
              (if j < 366 then
                (if j < 364 then
                  (if j < 363 then
                    1125
                  else
                    1127)
                else
                  (if j < 365 then
                    1128
                  else
                    1130))
              else
                (if j < 368 then
                  (if j < 367 then
                    1133
                  else
                    1137)
                else
                  (if j < 369 then
                    1140
                  else
                    1143)))
            else
              (if j < 374 then
                (if j < 372 then
                  (if j < 371 then
                    1146
                  else
                    1147)
                else
                  (if j < 373 then
                    1151
                  else
                    1154))
              else
                (if j < 376 then
                  (if j < 375 then
                    1158
                  else
                    1159)
                else
                  (if j < 377 then
                    1162
                  else
                    (if j < 378 then
                      1166
                    else
                      1170))))))
        else
          (if j < 396 then
            (if j < 387 then
              (if j < 383 then
                (if j < 381 then
                  (if j < 380 then
                    1174
                  else
                    1177)
                else
                  (if j < 382 then
                    1179
                  else
                    1182))
              else
                (if j < 385 then
                  (if j < 384 then
                    1183
                  else
                    1184)
                else
                  (if j < 386 then
                    1188
                  else
                    1192)))
            else
              (if j < 391 then
                (if j < 389 then
                  (if j < 388 then
                    1193
                  else
                    1197)
                else
                  (if j < 390 then
                    1199
                  else
                    1203))
              else
                (if j < 393 then
                  (if j < 392 then
                    1205
                  else
                    1208)
                else
                  (if j < 394 then
                    1211
                  else
                    (if j < 395 then
                      1214
                    else
                      1218)))))
          else
            (if j < 405 then
              (if j < 400 then
                (if j < 398 then
                  (if j < 397 then
                    1220
                  else
                    1223)
                else
                  (if j < 399 then
                    1227
                  else
                    1229))
              else
                (if j < 402 then
                  (if j < 401 then
                    1229
                  else
                    1231)
                else
                  (if j < 403 then
                    1233
                  else
                    (if j < 404 then
                      1236
                    else
                      1240))))
            else
              (if j < 409 then
                (if j < 407 then
                  (if j < 406 then
                    1242
                  else
                    1245)
                else
                  (if j < 408 then
                    1249
                  else
                    1252))
              else
                (if j < 411 then
                  (if j < 410 then
                    1254
                  else
                    1256)
                else
                  (if j < 412 then
                    1261
                  else
                    (if j < 413 then
                      1262
                    else
                      1266))))))))
    else
      (if j < 483 then
        (if j < 448 then
          (if j < 431 then
            (if j < 422 then
              (if j < 418 then
                (if j < 416 then
                  (if j < 415 then
                    1270
                  else
                    1272)
                else
                  (if j < 417 then
                    1274
                  else
                    1274))
              else
                (if j < 420 then
                  (if j < 419 then
                    1277
                  else
                    1281)
                else
                  (if j < 421 then
                    1284
                  else
                    1286)))
            else
              (if j < 426 then
                (if j < 424 then
                  (if j < 423 then
                    1288
                  else
                    1290)
                else
                  (if j < 425 then
                    1292
                  else
                    1295))
              else
                (if j < 428 then
                  (if j < 427 then
                    1298
                  else
                    1302)
                else
                  (if j < 429 then
                    1304
                  else
                    (if j < 430 then
                      1307
                    else
                      1310)))))
          else
            (if j < 439 then
              (if j < 435 then
                (if j < 433 then
                  (if j < 432 then
                    1312
                  else
                    1315)
                else
                  (if j < 434 then
                    1315
                  else
                    1318))
              else
                (if j < 437 then
                  (if j < 436 then
                    1322
                  else
                    1325)
                else
                  (if j < 438 then
                    1327
                  else
                    1330)))
            else
              (if j < 443 then
                (if j < 441 then
                  (if j < 440 then
                    1332
                  else
                    1335)
                else
                  (if j < 442 then
                    1336
                  else
                    1338))
              else
                (if j < 445 then
                  (if j < 444 then
                    1342
                  else
                    1345)
                else
                  (if j < 446 then
                    1348
                  else
                    (if j < 447 then
                      1350
                    else
                      1354))))))
        else
          (if j < 465 then
            (if j < 456 then
              (if j < 452 then
                (if j < 450 then
                  (if j < 449 then
                    1356
                  else
                    1357)
                else
                  (if j < 451 then
                    1359
                  else
                    1363))
              else
                (if j < 454 then
                  (if j < 453 then
                    1366
                  else
                    1369)
                else
                  (if j < 455 then
                    1370
                  else
                    1373)))
            else
              (if j < 460 then
                (if j < 458 then
                  (if j < 457 then
                    1376
                  else
                    1378)
                else
                  (if j < 459 then
                    1381
                  else
                    1383))
              else
                (if j < 462 then
                  (if j < 461 then
                    1387
                  else
                    1389)
                else
                  (if j < 463 then
                    1391
                  else
                    (if j < 464 then
                      1392
                    else
                      1396)))))
          else
            (if j < 474 then
              (if j < 469 then
                (if j < 467 then
                  (if j < 466 then
                    1398
                  else
                    1399)
                else
                  (if j < 468 then
                    1400
                  else
                    1404))
              else
                (if j < 471 then
                  (if j < 470 then
                    1407
                  else
                    1409)
                else
                  (if j < 472 then
                    1409
                  else
                    (if j < 473 then
                      1413
                    else
                      1417))))
            else
              (if j < 478 then
                (if j < 476 then
                  (if j < 475 then
                    1421
                  else
                    1423)
                else
                  (if j < 477 then
                    1425
                  else
                    1428))
              else
                (if j < 480 then
                  (if j < 479 then
                    1432
                  else
                    1436)
                else
                  (if j < 481 then
                    1438
                  else
                    (if j < 482 then
                      1440
                    else
                      1444)))))))
      else
        (if j < 518 then
          (if j < 500 then
            (if j < 491 then
              (if j < 487 then
                (if j < 485 then
                  (if j < 484 then
                    1446
                  else
                    1447)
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
                    1463)))
            else
              (if j < 495 then
                (if j < 493 then
                  (if j < 492 then
                    1467
                  else
                    1470)
                else
                  (if j < 494 then
                    1472
                  else
                    1475))
              else
                (if j < 497 then
                  (if j < 496 then
                    1476
                  else
                    1479)
                else
                  (if j < 498 then
                    1483
                  else
                    (if j < 499 then
                      1485
                    else
                      1488)))))
          else
            (if j < 509 then
              (if j < 504 then
                (if j < 502 then
                  (if j < 501 then
                    1492
                  else
                    1495)
                else
                  (if j < 503 then
                    1499
                  else
                    1501))
              else
                (if j < 506 then
                  (if j < 505 then
                    1504
                  else
                    1508)
                else
                  (if j < 507 then
                    1511
                  else
                    (if j < 508 then
                      1514
                    else
                      1516))))
            else
              (if j < 513 then
                (if j < 511 then
                  (if j < 510 then
                    1519
                  else
                    1521)
                else
                  (if j < 512 then
                    1523
                  else
                    1526))
              else
                (if j < 515 then
                  (if j < 514 then
                    1529
                  else
                    1531)
                else
                  (if j < 516 then
                    1532
                  else
                    (if j < 517 then
                      1535
                    else
                      1540))))))
        else
          (if j < 535 then
            (if j < 526 then
              (if j < 522 then
                (if j < 520 then
                  (if j < 519 then
                    1541
                  else
                    1545)
                else
                  (if j < 521 then
                    1547
                  else
                    1551))
              else
                (if j < 524 then
                  (if j < 523 then
                    1555
                  else
                    1556)
                else
                  (if j < 525 then
                    1558
                  else
                    1561)))
            else
              (if j < 530 then
                (if j < 528 then
                  (if j < 527 then
                    1563
                  else
                    1567)
                else
                  (if j < 529 then
                    1570
                  else
                    1572))
              else
                (if j < 532 then
                  (if j < 531 then
                    1575
                  else
                    1577)
                else
                  (if j < 533 then
                    1579
                  else
                    (if j < 534 then
                      1581
                    else
                      1585)))))
          else
            (if j < 544 then
              (if j < 539 then
                (if j < 537 then
                  (if j < 536 then
                    1586
                  else
                    1589)
                else
                  (if j < 538 then
                    1592
                  else
                    1593))
              else
                (if j < 541 then
                  (if j < 540 then
                    1597
                  else
                    1600)
                else
                  (if j < 542 then
                    1602
                  else
                    (if j < 543 then
                      1603
                    else
                      1605))))
            else
              (if j < 548 then
                (if j < 546 then
                  (if j < 545 then
                    1608
                  else
                    1610)
                else
                  (if j < 547 then
                    1613
                  else
                    1614))
              else
                (if j < 550 then
                  (if j < 549 then
                    1620
                  else
                    1624)
                else
                  (if j < 551 then
                    1625
                  else
                    (if j < 552 then
                      1629
                    else
                      1632))))))))))
else 0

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
private lemma prefOk27 : checkPrefMulti 540 12 = true := by rfl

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

private lemma getPref_step {j : ℕ} (hj : j < 552) :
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
  by_cases h9 : j < 200
  · exact checkPrefMulti_spec 180 20 j prefOk9 (by omega) h9
  by_cases h10 : j < 220
  · exact checkPrefMulti_spec 200 20 j prefOk10 (by omega) h10
  by_cases h11 : j < 240
  · exact checkPrefMulti_spec 220 20 j prefOk11 (by omega) h11
  by_cases h12 : j < 260
  · exact checkPrefMulti_spec 240 20 j prefOk12 (by omega) h12
  by_cases h13 : j < 280
  · exact checkPrefMulti_spec 260 20 j prefOk13 (by omega) h13
  by_cases h14 : j < 300
  · exact checkPrefMulti_spec 280 20 j prefOk14 (by omega) h14
  by_cases h15 : j < 320
  · exact checkPrefMulti_spec 300 20 j prefOk15 (by omega) h15
  by_cases h16 : j < 340
  · exact checkPrefMulti_spec 320 20 j prefOk16 (by omega) h16
  by_cases h17 : j < 360
  · exact checkPrefMulti_spec 340 20 j prefOk17 (by omega) h17
  by_cases h18 : j < 380
  · exact checkPrefMulti_spec 360 20 j prefOk18 (by omega) h18
  by_cases h19 : j < 400
  · exact checkPrefMulti_spec 380 20 j prefOk19 (by omega) h19
  by_cases h20 : j < 420
  · exact checkPrefMulti_spec 400 20 j prefOk20 (by omega) h20
  by_cases h21 : j < 440
  · exact checkPrefMulti_spec 420 20 j prefOk21 (by omega) h21
  by_cases h22 : j < 460
  · exact checkPrefMulti_spec 440 20 j prefOk22 (by omega) h22
  by_cases h23 : j < 480
  · exact checkPrefMulti_spec 460 20 j prefOk23 (by omega) h23
  by_cases h24 : j < 500
  · exact checkPrefMulti_spec 480 20 j prefOk24 (by omega) h24
  by_cases h25 : j < 520
  · exact checkPrefMulti_spec 500 20 j prefOk25 (by omega) h25
  by_cases h26 : j < 540
  · exact checkPrefMulti_spec 520 20 j prefOk26 (by omega) h26
  exact checkPrefMulti_spec 540 12 j prefOk27 (by omega) hj

private lemma natCount_25 : ∀ j : ℕ, j ≤ 552 →
    Nat.count Nat.Prime (25 * j) = getPref j
  | 0, _ => by simp [getPref]
  | j + 1, hj => by
    have ih := natCount_25 j (by omega)
    have hstep := getPref_step (by omega : j < 552)
    rw [show 25 * (j + 1) = 25 * j + 25 by ring, natCount_add (25 * j) 25 (by omega), ih, hstep]

private lemma natCount_eq_pref {q : ℕ} (hq : q ≤ 13800) :
    Nat.count Nat.Prime q =
      getPref (q / 25) + countPrimesFast (25 * (q / 25)) (q % 25) := by
  have hj : q / 25 ≤ 552 := by omega
  have h25 := natCount_25 (q / 25) hj
  have hq_eq : 25 * (q / 25) + q % 25 = q := by omega
  calc Nat.count Nat.Prime q
      = Nat.count Nat.Prime (25 * (q / 25) + q % 25) := by rw [hq_eq]
    _ = Nat.count Nat.Prime (25 * (q / 25)) + countPrimesFast (25 * (q / 25)) (q % 25) :=
        natCount_add (25 * (q / 25)) (q % 25) (by omega)
    _ = getPref (q / 25) + countPrimesFast (25 * (q / 25)) (q % 25) := by rw [h25]

private def a236568Pairs : List (ℕ × ℕ) :=
  [(3, 11), (5, 17), (11, 41), (31, 137), (41, 191), (43, 197), (47, 227), (67, 347), (79, 419), (107, 599), (199, 1229), (223, 1427), (251, 1607), (263, 1697), (311, 2081), (313, 2087), (461, 3299), (467, 3329), (499, 3581), (577, 4229), (599, 4421), (727, 5519), (743, 5657), (919, 7211), (1429, 11939), (1447, 12107), (1621, 13721)]

private def a236568Primes : List ℕ := a236568Pairs.map Prod.fst

private def checkA236568Pair (pq : ℕ × ℕ) : Bool :=
  let p := pq.1
  let q := pq.2
  Nat.ble p 13800 && Nat.ble q 13800 && isPrimeFast p && isPrimeFast q && isPrimeFast (q + 2) &&
    (getPref (q / 25) + countPrimesFast (25 * (q / 25)) (q % 25) == p + 1)

private def pairsA0 : List (ℕ × ℕ) := [(3, 11), (5, 17), (11, 41), (31, 137), (41, 191), (43, 197), (47, 227), (67, 347), (79, 419)]
private def pairsA1 : List (ℕ × ℕ) := [(107, 599), (199, 1229), (223, 1427), (251, 1607), (263, 1697), (311, 2081), (313, 2087), (461, 3299), (467, 3329)]
private def pairsA2 : List (ℕ × ℕ) := [(499, 3581), (577, 4229), (599, 4421), (727, 5519), (743, 5657), (919, 7211), (1429, 11939), (1447, 12107), (1621, 13721)]

private lemma a236568_ok0 : pairsA0.all checkA236568Pair = true := by rfl
private lemma a236568_ok1 : pairsA1.all checkA236568Pair = true := by rfl
private lemma a236568_ok2 : pairsA2.all checkA236568Pair = true := by rfl

private lemma a236568_ok : a236568Pairs.all checkA236568Pair = true := by
  have hcat : a236568Pairs = pairsA0 ++ pairsA1 ++ pairsA2 := rfl
  rw [hcat]
  simp only [List.all_append, a236568_ok0, a236568_ok1, a236568_ok2, Bool.and_self]

private lemma mem_a236568Primes_spec {p : ℕ} (hp : p ∈ a236568Primes) : InA236568 p := by
  simp only [a236568Primes, List.mem_map] at hp
  obtain ⟨⟨p', q⟩, hmem, hp_eq⟩ := hp
  dsimp only at hp_eq
  subst hp_eq
  have hchk := List.all_eq_true.mp a236568_ok (p', q) hmem
  simp only [checkA236568Pair, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hp13, hq13⟩, hpf⟩, hqf⟩, hq2f⟩, hcnt_eq⟩
  have hp_le : p' ≤ 14000 := by omega
  have hq_le : q ≤ 14000 := by omega
  have hq2_le : q + 2 ≤ 14000 := by omega
  have hp_pr : p'.Prime := (isPrimeFast_iff hp_le).mp hpf
  have hq_pr : q.Prime := (isPrimeFast_iff hq_le).mp hqf
  have hq2_pr : (q + 2).Prime := (isPrimeFast_iff hq2_le).mp hq2f
  have hcnt : Nat.count Nat.Prime q = p' + 1 := by
    rw [natCount_eq_pref hq13]
    exact hcnt_eq
  have hnth : Nat.nth Nat.Prime (p' + 1) = q := by
    rw [← hcnt]
    exact Nat.nth_count hq_pr
  exact ⟨hp_pr, by rw [hnth]; exact hq2_pr⟩

private def checkWitSlice (n0 : ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest =>
    (p ∈ a236568Primes) && Nat.blt p (2 * n0) && Nat.ble (2 * n0 - p) 14000 &&
      isPrimeFast (2 * n0 - p) && checkWitSlice (n0 + 1) rest

private lemma checkWitSlice_spec : ∀ (l : List ℕ) (n0 j : ℕ) (hj : j < l.length),
    checkWitSlice n0 l = true →
    let n := n0 + j
    let p := l[j]
    p ∈ a236568Primes ∧ p < 2 * n ∧ 2 * n - p ≤ 14000 ∧ (2 * n - p).Prime
  | [], _, j, hj, _ => by simp at hj
  | p :: rest, n0, 0, _, hchk => by
    simp only [checkWitSlice, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq, Nat.ble_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, _⟩
    refine ⟨h1, by simpa using h2, by simpa using h3, ?_⟩
    exact (isPrimeFast_iff h3).mp h4
  | p :: rest, n0, j + 1, hj, hchk => by
    simp only [checkWitSlice, Bool.and_eq_true] at hchk
    have ih := checkWitSlice_spec rest (n0 + 1) j (by simpa using hj) hchk.2
    simp only [List.getElem_cons_succ]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

open Classical in
private lemma pos_of_witness {n p : ℕ} (hp_in : InA236568 p) (hlt : p < 2 * n)
    (hq : (2 * n - p).Prime) : 0 < a n := by
  unfold a
  have hp_mem : p ∈ (List.range (2 * n)).filter (fun q => decide (InA236568 q ∧ Nat.Prime (2 * n - q))) := by
    simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨hlt, hp_in, hq⟩
  cases hL : (List.range (2 * n)).filter (fun q => decide (InA236568 q ∧ Nat.Prime (2 * n - q))) with
  | nil =>
    rw [hL] at hp_mem
    simp at hp_mem
  | cons m rest =>
    have hm_mem : m ∈ (List.range (2 * n)).filter (fun q => decide (InA236568 q ∧ Nat.Prime (2 * n - q))) := by
      rw [hL]
      exact List.mem_cons_self
    simp only [List.mem_filter, decide_eq_true_eq] at hm_mem
    have hm_pos : 0 < m := hm_mem.2.1.1.pos
    simpa [hL] using hm_pos

private def witSlice0 : List ℕ := [3, 3, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 11, 3, 3, 5, 31, 3, 5, 3, 3, 5, 3, 5, 11, 3, 5, 31, 3, 3, 5, 31, 3, 5, 3, 3, 5, 43, 3, 5, 3, 5, 11, 3, 5, 43, 31, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 11, 43, 11, 43, 31, 3, 5, 3, 5, 11, 3, 3, 5, 43, 11, 11, 3, 3, 5, 31, 3, 5, 67, 3, 5, 3, 5, 11, 3, 5, 31, 3, 3, 5, 31, 11, 11, 3, 3, 5, 3, 3, 5]
private lemma witOk0 : checkWitSlice 3 witSlice0 = true := by rfl
private def witSlice1 : List ℕ := [43, 11, 11, 31, 3, 5, 67, 41, 11, 31, 3, 5, 3, 3, 5, 3, 5, 11, 3, 3, 5, 67, 11, 11, 3, 5, 31, 3, 5, 31, 3, 5, 31, 3, 3, 5, 67, 3, 5, 3, 3, 5, 67, 11, 11, 3, 5, 31, 31, 11, 43, 31, 3, 5, 3, 3, 5, 3, 5, 11, 43, 11, 47, 223, 3, 5, 31, 3, 5, 31, 107, 11, 3, 3, 5, 3, 5, 11, 3, 5, 199, 31, 3, 5, 43, 3, 5, 31, 3, 5, 3, 5, 11, 3, 5, 43, 31, 3, 5, 3]
private lemma witOk1 : checkWitSlice 103 witSlice1 = true := by rfl
private def witSlice2 : List ℕ := [5, 11, 31, 3, 5, 43, 107, 11, 3, 3, 5, 31, 11, 11, 3, 3, 5, 31, 3, 5, 3, 5, 11, 3, 5, 47, 79, 3, 5, 3, 3, 5, 3, 5, 11, 43, 11, 31, 3, 5, 43, 31, 3, 5, 3, 5, 11, 43, 3, 5, 3, 5, 11, 3, 5, 67, 31, 11, 31, 3, 3, 5, 31, 11, 11, 79, 47, 31, 43, 3, 5, 199, 3, 5, 31, 47, 11, 3, 5, 41, 3, 5, 47, 3, 3, 5, 31, 3, 5, 43, 107, 11, 3, 5, 31, 3, 5, 31, 3, 3]
private lemma witOk2 : checkWitSlice 203 witSlice2 = true := by rfl
private def witSlice3 : List ℕ := [5, 31, 3, 5, 43, 3, 5, 3, 3, 5, 79, 11, 11, 31, 3, 5, 31, 41, 11, 3, 3, 5, 3, 5, 11, 3, 5, 41, 3, 3, 5, 67, 11, 11, 31, 3, 5, 3, 5, 11, 3, 5, 31, 31, 3, 5, 67, 41, 11, 3, 5, 31, 67, 3, 5, 43, 41, 11, 3, 5, 43, 67, 3, 5, 43, 3, 5, 31, 3, 5, 3, 5, 11, 43, 3, 5, 31, 3, 5, 3, 5, 11, 31, 3, 5, 3, 5, 11, 31, 11, 43, 31, 3, 5, 43, 599, 11, 3, 5, 31]
private lemma witOk3 : checkWitSlice 303 witSlice3 = true := by rfl
private def witSlice4 : List ℕ := [67, 11, 41, 3, 3, 5, 31, 11, 11, 3, 3, 5, 3, 3, 5, 67, 11, 11, 3, 5, 107, 79, 11, 31, 31, 3, 5, 3, 3, 5, 3, 5, 11, 43, 11, 47, 67, 3, 5, 3, 3, 5, 3, 5, 11, 43, 11, 41, 43, 41, 43, 31, 3, 5, 3, 5, 11, 43, 3, 5, 43, 41, 11, 3, 5, 79, 31, 3, 5, 3, 5, 11, 3, 5, 43, 3, 5, 31, 43, 11, 47, 31, 3, 5, 3, 5, 11, 3, 5, 31, 3, 5, 43, 223, 3, 5, 31, 3, 5, 67]
private lemma witOk4 : checkWitSlice 403 witSlice4 = true := by rfl
private def witSlice5 : List ℕ := [263, 11, 43, 3, 5, 3, 5, 11, 3, 3, 5, 31, 11, 11, 3, 3, 5, 31, 3, 5, 79, 107, 11, 3, 3, 5, 67, 11, 11, 3, 3, 5, 31, 3, 5, 43, 47, 11, 31, 107, 47, 67, 3, 5, 3, 3, 5, 3, 5, 11, 3, 5, 41, 3, 5, 47, 31, 3, 5, 31, 3, 5, 43, 3, 5, 43, 41, 11, 79, 41, 43, 31, 41, 43, 3, 3, 5, 31, 11, 11, 3, 5, 41, 43, 3, 5, 577, 251, 11, 3, 5, 79, 3, 5, 31, 3, 5, 47, 31, 3]
private lemma witOk5 : checkWitSlice 503 witSlice5 = true := by rfl
private def witSlice6 : List ℕ := [5, 79, 47, 11, 43, 3, 5, 3, 5, 11, 3, 5, 43, 3, 3, 5, 67, 3, 5, 31, 263, 11, 79, 3, 5, 43, 41, 11, 3, 5, 43, 31, 11, 41, 43, 47, 41, 3, 3, 5, 3, 5, 11, 3, 3, 5, 67, 3, 5, 3, 3, 5, 3, 5, 11, 67, 11, 31, 3, 3, 5, 31, 3, 5, 31, 47, 11, 43, 41, 41, 43, 41, 31, 31, 47, 67, 31, 41, 41, 3, 5, 41, 3, 5, 47, 3, 5, 79, 79, 3, 5, 67, 107, 11, 67, 107, 31, 79, 3, 5]
private lemma witOk6 : checkWitSlice 603 witSlice6 = true := by rfl
private def witSlice7 : List ℕ := [79, 41, 11, 3, 5, 43, 499, 11, 41, 43, 3, 5, 3, 3, 5, 3, 5, 11, 3, 5, 47, 67, 3, 5, 3, 3, 5, 31, 3, 5, 43, 41, 11, 43, 3, 5, 31, 41, 11, 3, 3, 5, 3, 3, 5, 3, 5, 11, 3, 5, 47, 79, 11, 31, 3, 5, 31, 31, 11, 31, 3, 5, 31, 43, 3, 5, 67, 41, 11, 223, 3, 5, 67, 3, 5, 3, 5, 11, 3, 5, 43, 79, 3, 5, 3, 5, 11, 31, 3, 5, 3, 5, 11, 43, 11, 43, 31, 3, 5, 3]
private lemma witOk7 : checkWitSlice 703 witSlice7 = true := by rfl
private def witSlice8 : List ℕ := [5, 11, 3, 3, 5, 3, 5, 11, 3, 3, 5, 31, 3, 5, 67, 263, 11, 3, 5, 31, 67, 11, 31, 31, 41, 43, 31, 3, 5, 43, 3, 5, 3, 3, 5, 67, 11, 11, 199, 47, 67, 31, 107, 79, 31, 3, 5, 3, 3, 5, 43, 11, 11, 3, 5, 47, 727, 11, 199, 3, 3, 5, 31, 11, 11, 3, 5, 31, 43, 3, 5, 79, 3, 5, 31, 3, 5, 67, 3, 5, 43, 47, 11, 31, 41, 43, 31, 3, 5, 31, 3, 5, 3, 3, 5, 43, 11, 11, 43, 3]
private lemma witOk8 : checkWitSlice 803 witSlice8 = true := by rfl
private def witSlice9 : List ℕ := [5, 31, 251, 11, 3, 5, 31, 31, 11, 41, 3, 5, 41, 31, 3, 5, 79, 107, 11, 43, 263, 47, 3, 5, 31, 67, 11, 107, 31, 3, 5, 67, 3, 5, 3, 3, 5, 3, 3, 5, 223, 11, 11, 3, 5, 107, 31, 11, 31, 3, 5, 31, 3, 5, 41, 3, 5, 31, 43, 11, 47, 67, 41, 31, 3, 3, 5, 67, 11, 11, 67, 41, 43, 3, 3, 5, 79, 11, 11, 31, 467, 67, 223, 41, 41, 3, 5, 31, 3, 5, 79, 199, 3, 5, 43, 3, 5, 3, 3, 5]
private lemma witOk9 : checkWitSlice 903 witSlice9 = true := by rfl
private def witSlice10 : List ℕ := [3, 5, 11, 79, 3, 5, 31, 3, 5, 31, 47, 11, 3, 3, 5, 43, 11, 11, 3, 5, 43, 31, 11, 41, 43, 3, 5, 31, 251, 11, 3, 5, 31, 3, 5, 47, 67, 11, 43, 3, 3, 5, 3, 3, 5, 43, 11, 11, 3, 5, 43, 79, 11, 31, 3, 3, 5, 31, 11, 11, 43, 41, 31, 3, 3, 5, 1429, 3, 5, 3, 3, 5, 67, 11, 11, 3, 5, 31, 31, 3, 5, 31, 41, 11, 31, 47, 41, 43, 3, 5, 43, 47, 11, 31, 41, 43, 67, 47, 41, 43]
private lemma witOk10 : checkWitSlice 1003 witSlice10 = true := by rfl
private def witSlice11 : List ℕ := [3, 5, 3, 5, 11, 3, 5, 41, 43, 3, 5, 67, 251, 11, 31, 107, 31, 3, 3, 5, 3, 5, 11, 31, 3, 5, 79, 47, 11, 43, 263, 31, 3, 3, 5, 3, 5, 11, 31, 3, 5, 67, 3, 5, 43, 3, 5, 3, 5, 11, 67, 11, 41, 3, 3, 5, 31, 11, 11, 31, 263, 31, 43, 251, 41, 3, 5, 31, 3, 3, 5, 67, 3, 5, 3, 5, 11, 3, 5, 31, 79, 11, 31, 31, 3, 5, 31, 3, 5, 3, 3, 5, 43, 3, 5, 3, 5, 11, 3, 5]
private lemma witOk11 : checkWitSlice 1103 witSlice11 = true := by rfl
private def witSlice12 : List ℕ := [67, 31, 11, 31, 3, 5, 41, 3, 5, 31, 3, 5, 31, 43, 11, 43, 67, 3, 5, 3, 5, 11, 3, 5, 31, 67, 11, 43, 3, 5, 43, 31, 3, 5, 223, 3, 5, 3, 5, 11, 199, 11, 31, 199, 47, 79, 31, 41, 43, 31, 3, 5, 43, 599, 11, 43, 41, 43, 1429, 3, 5, 499, 107, 11, 3, 5, 79, 67, 3, 5, 3, 5, 11, 3, 3, 5, 727, 3, 5, 43, 107, 11, 31, 41, 31, 199, 47, 31, 3, 5, 43, 31, 11, 41, 3, 3, 5, 43, 11, 11]
private lemma witOk12 : checkWitSlice 1203 witSlice12 = true := by rfl
private def witSlice13 : List ℕ := [67, 251, 31, 3, 5, 67, 67, 3, 5, 3, 5, 11, 79, 11, 41, 3, 5, 31, 499, 11, 67, 31, 3, 5, 313, 47, 11, 3, 3, 5, 3, 5, 11, 79, 3, 5, 31, 3, 5, 67, 3, 5, 3, 3, 5, 3, 5, 11, 3, 5, 43, 31, 3, 5, 3, 3, 5, 31, 3, 5, 43, 41, 11, 3, 3, 5, 31, 11, 11, 3, 5, 41, 31, 3, 5, 3, 5, 11, 31, 11, 47, 79, 3, 5, 43, 47, 11, 3, 5, 31, 67, 11, 41, 3, 3, 5, 31, 3, 5, 3]
private lemma witOk13 : checkWitSlice 1303 witSlice13 = true := by rfl
private def witSlice14 : List ℕ := [3, 5, 43, 11, 11, 67, 41, 31, 3, 5, 107, 31, 11, 31, 31, 3, 5, 3, 5, 11, 3, 5, 31, 313, 3, 5, 67, 3, 5, 3, 5, 11, 67, 11, 31, 43, 41, 43, 3, 5, 43, 31, 3, 5, 43, 107, 11, 3, 5, 43, 3, 5, 31, 3, 5, 79, 31, 3, 5, 67, 47, 11, 3, 5, 31, 79, 11, 31, 3, 5, 43, 31, 11, 43, 67, 3, 5, 3, 5, 11, 3, 5, 31, 3, 3, 5, 727, 11, 11, 31, 47, 31, 199, 251, 31, 43, 41, 31, 3, 3]
private lemma witOk14 : checkWitSlice 1403 witSlice14 = true := by rfl
private def witSlice15 : List ℕ := [5, 727, 11, 11, 3, 5, 47, 67, 3, 5, 3, 5, 11, 31, 11, 67, 67, 3, 5, 3, 5, 11, 31, 3, 5, 199, 47, 11, 43, 3, 5, 31, 3, 5, 223, 107, 11, 31, 3, 5, 3, 5, 11, 3, 5, 47, 31, 11, 41, 43, 107, 41, 31, 3, 5, 67, 107, 11, 3, 3, 5, 67, 11, 11, 67, 47, 199, 3, 5, 107, 67, 11, 31, 31, 251, 47, 79, 41, 41, 43, 3, 5, 3, 3, 5, 67, 11, 11, 499, 3, 5, 67, 3, 5, 3, 5, 11, 31, 11, 41]
private lemma witOk15 : checkWitSlice 1503 witSlice15 = true := by rfl
private def witSlice16 : List ℕ := [3, 5, 41, 3, 5, 47, 31, 3, 5, 3, 5, 11, 43, 3, 5, 67, 47, 11, 79, 41, 43, 31, 41, 31, 3, 3, 5, 3, 3, 5, 79, 11, 11, 43, 3, 5, 199, 311, 11, 31, 263, 31, 31, 41, 41, 43, 41, 41, 3, 3, 5, 79, 3, 5, 43, 3, 5, 67, 3, 5, 3, 5, 11, 3, 3, 5, 31, 11, 11, 31, 3, 5, 3, 5, 11, 43, 11, 31, 3, 3, 5, 67, 11, 11, 3, 3, 5, 67, 11, 11, 43, 41, 31, 3, 3, 5, 67, 11, 11, 31]
private lemma witOk16 : checkWitSlice 1603 witSlice16 = true := by rfl
private def witSlice17 : List ℕ := [47, 47, 3, 5, 41, 3, 5, 31, 31, 11, 67, 67, 41, 41, 43, 3, 5, 67, 251, 11, 727, 41, 43, 3, 5, 43, 67, 3, 5, 3, 3, 5, 3, 3, 5, 43, 11, 11, 223, 263, 79, 31, 41, 31, 3, 5, 31, 31, 3, 5, 43, 41, 11, 43, 3, 5, 199, 3, 5, 67, 599, 11, 3, 3, 5, 3, 5, 11, 3, 3, 5, 31, 3, 5, 43, 107, 11, 3, 3, 5, 67, 11, 11, 31, 3, 5, 31, 41, 11, 3, 3, 5, 31, 11, 11, 3, 5, 41, 31, 11]
private lemma witOk17 : checkWitSlice 1703 witSlice17 = true := by rfl
private def witSlice18 : List ℕ := [47, 67, 3, 5, 31, 3, 5, 3, 5, 11, 3, 5, 47, 199, 3, 5, 31, 3, 5, 31, 3, 5, 43, 263, 11, 43, 41, 43, 3, 5, 43, 31, 11, 41, 3, 3, 5, 3, 5, 11, 43, 11, 31, 79, 3, 5, 67, 3, 5, 3, 5, 11, 67, 3, 5, 43, 41, 11, 3, 5, 67, 31, 3, 5, 43, 3, 5, 31, 3, 5, 199, 47, 11, 43, 263, 47, 31, 41, 43, 3, 5, 41, 3, 3, 5, 43, 11, 11, 3, 5, 47, 79, 11, 31, 67, 3, 5, 3, 5, 11]
private lemma witOk18 : checkWitSlice 1803 witSlice18 = true := by rfl
private def witSlice19 : List ℕ := [3, 5, 31, 43, 11, 47, 79, 41, 43, 3, 3, 5, 199, 11, 11, 3, 5, 43, 199, 11, 43, 79, 3, 5, 3, 3, 5, 67, 11, 11, 3, 5, 47, 79, 11, 43, 31, 3, 5, 3, 5, 11, 43, 3, 5, 43, 47, 11, 79, 41, 43, 31, 3, 5, 3, 5, 11, 3, 3, 5, 3, 5, 11, 3, 3, 5, 31, 11, 11, 67, 3, 5, 3, 5, 11, 67, 11, 31, 31, 41, 43, 79, 3, 5, 31, 47, 11, 727, 263, 41, 43, 41, 43, 3, 5, 67, 31, 11, 79, 3]
private lemma witOk19 : checkWitSlice 1903 witSlice19 = true := by rfl
private def witSlice20 : List ℕ := [3, 5, 3, 5, 11, 3, 5, 31, 3, 3, 5, 499, 3, 5, 31, 47, 11, 313, 41, 31, 43, 41, 31, 3, 3, 5, 31, 3, 5, 43, 47, 11, 43, 251, 47, 3, 5, 31, 3, 5, 67, 31, 11, 41, 3, 3, 5, 43, 3, 5, 79, 107, 11, 223, 3, 5, 67, 41, 11, 31, 47, 79, 3, 3, 5, 3, 5, 11, 3, 5, 47, 577, 11, 41, 43, 3, 5, 3, 3, 5, 67, 11, 11, 43, 41, 43, 67, 3, 5, 31, 47, 11, 31, 263, 41, 43, 41, 41, 43, 3]
private lemma witOk20 : checkWitSlice 2003 witSlice20 = true := by rfl
private def witSlice21 : List ℕ := [5, 31, 263, 11, 3, 5, 41, 3, 3, 5, 67, 11, 11, 3, 3, 5, 79, 11, 11, 3, 3, 5, 31, 11, 11, 3, 5, 31, 3, 3, 5, 67, 11, 11, 3, 3, 5, 79, 11, 11, 3, 5, 31, 3, 5, 43, 67, 3, 5, 31, 47, 11, 67, 41, 31, 43, 47, 31, 79, 41, 43, 31, 3, 5, 223, 47, 11, 3, 3, 5, 499, 11, 11, 3, 5, 67, 31, 3, 5, 67, 3, 5, 31, 461, 11, 3, 5, 31, 43, 11, 47, 31, 41, 43, 3, 5, 41, 3, 5, 31]
private lemma witOk21 : checkWitSlice 2103 witSlice21 = true := by rfl
private def witSlice22 : List ℕ := [43, 11, 47, 3, 5, 43, 79, 11, 31, 3, 3, 5, 67, 11, 11, 79, 41, 31, 79, 3, 5, 919, 3, 5, 3, 5, 11, 3, 5, 41, 3, 5, 47, 31, 11, 67, 31, 107, 31, 3, 3, 5, 43, 11, 11, 3, 5, 43, 79, 11, 43, 67, 3, 5, 31, 3, 5, 3, 3, 5, 3, 5, 11, 313, 11, 43, 31, 47, 79, 31, 263, 31, 3, 3, 5, 43, 11, 11, 43, 3, 5, 1447, 3, 5, 67, 743, 11, 31, 311, 67, 3, 5, 41, 31, 3, 5, 31, 3, 5, 43]
private lemma witOk22 : checkWitSlice 2203 witSlice22 = true := by rfl
private def witSlice23 : List ℕ := [3, 5, 43, 263, 11, 67, 461, 107, 31, 3, 5, 31, 47, 11, 31, 263, 41, 3, 3, 5, 3, 5, 11, 3, 3, 5, 67, 3, 5, 43, 3, 5, 31, 251, 11, 3, 5, 31, 3, 5, 43, 31, 11, 41, 3, 5, 41, 43, 11, 31, 3, 5, 31, 199, 11, 43, 67, 41, 31, 3, 3, 5, 67, 3, 5, 3, 5, 11, 79, 11, 43, 199, 47, 31, 3, 5, 67, 31, 3, 5, 43, 47, 11, 43, 41, 43, 577, 47, 31, 223, 3, 5, 3, 3, 5, 3, 5, 11, 3, 3]
private lemma witOk23 : checkWitSlice 2303 witSlice23 = true := by rfl
private def witSlice24 : List ℕ := [5, 79, 11, 11, 31, 3, 5, 3, 5, 11, 43, 11, 31, 31, 3, 5, 79, 41, 11, 31, 47, 31, 67, 461, 41, 43, 41, 43, 31, 3, 5, 67, 461, 11, 3, 5, 47, 3, 5, 67, 223, 11, 107, 3, 5, 79, 67, 11, 31, 43, 3, 5, 79, 3, 5, 313, 41, 11, 3, 5, 223, 67, 11, 43, 3, 3, 5, 3, 5, 11, 3, 5, 31, 43, 3, 5, 199, 3, 5, 31, 47, 11, 3, 3, 5, 3, 5, 11, 31, 11, 43, 31, 3, 5, 43, 3, 5, 31, 3, 5]
private lemma witOk24 : checkWitSlice 2403 witSlice24 = true := by rfl
private def witSlice25 : List ℕ := [3, 5, 11, 3, 3, 5, 31, 11, 11, 3, 3, 5, 31, 11, 11, 43, 107, 31, 3, 5, 43, 79, 11, 31, 3, 5, 47, 67, 3, 5, 43, 47, 11, 79, 107, 67, 67, 3, 5, 3, 5, 11, 3, 5, 43, 313, 11, 41, 3, 3, 5, 31, 3, 5, 313, 3, 5, 43, 3, 5, 67, 41, 11, 31, 47, 199, 31, 41, 41, 31, 47, 41, 3, 5, 41, 3, 5, 41, 43, 11, 47, 67, 3, 5, 3, 5, 11, 67, 3, 5, 67, 41, 11, 3, 5, 43, 31, 3, 5, 1621]
private lemma witOk25 : checkWitSlice 2503 witSlice25 = true := by rfl
private def witSlice26 : List ℕ := [107, 11, 31, 3, 5, 223, 47, 11, 43, 251, 47, 31, 3, 5, 3, 3, 5, 3, 5, 11, 67, 11, 41, 43, 107, 47, 31, 107, 31, 3, 5, 31, 43, 11, 41, 3, 5, 43, 3, 3, 5, 79, 11, 11, 67, 107, 67, 3, 5, 31, 3, 5, 31, 3, 5, 43, 199, 11, 41, 43, 3, 5, 223, 251, 11, 3, 5, 31, 223, 11, 43, 67, 3, 5, 3, 5, 11, 79, 11, 31, 43, 107, 47, 313, 41, 43, 31, 47, 31, 3, 5, 41, 3, 5, 43, 3, 5, 67, 3, 5]
private lemma witOk26 : checkWitSlice 2603 witSlice26 = true := by rfl
private def witSlice27 : List ℕ := [727, 199, 3, 5, 67, 3, 5, 3, 3, 5, 79, 11, 11, 199, 3, 5, 31, 3, 5, 3, 3, 5, 31, 3, 5, 43, 41, 11, 31, 47, 47, 31, 461, 31, 3, 5, 41, 3, 3, 5, 3, 5, 11, 43, 11, 47, 67, 107, 31, 3, 3, 5, 3, 5, 11, 67, 11, 41, 3, 3, 5, 79, 3, 5, 3, 5, 11, 313, 11, 41, 43, 41, 31, 31, 47, 79, 31, 3, 5, 43, 3, 5, 43, 3, 5, 3, 5, 11, 79, 3, 5, 31, 107, 11, 3, 5, 41, 31, 11, 31]
private lemma witOk27 : checkWitSlice 2703 witSlice27 = true := by rfl
private def witSlice28 : List ℕ := [43, 107, 41, 31, 41, 43, 199, 47, 31, 43, 3, 5, 67, 41, 11, 67, 47, 67, 3, 3, 5, 67, 3, 5, 3, 3, 5, 3, 3, 5, 43, 11, 11, 3, 5, 107, 31, 11, 31, 31, 3, 5, 31, 3, 5, 3, 5, 11, 43, 3, 5, 67, 41, 11, 3, 5, 67, 3, 5, 31, 43, 11, 41, 31, 41, 43, 79, 3, 5, 3, 3, 5, 67, 3, 5, 67, 41, 11, 79, 47, 107, 31, 251, 31, 31, 107, 41, 31, 3, 5, 3, 5, 11, 43, 3, 5, 1621, 107, 11, 3]
private lemma witOk28 : checkWitSlice 2803 witSlice28 = true := by rfl
private def witSlice29 : List ℕ := [5, 67, 3, 5, 31, 3, 5, 41, 31, 3, 5, 79, 3, 5, 43, 263, 11, 199, 3, 5, 3, 5, 11, 3, 3, 5, 31, 3, 5, 3, 5, 11, 3, 3, 5, 223, 11, 11, 3, 3, 5, 31, 11, 11, 43, 47, 31, 3, 5, 43, 3, 5, 31, 31, 11, 47, 67, 41, 41, 43, 3, 5, 3, 5, 11, 67, 11, 43, 3, 5, 43, 67, 11, 251, 31, 3, 5, 79, 251, 11, 43, 41, 31, 223, 47, 79, 199, 41, 43, 3, 5, 107, 3, 5, 41, 43, 11, 47]
private lemma witOk29 : checkWitSlice 2903 witSlice29 = true := by rfl

private lemma witness_from_slice (l : List ℕ) (n0 n : ℕ)
    (hok : checkWitSlice n0 l = true) (hlo : n0 ≤ n) (hlt : n - n0 < l.length) :
    0 < a n := by
  have hs := checkWitSlice_spec l n0 (n - n0) hlt hok
  have heq : n0 + (n - n0) = n := by omega
  rw [heq] at hs
  exact pos_of_witness (mem_a236568Primes_spec hs.1) hs.2.1 hs.2.2.2

end OeisA236569H1

open OeisA236569H1 in
/-- Proof of `OMA.R_oeis_a236569_R1.H1` (`2 < n ≤ 3000` case of OEIS A236569). -/
theorem OMA.solution : OMA.R_oeis_a236569_R1.H1 := by
  intro n hn hn3000
  by_cases h0 : n < 103
  · exact witness_from_slice witSlice0 3 n witOk0 (by omega) (by simp [witSlice0]; omega)
  by_cases h1 : n < 203
  · exact witness_from_slice witSlice1 103 n witOk1 (by omega) (by simp [witSlice1]; omega)
  by_cases h2 : n < 303
  · exact witness_from_slice witSlice2 203 n witOk2 (by omega) (by simp [witSlice2]; omega)
  by_cases h3 : n < 403
  · exact witness_from_slice witSlice3 303 n witOk3 (by omega) (by simp [witSlice3]; omega)
  by_cases h4 : n < 503
  · exact witness_from_slice witSlice4 403 n witOk4 (by omega) (by simp [witSlice4]; omega)
  by_cases h5 : n < 603
  · exact witness_from_slice witSlice5 503 n witOk5 (by omega) (by simp [witSlice5]; omega)
  by_cases h6 : n < 703
  · exact witness_from_slice witSlice6 603 n witOk6 (by omega) (by simp [witSlice6]; omega)
  by_cases h7 : n < 803
  · exact witness_from_slice witSlice7 703 n witOk7 (by omega) (by simp [witSlice7]; omega)
  by_cases h8 : n < 903
  · exact witness_from_slice witSlice8 803 n witOk8 (by omega) (by simp [witSlice8]; omega)
  by_cases h9 : n < 1003
  · exact witness_from_slice witSlice9 903 n witOk9 (by omega) (by simp [witSlice9]; omega)
  by_cases h10 : n < 1103
  · exact witness_from_slice witSlice10 1003 n witOk10 (by omega) (by simp [witSlice10]; omega)
  by_cases h11 : n < 1203
  · exact witness_from_slice witSlice11 1103 n witOk11 (by omega) (by simp [witSlice11]; omega)
  by_cases h12 : n < 1303
  · exact witness_from_slice witSlice12 1203 n witOk12 (by omega) (by simp [witSlice12]; omega)
  by_cases h13 : n < 1403
  · exact witness_from_slice witSlice13 1303 n witOk13 (by omega) (by simp [witSlice13]; omega)
  by_cases h14 : n < 1503
  · exact witness_from_slice witSlice14 1403 n witOk14 (by omega) (by simp [witSlice14]; omega)
  by_cases h15 : n < 1603
  · exact witness_from_slice witSlice15 1503 n witOk15 (by omega) (by simp [witSlice15]; omega)
  by_cases h16 : n < 1703
  · exact witness_from_slice witSlice16 1603 n witOk16 (by omega) (by simp [witSlice16]; omega)
  by_cases h17 : n < 1803
  · exact witness_from_slice witSlice17 1703 n witOk17 (by omega) (by simp [witSlice17]; omega)
  by_cases h18 : n < 1903
  · exact witness_from_slice witSlice18 1803 n witOk18 (by omega) (by simp [witSlice18]; omega)
  by_cases h19 : n < 2003
  · exact witness_from_slice witSlice19 1903 n witOk19 (by omega) (by simp [witSlice19]; omega)
  by_cases h20 : n < 2103
  · exact witness_from_slice witSlice20 2003 n witOk20 (by omega) (by simp [witSlice20]; omega)
  by_cases h21 : n < 2203
  · exact witness_from_slice witSlice21 2103 n witOk21 (by omega) (by simp [witSlice21]; omega)
  by_cases h22 : n < 2303
  · exact witness_from_slice witSlice22 2203 n witOk22 (by omega) (by simp [witSlice22]; omega)
  by_cases h23 : n < 2403
  · exact witness_from_slice witSlice23 2303 n witOk23 (by omega) (by simp [witSlice23]; omega)
  by_cases h24 : n < 2503
  · exact witness_from_slice witSlice24 2403 n witOk24 (by omega) (by simp [witSlice24]; omega)
  by_cases h25 : n < 2603
  · exact witness_from_slice witSlice25 2503 n witOk25 (by omega) (by simp [witSlice25]; omega)
  by_cases h26 : n < 2703
  · exact witness_from_slice witSlice26 2603 n witOk26 (by omega) (by simp [witSlice26]; omega)
  by_cases h27 : n < 2803
  · exact witness_from_slice witSlice27 2703 n witOk27 (by omega) (by simp [witSlice27]; omega)
  by_cases h28 : n < 2903
  · exact witness_from_slice witSlice28 2803 n witOk28 (by omega) (by simp [witSlice28]; omega)
  exact witness_from_slice witSlice29 2903 n witOk29 (by omega) (by simp [witSlice29]; omega)
