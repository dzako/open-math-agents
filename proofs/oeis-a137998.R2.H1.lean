import OMAReductions.R_oeis_a137998_R2
import Mathlib

-- Step oeis-a137998.R2.H1: for every n < 5^12 other than 4, one of the last 38 decimal digits of 16^n is 1, 2, 4 or 8.

/-!
A verified search over residue classes instead of 244140625 separate cases.

The last j+1 decimal digits of 16^n depend only on n modulo 5^j once 16^(5^j) fixes them, so the
exponents are split by n mod 5, then n mod 25, and so on up to n mod 5^12. For a class
n = r (mod s), s = 5^j, the search keeps v = 16^r mod 10^38 and p = 16^s mod 10^38. If digit j of
v is 1, 2, 4 or 8 and v * p = v modulo 10^(j+1), then 16^n has the same digit j for every n in the
class (induction on (n - r) / s), and the class is closed. Otherwise the class is split into the
five classes modulo 5 s. At depth 12 a class is the single exponent r, and digits 12 to 37 of v
(then digits 0 to 11) are inspected directly; r = 4 is the one exception (16^4 = 65536).

`sound` proves that a successful search gives the statement for every exponent of the class;
the search itself (about 1.8 million classes) is evaluated by the kernel. To keep the kernel's
memory small the tree is cut at depth 4: `t4_r` settles the class r modulo 625 (or a class closed
earlier), and `split5` joins five classes into one.
No number theory is assumed: the congruence that justifies closing a class is checked by the
search at that class. The lemma `digit_mod` is taken from the reduction file (credit @IvanWest33).
-/

namespace A137998

def M : ℕ := 100000000000000000000000000000000000000

theorem hM38 : M = 10^38 := by norm_num [M]

/-- The digit `c` is 1, 2, 4 or 8 (278 = 2 + 4 + 16 + 256). -/
def gd (c : ℕ) : Bool := Nat.beq ((278 / Nat.pow 2 c) % 2) 1

/-- One of the lowest `k` decimal digits of `v` is 1, 2, 4 or 8. -/
def hit : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, v => gd (v % 10) || hit k (v / 10)

/-- Search over the residue classes `n ≡ r (mod s)`, `s = 5^j`, with `v = 16^r % M`, `p = 16^s % M`,
`T = 10^j`. A class is closed when digit `j` of `v` is 1, 2, 4 or 8 and `16^s` fixes `v` modulo
`10^(j+1)`; otherwise it is split into five classes modulo `5 s`. -/
def chk : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, r, v, _ => Nat.beq r 4 || hit 26 (v / 1000000000000) || hit 12 v
  | d+1, s, p, r, v, T =>
      (gd (v / T % 10) && Nat.beq (v * p % (10*T)) (v % (10*T))) ||
      (chk d (5*s) (Nat.pow p 5 % M) r v (10*T) &&
       chk d (5*s) (Nat.pow p 5 % M) (r+s) (v*p % M) (10*T) &&
       chk d (5*s) (Nat.pow p 5 % M) (r+2*s) (v*Nat.pow p 2 % M) (10*T) &&
       chk d (5*s) (Nat.pow p 5 % M) (r+3*s) (v*Nat.pow p 3 % M) (10*T) &&
       chk d (5*s) (Nat.pow p 5 % M) (r+4*s) (v*Nat.pow p 4 % M) (10*T))

def Good (n : ℕ) : Prop := ∃ j < 38, (16^n % 10^38 / 10^j) % 10 ∈ ([1,2,4,8] : List ℕ)

theorem digit_mod {x i w : ℕ} (h : i < w) : x % 10^w / 10^i % 10 = x / 10^i % 10 := by
  obtain ⟨b, rfl⟩ : ∃ b, w = i + (b+1) := ⟨w-i-1, by omega⟩
  rw [pow_add, Nat.mod_mul_right_div_self, pow_succ, Nat.mod_mod_of_dvd _ (dvd_mul_left 10 (10^b))]

theorem gd_spec (c : ℕ) (hc : c < 10) (h : gd c = true) : c ∈ ([1,2,4,8] : List ℕ) := by
  have h' : (278 / 2^c) % 2 = 1 := Nat.eq_of_beq_eq_true h
  interval_cases c <;> simp_all

theorem hit_spec : ∀ k v, hit k v = true → ∃ i < k, (v / 10^i) % 10 ∈ ([1,2,4,8] : List ℕ) := by
  intro k
  induction k with
  | zero => intro v h; simp [hit] at h
  | succ k ih =>
    intro v h
    simp only [hit, Bool.or_eq_true] at h
    rcases h with h | h
    · refine ⟨0, by omega, ?_⟩
      rw [pow_zero, Nat.div_one]
      exact gd_spec _ (Nat.mod_lt _ (by norm_num)) h
    · obtain ⟨i, hi, hm⟩ := ih (v / 10) h
      refine ⟨i+1, by omega, ?_⟩
      rwa [pow_succ', ← Nat.div_div_eq_div_mul]

/-- Every exponent `n < s * 5^d` in the class `n ≡ r (mod s)` is 4 or has a digit 1, 2, 4, 8. -/
def P (d s r : ℕ) : Prop := ∀ n, n < s * 5^d → n % s = r → n = 4 ∨ Good n

theorem split5 (d s r : ℕ) (h0 : P d (5*s) r) (h1 : P d (5*s) (r+s)) (h2 : P d (5*s) (r+2*s))
    (h3 : P d (5*s) (r+3*s)) (h4 : P d (5*s) (r+4*s)) : P (d+1) s r := by
  intro n hn hr
  have hlt : n < 5*s * 5^d := by rw [pow_succ] at hn; linarith
  have hmod : n % (5*s) = r + s * (n / s % 5) := by rw [mul_comm 5 s, Nat.mod_mul, hr]
  have h5 : n / s % 5 < 5 := Nat.mod_lt _ (by norm_num)
  generalize n / s % 5 = i at hmod h5
  interval_cases i
  · exact h0 n hlt (by simpa using hmod)
  · exact h1 n hlt (by simpa using hmod)
  · exact h2 n hlt (by rw [hmod]; ring)
  · exact h3 n hlt (by rw [hmod]; ring)
  · exact h4 n hlt (by rw [hmod]; ring)

theorem sound : ∀ d s p r v j, 0 < s → p = 16^s % M → v = 16^r % M → j + d ≤ 37 →
    chk d s p r v (10^j) = true → P d s r := by
  intro d
  induction d with
  | zero =>
    intro s p r v j hs hp hv he h n hn hr
    simp only [chk, Bool.or_eq_true] at h
    have hnr : n = r := by
      rw [pow_zero, mul_one] at hn
      rw [← hr, Nat.mod_eq_of_lt hn]
    rcases h with (h | h) | h
    · left; rw [hnr]; exact Nat.eq_of_beq_eq_true h
    · right
      obtain ⟨i, hi, hm⟩ := hit_spec 26 _ h
      refine ⟨12 + i, by omega, ?_⟩
      rw [hnr, pow_add, ← Nat.div_div_eq_div_mul]; rw [hv, hM38] at hm; norm_num at hm ⊢; exact hm
    · right
      obtain ⟨i, hi, hm⟩ := hit_spec 12 v h
      refine ⟨i, by omega, ?_⟩
      rw [hnr]; rw [hv, hM38] at hm; exact hm
  | succ d ih =>
    intro s p r v j hs hp hv he h n hn hr
    have hM : (10:ℕ)^(j+1) ∣ M := by rw [hM38]; exact pow_dvd_pow 10 (by omega)
    have hT : 10 * 10^j = 10^(j+1) := (pow_succ' 10 j).symm
    simp only [chk, Nat.pow_eq, Bool.or_eq_true, Bool.and_eq_true, hT] at h
    rcases h with ⟨h1, h2⟩ | ⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩
    · right
      have h2' : v * p % 10^(j+1) = v % 10^(j+1) := Nat.eq_of_beq_eq_true h2
      have hp' : 16^s % 10^(j+1) = p % 10^(j+1) := by rw [hp, Nat.mod_mod_of_dvd _ hM]
      have key : ∀ t, 16^(r + s*t) % 10^(j+1) = v % 10^(j+1) := by
        intro t
        induction t with
        | zero => rw [mul_zero, add_zero, hv, Nat.mod_mod_of_dvd _ hM]
        | succ t iht =>
          have e1 : r + s*(t+1) = (r + s*t) + s := by ring
          calc 16^(r + s*(t+1)) % 10^(j+1)
                = (16^(r+s*t) % 10^(j+1)) * (16^s % 10^(j+1)) % 10^(j+1) := by
                rw [e1, pow_add, Nat.mul_mod]
            _ = (v % 10^(j+1)) * (p % 10^(j+1)) % 10^(j+1) := by rw [iht, hp']
            _ = v * p % 10^(j+1) := (Nat.mul_mod _ _ _).symm
            _ = v % 10^(j+1) := h2'
      have hm := gd_spec _ (Nat.mod_lt _ (by norm_num)) h1
      have hn' : n = r + s * (n / s) := by rw [← hr]; exact (Nat.mod_add_div n s).symm
      refine ⟨j, by omega, ?_⟩
      rw [digit_mod (by omega : j < 38), ← digit_mod (Nat.lt_succ_self j), hn', key,
        digit_mod (Nat.lt_succ_self j)]
      exact hm
    · have hp5 : p^5 % M = 16^(5*s) % M := by rw [hp, ← Nat.pow_mod, ← pow_mul, mul_comm]
      have hlt : n < 5*s * 5^d := by rw [pow_succ] at hn; linarith
      have hmod : n % (5*s) = r + s * (n / s % 5) := by rw [mul_comm 5 s, Nat.mod_mul, hr]
      have hv' : ∀ i, v * p^i % M = 16^(r + i*s) % M := by
        intro i
        rw [hv, hp, pow_add, pow_mul', Nat.mul_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      have h5 : n / s % 5 < 5 := Nat.mod_lt _ (by norm_num)
      generalize n / s % 5 = i at hmod h5
      interval_cases i
      · exact ih (5*s) _ r v (j+1) (by omega) hp5 hv (by omega) c0 n hlt (by simpa using hmod)
      · exact ih (5*s) _ (r+s) _ (j+1) (by omega) hp5 (by simpa using hv' 1) (by omega) c1 n hlt
          (by simpa using hmod)
      · exact ih (5*s) _ (r+2*s) _ (j+1) (by omega) hp5 (hv' 2) (by omega) c2 n hlt
          (by rw [hmod]; ring)
      · exact ih (5*s) _ (r+3*s) _ (j+1) (by omega) hp5 (hv' 3) (by omega) c3 n hlt
          (by rw [hmod]; ring)
      · exact ih (5*s) _ (r+4*s) _ (j+1) (by omega) hp5 (hv' 4) (by omega) c4 n hlt
          (by rw [hmod]; ring)

theorem hp0 : 16 = 16^1 % M := by decide +kernel
theorem hp1 : 1048576 = 16^5 % M := by decide +kernel
theorem hp2 : 1267650600228229401496703205376 = 16^25 % M := by decide +kernel
theorem hp3 : 60071009217256545885393053328527589376 = 16^125 % M := by decide +kernel
theorem hp4 : 86263597879792176338220932619489509376 = 16^625 % M := by decide +kernel
theorem t4_0 : P 8 625 0 :=
  sound 8 625 86263597879792176338220932619489509376 0 1 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_125 : P 8 625 125 :=
  sound 8 625 86263597879792176338220932619489509376 125 60071009217256545885393053328527589376 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_250 : P 8 625 250 :=
  sound 8 625 86263597879792176338220932619489509376 250 42167660429831652624386837205668069376 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_375 : P 8 625 375 :=
  sound 8 625 86263597879792176338220932619489509376 375 58880434182538386715523683713208549376 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_500 : P 8 625 500 :=
  sound 8 625 86263597879792176338220932619489509376 500 822842770817965453762184851149029376 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_0 : P 9 125 0 :=
  split5 8 125 0 t4_0 t4_125 t4_250 t4_375 t4_500
theorem t4_25 : P 8 625 25 :=
  sound 8 625 86263597879792176338220932619489509376 25 1267650600228229401496703205376 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_150 : P 8 625 150 :=
  sound 8 625 86263597879792176338220932619489509376 150 74834113963687061181803401509523685376 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_275 : P 8 625 275 :=
  sound 8 625 86263597879792176338220932619489509376 275 75437183658467465148948790552744165376 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_400 : P 8 625 400 :=
  sound 8 625 86263597879792176338220932619489509376 400 46788246559538970957296160626364645376 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_525 : P 8 625 525 :=
  sound 8 625 86263597879792176338220932619489509376 525 6567217223554270198636103730385125376 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_25 : P 9 125 25 :=
  split5 8 125 25 t4_25 t4_150 t4_275 t4_400 t4_525
theorem t3_50 : P 9 125 50 :=
  sound 9 125 60071009217256545885393053328527589376 50 62092341162602522202993782792835301376 3 (by norm_num) hp3 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_75 : P 8 625 75 :=
  sound 8 625 86263597879792176338220932619489509376 75 50636140449354381299763336706183397376 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_200 : P 8 625 200 :=
  sound 8 625 86263597879792176338220932619489509376 200 35886601981690748037476461291163877376 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_325 : P 8 625 325 :=
  sound 8 625 86263597879792176338220932619489509376 325 68983831207677967583314011706544357376 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_450 : P 8 625 450 :=
  sound 8 625 86263597879792176338220932619489509376 450 91039551943299284254570579952324837376 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_575 : P 8 625 575 :=
  sound 8 625 86263597879792176338220932619489509376 575 97916350226373873852700758028505317376 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_75 : P 9 125 75 :=
  split5 8 125 75 t4_75 t4_200 t4_325 t4_450 t4_575
theorem t4_100 : P 8 625 100 :=
  sound 8 625 86263597879792176338220932619489509376 100 29645353280137831435903171972747493376 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_225 : P 8 625 225 :=
  sound 8 625 86263597879792176338220932619489509376 225 14350380272583623832617294363807973376 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_350 : P 8 625 350 :=
  sound 8 625 86263597879792176338220932619489509376 350 15740681597522011228581960985268453376 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_475 : P 8 625 475 :=
  sound 8 625 86263597879792176338220932619489509376 475 93530763462305632493923763837128933376 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_600 : P 8 625 600 :=
  sound 8 625 86263597879792176338220932619489509376 600 99965267987276097342929294919389413376 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_100 : P 9 125 100 :=
  split5 8 125 100 t4_100 t4_225 t4_350 t4_475 t4_600
theorem t2_0 : P 10 25 0 :=
  split5 9 25 0 t3_0 t3_25 t3_50 t3_75 t3_100
theorem t3_5 : P 9 125 5 :=
  sound 9 125 60071009217256545885393053328527589376 5 1048576 3 (by norm_num) hp3 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_30 : P 9 125 30 :=
  sound 9 125 60071009217256545885393053328527589376 30 1329227995784915872903807060280344576 3 (by norm_num) hp3 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_55 : P 8 625 55 :=
  sound 8 625 86263597879792176338220932619489509376 55 38726917102321526408785780068975640576 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_180 : P 8 625 180 :=
  sound 8 625 86263597879792176338220932619489509376 180 22016587311577585463592732098692120576 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_305 : P 8 625 305 :=
  sound 8 625 86263597879792176338220932619489509376 305 60032508486023552445858223238808600576 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_430 : P 8 625 430 :=
  sound 8 625 86263597879792176338220932619489509376 430 32178212988775702754451245489325080576 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_555 : P 8 625 555 :=
  sound 8 625 86263597879792176338220932619489509376 555 78293926714572854984400790850241560576 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_55 : P 9 125 55 :=
  split5 8 125 55 t4_55 t4_180 t4_305 t4_430 t4_555
theorem t4_80 : P 8 625 80 :=
  sound 8 625 86263597879792176338220932619489509376 80 41607822219725780640550022962086936576 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_205 : P 8 625 205 :=
  sound 8 625 86263597879792176338220932619489509376 205 29559553357814144917874843453883416576 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_330 : P 8 625 330 :=
  sound 8 625 86263597879792176338220932619489509376 330 89792422132536641073139201456079896576 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_455 : P 8 625 455 :=
  sound 8 625 86263597879792176338220932619489509376 455 89218496990286520600444088968676376576 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_580 : P 8 625 580 :=
  sound 8 625 86263597879792176338220932619489509376 580 34854970211148969550050497991672856576 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_80 : P 9 125 80 :=
  split5 8 125 80 t4_80 t4_205 t4_330 t4_455 t4_580
theorem t3_105 : P 9 125 105 :=
  sound 9 125 60071009217256545885393053328527589376 105 5961073806735733604454495675614232576 3 (by norm_num) hp3 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t2_5 : P 10 25 5 :=
  split5 9 25 5 t3_5 t3_30 t3_55 t3_80 t3_105
theorem t4_10 : P 8 625 10 :=
  sound 8 625 86263597879792176338220932619489509376 10 1099511627776 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_135 : P 8 625 135 :=
  sound 8 625 86263597879792176338220932619489509376 135 12844395439751206812144692131084107776 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_260 : P 8 625 260 :=
  sound 8 625 86263597879792176338220932619489509376 260 9824206687753689912418253153056587776 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_385 : P 8 625 385 :=
  sound 8 625 86263597879792176338220932619489509376 385 413493190419727789712076165429067776 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_510 : P 8 625 510 :=
  sound 8 625 86263597879792176338220932619489509376 510 45775307050594328881077553168201547776 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_10 : P 9 125 10 :=
  split5 8 125 10 t4_10 t4_135 t4_260 t4_385 t4_510
theorem t4_35 : P 8 625 35 :=
  sound 8 625 86263597879792176338220932619489509376 35 96574908163946345982392040522594123776 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_160 : P 8 625 160 :=
  sound 8 625 86263597879792176338220932619489509376 160 88251994674360264950082874192246603776 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_285 : P 8 625 285 :=
  sound 8 625 86263597879792176338220932619489509376 285 58629451457234995914228056252299083776 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_410 : P 8 625 410 :=
  sound 8 625 86263597879792176338220932619489509376 410 63525657364690554009350978702751563776 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_535 : P 8 625 535 :=
  sound 8 625 86263597879792176338220932619489509376 535 28738914378109267678135033543604043776 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_35 : P 9 125 35 :=
  split5 8 125 35 t4_35 t4_160 t4_285 t4_410 t4_535
theorem t4_60 : P 8 625 60 :=
  sound 8 625 86263597879792176338220932619489509376 60 15827483896875618958121606201292619776 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_185 : P 8 625 185 :=
  sound 8 625 86263597879792176338220932619489509376 185 65056824778255072212653118189025099776 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_310 : P 8 625 310 :=
  sound 8 625 86263597879792176338220932619489509376 310 47618240632529468232290856967157579776 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_435 : P 8 625 435 :=
  sound 8 625 86263597879792176338220932619489509376 435 1862918471291451469190214535690059776 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_560 : P 8 625 560 :=
  sound 8 625 86263597879792176338220932619489509376 560 32498659945988123043666582894622539776 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_60 : P 9 125 60 :=
  split5 8 125 60 t4_60 t4_185 t4_310 t4_435 t4_560
theorem t4_85 : P 8 625 85 :=
  sound 8 625 86263597879792176338220932619489509376 85 63791871180160945380877493271607115776 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_210 : P 8 625 210 :=
  sound 8 625 86263597879792176338220932619489509376 210 38221723324821405531849499257419595776 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_335 : P 8 625 335 :=
  sound 8 625 86263597879792176338220932619489509376 335 78830046740949908011306010433632075776 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_460 : P 8 625 460 :=
  sound 8 625 86263597879792176338220932619489509376 460 74700086678625131261034418800244555776 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_585 : P 8 625 585 :=
  sound 8 625 86263597879792176338220932619489509376 585 85244125741894913750982116357257035776 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_85 : P 9 125 85 :=
  split5 8 125 85 t4_85 t4_210 t4_335 t4_460 t4_585
theorem t3_110 : P 9 125 110 :=
  sound 9 125 60071009217256545885393053328527589376 110 38927971728600024477257552869537611776 3 (by norm_num) hp3 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t2_10 : P 10 25 10 :=
  split5 9 25 10 t3_10 t3_35 t3_60 t3_85 t3_110
theorem t4_15 : P 8 625 15 :=
  sound 8 625 86263597879792176338220932619489509376 15 1152921504606846976 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_140 : P 8 625 140 :=
  sound 8 625 86263597879792176338220932619489509376 140 24792632561434251432696043649395326976 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_265 : P 8 625 265 :=
  sound 8 625 86263597879792176338220932619489509376 265 27351818013153603882218219464583806976 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_390 : P 8 625 390 :=
  sound 8 625 86263597879792176338220932619489509376 390 79035637556486825129977240950172286976 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_515 : P 8 625 515 :=
  sound 8 625 86263597879792176338220932619489509376 515 88365883999000804776390900106160766976 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_15 : P 9 125 15 :=
  split5 8 125 15 t4_15 t4_140 t4_265 t4_390 t4_515
theorem t3_40 : P 9 125 40 :=
  sound 9 125 60071009217256545885393053328527589376 40 30902918203684832716283019655932542976 3 (by norm_num) hp3 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_65 : P 9 125 65 :=
  sound 9 125 60071009217256545885393053328527589376 65 19754650249024631321344126610074238976 3 (by norm_num) hp3 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_90 : P 9 125 90 :=
  sound 9 125 60071009217256545885393053328527589376 90 25114608443463698998384768703031934976 3 (by norm_num) hp3 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_115 : P 8 625 115 :=
  sound 8 625 86263597879792176338220932619489509376 115 36883288499266264815757728270805630976 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_240 : P 8 625 240 :=
  sound 8 625 86263597879792176338220932619489509376 240 27738803104277547081828589991914110976 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_365 : P 8 625 365 :=
  sound 8 625 86263597879792176338220932619489509376 365 86396683853908034902071938983422590976 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_490 : P 8 625 490 :=
  sound 8 625 86263597879792176338220932619489509376 490 92637319731148475368873567245331070976 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_615 : P 8 625 615 :=
  sound 8 625 86263597879792176338220932619489509376 615 94968552613760278834779266777639550976 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_115 : P 9 125 115 :=
  split5 8 125 115 t4_115 t4_240 t4_365 t4_490 t4_615
theorem t2_15 : P 10 25 15 :=
  split5 9 25 15 t3_15 t3_40 t3_65 t3_90 t3_115
theorem t2_20 : P 10 25 20 :=
  sound 10 25 1267650600228229401496703205376 20 1208925819614629174706176 2 (by norm_num) hp2 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t1_0 : P 11 5 0 :=
  split5 10 5 0 t2_0 t2_5 t2_10 t2_15 t2_20
theorem t1_1 : P 11 5 1 :=
  sound 11 5 1048576 1 16 1 (by norm_num) hp1 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t2_2 : P 10 25 2 :=
  sound 10 25 1267650600228229401496703205376 2 256 2 (by norm_num) hp2 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t2_7 : P 10 25 7 :=
  sound 10 25 1267650600228229401496703205376 7 268435456 2 (by norm_num) hp2 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_12 : P 8 625 12 :=
  sound 8 625 86263597879792176338220932619489509376 12 281474976710656 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_137 : P 8 625 137 :=
  sound 8 625 86263597879792176338220932619489509376 137 88165232576308943909041185557531590656 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_262 : P 8 625 262 :=
  sound 8 625 86263597879792176338220932619489509376 262 14996912064944617579072807182486470656 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_387 : P 8 625 387 :=
  sound 8 625 86263597879792176338220932619489509376 387 5854256747450314166291498349841350656 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_512 : P 8 625 512 :=
  sound 8 625 86263597879792176338220932619489509376 512 18478604952148193555853611059596230656 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_12 : P 9 125 12 :=
  split5 8 125 12 t4_12 t4_137 t4_262 t4_387 t4_512
theorem t4_37 : P 8 625 37 :=
  sound 8 625 86263597879792176338220932619489509376 37 23176489970264571492362373784095686656 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_162 : P 8 625 162 :=
  sound 8 625 86263597879792176338220932619489509376 162 92510636636227827221215793215130566656 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_287 : P 8 625 287 :=
  sound 8 625 86263597879792176338220932619489509376 287 9139573052158954042382400588565446656 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_412 : P 8 625 412 :=
  sound 8 625 86263597879792176338220932619489509376 412 62568285360781826393850547904400326656 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_537 : P 8 625 537 :=
  sound 8 625 86263597879792176338220932619489509376 537 57162080795972525602568587162635206656 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_37 : P 9 125 37 :=
  split5 8 125 37 t4_37 t4_162 t4_287 t4_412 t4_537
theorem t3_62 : P 9 125 62 :=
  sound 9 125 60071009217256545885393053328527589376 62 51835877600158453279131187530910662656 3 (by norm_num) hp3 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_87 : P 9 125 87 :=
  sound 9 125 60071009217256545885393053328527589376 87 30719022121202017504638277531421638656 3 (by norm_num) hp3 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_112 : P 9 125 112 :=
  sound 9 125 60071009217256545885393053328527589376 112 65560762521606266177933534601628614656 3 (by norm_num) hp3 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t2_12 : P 10 25 12 :=
  split5 9 25 12 t3_12 t3_37 t3_62 t3_87 t3_112
theorem t2_17 : P 10 25 17 :=
  sound 10 25 1267650600228229401496703205376 17 295147905179352825856 2 (by norm_num) hp2 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_22 : P 9 125 22 :=
  sound 9 125 60071009217256545885393053328527589376 22 309485009821345068724781056 3 (by norm_num) hp3 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_47 : P 8 625 47 :=
  sound 8 625 86263597879792176338220932619489509376 47 39736838950479151006397215279002157056 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_172 : P 8 625 172 :=
  sound 8 625 86263597879792176338220932619489509376 172 92919480386659639727225896311829037056 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_297 : P 8 625 297 :=
  sound 8 625 86263597879792176338220932619489509376 297 56956110233448564188094705447055917056 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_422 : P 8 625 422 :=
  sound 8 625 86263597879792176338220932619489509376 422 86497370300856002836668794684682797056 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_547 : P 8 625 547 :=
  sound 8 625 86263597879792176338220932619489509376 547 42981370254022517873573316024709677056 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_47 : P 9 125 47 :=
  split5 8 125 47 t4_47 t4_172 t4_297 t4_422 t4_547
theorem t4_72 : P 8 625 72 :=
  sound 8 625 86263597879792176338220932619489509376 72 47717440463976893159497012533375533056 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_197 : P 8 625 197 :=
  sound 8 625 86263597879792176338220932619489509376 197 74642550439936936217782587026682413056 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_322 : P 8 625 322 :=
  sound 8 625 86263597879792176338220932619489509376 322 45304927693165937003804520022389293056 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_447 : P 8 625 447 :=
  sound 8 625 86263597879792176338220932619489509376 447 12180429578111157051819963520496173056 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_572 : P 8 625 572 :=
  sound 8 625 86263597879792176338220932619489509376 572 35912577233941985809046069521003053056 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_72 : P 9 125 72 :=
  split5 8 125 72 t4_72 t4_197 t4_322 t4_447 t4_572
theorem t4_97 : P 8 625 97 :=
  sound 8 625 86263597879792176338220932619489509376 97 69782628260078158650252906047844909056 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_222 : P 8 625 222 :=
  sound 8 625 86263597879792176338220932619489509376 222 42337487885808736236287260081631789056 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_347 : P 8 625 347 :=
  sound 8 625 86263597879792176338220932619489509376 347 99271421064843145022272603017818669056 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_472 : P 8 625 472 :=
  sound 8 625 86263597879792176338220932619489509376 472 93333381534048414461058086856405549056 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_597 : P 8 625 597 :=
  sound 8 625 86263597879792176338220932619489509376 597 2465811833004706078452863597392429056 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_97 : P 9 125 97 :=
  split5 8 125 97 t4_97 t4_222 t4_347 t4_472 t4_597
theorem t4_122 : P 8 625 122 :=
  sound 8 625 86263597879792176338220932619489509376 122 67080095461234681773897801038410285056 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_247 : P 8 625 247 :=
  sound 8 625 86263597879792176338220932619489509376 247 60190958901472126868316500692677165056 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_372 : P 8 625 372 :=
  sound 8 625 86263597879792176338220932619489509376 372 27211640731001596285819219649344045056 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_497 : P 8 625 497 :=
  sound 8 625 86263597879792176338220932619489509376 497 64648638389348344229847109908410925056 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_622 : P 8 625 622 :=
  sound 8 625 86263597879792176338220932619489509376 622 26534732323701121136801323469877805056 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_122 : P 9 125 122 :=
  split5 8 125 122 t4_122 t4_247 t4_372 t4_497 t4_622
theorem t2_22 : P 10 25 22 :=
  split5 9 25 22 t3_22 t3_47 t3_72 t3_97 t3_122
theorem t1_2 : P 11 5 2 :=
  split5 10 5 2 t2_2 t2_7 t2_12 t2_17 t2_22
theorem t3_3 : P 9 125 3 :=
  sound 9 125 60071009217256545885393053328527589376 3 4096 3 (by norm_num) hp3 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_28 : P 8 625 28 :=
  sound 8 625 86263597879792176338220932619489509376 28 5192296858534827628530496329220096 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_153 : P 8 625 153 :=
  sound 8 625 86263597879792176338220932619489509376 153 20530795262202600666732583009015300096 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_278 : P 8 625 278 :=
  sound 8 625 86263597879792176338220932619489509376 278 90704265082737250094246104040101380096 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_403 : P 8 625 403 :=
  sound 8 625 86263597879792176338220932619489509376 403 44657907871625041085073925589587460096 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_528 : P 8 625 528 :=
  sound 8 625 86263597879792176338220932619489509376 528 99321747678290733613480879657473540096 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_28 : P 9 125 28 :=
  split5 8 125 28 t4_28 t4_153 t4_278 t4_403 t4_528
theorem t4_53 : P 8 625 53 :=
  sound 8 625 86263597879792176338220932619489509376 53 30229402019930943462534319453394436096 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_178 : P 8 625 178 :=
  sound 8 625 86263597879792176338220932619489509376 178 93054752294185849943217159109760516096 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_303 : P 8 625 303 :=
  sound 8 625 86263597879792176338220932619489509376 303 63906376986273529501741633684526596096 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_428 : P 8 625 428 :=
  sound 8 625 86263597879792176338220932619489509376 428 64969446144487405088884575177692676096 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_553 : P 8 625 553 :=
  sound 8 625 86263597879792176338220932619489509376 553 32727710651228800214782815589258756096 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_53 : P 9 125 53 :=
  split5 8 125 53 t4_53 t4_178 t4_303 t4_428 t4_553
theorem t3_78 : P 9 125 78 :=
  sound 9 125 60071009217256545885393053328527589376 78 5631280555545803830627148527195652096 3 (by norm_num) hp3 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_103 : P 9 125 103 :=
  sound 9 125 60071009217256545885393053328527589376 103 27367035444557561459392400373732868096 3 (by norm_num) hp3 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t2_3 : P 10 25 3 :=
  split5 9 25 3 t3_3 t3_28 t3_53 t3_78 t3_103
theorem t2_8 : P 10 25 8 :=
  sound 10 25 1267650600228229401496703205376 8 4294967296 2 (by norm_num) hp2 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t2_13 : P 10 25 13 :=
  sound 10 25 1267650600228229401496703205376 13 4503599627370496 2 (by norm_num) hp2 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_18 : P 8 625 18 :=
  sound 8 625 86263597879792176338220932619489509376 18 4722366482869645213696 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_143 : P 8 625 143 :=
  sound 8 625 86263597879792176338220932619489509376 143 50622971634693868322994787923259293696 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_268 : P 8 625 268 :=
  sound 8 625 86263597879792176338220932619489509376 268 33046581877161501565826926935273373696 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_393 : P 8 625 393 :=
  sound 8 625 86263597879792176338220932619489509376 393 29971431370035732386778931905687453696 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_518 : P 8 625 518 :=
  sound 8 625 86263597879792176338220932619489509376 518 46660859907296364097126834834501533696 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_18 : P 9 125 18 :=
  split5 8 125 18 t4_18 t4_143 t4_268 t4_393 t4_518
theorem t4_43 : P 8 625 43 :=
  sound 8 625 86263597879792176338220932619489509376 43 78352962293074805895248510699696029696 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_168 : P 8 625 168 :=
  sound 8 625 86263597879792176338220932619489509376 168 33143507682501017145381579984990109696 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_293 : P 8 625 293 :=
  sound 8 625 86263597879792176338220932619489509376 293 91243850038303122689272889628684189696 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_418 : P 8 625 418 :=
  sound 8 625 86263597879792176338220932619489509376 418 38247474630284131713910471630778269696 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_543 : P 8 625 543 :=
  sound 8 625 86263597879792176338220932619489509376 543 76523482992099823341642357991272349696 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_43 : P 9 125 43 :=
  split5 8 125 43 t4_43 t4_168 t4_293 t4_418 t4_543
theorem t4_68 : P 8 625 68 :=
  sound 8 625 86263597879792176338220932619489509376 68 15047420004889892225542594864082845696 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_193 : P 8 625 193 :=
  sound 8 625 86263597879792176338220932619489509376 193 4207987099463500014285549661056925696 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_318 : P 8 625 318 :=
  sound 8 625 86263597879792176338220932619489509376 318 9772419813960161833755551216431005696 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_443 : P 8 625 443 :=
  sound 8 625 86263597879792176338220932619489509376 443 9311098944543123034012631530205085696 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_568 : P 8 625 568 :=
  sound 8 625 86263597879792176338220932619489509376 568 31844114876971953460476822602379165696 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_68 : P 9 125 68 :=
  split5 8 125 68 t4_68 t4_193 t4_318 t4_443 t4_568
theorem t3_93 : P 9 125 93 :=
  sound 9 125 60071009217256545885393053328527589376 93 69436184427311097384012607618805661696 3 (by norm_num) hp3 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_118 : P 8 625 118 :=
  sound 8 625 86263597879792176338220932619489509376 118 73949692994620685343654997219864477696 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_243 : P 8 625 243 :=
  sound 8 625 86263597879792176338220932619489509376 243 18137515120832847169904606880198557696 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_368 : P 8 625 368 :=
  sound 8 625 86263597879792176338220932619489509376 368 80817065607310958886662076098932637696 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_493 : P 8 625 493 :=
  sound 8 625 86263597879792176338220932619489509376 493 42461618784155110906131436876066717696 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_618 : P 8 625 618 :=
  sound 8 625 86263597879792176338220932619489509376 618 91191505962102107255876721211600797696 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_118 : P 9 125 118 :=
  split5 8 125 118 t4_118 t4_243 t4_368 t4_493 t4_618
theorem t2_18 : P 10 25 18 :=
  split5 9 25 18 t3_18 t3_43 t3_68 t3_93 t3_118
theorem t2_23 : P 10 25 23 :=
  sound 10 25 1267650600228229401496703205376 23 4951760157141521099596496896 2 (by norm_num) hp2 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t1_3 : P 11 5 3 :=
  split5 10 5 3 t2_3 t2_8 t2_13 t2_18 t2_23
theorem t4_4 : P 8 625 4 :=
  sound 8 625 86263597879792176338220932619489509376 4 65536 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_129 : P 8 625 129 :=
  sound 8 625 86263597879792176338220932619489509376 129 13660062124991145119142938384097345536 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_254 : P 8 625 254 :=
  sound 8 625 86263597879792176338220932619489509376 254 99793929447186391815763110662594625536 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_379 : P 8 625 379 :=
  sound 8 625 86263597879792176338220932619489509376 379 88134586835711788560135828835491905536 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_504 : P 8 625 504 :=
  sound 8 625 86263597879792176338220932619489509376 504 25823828326183977758546404902789185536 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_4 : P 9 125 4 :=
  split5 8 125 4 t4_4 t4_129 t4_254 t4_379 t4_504
theorem t3_29 : P 9 125 29 :=
  sound 9 125 60071009217256545885393053328527589376 29 83076749736557242056487941267521536 3 (by norm_num) hp3 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_54 : P 8 625 54 :=
  sound 8 625 86263597879792176338220932619489509376 54 83670432318895095400549111254310977536 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_179 : P 8 625 179 :=
  sound 8 625 86263597879792176338220932619489509376 179 88876036706973599091474545756168257536 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_304 : P 8 625 304 :=
  sound 8 625 86263597879792176338220932619489509376 304 22502031780376472027866138952425537536 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_429 : P 8 625 429 :=
  sound 8 625 86263597879792176338220932619489509376 429 39511138311798481422153202843082817536 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_554 : P 8 625 554 :=
  sound 8 625 86263597879792176338220932619489509376 554 23643370419660803436525049428140097536 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_54 : P 9 125 54 :=
  split5 8 125 54 t4_54 t4_179 t4_304 t4_429 t4_554
theorem t4_79 : P 8 625 79 :=
  sound 8 625 86263597879792176338220932619489509376 79 90100488888732861290034376435130433536 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_204 : P 8 625 204 :=
  sound 8 625 86263597879792176338220932619489509376 204 64347472084863384057367177715867713536 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_329 : P 8 625 329 :=
  sound 8 625 86263597879792176338220932619489509376 329 24362026383283540067071200091004993536 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_454 : P 8 625 454 :=
  sound 8 625 86263597879792176338220932619489509376 454 68076156061892907537527755560542273536 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_579 : P 8 625 579 :=
  sound 8 625 86263597879792176338220932619489509376 579 45928435638196810596878156124479553536 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_79 : P 9 125 79 :=
  split5 8 125 79 t4_79 t4_204 t4_329 t4_454 t4_579
theorem t4_104 : P 8 625 104 :=
  sound 8 625 86263597879792176338220932619489509376 104 37872567112920983350278405979725889536 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_229 : P 8 625 229 :=
  sound 8 625 86263597879792176338220932619489509376 229 66521544040371494407003426519343169536 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_354 : P 8 625 354 :=
  sound 8 625 86263597879792176338220932619489509376 354 81309175202527876347395130553360449536 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_479 : P 8 625 479 :=
  sound 8 625 86263597879792176338220932619489509376 479 32114265661931121787786830081777729536 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_604 : P 8 625 604 :=
  sound 8 625 86263597879792176338220932619489509376 604 23802814126315466214271837104595009536 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_104 : P 9 125 104 :=
  split5 8 125 104 t4_104 t4_229 t4_354 t4_479 t4_604
theorem t2_4 : P 10 25 4 :=
  split5 9 25 4 t3_4 t3_29 t3_54 t3_79 t3_104
theorem t4_9 : P 8 625 9 :=
  sound 8 625 86263597879792176338220932619489509376 9 68719476736 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_134 : P 8 625 134 :=
  sound 8 625 86263597879792176338220932619489509376 134 13302774714984450425759043258192756736 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_259 : P 8 625 259 :=
  sound 8 625 86263597879792176338220932619489509376 259 19364012917984605619526140822066036736 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_384 : P 8 625 384 :=
  sound 8 625 86263597879792176338220932619489509376 384 12525843324401232986857004760339316736 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_509 : P 8 625 509 :=
  sound 8 625 86263597879792176338220932619489509376 509 46610956690662145555067347073012596736 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_9 : P 9 125 9 :=
  split5 8 125 9 t4_9 t4_134 t4_259 t4_384 t4_509
theorem t3_34 : P 9 125 34 :=
  sound 9 125 60071009217256545885393053328527589376 34 12285931760246646623899502532662132736 3 (by norm_num) hp3 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_59 : P 9 125 59 :=
  sound 9 125 60071009217256545885393053328527589376 59 7239217743554726184882600387580788736 3 (by norm_num) hp3 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_84 : P 9 125 84 :=
  sound 9 125 60071009217256545885393053328527589376 84 10236991948760059086304843329475444736 3 (by norm_num) hp3 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_109 : P 8 625 109 :=
  sound 8 625 86263597879792176338220932619489509376 109 64932998233037501529828597054346100736 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_234 : P 8 625 234 :=
  sound 8 625 86263597879792176338220932619489509376 234 94563676580119318024965946783339380736 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_359 : P 8 625 359 :=
  sound 8 625 86263597879792176338220932619489509376 359 49697165870468846196415120486732660736 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_484 : P 8 625 484 :=
  sound 8 625 86263597879792176338220932619489509376 484 48230725087959750363139830164525940736 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_609 : P 8 625 609 :=
  sound 8 625 86263597879792176338220932619489509376 609 59625315366301096305863787816719220736 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_109 : P 9 125 109 :=
  split5 8 125 109 t4_109 t4_234 t4_359 t4_484 t4_609
theorem t2_9 : P 10 25 9 :=
  split5 9 25 9 t3_9 t3_34 t3_59 t3_84 t3_109
theorem t4_14 : P 8 625 14 :=
  sound 8 625 86263597879792176338220932619489509376 14 72057594037927936 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_139 : P 8 625 139 :=
  sound 8 625 86263597879792176338220932619489509376 139 70299539535089640714543502728087207936 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_264 : P 8 625 264 :=
  sound 8 625 86263597879792176338220932619489509376 264 39209488625822100242638638716536487936 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_389 : P 8 625 389 :=
  sound 8 625 86263597879792176338220932619489509376 389 98689727347280426570623577559385767936 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_514 : P 8 625 514 :=
  sound 8 625 86263597879792176338220932619489509376 514 30522867749937550298524431256635047936 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_14 : P 9 125 14 :=
  split5 8 125 14 t4_14 t4_139 t4_264 t4_389 t4_514
theorem t4_39 : P 8 625 39 :=
  sound 8 625 86263597879792176338220932619489509376 39 33181432387730302044767688728495783936 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_164 : P 8 625 164 :=
  sound 8 625 86263597879792176338220932619489509376 164 82722978874323768631243063073425063936 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_289 : P 8 625 289 :=
  sound 8 625 86263597879792176338220932619489509376 289 39730701352692234849894550672754343936 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_414 : P 8 625 414 :=
  sound 8 625 86263597879792176338220932619489509376 414 17481052360147556825740263526483623936 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_539 : P 8 625 539 :=
  sound 8 625 86263597879792176338220932619489509376 539 33492683768966554257558313634612903936 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_39 : P 9 125 39 :=
  split5 8 125 39 t4_39 t4_164 t4_289 t4_414 t4_539
theorem t4_64 : P 8 625 64 :=
  sound 8 625 86263597879792176338220932619489509376 64 69984665640564039457584007913129639936 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_189 : P 8 625 189 :=
  sound 8 625 86263597879792176338220932619489509376 189 64068667724412528434753635948938919936 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_314 : P 8 625 314 :=
  sound 8 625 86263597879792176338220932619489509376 314 9018093451230071413602199639148199936 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_439 : P 8 625 439 :=
  sound 8 625 86263597879792176338220932619489509376 439 88224934556563484849899810983757479936 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_564 : P 8 625 564 :=
  sound 8 625 86263597879792176338220932619489509376 564 32178220277631789733176581982766759936 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_64 : P 9 125 64 :=
  split5 8 125 64 t4_64 t4_189 t4_314 t4_439 t4_564
theorem t4_89 : P 8 625 89 :=
  sound 8 625 86263597879792176338220932619489509376 89 64069663027716481187399048043939495936 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_214 : P 8 625 214 :=
  sound 8 625 86263597879792176338220932619489509376 214 98859815495632935288783334250628775936 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_339 : P 8 625 339 :=
  sound 8 625 86263597879792176338220932619489509376 339 5943214893171428950699778511718055936 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_464 : P 8 625 464 :=
  sound 8 625 86263597879792176338220932619489509376 464 44880570376602323151670492827207335936 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_589 : P 8 625 589 :=
  sound 8 625 86263597879792176338220932619489509376 589 59024620825067584363977589197096615936 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_89 : P 9 125 89 :=
  split5 8 125 89 t4_89 t4_214 t4_339 t4_464 t4_589
theorem t3_114 : P 9 125 114 :=
  sound 9 125 60071009217256545885393053328527589376 114 83555205531204141550984858016925351936 3 (by norm_num) hp3 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t2_14 : P 10 25 14 :=
  split5 9 25 14 t3_14 t3_39 t3_64 t3_89 t3_114
theorem t2_19 : P 10 25 19 :=
  sound 10 25 1267650600228229401496703205376 19 75557863725914323419136 2 (by norm_num) hp2 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_24 : P 8 625 24 :=
  sound 8 625 86263597879792176338220932619489509376 24 79228162514264337593543950336 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_149 : P 8 625 149 :=
  sound 8 625 86263597879792176338220932619489509376 149 29677132122730441323862712594345230336 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_274 : P 8 625 274 :=
  sound 8 625 86263597879792176338220932619489509376 274 42214823978654216571809299409546510336 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_399 : P 8 625 399 :=
  sound 8 625 86263597879792176338220932619489509376 399 77924265409971185684831010039147790336 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_524 : P 8 625 524 :=
  sound 8 625 86263597879792176338220932619489509376 524 25410451076472141887414756483149070336 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_24 : P 9 125 24 :=
  split5 8 125 24 t4_24 t4_149 t4_274 t4_399 t4_524
theorem t4_49 : P 8 625 49 :=
  sound 8 625 86263597879792176338220932619489509376 49 72630771322662657637687111424552206336 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_174 : P 8 625 174 :=
  sound 8 625 86263597879792176338220932619489509376 174 87386978984867770169829455828233486336 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_299 : P 8 625 299 :=
  sound 8 625 86263597879792176338220932619489509376 299 80764219762832432152244594446314766336 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_424 : P 8 625 424 :=
  sound 8 625 86263597879792176338220932619489509376 424 43326797019136726187211439278796046336 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t4_549 : P 8 625 549 :=
  sound 8 625 86263597879792176338220932619489509376 549 3230785029764575634768902325677326336 4 (by norm_num) hp4 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_49 : P 9 125 49 :=
  split5 8 125 49 t4_49 t4_174 t4_299 t4_424 t4_549
theorem t3_74 : P 9 125 74 :=
  sound 9 125 60071009217256545885393053328527589376 74 15664758778084648831235208544136462336 3 (by norm_num) hp3 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_99 : P 9 125 99 :=
  sound 9 125 60071009217256545885393053328527589376 99 64352834580008614464743948248296718336 3 (by norm_num) hp3 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t3_124 : P 9 125 124 :=
  sound 9 125 60071009217256545885393053328527589376 124 72504438076078534117837065833032974336 3 (by norm_num) hp3 (by decide +kernel) (by norm_num) (by decide +kernel)
theorem t2_24 : P 10 25 24 :=
  split5 9 25 24 t3_24 t3_49 t3_74 t3_99 t3_124
theorem t1_4 : P 11 5 4 :=
  split5 10 5 4 t2_4 t2_9 t2_14 t2_19 t2_24
theorem t0_0 : P 12 1 0 :=
  split5 11 1 0 t1_0 t1_1 t1_2 t1_3 t1_4

theorem main : ∀ n < 244140625, n ≠ 4 →
    ∃ j < 38, (16^n % 10^38 / 10^j) % 10 ∈ ([1,2,4,8] : List ℕ) := by
  intro n hn h4
  rcases t0_0 n (by simpa using hn) (Nat.mod_one n) with h | h
  · exact absurd h h4
  · exact h

end A137998

theorem OMA.solution : OMA.R_oeis_a137998_R2.H1 := A137998.main
