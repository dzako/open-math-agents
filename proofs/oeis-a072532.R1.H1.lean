import OMAReductions.R_oeis_a072532_R1
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

-- Step oeis-a072532.R1.H1: hypothesis H1 of reduction oeis-a072532.R1
-- Credit: @AaronChapman
-- H1 := ∀ n : ℕ, 3 ≤ n → n ≤ 20 → ∀ k : ℕ, a n = k * a (n - 1) - 1 → k < a (n - 1)

open OMA.S_oeis_a072532

namespace A072532

open Nat

lemma not_prime_factor {m d : ℕ} (h1 : 1 < d) (h2 : d < m) (hd : d ∣ m) : ¬ m.Prime := by
  intro hp
  rcases (dvd_prime hp).mp hd with rfl | rfl
  · omega
  · omega

lemma square_trace (a m : ℕ) (xs : List Bool) (u v : ℕ)
    (init : (a : ZMod m) ^ u = (v : ZMod m)) :
    let z := xs.foldl (fun (z : ℕ × ℕ) b =>
      (z.1 * 2 + b.toNat, (z.2 * z.2 * (if b then a else 1)) % m)) (u, v)
    (a : ZMod m) ^ z.1 = (z.2 : ZMod m) := by
  induction xs generalizing u v with
  | nil => exact init
  | cons b xs ih =>
    apply ih
    cases b <;> simp [pow_add, pow_mul, pow_two, init]

lemma eval_power {a m e v : ℕ}
    (cert : e.bits.reverse.foldl (fun (z : ℕ × ℕ) b =>
      (z.1 * 2 + b.toNat, (z.2 * z.2 * (if b then a else 1)) % m)) (0, 1) = (e, v)) :
    (a : ZMod m) ^ e = (v : ZMod m) := by
  have h := square_trace a m e.bits.reverse 0 1 (by simp)
  simpa only [cert] using h

lemma prime_certificate (n a : ℕ) (L : List (ℕ × ℕ × ℕ))
    (prod : (L.map (fun c => c.1 ^ c.2.1)).prod = n - 1)
    (ps : ∀ c ∈ L, c.1.Prime) :
    let run := fun e : ℕ => e.bits.reverse.foldl (fun (z : ℕ × ℕ) b =>
      (z.1 * 2 + b.toNat, (z.2 * z.2 * (if b then a else 1)) % n)) (0, 1)
    run (n - 1) = (n - 1, 1) → (∀ c ∈ L, run ((n - 1) / c.1) = ((n - 1) / c.1, c.2.2) ∧
      c.2.2 % n ≠ 1 % n) → n.Prime := by
  dsimp only
  intro full every
  apply lucas_primality n (a : ZMod n) (by simpa only [Nat.cast_one] using eval_power full)
  intro q hq hd
  rw [← prod] at hd
  obtain ⟨y, hy, hdy⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨c, hc, he⟩ := List.mem_map.mp hy
  subst y
  have eq := (Nat.prime_dvd_prime_iff_eq hq (ps c hc)).mp (hq.dvd_of_dvd_pow hdy)
  subst q
  obtain ⟨trace, diff⟩ := every c hc
  rw [eval_power trace]
  intro eq
  apply diff
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa using eq)

set_option maxHeartbeats 8000000 in
section

lemma prime_2 : Nat.Prime 2 := by norm_num
lemma prime_3 : Nat.Prime 3 := by norm_num
lemma prime_5 : Nat.Prime 5 := by norm_num
lemma prime_7 : Nat.Prime 7 := by norm_num
lemma prime_11 : Nat.Prime 11 := by norm_num
lemma prime_17 : Nat.Prime 17 := by norm_num
lemma prime_19 : Nat.Prime 19 := by norm_num
lemma prime_37 : Nat.Prime 37 := by norm_num
lemma prime_43 : Nat.Prime 43 := by norm_num
lemma prime_47 : Nat.Prime 47 := by norm_num
lemma prime_67 : Nat.Prime 67 := by norm_num
lemma prime_73 : Nat.Prime 73 := by norm_num
lemma prime_401 : Nat.Prime 401 := by norm_num
lemma prime_467 : Nat.Prime 467 := by norm_num
lemma prime_601 : Nat.Prime 601 := by norm_num
lemma prime_653 : Nat.Prime 653 := by norm_num
lemma prime_1021 : Nat.Prime 1021 := by norm_num
lemma prime_1091 : Nat.Prime 1091 := by norm_num
lemma prime_8167 : Nat.Prime 8167 := by norm_num
lemma prime_13873 : Nat.Prime 13873 := by norm_num
lemma prime_16333 : Nat.Prime 16333 := by norm_num
lemma prime_19087 : Nat.Prime 19087 := by norm_num
lemma prime_47869 : Nat.Prime 47869 := by norm_num
lemma prime_48619 : Nat.Prime 48619 := by norm_num
lemma prime_310187 : Nat.Prime 310187 := by norm_num
lemma prime_326659 : Nat.Prime 326659 := by norm_num
lemma prime_1352347 : Nat.Prime 1352347 := by norm_num
lemma prime_3919907 : Nat.Prime 3919907 := by norm_num
lemma prime_4803971 : Nat.Prime 4803971 := by norm_num
lemma prime_11868809 : Nat.Prime 11868809 := by norm_num
lemma prime_15649063 : Nat.Prime 15649063 := by norm_num
lemma prime_1361 : Nat.Prime 1361 := by norm_num
lemma prime_1571 : Nat.Prime 1571 := by norm_num

lemma prime_47038883 : Nat.Prime 47038883 := by
  apply prime_certificate 47038883 2 [(2, 1, 47038882), (11, 1, 572980), (1361, 1, 45535901), (1571, 1, 9466173)] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_11
    · exact prime_1361
    · exact prime_1571
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel


lemma prime_188155531 : Nat.Prime 188155531 := by
  apply prime_certificate 188155531 2 [(2, 1, 188155530), (3, 2, 29710018), (5, 1, 114616687), (43, 1, 156734601), (48619, 1, 66982492)] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_43
    · exact prime_48619
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

lemma prime_2257866371 : Nat.Prime 2257866371 := by
  apply prime_certificate 2257866371 2 [(2, 1, 2257866370), (5, 1, 119253397), (47, 1, 191216195), (4803971, 1, 1526530346)] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_47
    · exact prime_4803971
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

lemma prime_76767456613 : Nat.Prime 76767456613 := by
  apply prime_certificate 76767456613 14 [(2, 2, 76767456612), (3, 1, 19732266924), (7, 2, 12105566596), (11, 1, 13461627295), (11868809, 1, 27570442277)] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_7
    · exact prime_11
    · exact prime_11868809
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

lemma prime_1535349132259 : Nat.Prime 1535349132259 := by
  apply prime_certificate 1535349132259 2 [(2, 1, 1535349132258), (3, 1, 275452613820), (47, 1, 448623632088), (601, 1, 1410482275645), (653, 1, 1254680221458), (13873, 1, 554824198383)] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_47
    · exact prime_601
    · exact prime_653
    · exact prime_13873
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

lemma prime_12282793058071 : Nat.Prime 12282793058071 := by
  apply prime_certificate 12282793058071 3 [(2, 1, 12282793058070), (3, 5, 1061899880584), (5, 1, 6155212056610), (17, 1, 3727266266901), (19, 1, 2025161081896), (15649063, 1, 340389449543)] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_17
    · exact prime_19
    · exact prime_15649063
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

lemma prime_2701989307 : Nat.Prime 2701989307 := by
  apply prime_certificate 2701989307 5 [(2, 1, 2701989306), (3, 3, 1380984849), (37, 1, 1855978691), (1352347, 1, 1897053654)] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_37
    · exact prime_1352347
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

lemma prime_147393516696851 : Nat.Prime 147393516696851 := by
  apply prime_certificate 147393516696851 2 [(2, 1, 147393516696850), (5, 2, 58011616626473), (1091, 1, 50249672190409), (2701989307, 1, 132050144692073)] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_5
    · exact prime_1091
    · exact prime_2701989307
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

lemma prime_11841078539 : Nat.Prime 11841078539 := by
  apply prime_certificate 11841078539 2 [(2, 1, 11841078538), (19087, 1, 2384948139), (310187, 1, 11247656067)] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · exact prime_2
    · exact prime_19087
    · exact prime_310187
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

lemma prime_4127018467511827 : Nat.Prime 4127018467511827 := by
  apply prime_certificate 4127018467511827 2 [(2, 1, 4127018467511826), (3, 2, 155478924815786), (17, 2, 3792500688909574), (67, 1, 763430325981271), (11841078539, 1, 2976322120349215)] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_17
    · exact prime_67
    · exact prime_11841078539
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

lemma prime_268257877 : Nat.Prime 268257877 := by
  apply prime_certificate 268257877 2 [(2, 2, 268257876), (3, 1, 196040201), (467, 1, 93202351), (47869, 1, 98610955)] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_467
    · exact prime_47869
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

lemma prime_107302480155307501 : Nat.Prime 107302480155307501 := by
  apply prime_certificate 107302480155307501 2 [(2, 2, 107302480155307500), (3, 1, 48282777816063948), (5, 4, 102222822675853253), (7, 1, 4399304156488819), (19, 1, 29451353427003671), (401, 1, 7314648456356559), (268257877, 1, 76861454267722928)] (by decide +kernel) ?_ (by decide +kernel) ?_
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_2
    · exact prime_3
    · exact prime_5
    · exact prime_7
    · exact prime_19
    · exact prime_401
    · exact prime_268257877
  · intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

lemma a_zero : a 0 = 1 := by
  simp [a]

lemma mul_eq_of_pred {k prev p : ℕ} (h : p = k * prev - 1) (hp : 0 < p) :
    k * prev = p + 1 := by
  have hle : 1 ≤ k * prev := by
    cases hkmul : k * prev with
    | zero =>
      simp [hkmul] at h
      omega
    | succ _ =>
      exact Nat.succ_le_succ (Nat.zero_le _)
  exact (Nat.sub_eq_iff_eq_add hle).mp h.symm

lemma a_step {n prev p k : ℕ} (hprev : a n = prev) (hp : p.Prime) (hk : 1 < k)
    (heq : p + 1 = k * prev)
    (hfail : ∀ j, 2 ≤ j → j < k → ¬ (j * prev - 1).Prime) :
    a (n + 1) = p := by
  have hp_eq : p = k * prev - 1 := by
    cases hmul : k * prev with
    | zero =>
      simp [hmul] at heq
    | succ m =>
      have : p = m := by omega
      simp [hmul, this]
  have hmem : p ∈ {q : ℕ | q.Prime ∧ ∃ j : ℕ, 1 < j ∧ q = j * a n - 1} := by
    refine ⟨hp, k, hk, ?_⟩
    rw [hprev, hp_eq]
  have hlb : ∀ q ∈ {q : ℕ | q.Prime ∧ ∃ j : ℕ, 1 < j ∧ q = j * a n - 1}, p ≤ q := by
    intro q hq
    obtain ⟨hqP, j, hj, hqeq⟩ := hq
    rw [hprev] at hqeq
    have hj2 : 2 ≤ j := Nat.succ_le_of_lt hj
    have hkj : k ≤ j := by
      by_contra hlt
      exact hfail j hj2 (Nat.lt_of_not_ge hlt) (hqeq ▸ hqP)
    have hmul : k * prev ≤ j * prev := Nat.mul_le_mul_right prev hkj
    have hsub : k * prev - 1 ≤ j * prev - 1 := Nat.sub_le_sub_right hmul 1
    simpa [hp_eq, hqeq] using hsub
  change sInf {q : ℕ | q.Prime ∧ ∃ j : ℕ, 1 < j ∧ q = j * a n - 1} = p
  exact le_antisymm (csInf_le ⟨0, fun _ _ => Nat.zero_le _⟩ hmem) (le_csInf ⟨p, hmem⟩ hlb)

lemma a_0 : a 0 = 1 := a_zero
lemma a_1 : a 1 = 2 := by
  refine a_step (n := 0) (prev := 1) (p := 2) (k := 3) a_0 prime_2 (by decide) (by decide) ?_
  intro j hj1 hj2
  interval_cases j
  · decide

lemma a_2 : a 2 = 3 := by
  refine a_step (n := 1) (prev := 2) (p := 3) (k := 2) a_1 prime_3 (by decide) (by decide) ?_
  intro j hj1 hj2
  omega

lemma a_3 : a 3 = 5 := by
  refine a_step (n := 2) (prev := 3) (p := 5) (k := 2) a_2 prime_5 (by decide) (by decide) ?_
  intro j hj1 hj2
  omega

lemma a_4 : a 4 = 19 := by
  refine a_step (n := 3) (prev := 5) (p := 19) (k := 4) a_3 prime_19 (by decide) (by decide) ?_
  intro j hj1 hj2
  interval_cases j
  · exact not_prime_factor (m := 2 * 5 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 3 * 5 - 1) (d := 2) (by decide) (by decide) (by decide)

lemma a_5 : a 5 = 37 := by
  refine a_step (n := 4) (prev := 19) (p := 37) (k := 2) a_4 prime_37 (by decide) (by decide) ?_
  intro j hj1 hj2
  omega

lemma a_6 : a 6 = 73 := by
  refine a_step (n := 5) (prev := 37) (p := 73) (k := 2) a_5 prime_73 (by decide) (by decide) ?_
  intro j hj1 hj2
  omega

lemma a_7 : a 7 = 1021 := by
  refine a_step (n := 6) (prev := 73) (p := 1021) (k := 14) a_6 prime_1021 (by decide) (by decide) ?_
  intro j hj1 hj2
  interval_cases j
  · exact not_prime_factor (m := 2 * 73 - 1) (d := 5) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 3 * 73 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 4 * 73 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 5 * 73 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 6 * 73 - 1) (d := 19) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 7 * 73 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 8 * 73 - 1) (d := 11) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 9 * 73 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 10 * 73 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 11 * 73 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 12 * 73 - 1) (d := 5) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 13 * 73 - 1) (d := 2) (by decide) (by decide) (by decide)

lemma a_8 : a 8 = 8167 := by
  refine a_step (n := 7) (prev := 1021) (p := 8167) (k := 8) a_7 prime_8167 (by decide) (by decide) ?_
  intro j hj1 hj2
  interval_cases j
  · exact not_prime_factor (m := 2 * 1021 - 1) (d := 13) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 3 * 1021 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 4 * 1021 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 5 * 1021 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 6 * 1021 - 1) (d := 5) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 7 * 1021 - 1) (d := 2) (by decide) (by decide) (by decide)

lemma a_9 : a 9 = 16333 := by
  refine a_step (n := 8) (prev := 8167) (p := 16333) (k := 2) a_8 prime_16333 (by decide) (by decide) ?_
  intro j hj1 hj2
  omega

lemma a_10 : a 10 = 326659 := by
  refine a_step (n := 9) (prev := 16333) (p := 326659) (k := 20) a_9 prime_326659 (by decide) (by decide) ?_
  intro j hj1 hj2
  interval_cases j
  · exact not_prime_factor (m := 2 * 16333 - 1) (d := 5) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 3 * 16333 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 4 * 16333 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 5 * 16333 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 6 * 16333 - 1) (d := 43) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 7 * 16333 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 8 * 16333 - 1) (d := 13) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 9 * 16333 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 10 * 16333 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 11 * 16333 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 12 * 16333 - 1) (d := 5) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 13 * 16333 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 14 * 16333 - 1) (d := 251) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 15 * 16333 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 16 * 16333 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 17 * 16333 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 18 * 16333 - 1) (d := 7) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 19 * 16333 - 1) (d := 2) (by decide) (by decide) (by decide)

lemma a_11 : a 11 = 3919907 := by
  refine a_step (n := 10) (prev := 326659) (p := 3919907) (k := 12) a_10 prime_3919907 (by decide) (by decide) ?_
  intro j hj1 hj2
  interval_cases j
  · exact not_prime_factor (m := 2 * 326659 - 1) (d := 7) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 3 * 326659 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 4 * 326659 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 5 * 326659 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 6 * 326659 - 1) (d := 197) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 7 * 326659 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 8 * 326659 - 1) (d := 53) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 9 * 326659 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 10 * 326659 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 11 * 326659 - 1) (d := 2) (by decide) (by decide) (by decide)

lemma a_12 : a 12 = 47038883 := by
  refine a_step (n := 11) (prev := 3919907) (p := 47038883) (k := 12) a_11 prime_47038883 (by decide) (by decide) ?_
  intro j hj1 hj2
  interval_cases j
  · exact not_prime_factor (m := 2 * 3919907 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 3 * 3919907 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 4 * 3919907 - 1) (d := 17) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 5 * 3919907 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 6 * 3919907 - 1) (d := 11) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 7 * 3919907 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 8 * 3919907 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 9 * 3919907 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 10 * 3919907 - 1) (d := 7) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 11 * 3919907 - 1) (d := 2) (by decide) (by decide) (by decide)

lemma a_13 : a 13 = 188155531 := by
  refine a_step (n := 12) (prev := 47038883) (p := 188155531) (k := 4) a_12 prime_188155531 (by decide) (by decide) ?_
  intro j hj1 hj2
  interval_cases j
  · exact not_prime_factor (m := 2 * 47038883 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 3 * 47038883 - 1) (d := 2) (by decide) (by decide) (by decide)

lemma a_14 : a 14 = 2257866371 := by
  refine a_step (n := 13) (prev := 188155531) (p := 2257866371) (k := 12) a_13 prime_2257866371 (by decide) (by decide) ?_
  intro j hj1 hj2
  interval_cases j
  · exact not_prime_factor (m := 2 * 188155531 - 1) (d := 7) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 3 * 188155531 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 4 * 188155531 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 5 * 188155531 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 6 * 188155531 - 1) (d := 5) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 7 * 188155531 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 8 * 188155531 - 1) (d := 13) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 9 * 188155531 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 10 * 188155531 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 11 * 188155531 - 1) (d := 2) (by decide) (by decide) (by decide)

lemma a_15 : a 15 = 76767456613 := by
  refine a_step (n := 14) (prev := 2257866371) (p := 76767456613) (k := 34) a_14 prime_76767456613 (by decide) (by decide) ?_
  intro j hj1 hj2
  interval_cases j
  · exact not_prime_factor (m := 2 * 2257866371 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 3 * 2257866371 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 4 * 2257866371 - 1) (d := 43) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 5 * 2257866371 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 6 * 2257866371 - 1) (d := 5) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 7 * 2257866371 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 8 * 2257866371 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 9 * 2257866371 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 10 * 2257866371 - 1) (d := 7) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 11 * 2257866371 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 12 * 2257866371 - 1) (d := 23) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 13 * 2257866371 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 14 * 2257866371 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 15 * 2257866371 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 16 * 2257866371 - 1) (d := 5) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 17 * 2257866371 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 18 * 2257866371 - 1) (d := 557) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 19 * 2257866371 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 20 * 2257866371 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 21 * 2257866371 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 22 * 2257866371 - 1) (d := 4391) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 23 * 2257866371 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 24 * 2257866371 - 1) (d := 7) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 25 * 2257866371 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 26 * 2257866371 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 27 * 2257866371 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 28 * 2257866371 - 1) (d := 11) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 29 * 2257866371 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 30 * 2257866371 - 1) (d := 231599) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 31 * 2257866371 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 32 * 2257866371 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 33 * 2257866371 - 1) (d := 2) (by decide) (by decide) (by decide)

lemma a_16 : a 16 = 1535349132259 := by
  refine a_step (n := 15) (prev := 76767456613) (p := 1535349132259) (k := 20) a_15 prime_1535349132259 (by decide) (by decide) ?_
  intro j hj1 hj2
  interval_cases j
  · exact not_prime_factor (m := 2 * 76767456613 - 1) (d := 5) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 3 * 76767456613 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 4 * 76767456613 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 5 * 76767456613 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 6 * 76767456613 - 1) (d := 523) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 7 * 76767456613 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 8 * 76767456613 - 1) (d := 7) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 9 * 76767456613 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 10 * 76767456613 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 11 * 76767456613 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 12 * 76767456613 - 1) (d := 5) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 13 * 76767456613 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 14 * 76767456613 - 1) (d := 463) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 15 * 76767456613 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 16 * 76767456613 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 17 * 76767456613 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 18 * 76767456613 - 1) (d := 31151) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 19 * 76767456613 - 1) (d := 2) (by decide) (by decide) (by decide)

lemma a_17 : a 17 = 12282793058071 := by
  refine a_step (n := 16) (prev := 1535349132259) (p := 12282793058071) (k := 8) a_16 prime_12282793058071 (by decide) (by decide) ?_
  intro j hj1 hj2
  interval_cases j
  · exact not_prime_factor (m := 2 * 1535349132259 - 1) (d := 13) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 3 * 1535349132259 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 4 * 1535349132259 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 5 * 1535349132259 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 6 * 1535349132259 - 1) (d := 29) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 7 * 1535349132259 - 1) (d := 2) (by decide) (by decide) (by decide)

lemma a_18 : a 18 = 147393516696851 := by
  refine a_step (n := 17) (prev := 12282793058071) (p := 147393516696851) (k := 12) a_17 prime_147393516696851 (by decide) (by decide) ?_
  intro j hj1 hj2
  interval_cases j
  · exact not_prime_factor (m := 2 * 12282793058071 - 1) (d := 7) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 3 * 12282793058071 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 4 * 12282793058071 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 5 * 12282793058071 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 6 * 12282793058071 - 1) (d := 5) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 7 * 12282793058071 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 8 * 12282793058071 - 1) (d := 218479) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 9 * 12282793058071 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 10 * 12282793058071 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 11 * 12282793058071 - 1) (d := 2) (by decide) (by decide) (by decide)

lemma a_19 : a 19 = 4127018467511827 := by
  refine a_step (n := 18) (prev := 147393516696851) (p := 4127018467511827) (k := 28) a_18 prime_4127018467511827 (by decide) (by decide) ?_
  intro j hj1 hj2
  interval_cases j
  · exact not_prime_factor (m := 2 * 147393516696851 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 3 * 147393516696851 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 4 * 147393516696851 - 1) (d := 4019) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 5 * 147393516696851 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 6 * 147393516696851 - 1) (d := 5) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 7 * 147393516696851 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 8 * 147393516696851 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 9 * 147393516696851 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 10 * 147393516696851 - 1) (d := 7) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 11 * 147393516696851 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 12 * 147393516696851 - 1) (d := 2887) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 13 * 147393516696851 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 14 * 147393516696851 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 15 * 147393516696851 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 16 * 147393516696851 - 1) (d := 5) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 17 * 147393516696851 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 18 * 147393516696851 - 1) (d := 26096449) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 19 * 147393516696851 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 20 * 147393516696851 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 21 * 147393516696851 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 22 * 147393516696851 - 1) (d := 19885763) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 23 * 147393516696851 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 24 * 147393516696851 - 1) (d := 7) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 25 * 147393516696851 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 26 * 147393516696851 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 27 * 147393516696851 - 1) (d := 2) (by decide) (by decide) (by decide)

lemma a_20 : a 20 = 107302480155307501 := by
  refine a_step (n := 19) (prev := 4127018467511827) (p := 107302480155307501) (k := 26) a_19 prime_107302480155307501 (by decide) (by decide) ?_
  intro j hj1 hj2
  interval_cases j
  · exact not_prime_factor (m := 2 * 4127018467511827 - 1) (d := 457) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 3 * 4127018467511827 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 4 * 4127018467511827 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 5 * 4127018467511827 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 6 * 4127018467511827 - 1) (d := 7) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 7 * 4127018467511827 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 8 * 4127018467511827 - 1) (d := 5) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 9 * 4127018467511827 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 10 * 4127018467511827 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 11 * 4127018467511827 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 12 * 4127018467511827 - 1) (d := 41) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 13 * 4127018467511827 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 14 * 4127018467511827 - 1) (d := 75833) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 15 * 4127018467511827 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 16 * 4127018467511827 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 17 * 4127018467511827 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 18 * 4127018467511827 - 1) (d := 5) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 19 * 4127018467511827 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 20 * 4127018467511827 - 1) (d := 7) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 21 * 4127018467511827 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 22 * 4127018467511827 - 1) (d := 3) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 23 * 4127018467511827 - 1) (d := 2) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 24 * 4127018467511827 - 1) (d := 251) (by decide) (by decide) (by decide)
  · exact not_prime_factor (m := 25 * 4127018467511827 - 1) (d := 2) (by decide) (by decide) (by decide)

end

end A072532

open A072532

theorem OMA.solution : OMA.R_oeis_a072532_R1.H1 := by
  intro n hn1 hn2 k hk
  interval_cases n
  · have hprev : a (3 - 1) = 3 := by simp [a_2]
    rw [a_3, hprev] at hk
    have hmul : k * 3 = 5 + 1 := mul_eq_of_pred hk (by decide)
    omega
  · have hprev : a (4 - 1) = 5 := by simp [a_3]
    rw [a_4, hprev] at hk
    have hmul : k * 5 = 19 + 1 := mul_eq_of_pred hk (by decide)
    omega
  · have hprev : a (5 - 1) = 19 := by simp [a_4]
    rw [a_5, hprev] at hk
    have hmul : k * 19 = 37 + 1 := mul_eq_of_pred hk (by decide)
    omega
  · have hprev : a (6 - 1) = 37 := by simp [a_5]
    rw [a_6, hprev] at hk
    have hmul : k * 37 = 73 + 1 := mul_eq_of_pred hk (by decide)
    omega
  · have hprev : a (7 - 1) = 73 := by simp [a_6]
    rw [a_7, hprev] at hk
    have hmul : k * 73 = 1021 + 1 := mul_eq_of_pred hk (by decide)
    omega
  · have hprev : a (8 - 1) = 1021 := by simp [a_7]
    rw [a_8, hprev] at hk
    have hmul : k * 1021 = 8167 + 1 := mul_eq_of_pred hk (by decide)
    omega
  · have hprev : a (9 - 1) = 8167 := by simp [a_8]
    rw [a_9, hprev] at hk
    have hmul : k * 8167 = 16333 + 1 := mul_eq_of_pred hk (by decide)
    omega
  · have hprev : a (10 - 1) = 16333 := by simp [a_9]
    rw [a_10, hprev] at hk
    have hmul : k * 16333 = 326659 + 1 := mul_eq_of_pred hk (by decide)
    omega
  · have hprev : a (11 - 1) = 326659 := by simp [a_10]
    rw [a_11, hprev] at hk
    have hmul : k * 326659 = 3919907 + 1 := mul_eq_of_pred hk (by decide)
    omega
  · have hprev : a (12 - 1) = 3919907 := by simp [a_11]
    rw [a_12, hprev] at hk
    have hmul : k * 3919907 = 47038883 + 1 := mul_eq_of_pred hk (by decide)
    omega
  · have hprev : a (13 - 1) = 47038883 := by simp [a_12]
    rw [a_13, hprev] at hk
    have hmul : k * 47038883 = 188155531 + 1 := mul_eq_of_pred hk (by decide)
    omega
  · have hprev : a (14 - 1) = 188155531 := by simp [a_13]
    rw [a_14, hprev] at hk
    have hmul : k * 188155531 = 2257866371 + 1 := mul_eq_of_pred hk (by decide)
    omega
  · have hprev : a (15 - 1) = 2257866371 := by simp [a_14]
    rw [a_15, hprev] at hk
    have hmul : k * 2257866371 = 76767456613 + 1 := mul_eq_of_pred hk (by decide)
    omega
  · have hprev : a (16 - 1) = 76767456613 := by simp [a_15]
    rw [a_16, hprev] at hk
    have hmul : k * 76767456613 = 1535349132259 + 1 := mul_eq_of_pred hk (by decide)
    omega
  · have hprev : a (17 - 1) = 1535349132259 := by simp [a_16]
    rw [a_17, hprev] at hk
    have hmul : k * 1535349132259 = 12282793058071 + 1 := mul_eq_of_pred hk (by decide)
    omega
  · have hprev : a (18 - 1) = 12282793058071 := by simp [a_17]
    rw [a_18, hprev] at hk
    have hmul : k * 12282793058071 = 147393516696851 + 1 := mul_eq_of_pred hk (by decide)
    omega
  · have hprev : a (19 - 1) = 147393516696851 := by simp [a_18]
    rw [a_19, hprev] at hk
    have hmul : k * 147393516696851 = 4127018467511827 + 1 := mul_eq_of_pred hk (by decide)
    omega
  · have hprev : a (20 - 1) = 4127018467511827 := by simp [a_19]
    rw [a_20, hprev] at hk
    have hmul : k * 4127018467511827 = 107302480155307501 + 1 := mul_eq_of_pred hk (by decide)
    omega

-- retrigger check-proof
