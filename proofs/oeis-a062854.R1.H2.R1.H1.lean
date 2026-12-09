import OMAReductions.R_oeis_a062854_R1_H2_R1
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

-- Proof of step oeis-a062854.R1.H2.R1.H1
-- Credit: @henry200803

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl

private def P316 : ℕ := 61076929465933196099278943388997855150356143888238371488665496574810764573680243467182799164806563626522181311132959748531230210

private def tinyPrimes7 : List ℕ := [2, 3, 5, 7, 11, 13, 17]

private def noSmallFactor (m : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps =>
    (match Nat.beq (Nat.mod m p) 0 with
     | false => true
     | true => Nat.beq m p) && noSmallFactor m ps

private def isPrimeCert (m : ℕ) : Bool :=
  (Nat.ble 2 m && Nat.ble m 316 && noSmallFactor m tinyPrimes7) ||
  (Nat.ble 317 m && Nat.ble m 100000 && Nat.beq (Nat.gcd m P316) 1)

private lemma noSmallFactor_sound {m : ℕ} {ps : List ℕ} (h : noSmallFactor m ps = true) :
    ∀ p ∈ ps, m = p ∨ m % p ≠ 0 := by
  induction ps with
  | nil => intro p hp; cases hp
  | cons p ps ih =>
    simp only [noSmallFactor, Bool.and_eq_true] at h
    have h1 : m = p ∨ m % p ≠ 0 := by
      revert h
      change ((match Nat.beq (m % p) 0 with | false => true | true => Nat.beq m p) = true ∧
        noSmallFactor m ps = true) → _
      cases hrem : Nat.beq (m % p) 0 with
      | false =>
        intro _
        right
        intro h0
        rw [h0] at hrem
        simp at hrem
      | true =>
        intro ⟨hmp, _⟩
        exact Or.inl (Nat.beq_eq.mp hmp)
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq'
    · exact h1
    · exact ih h.2 q hq'

private lemma noSmallFactor_of_prime {p : ℕ} (hp : Nat.Prime p) :
    ∀ ps : List ℕ, (∀ q ∈ ps, q ≠ 1) → noSmallFactor p ps = true := by
  intro ps hps
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    have hq1 : q ≠ 1 := hps q List.mem_cons_self
    have hqs : noSmallFactor p qs = true := ih (fun r hr => hps r (List.mem_cons_of_mem q hr))
    simp only [noSmallFactor, hqs, Bool.and_true]
    change (match Nat.beq (p % q) 0 with | false => true | true => Nat.beq p q) = true
    cases hrem : Nat.beq (p % q) 0 with
    | false => rfl
    | true =>
      have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp hrem)
      rcases hp.eq_one_or_self_of_dvd q hdvd with rfl | rfl
      · exact absurd rfl hq1
      · exact Nat.beq_eq.mpr rfl

private lemma tinyPrimes7_ne_one : ∀ q ∈ tinyPrimes7, q ≠ 1 := by
  decide

private lemma P316_divisible_by_small_primes :
    ((List.range 317).all (fun p =>
      Nat.ble p 1 || !noSmallFactor p tinyPrimes7 || Nat.beq (Nat.mod P316 p) 0)) = true := by
  decide +kernel

private lemma isPrimeCert_sound {m : ℕ} (h : isPrimeCert m = true) : Nat.Prime m := by
  simp only [isPrimeCert, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  by_contra hnp
  rcases h with ⟨⟨hm2, hm316⟩, hnsf⟩ | ⟨⟨hm317, hm100k⟩, hgcd⟩
  · have hp : Nat.Prime m.minFac := Nat.minFac_prime (by omega)
    have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
    have hplt : m.minFac ≤ 17 := by
      by_contra hge
      have h18 : 18 ≤ m.minFac := by omega
      have hpow : 18 ^ 2 ≤ m.minFac ^ 2 := Nat.pow_le_pow_left h18 2
      omega
    have hmem : m.minFac ∈ tinyPrimes7 := by
      have hp2 : 2 ≤ m.minFac := hp.two_le
      have hcases : m.minFac = 2 ∨ m.minFac = 3 ∨ m.minFac = 4 ∨ m.minFac = 5 ∨
          m.minFac = 6 ∨ m.minFac = 7 ∨ m.minFac = 8 ∨ m.minFac = 9 ∨
          m.minFac = 10 ∨ m.minFac = 11 ∨ m.minFac = 12 ∨ m.minFac = 13 ∨
          m.minFac = 14 ∨ m.minFac = 15 ∨ m.minFac = 16 ∨ m.minFac = 17 := by omega
      rcases hcases with h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h' | h'
      all_goals rw [h'] at hp ⊢
      all_goals first | decide | (exfalso; revert hp; decide)
    rcases noSmallFactor_sound hnsf m.minFac hmem with heq | hmod
    · exact hnp (heq ▸ hp)
    · exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
  · have hp : Nat.Prime m.minFac := Nat.minFac_prime (by omega)
    have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
    have hsq : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
    have hplt : m.minFac < 317 := by
      by_contra hge
      have h317 : 317 ≤ m.minFac := by omega
      have hpow : 317 ^ 2 ≤ m.minFac ^ 2 := Nat.pow_le_pow_left h317 2
      omega
    have hall := List.all_eq_true.mp P316_divisible_by_small_primes m.minFac (List.mem_range.mpr hplt)
    have hp2 : 2 ≤ m.minFac := hp.two_le
    have htiny : noSmallFactor m.minFac tinyPrimes7 = true :=
      noSmallFactor_of_prime hp tinyPrimes7 tinyPrimes7_ne_one
    have hble_f : Nat.ble m.minFac 1 = false := by
      cases hb : Nat.ble m.minFac 1 with
      | false => rfl
      | true => have := Nat.ble_eq.mp hb; omega
    have hmodP : P316 % m.minFac = 0 := by
      rw [hble_f, htiny] at hall
      have hmod0 : Nat.mod P316 m.minFac = 0 := Nat.beq_eq.mp (by simpa using hall)
      exact hmod0
    have hdvdP : m.minFac ∣ P316 := Nat.dvd_of_mod_eq_zero hmodP
    have hdvdG : m.minFac ∣ Nat.gcd m P316 := Nat.dvd_gcd hdvd hdvdP
    rw [hgcd] at hdvdG
    have hle1 : m.minFac ≤ 1 := Nat.le_of_dvd (by omega) hdvdG
    omega

private def advanceCount : ℕ → ℕ → ℕ → ℕ
  | 0, _, c => c
  | k + 1, n, c =>
    match Nat.add n 1 with
    | 0 => 0
    | m + 1 =>
      match isPrimeCert (Nat.add m 1) with
      | false => advanceCount k (Nat.add m 1) c
      | true =>
        match Nat.add c 1 with
        | 0 => 0
        | d + 1 => advanceCount k (Nat.add m 1) (Nat.add d 1)

private lemma advanceCount_succ (k n c : ℕ) :
    advanceCount (k + 1) n c =
      advanceCount k (n + 1) (if isPrimeCert (n + 1) then c + 1 else c) := by
  simp only [advanceCount, nat_add_eq]
  cases isPrimeCert (n + 1) <;> simp

private lemma primeCounting_succ_eq (n : ℕ) :
    (n + 1).primeCounting = n.primeCounting + if (n + 1).Prime then 1 else 0 := by
  simp [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]

private lemma advanceCount_le (k n c : ℕ) (hc : c ≤ n.primeCounting) :
    advanceCount k n c ≤ (n + k).primeCounting := by
  induction k generalizing n c with
  | zero =>
    simpa [advanceCount] using hc
  | succ k ih =>
    rw [advanceCount_succ]
    set c' := if isPrimeCert (n + 1) then c + 1 else c
    have hc' : c' ≤ (n + 1).primeCounting := by
      rw [primeCounting_succ_eq]
      by_cases hcert : isPrimeCert (n + 1) = true
      · have hprime : (n + 1).Prime := isPrimeCert_sound hcert
        have hc_val : c' = c + 1 := by simp [c', hcert]
        rw [hc_val, if_pos hprime]
        omega
      · have hc_val : c' = c := by simp [c', hcert]
        omega
    have hstep := ih (n + 1) c' hc'
    have hnk : n + 1 + k = n + (k + 1) := by omega
    rwa [hnk] at hstep

private lemma ceil_div_ge (m d : ℕ) (hd : 0 < d) :
    (m : ℝ) / (d : ℝ) ≤ (((m + (d - 1)) / d : ℕ) : ℝ) := by
  have hmul_nat : m ≤ ((m + (d - 1)) / d) * d := by
    have h := Nat.div_add_mod (m + (d - 1)) d
    have hlt := Nat.mod_lt (m + (d - 1)) hd
    rw [Nat.mul_comm] at h
    omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [div_le_iff₀ hd_pos]
  have hcast : (m : ℝ) ≤ (((((m + (d - 1)) / d) * d : ℕ)) : ℝ) := Nat.cast_le.mpr hmul_nat
  rwa [Nat.cast_mul] at hcast

private def stepCeilB (u : ℕ) : ℕ :=
  Nat.div (Nat.add (Nat.mul u u) 1099511627775) 1099511627776

private lemma stepCeilB_eq (u : ℕ) :
    stepCeilB u = (u * u + 1099511627775) / 1099511627776 := by
  unfold stepCeilB
  rw [nat_div_eq, nat_add_eq, nat_mul_eq]

private def iterFn (step : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, u => u
  | k + 1, u =>
    match step u with
    | 0 => iterFn step k 0
    | v + 1 => iterFn step k (v + 1)

private lemma iterFn_succ (step : ℕ → ℕ) (k u : ℕ) :
    iterFn step (k + 1) u = iterFn step k (step u) := by
  simp only [iterFn]
  cases step u <;> rfl

private def iterCeilSq : ℕ → ℕ → ℕ := iterFn stepCeilB

private lemma iterCeilSq_succ (k u : ℕ) :
    iterCeilSq (k + 1) u = iterCeilSq k (stepCeilB u) :=
  iterFn_succ stepCeilB k u

private lemma iterCeilSq_ge (k : ℕ) (x : ℝ) (hx : 0 ≤ x) (u : ℕ)
    (hu : x ≤ (u : ℝ) / (1099511627776 : ℝ)) :
    x ^ (2 ^ k) ≤ (iterCeilSq k u : ℝ) / (1099511627776 : ℝ) := by
  induction k generalizing x u with
  | zero =>
    simpa [iterCeilSq, iterFn] using hu
  | succ k ih =>
    rw [iterCeilSq_succ, stepCeilB_eq]
    have hexp : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [hexp, pow_mul]
    apply ih (x ^ 2) (sq_nonneg x) ((u * u + 1099511627775) / 1099511627776)
    have hsq : x ^ 2 ≤ ((u : ℝ) / (1099511627776 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hx hu 2
    have hdiv : ((u : ℝ) / (1099511627776 : ℝ)) ^ 2 =
        (((u * u : ℕ) : ℝ) / (1099511627776 : ℝ)) / (1099511627776 : ℝ) := by
      push_cast
      ring
    have hceil : ((u * u : ℕ) : ℝ) / (1099511627776 : ℝ) ≤
        (((u * u + 1099511627775) / 1099511627776 : ℕ) : ℝ) := by
      have hc := ceil_div_ge (u * u) 1099511627776 (by omega)
      have hb : (1099511627776 : ℕ) - 1 = 1099511627775 := by omega
      rwa [hb] at hc
    exact le_trans hsq (by rw [hdiv]; exact div_le_div_of_nonneg_right hceil (by positivity))

private def initU0 (b c : ℕ) : ℕ :=
  let p := Nat.mul 1048576 c
  let q := Nat.sub p (Nat.add c b)
  Nat.div (Nat.add (Nat.mul 1099511627776 p) (Nat.sub q 1)) q

private lemma initU0_eq (b c : ℕ) :
    initU0 b c =
      (1099511627776 * (1048576 * c) + ((1048576 * c - (c + b)) - 1)) /
        (1048576 * c - (c + b)) := by
  unfold initU0
  dsimp only []
  rw [nat_div_eq, nat_add_eq, nat_mul_eq, nat_mul_eq, nat_sub_eq, nat_sub_eq, nat_add_eq]

private def okExpBoundAux (f : ℕ → ℕ → ℕ) (g : ℕ → ℕ) (a b c : ℕ) : Bool :=
  Nat.ble 2 a && Nat.ble 1 c && Nat.ble 1 b &&
  Nat.ble (Nat.add (Nat.add c b) 1) (Nat.mul 1048576 c) &&
  match f b c with
  | 0 => Nat.ble (g 0) (Nat.mul a 1099511627776)
  | u + 1 => Nat.ble (g (u + 1)) (Nat.mul a 1099511627776)

private lemma okExpBoundAux_eq (f : ℕ → ℕ → ℕ) (g : ℕ → ℕ) (a b c : ℕ) :
    okExpBoundAux f g a b c =
      (Nat.ble 2 a && Nat.ble 1 c && Nat.ble 1 b && Nat.ble (c + b + 1) (1048576 * c) &&
       Nat.ble (g (f b c)) (a * 1099511627776)) := by
  simp only [okExpBoundAux, nat_add_eq, nat_mul_eq]
  cases f b c <;> rfl

private def okExpBound (a b c : ℕ) : Bool :=
  okExpBoundAux initU0 (iterCeilSq 20) a b c

private lemma okExpBound_eq (a b c : ℕ) :
    okExpBound a b c =
      (Nat.ble 2 a && Nat.ble 1 c && Nat.ble 1 b && Nat.ble (c + b + 1) (1048576 * c) &&
       Nat.ble (iterCeilSq 20 (initU0 b c)) (a * 1099511627776)) :=
  okExpBoundAux_eq initU0 (iterCeilSq 20) a b c

private lemma okExpBound_sound {a b c n : ℕ} (hok : okExpBound a b c = true)
    (hc_pi : c ≤ a.primeCounting) (han : a ≤ n) (hnb : n ≤ b) :
    (n : ℝ) / (Real.log (n : ℝ) - 1) ≤ n.primeCounting := by
  rw [okExpBound_eq, initU0_eq] at hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hok
  rcases hok with ⟨⟨⟨⟨ha2, hc1⟩, hb1⟩, hcb⟩, hiter⟩
  set p : ℕ := 1048576 * c
  set q : ℕ := p - (c + b)
  set u0 : ℕ := (1099511627776 * p + (q - 1)) / q
  have hq_pos_nat : 0 < q := by omega
  have hp_pos_nat : 0 < p := by omega
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc1
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb1
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos_nat
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos_nat
  set r : ℝ := 1 + (b : ℝ) / (c : ℝ)
  set x : ℝ := r / (1048576 : ℝ)
  have h1mx : 1 - x = (q : ℝ) / (p : ℝ) := by
    have hq_cast : (q : ℝ) = (p : ℝ) - ((c : ℝ) + (b : ℝ)) := by
      have hsub : c + b ≤ p := by omega
      rw [show q = p - (c + b) from rfl, Nat.cast_sub hsub, Nat.cast_add]
    have hp_cast : (p : ℝ) = 1048576 * (c : ℝ) := by
      simp [p]
    have hc_ne : (c : ℝ) ≠ 0 := ne_of_gt hc_pos
    have hp_ne : 1048576 * (c : ℝ) ≠ 0 := by positivity
    rw [hq_cast, hp_cast, eq_div_iff hp_ne]
    simp only [x, r]
    calc (1 - (1 + (b : ℝ) / (c : ℝ)) / 1048576) * (1048576 * (c : ℝ))
        = 1048576 * (c : ℝ) - (1 + (b : ℝ) / (c : ℝ)) * (c : ℝ) := by ring
      _ = 1048576 * (c : ℝ) - ((c : ℝ) + (b : ℝ) / (c : ℝ) * (c : ℝ)) := by ring
      _ = 1048576 * (c : ℝ) - ((c : ℝ) + (b : ℝ)) := by rw [div_mul_cancel₀ _ hc_ne]
  have h1mx_pos : 0 < 1 - x := by
    rw [h1mx]
    positivity
  have hexp_x : Real.exp x ≤ (p : ℝ) / (q : ℝ) := by
    have h1 := Real.add_one_le_exp (-x)
    have hmul : (1 - x) * Real.exp x ≤ 1 := by
      calc (1 - x) * Real.exp x = (-x + 1) * Real.exp x := by ring
        _ ≤ Real.exp (-x) * Real.exp x :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg x)
        _ = Real.exp (-x + x) := (Real.exp_add (-x) x).symm
        _ = 1 := by simp
    have hinv : Real.exp x ≤ 1 / (1 - x) := by
      rw [le_div_iff₀' h1mx_pos]
      exact hmul
    have hdiv_eq : 1 / (1 - x) = (p : ℝ) / (q : ℝ) := by
      rw [h1mx, one_div_div]
    exact hdiv_eq ▸ hinv
  have hu0 : (p : ℝ) / (q : ℝ) ≤ (u0 : ℝ) / (1099511627776 : ℝ) := by
    have hceil := ceil_div_ge (1099511627776 * p) q hq_pos_nat
    have heq : (p : ℝ) / (q : ℝ) =
        (((1099511627776 * p : ℕ) : ℝ) / (q : ℝ)) / (1099511627776 : ℝ) := by
      push_cast
      ring
    rw [heq]
    exact div_le_div_of_nonneg_right hceil (by positivity)
  have hexp_r : Real.exp r ≤ (a : ℝ) := by
    have hrx : r = ((2 ^ 20 : ℕ) : ℝ) * x := by
      simp only [x]
      push_cast
      ring
    rw [hrx, Real.exp_nat_mul]
    calc (Real.exp x) ^ (2 ^ 20)
        ≤ ((p : ℝ) / (q : ℝ)) ^ (2 ^ 20) :=
          pow_le_pow_left₀ (Real.exp_nonneg x) hexp_x (2 ^ 20)
      _ ≤ (iterCeilSq 20 u0 : ℝ) / (1099511627776 : ℝ) :=
          iterCeilSq_ge 20 ((p : ℝ) / (q : ℝ)) (by positivity) u0 hu0
      _ ≤ ((a * 1099511627776 : ℕ) : ℝ) / (1099511627776 : ℝ) := by
          have hcast : (iterCeilSq 20 u0 : ℝ) ≤ ((a * 1099511627776 : ℕ) : ℝ) := Nat.cast_le.mpr hiter
          exact div_le_div_of_nonneg_right hcast (by positivity)
      _ = (a : ℝ) := by
          push_cast
          ring
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have hn1 : 0 < n := by omega
    exact Nat.cast_pos.mpr hn1
  have han_cast : (a : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr han
  have hlog_ge : r ≤ Real.log (n : ℝ) := by
    have hexp_n : Real.exp r ≤ (n : ℝ) := le_trans hexp_r han_cast
    have hlog := Real.log_le_log (Real.exp_pos r) hexp_n
    rwa [Real.log_exp] at hlog
  have hbc_pos : 0 < (b : ℝ) / (c : ℝ) := by positivity
  have hlog_sub_pos : 0 < Real.log (n : ℝ) - 1 := by
    simp only [r] at hlog_ge
    linarith
  have hnb_cast : (n : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hnb
  have hmul_c : (n : ℝ) ≤ (c : ℝ) * (Real.log (n : ℝ) - 1) := by
    have hbc_le : (b : ℝ) / (c : ℝ) ≤ Real.log (n : ℝ) - 1 := by
      simp only [r] at hlog_ge
      linarith
    have hb_le : (b : ℝ) ≤ (Real.log (n : ℝ) - 1) * (c : ℝ) :=
      (div_le_iff₀ hc_pos).mp hbc_le
    linarith
  have hdiv_le_c : (n : ℝ) / (Real.log (n : ℝ) - 1) ≤ (c : ℝ) :=
    (div_le_iff₀ hlog_sub_pos).mpr hmul_c
  have hc_le_npi : (c : ℝ) ≤ (n.primeCounting : ℝ) := Nat.cast_le.mpr (le_trans hc_pi (Nat.monotone_primeCounting han))
  exact le_trans hdiv_le_c hc_le_npi

private def checkChunk : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], a, c, aEnd, cEnd => Nat.beq a aEnd && Nat.beq c cEnd
  | b :: rest, a, c, aEnd, cEnd =>
    Nat.ble a b && okExpBound a b c &&
    match Nat.sub (Nat.add b 1) a with
    | 0 =>
      match advanceCount 0 a c with
      | 0 => checkChunk rest (Nat.add b 1) 0 aEnd cEnd
      | c' + 1 => checkChunk rest (Nat.add b 1) (Nat.add c' 1) aEnd cEnd
    | d + 1 =>
      match advanceCount (Nat.add d 1) a c with
      | 0 => checkChunk rest (Nat.add b 1) 0 aEnd cEnd
      | c' + 1 => checkChunk rest (Nat.add b 1) (Nat.add c' 1) aEnd cEnd

private lemma checkChunk_cons (b : ℕ) (rest : List ℕ) (a c aEnd cEnd : ℕ) :
    checkChunk (b :: rest) a c aEnd cEnd =
      (Nat.ble a b && okExpBound a b c &&
       checkChunk rest (b + 1) (advanceCount (b + 1 - a) a c) aEnd cEnd) := by
  simp only [checkChunk, nat_add_eq, nat_sub_eq]
  cases b + 1 - a with
  | zero =>
    dsimp only []
    cases advanceCount 0 a c <;> rfl
  | succ d =>
    dsimp only []
    cases advanceCount (d + 1) a c <;> rfl

private lemma checkChunk_sound (ends : List ℕ) (a c aEnd cEnd : ℕ) (hc : c ≤ a.primeCounting)
    (hok : checkChunk ends a c aEnd cEnd = true) :
    cEnd ≤ aEnd.primeCounting ∧
      ∀ n : ℕ, a ≤ n → n < aEnd → (n : ℝ) / (Real.log (n : ℝ) - 1) ≤ n.primeCounting := by
  induction ends generalizing a c with
  | nil =>
    simp only [checkChunk, Bool.and_eq_true, Nat.beq_eq] at hok
    rcases hok with ⟨rfl, rfl⟩
    refine ⟨hc, ?_⟩
    intro n han hlt
    omega
  | cons b rest ih =>
    rw [checkChunk_cons] at hok
    simp only [Bool.and_eq_true, Nat.ble_eq] at hok
    rcases hok with ⟨⟨hab, hexp⟩, hrest⟩
    have hc' : advanceCount (b + 1 - a) a c ≤ (b + 1).primeCounting := by
      have hstep := advanceCount_le (b + 1 - a) a c hc
      have hlen : a + (b + 1 - a) = b + 1 := by omega
      rwa [hlen] at hstep
    rcases ih (b + 1) (advanceCount (b + 1 - a) a c) hc' hrest with ⟨hcEnd, hrange⟩
    refine ⟨hcEnd, ?_⟩
    intro n han hlt
    by_cases hnb : n ≤ b
    · exact okExpBound_sound hexp hc han hnb
    · exact hrange n (by omega) hlt

private def advance250Blocks : ℕ → ℕ → ℕ → ℕ
  | 0, n, c => advanceCount 143 n c
  | b + 1, n, c =>
    match Nat.add n 250 with
    | 0 => 0
    | nNext + 1 =>
      match advanceCount 250 n c with
      | 0 => advance250Blocks b (Nat.add nNext 1) 0
      | cNext + 1 => advance250Blocks b (Nat.add nNext 1) (Nat.add cNext 1)

private lemma advance250Blocks_succ (b n c : ℕ) :
    advance250Blocks (b + 1) n c = advance250Blocks b (n + 250) (advanceCount 250 n c) := by
  simp only [advance250Blocks, nat_add_eq]
  cases advanceCount 250 n c <;> rfl

private lemma advance250Blocks_le (b n c : ℕ) (hc : c ≤ n.primeCounting) :
    advance250Blocks b n c ≤ (n + 250 * b + 143).primeCounting := by
  induction b generalizing n c with
  | zero =>
    simpa [advance250Blocks] using advanceCount_le 143 n c hc
  | succ b ih =>
    rw [advance250Blocks_succ]
    have hc' := advanceCount_le 250 n c hc
    have hstep := ih (n + 250) (advanceCount 250 n c) hc'
    have heq : n + 250 + 250 * b + 143 = n + 250 * (b + 1) + 143 := by omega
    rwa [heq] at hstep

private lemma init_count_eq : advance250Blocks 21 0 0 = 711 := by
  decide +kernel

private def ends_0 : List ℕ :=
[
   5398, 5406, 5415, 5424, 5440, 5465, 5484, 5517, 5544, 5578, 5613, 5633, 5643, 5659, 5700, 5743,
   5787, 5816, 5851, 5901, 5962, 6008, 6037, 6064, 6091, 6133, 6177, 6213, 6249, 6285, 6328, 6388,
   6465, 6514, 6552, 6596, 6640, 6677, 6713, 6765, 6810, 6855, 6900, 6953, 6999, 7068, 7140, 7196,
   7242, 7304, 7343, 7387, 7417, 7444, 7456, 7473, 7483, 7500, 7526, 7553, 7596, 7657, 7713, 7775,
   7839, 7887, 7949, 8012, 8060, 8098, 8143, 8181, 8225, 8263, 8308, 8362, 8409, 8447, 8500, 8530,
   8558, 8586, 8613, 8641, 8677, 8713, 8766, 8830, 8894, 8967, 9024, 9088, 9145, 9201, 9264, 9329,
   9394, 9459, 9541, 9640, 9726, 9810, 9911, 10022, 10109, 10202, 10304, 10415, 10511, 10614, 10709, 10803,
   10898, 10992, 11087, 11173, 11267, 11345, 11421, 11488, 11563, 11631, 11689, 11738, 11785, 11824, 11871, 11927,
   11984, 12058, 12126, 12201, 12260, 12326, 12393, 12460, 12535, 12620, 12732, 12838, 12944, 13049, 13180, 13306,
   13415, 13521, 13627, 13725, 13847, 13964, 14089, 14215, 14307, 14377, 14437, 14521, 14591, 14677, 14764, 14869,
   14993, 15111, 15219, 15327, 15460, 15614, 15753, 15917, 16092, 16269, 16437, 16587, 16726, 16864, 16976, 17094,
   17230, 17368, 17489
  ]

private lemma chunk_0_ok : checkChunk ends_0 5393 711 17490 2012 = true := by
  decide +kernel
private def ends_1 : List ℕ :=
[
   17643, 17793, 17942, 18091, 18248, 18416, 18603, 18792, 18955, 19071, 19173, 19264, 19363, 19436, 19551, 19688,
   19801, 19930, 20051, 20198, 20358, 20527, 20680, 20814, 20963, 21105, 21246, 21405, 21558, 21718, 21889, 22079,
   22280, 22492, 22687, 22871, 23082, 23322, 23548, 23736, 23939, 24188, 24479, 24730, 24940, 25137, 25332, 25527,
   25713, 25917, 26113, 26327, 26552, 26761, 27004, 27252, 27481, 27691, 27871, 28093, 28321, 28540, 28740, 29002,
   29244, 29511
  ]

private lemma chunk_1_ok : checkChunk ends_1 17490 2012 29512 3204 = true := by
  decide +kernel
private def ends_2 : List ℕ :=
[
   29773, 30015, 30227, 30455, 30657, 30846, 31044, 31243, 31470, 31682, 31901, 32102, 32302, 32502, 32748, 33000,
   33272, 33527, 33799, 34129, 34419, 34724, 35059, 35369, 35686, 35986, 36274, 36560, 36847, 37173, 37502, 37832,
   38173, 38466, 38784, 39095, 39386, 39732, 40056, 40388, 40692, 40964, 41261, 41591
  ]

private lemma chunk_2_ok : checkChunk ends_2 29512 3204 41592 4347 = true := by
  decide +kernel
private def ends_3 : List ℕ :=
[
   41885, 42205, 42576, 43011, 43462, 43858, 44228, 44635, 45027, 45436, 45829, 46200, 46560, 46899, 47266, 47567,
   47901, 48248, 48587, 48926, 49284, 49663, 50046, 50448, 50873, 51260, 51635, 52057, 52494, 52884, 53289, 53726
  ]

private lemma chunk_3_ok : checkChunk ends_3 41592 4347 53727 5475 = true := by
  decide +kernel
private def ends_4 : List ℕ :=
[
   54156, 54576, 55025, 55457, 55868, 56307, 56749, 57231, 57777, 58311, 58873, 59389, 59980, 60570, 61110, 61665,
   62222, 62790, 63309, 63763, 64342, 64883, 65360, 65851
  ]

private lemma chunk_4_ok : checkChunk ends_4 53727 5475 65852 6579 = true := by
  decide +kernel
private def ends_5 : List ℕ :=
[
   66415, 66916, 67400, 67914, 68481, 68994, 69511, 70049, 70488, 70989, 71496, 72075, 72662, 73240, 73807, 74373,
   74950, 75579, 76194, 76797, 77378, 77979
  ]

private lemma chunk_5_ok : checkChunk ends_5 65852 6579 77980 7660 = true := by
  decide +kernel
private def ends_6 : List ℕ :=
[
   78623, 79251, 79837, 80439, 81054, 81752, 82449, 83147, 83855, 84534, 85262, 85964, 86623, 87319, 87988, 88707,
   89286, 89924, 90610
  ]

private lemma chunk_6_ok : checkChunk ends_6 77980 7660 90611 8769 = true := by
  decide +kernel
private def ends_7 : List ℕ :=
[
   91322, 92037, 92721, 93486, 94291, 95059, 95844, 96715, 97553, 98388, 99172, 100000
  ]

private lemma chunk_7_ok : checkChunk ends_7 90611 8769 100001 9592 = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a062854_R1_H2_R1.H1 := by
  intro n hn100k hn5393
  have hc_0 : (711 : ℕ) ≤ (5393 : ℕ).primeCounting := by
    have h := advance250Blocks_le 21 0 0 (Nat.zero_le _)
    rw [init_count_eq] at h
    simpa using h
  have hchunk_0 := checkChunk_sound ends_0 5393 711 17490 2012 hc_0 chunk_0_ok
  have hc_1 : (2012 : ℕ) ≤ (17490 : ℕ).primeCounting := hchunk_0.1
  have hchunk_1 := checkChunk_sound ends_1 17490 2012 29512 3204 hc_1 chunk_1_ok
  have hc_2 : (3204 : ℕ) ≤ (29512 : ℕ).primeCounting := hchunk_1.1
  have hchunk_2 := checkChunk_sound ends_2 29512 3204 41592 4347 hc_2 chunk_2_ok
  have hc_3 : (4347 : ℕ) ≤ (41592 : ℕ).primeCounting := hchunk_2.1
  have hchunk_3 := checkChunk_sound ends_3 41592 4347 53727 5475 hc_3 chunk_3_ok
  have hc_4 : (5475 : ℕ) ≤ (53727 : ℕ).primeCounting := hchunk_3.1
  have hchunk_4 := checkChunk_sound ends_4 53727 5475 65852 6579 hc_4 chunk_4_ok
  have hc_5 : (6579 : ℕ) ≤ (65852 : ℕ).primeCounting := hchunk_4.1
  have hchunk_5 := checkChunk_sound ends_5 65852 6579 77980 7660 hc_5 chunk_5_ok
  have hc_6 : (7660 : ℕ) ≤ (77980 : ℕ).primeCounting := hchunk_5.1
  have hchunk_6 := checkChunk_sound ends_6 77980 7660 90611 8769 hc_6 chunk_6_ok
  have hc_7 : (8769 : ℕ) ≤ (90611 : ℕ).primeCounting := hchunk_6.1
  have hchunk_7 := checkChunk_sound ends_7 90611 8769 100001 9592 hc_7 chunk_7_ok
  have hc_8 : (9592 : ℕ) ≤ (100001 : ℕ).primeCounting := hchunk_7.1
  by_cases hn_0 : n < 17490
  · exact hchunk_0.2 n (by omega) hn_0
  by_cases hn_1 : n < 29512
  · exact hchunk_1.2 n (by omega) hn_1
  by_cases hn_2 : n < 41592
  · exact hchunk_2.2 n (by omega) hn_2
  by_cases hn_3 : n < 53727
  · exact hchunk_3.2 n (by omega) hn_3
  by_cases hn_4 : n < 65852
  · exact hchunk_4.2 n (by omega) hn_4
  by_cases hn_5 : n < 77980
  · exact hchunk_5.2 n (by omega) hn_5
  by_cases hn_6 : n < 90611
  · exact hchunk_6.2 n (by omega) hn_6
  exact hchunk_7.2 n (by omega) (by omega)

