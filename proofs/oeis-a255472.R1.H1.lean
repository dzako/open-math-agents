import OMAReductions.R_oeis_a255472_R1

open OMA.S_oeis_a255472

private def W : ℕ := 8617633974682806797613693519933848663271456316090745902837870136056241639621607370770043986884280318822293007483833165964227444242301025200856845971232110647496236293475292618871900905644200789322756953841048434314522449237791270634951497523968968224314365410772884955175554144325137620254912957166737934598963963197159212419729353034147958250960331304278978586803306030408213062236748682665517443971165238746607369911425952474252264349155968689546774222820669350814404927347658403914543560107228907999645812939699912633200717183238576072238052839907213925695878498277241391565790031424996919489194788179076610280474488250926703563109136655358418110866227002453259977404102244439552318939483140105246540289115517475857561992721264457764017378106373922756756416887187754290190563042023405752784994616687237157031229113320555093113328883371134002036557529717622369078341853242762982612186391861045810429952

private def getP (n : ℕ) : ℕ := (W >>> (10 * n)) &&& 1023

private def noDivFrom (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => true
  | fuel' + 1 =>
    if Nat.blt n (d * d) then true
    else if Nat.beq (n % d) 0 then false
    else noDivFrom n (d + 1) fuel'

private def isPrimeB (n : ℕ) : Bool :=
  if Nat.blt n 2 then false else noDivFrom n 2 25

private lemma noDivFrom_sound (n d fuel : ℕ) (hd : 2 ≤ d)
    (h : noDivFrom n d fuel = true) :
    ∀ k, d ≤ k → k < d + fuel → k * k ≤ n → ¬ (k ∣ n) := by
  induction fuel generalizing d with
  | zero => intro k h1 h2; omega
  | succ fuel' ih =>
    intro k hk1 hk2 hsq hdvd
    unfold noDivFrom at h
    by_cases hlt : n < d * d
    · nlinarith
    · have hblt : Nat.blt n (d * d) = false := by
        cases hb : Nat.blt n (d * d)
        · rfl
        · exact absurd (Nat.blt_eq.mp hb) hlt
      rw [hblt] at h
      by_cases hmod : n % d = 0
      · have hbeq : Nat.beq (n % d) 0 = true := Nat.beq_eq.mpr hmod
        rw [hbeq] at h; simp at h
      · have hbeq : Nat.beq (n % d) 0 = false := by
          cases hb : Nat.beq (n % d) 0
          · rfl
          · exact absurd (Nat.beq_eq.mp hb) hmod
        rw [hbeq] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rcases eq_or_lt_of_le hk1 with rfl | hgt
        · exact hmod (Nat.dvd_iff_mod_eq_zero.mp hdvd)
        · exact ih (d + 1) (by omega) h k (by omega) (by omega) hsq hdvd

private lemma isPrime_of_isPrimeB {n : ℕ} (hle : n < 625) (h : isPrimeB n = true) : n.Prime := by
  unfold isPrimeB at h
  by_cases h2 : n < 2
  · have : Nat.blt n 2 = true := by rw [Nat.blt_eq]; simpa using h2
    rw [this] at h; simp at h
  · have hblt : Nat.blt n 2 = false := by
      cases hb : Nat.blt n 2
      · rfl
      · exact absurd (Nat.blt_eq.mp hb) h2
    rw [hblt] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [Nat.prime_def_lt']
    refine ⟨by omega, fun m hm1 hm2 hdvd => ?_⟩
    by_cases hsq : m * m ≤ n
    · have hmlt : m < 27 := by nlinarith
      exact noDivFrom_sound n 2 25 (by omega) h m hm1 hmlt hsq hdvd
    · obtain ⟨k, hk⟩ := hdvd
      have hk_dvd : k ∣ n := ⟨m, by rw [mul_comm]; exact hk⟩
      have hk2 : 2 ≤ k := by
        rcases k with _ | _ | k
        · simp at hk; omega
        · simp at hk; omega
        · omega
      have hksq : k * k ≤ n := by nlinarith
      have hklt : k < 27 := by nlinarith
      exact noDivFrom_sound n 2 25 (by omega) h k hk2 hklt hksq hk_dvd

private def checkOne (n : ℕ) : Bool :=
  let p := getP n
  let q := 2 * n - p
  Nat.ble p q && Nat.beq (p + q) (2 * n) &&
    isPrimeB p && isPrimeB q && (isPrimeB (p + 6) || isPrimeB (q + 6))

private def checkRange (lo : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => checkOne lo && checkRange (lo + 1) len

private lemma checkRange_sound : ∀ len lo, checkRange lo len = true →
    ∀ n, lo ≤ n → n < lo + len → checkOne n = true := by
  intro len
  induction len with
  | zero => intro lo _ n h1 h2; omega
  | succ len ih =>
    intro lo h n h1 h2
    unfold checkRange at h
    rw [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le h1 with rfl | hgt
    · exact h.1
    · exact ih (lo + 1) h.2 n (by omega) (by omega)

private lemma all_ok : checkRange 4 297 = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a255472_R1.H1 := by
  intro n hle hgt
  have hok := checkRange_sound 297 4 all_ok n (by omega) (by omega)
  unfold checkOne at hok
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.beq_eq] at hok
  rcases hok with ⟨⟨⟨⟨hpq, hsum⟩, hpB⟩, hqB⟩, h6⟩
  set p := getP n
  set q := 2 * n - p
  have hp_lt : p < 625 := by omega
  have hq_lt : q < 625 := by omega
  have hp : p.Prime := isPrime_of_isPrimeB hp_lt hpB
  have hq : q.Prime := isPrime_of_isPrimeB hq_lt hqB
  refine ⟨p, q, hp, hq, hpq, hsum, ?_⟩
  rcases h6 with hp6 | hq6
  · exact Or.inl ⟨hp, isPrime_of_isPrimeB (by omega) hp6⟩
  · exact Or.inr ⟨hq, isPrime_of_isPrimeB (by omega) hq6⟩
