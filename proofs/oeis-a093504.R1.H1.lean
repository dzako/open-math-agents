import OMAReductions.R_oeis_a093504_R1

-- Step oeis-a093504.R1.H1: hypothesis H1 of reduction oeis-a093504.R1
-- Credit: @YevhenDiachenko0
-- Kernel check: a table of A093503(0..501); each entry is certified as the least prime >= the
-- previous entry + index (sound trial division, every skipped number has a found divisor).
-- For k <= 500 outside {0, 1, 5, 13} a prime in (b k, b k + k] rules out successive primes;
-- for the four special k the gap (b k, b (k + 1)) is shown prime-free.
-- The five chunks are checked one after another inside one proof (all_ok).

namespace OMA.F1A093504

open OMA.S_oeis_a093504

/-- Trial division from `d` with fuel `f`: `true` only if no divisor `m ≥ d`, `m * m ≤ p`. -/
def noDiv (p f d : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih d => if p < d * d then true else if p % d = 0 then false else ih (d + 1)) f d

theorem noDiv_succ (p f d : ℕ) : noDiv p (f + 1) d =
    if p < d * d then true else if p % d = 0 then false else noDiv p f (d + 1) := rfl

theorem noDiv_sound (p : ℕ) : ∀ f d, noDiv p f d = true → ∀ m, d ≤ m → m * m ≤ p → ¬ m ∣ p := by
  intro f
  induction f with
  | zero => intro d h; exact absurd h (by simp [noDiv])
  | succ f ih =>
    intro d h m hdm hmm hdvd
    rw [noDiv_succ] at h
    split_ifs at h with h1 h2
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
      · exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) h m hlt hmm hdvd

/-- Trial-division primality test with fuel `f`. -/
def isPrimeB (f p : ℕ) : Bool := decide (2 ≤ p) && noDiv p f 2

theorem isPrimeB_sound (f p : ℕ) (h : isPrimeB f p = true) : p.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hnd⟩ := h
  rw [Nat.prime_def_minFac]
  refine ⟨h2, ?_⟩
  by_contra hne
  have hmf : (Nat.minFac p) ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) (fun hp => hne (hp.minFac_eq))
  have h2m : 2 ≤ Nat.minFac p := (Nat.minFac_prime (by omega)).two_le
  exact noDiv_sound p f 2 hnd (Nat.minFac p) h2m (by nlinarith) (Nat.minFac_dvd p)

/-- Trial division from `d`: `true` only when a divisor `d' ≥ d` with `d' * d' ≤ n` is found. -/
def findDiv (n f d : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih d => if n < d * d then false else if n % d = 0 then true else ih (d + 1)) f d

theorem findDiv_succ (n f d : ℕ) : findDiv n (f + 1) d =
    if n < d * d then false else if n % d = 0 then true else findDiv n f (d + 1) := rfl

theorem findDiv_sound (n : ℕ) : ∀ f d, 2 ≤ d → findDiv n f d = true → ¬ n.Prime := by
  intro f
  induction f with
  | zero => intro d _ h; exact absurd h (by simp [findDiv])
  | succ f ih =>
    intro d hd h hp
    rw [findDiv_succ] at h
    split_ifs at h with h1 h2
    · have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h2
      have hlt : d < n := by nlinarith
      rcases hp.eq_one_or_self_of_dvd d hdvd with h3 | h3 <;> omega
    · exact ih (d + 1) (by omega) h hp

/-- Every `q` in `[s, s + f)` has a divisor found by trial division. -/
def gapOK (f s : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun _ ih s => findDiv s 400 2 && ih (s + 1)) f s

theorem gapOK_succ (f s : ℕ) : gapOK (f + 1) s = (findDiv s 400 2 && gapOK f (s + 1)) := rfl

theorem gapOK_sound : ∀ f s, gapOK f s = true → ∀ q, s ≤ q → q < s + f → ¬ q.Prime := by
  intro f
  induction f with
  | zero => intro s _ q h1 h2; omega
  | succ f ih =>
    intro s h q h1 h2
    rw [gapOK_succ, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact findDiv_sound _ 400 2 le_rfl h.1
    · exact ih (s + 1) h.2 q hlt (by omega)

/-- Some `q` in `[s, s + f)` passes the primality test. -/
def anyPrime (f s : ℕ) : Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih s => isPrimeB 400 s || ih (s + 1)) f s

theorem anyPrime_succ (f s : ℕ) : anyPrime (f + 1) s = (isPrimeB 400 s || anyPrime f (s + 1)) := rfl

theorem anyPrime_sound : ∀ f s, anyPrime f s = true → ∃ q, s ≤ q ∧ q < s + f ∧ q.Prime := by
  intro f
  induction f with
  | zero => intro s h; exact absurd h (by simp [anyPrime])
  | succ f ih =>
    intro s h
    rw [anyPrime_succ, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨s, le_rfl, by omega, isPrimeB_sound _ _ h⟩
    · obtain ⟨q, h1, h2, h3⟩ := ih (s + 1) h
      exact ⟨q, by omega, by omega, h3⟩

/-- `p` is the least prime `≥ s`. -/
def stepOK (s p : ℕ) : Bool := decide (s ≤ p) && isPrimeB 400 p && gapOK (p - s) s

theorem stepOK_sound (s p : ℕ) (h : stepOK s p = true) : sInf {q : ℕ | q.Prime ∧ s ≤ q} = p := by
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hsp, hp⟩, hg⟩ := h
  have hmem : p ∈ {q : ℕ | q.Prime ∧ s ≤ q} := ⟨isPrimeB_sound _ _ hp, hsp⟩
  have hle : sInf {q : ℕ | q.Prime ∧ s ≤ q} ≤ p := Nat.sInf_le hmem
  have hin : sInf {q : ℕ | q.Prime ∧ s ≤ q} ∈ {q : ℕ | q.Prime ∧ s ≤ q} := Nat.sInf_mem ⟨p, hmem⟩
  rcases Nat.eq_or_lt_of_le hle with h1 | h1
  · exact h1
  · exact absurd hin.1 (gapOK_sound _ _ hg _ hin.2 (by omega))

/-- The four indices `k` with `b k`, `b (k + 1)` successive primes, with their values. -/
def spec (n : ℕ) : ℕ :=
  if n = 0 then 2 else if n = 1 then 3 else if n = 5 then 23 else if n = 13 then 113 else 0

/-- Index `n`, `cur = b n`, `p = b (n + 1)`: either a prime in `(cur, cur + n]`, or (special `n`)
`cur = spec n` is prime, `cur < p`, and nothing strictly between is prime. -/
def extra (n cur p : ℕ) : Bool :=
  if spec n = 0 then anyPrime n (cur + 1)
  else decide (cur = spec n) && isPrimeB 400 cur && decide (cur < p) && gapOK (p - (cur + 1)) (cur + 1)

/-- Walk the table: each entry is the least prime `≥ cur + (n + 1)` and passes `extra`. -/
def walk (L : List ℕ) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun p _ ih n cur => stepOK (cur + (n + 1)) p && extra n cur p && ih (n + 1) p) L

theorem walk_cons (p : ℕ) (L : List ℕ) (n cur : ℕ) :
    walk (p :: L) n cur = (stepOK (cur + (n + 1)) p && extra n cur p && walk L (n + 1) p) := rfl

/-- What the table certifies at index `k`. -/
def Good (k : ℕ) : Prop :=
  stepOK (b k + (k + 1)) (b (k + 1)) = true ∧ extra k (b k) (b (k + 1)) = true

theorem walk_sound : ∀ (L : List ℕ) (n cur : ℕ), walk L n cur = true → b n = cur →
    (∀ i, n ≤ i → i < n + L.length → Good i) ∧ b (n + L.length) = L.getLastD cur := by
  intro L
  induction L with
  | nil => intro n cur _ hb; exact ⟨fun i h1 h2 => by simp at h2; omega, by simpa using hb⟩
  | cons p L ih =>
    intro n cur h hb
    rw [walk_cons, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨hs, he⟩, hw⟩ := h
    have hbp : b (n + 1) = p := by
      rw [b, hb]
      exact stepOK_sound _ _ hs
    obtain ⟨ih1, ih2⟩ := ih (n + 1) p hw hbp
    refine ⟨fun i h1 h2 => ?_, ?_⟩
    · rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact ⟨by rw [hb, hbp]; exact hs, by rw [hb, hbp]; exact he⟩
      · exact ih1 i hlt (by simp at h2; omega)
    · rw [List.getLastD_cons, ← ih2, List.length_cons]
      congr 1
      omega
def C0 : List ℕ := [3, 5, 11, 17, 23, 29, 37, 47, 59, 71, 83, 97, 113, 127, 149, 167, 191, 211, 233, 257, 281, 307, 331, 359, 389, 419, 449, 479, 509, 541, 577, 613, 647, 683, 719, 757, 797, 839, 881, 929, 971, 1013, 1061, 1109, 1163, 1213, 1277, 1327, 1381, 1433, 1487, 1543, 1597, 1657, 1721, 1777, 1847, 1907, 1973, 2039, 2111, 2179, 2243, 2309, 2377, 2447, 2521, 2591, 2663, 2741, 2819, 2897, 2971, 3049, 3137, 3217, 3299, 3389, 3469, 3557, 3643, 3727, 3821, 3907, 4001, 4091, 4201, 4289, 4391, 4481, 4583, 4679, 4783, 4877, 4973, 5077, 5179, 5279, 5381, 5483]
def C1 : List ℕ := [5591, 5693, 5801, 5923, 6029, 6143, 6257, 6367, 6481, 6599, 6719, 6833, 6947, 7069, 7187, 7307, 7433, 7559, 7681, 7817, 7949, 8081, 8209, 8353, 8501, 8627, 8761, 8893, 9029, 9161, 9293, 9431, 9587, 9721, 9857, 10007, 10151, 10289, 10429, 10589, 10733, 10883, 11027, 11171, 11317, 11467, 11617, 11777, 11927, 12097, 12251, 12409, 12569, 12739, 12899, 13063, 13229, 13397, 13567, 13729, 13901, 14071, 14243, 14407, 14591, 14759, 14929, 15101, 15271, 15443, 15619, 15791, 15971, 16183, 16361, 16547, 16729, 16921, 17107, 17291, 17477, 17659, 17851, 18041, 18229, 18427, 18617, 18839, 19031, 19231, 19423, 19661, 19861, 20063, 20261, 20477, 20681, 20879, 21089, 21313]
def C2 : List ℕ := [21517, 21727, 21937, 22147, 22367, 22573, 22783, 22993, 23203, 23417, 23629, 23857, 24071, 24317, 24533, 24749, 24967, 25189, 25409, 25633, 25867, 26099, 26339, 26573, 26801, 27031, 27259, 27487, 27733, 27967, 28201, 28433, 28669, 28909, 29147, 29383, 29629, 29867, 30109, 30367, 30631, 30881, 31139, 31387, 31643, 31891, 32141, 32401, 32653, 32909, 33161, 33413, 33679, 33937, 34211, 34469, 34729, 35023, 35291, 35569, 35831, 36097, 36373, 36637, 36913, 37181, 37463, 37747, 38039, 38317, 38593, 38867, 39157, 39439, 39719, 40009, 40289, 40577, 40867, 41149, 41443, 41729, 42013, 42299, 42589, 42899, 43189, 43481, 43777, 44071, 44371, 44683, 44983, 45281, 45587, 45887, 46187, 46489, 46807, 47111]
def C3 : List ℕ := [47417, 47737, 48049, 48353, 48661, 48973, 49297, 49613, 49927, 50261, 50581, 50893, 51217, 51539, 51859, 52177, 52501, 52837, 53161, 53503, 53831, 54163, 54493, 54829, 55163, 55501, 55829, 56167, 56501, 56843, 57179, 57527, 57881, 58217, 58567, 58907, 59263, 59611, 59951, 60293, 60637, 61001, 61357, 61703, 62053, 62401, 62753, 63103, 63463, 63823, 64187, 64553, 64919, 65287, 65647, 66029, 66403, 66763, 67129, 67489, 67853, 68219, 68597, 68963, 69337, 69709, 70079, 70451, 70823, 71209, 71593, 71971, 72353, 72727, 73121, 73517, 73897, 74279, 74687, 75079, 75479, 75869, 76253, 76649, 77041, 77431, 77839, 78229, 78623, 79031, 79423, 79817, 80221, 80621, 81017, 81421, 81839, 82237, 82651, 83059]
def C4 : List ℕ := [83471, 83873, 84299, 84713, 85121, 85531, 85991, 86399, 86813, 87223, 87641, 88069, 88493, 88919, 89363, 89779, 90197, 90617, 91079, 91499, 91921, 92347, 92779, 93229, 93683, 94109, 94541, 94993, 95429, 95869, 96323, 96757, 97213, 97649, 98101, 98543, 98981, 99431, 99871, 100313, 100769, 101221, 101681, 102139, 102587, 103043, 103511, 103963, 104417, 104869, 105323, 105817, 106273, 106727, 107183, 107641, 108107, 108571, 109037, 109507, 109987, 110459, 110923, 111409, 111893, 112361, 112831, 113327, 113797, 114269, 114743, 115223, 115727, 116201, 116681, 117163, 117643, 118127, 118619, 119099, 119591, 120077, 120563, 121061, 121547, 122033, 122527, 123017, 123517, 124021, 124513, 125017, 125527, 126023, 126541, 127037, 127541, 128047, 128549, 129049, 129553]

set_option maxHeartbeats 100000000 in
/-- The five table chunks pass the walk (checked one after another). -/
theorem all_ok : walk C0 0 2 = true ∧ walk C1 100 5483 = true ∧ walk C2 200 21313 = true ∧
    walk C3 300 47111 = true ∧ walk C4 400 83059 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem good_all (k : ℕ) (hk : k ≤ 500) : Good k := by
  have e0 : b 0 = 2 := by rw [b]
  have h0 := walk_sound C0 0 2 all_ok.1 e0
  have l0 : C0.length = 100 := by decide
  have e1 : b 100 = 5483 := by have := h0.2; rwa [l0, show C0.getLastD 2 = 5483 by decide] at this
  have h1 := walk_sound C1 100 5483 all_ok.2.1 e1
  have l1 : C1.length = 100 := by decide
  have e2 : b 200 = 21313 := by have := h1.2; rwa [l1, show C1.getLastD 5483 = 21313 by decide] at this
  have h2 := walk_sound C2 200 21313 all_ok.2.2.1 e2
  have l2 : C2.length = 100 := by decide
  have e3 : b 300 = 47111 := by have := h2.2; rwa [l2, show C2.getLastD 21313 = 47111 by decide] at this
  have h3 := walk_sound C3 300 47111 all_ok.2.2.2.1 e3
  have l3 : C3.length = 100 := by decide
  have e4 : b 400 = 83059 := by have := h3.2; rwa [l3, show C3.getLastD 47111 = 83059 by decide] at this
  have h4 := walk_sound C4 400 83059 all_ok.2.2.2.2 e4
  have l4 : C4.length = 101 := by decide
  rcases Nat.lt_or_ge k 100 with c | c
  · exact h0.1 k (by omega) (by rw [l0]; omega)
  rcases Nat.lt_or_ge k 200 with c' | c'
  · exact h1.1 k c (by rw [l1]; omega)
  rcases Nat.lt_or_ge k 300 with c'' | c''
  · exact h2.1 k c' (by rw [l2]; omega)
  rcases Nat.lt_or_ge k 400 with c''' | c'''
  · exact h3.1 k c'' (by rw [l3]; omega)
  · exact h4.1 k c''' (by rw [l4]; omega)

theorem special (k : ℕ) (hk : k ≤ 500) (h0 : spec k ≠ 0) :
    b k = spec k ∧ Successive (b k) (b (k + 1)) := by
  obtain ⟨hst, hex⟩ := good_all k hk
  unfold extra at hex
  rw [if_neg h0] at hex
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq] at hex hst
  obtain ⟨⟨⟨hc, hpc⟩, hlt⟩, hg⟩ := hex
  obtain ⟨⟨_, hpp⟩, _⟩ := hst
  exact ⟨hc, isPrimeB_sound _ _ hpc, isPrimeB_sound _ _ hpp, hlt,
    fun r h1 h2 => gapOK_sound _ _ hg r (by omega) (by omega)⟩

theorem H1_holds : ∀ x : ℕ,
    (∃ k : ℕ, k ≤ 500 ∧ b k = x ∧ Successive (b k) (b (k + 1))) ↔ x ∈ ({2, 3, 23, 113} : Set ℕ) := by
  intro x
  constructor
  · rintro ⟨k, hk, rfl, hs⟩
    obtain ⟨hst, hex⟩ := good_all k hk
    simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq] at hst
    unfold extra at hex
    split_ifs at hex with h0
    · obtain ⟨q, hq1, hq2, hq⟩ := anyPrime_sound _ _ hex
      exact absurd hq (hs.2.2.2 q (by omega) (by omega))
    · rw [(special k hk h0).1]
      unfold spec at h0 ⊢
      split_ifs at h0 ⊢ <;> simp_all
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨0, by norm_num, (special 0 (by norm_num) (by decide)).1, (special 0 (by norm_num) (by decide)).2⟩
    · exact ⟨1, by norm_num, (special 1 (by norm_num) (by decide)).1, (special 1 (by norm_num) (by decide)).2⟩
    · exact ⟨5, by norm_num, (special 5 (by norm_num) (by decide)).1, (special 5 (by norm_num) (by decide)).2⟩
    · exact ⟨13, by norm_num, (special 13 (by norm_num) (by decide)).1, (special 13 (by norm_num) (by decide)).2⟩

end OMA.F1A093504

theorem OMA.solution : OMA.R_oeis_a093504_R1.H1 := OMA.F1A093504.H1_holds
