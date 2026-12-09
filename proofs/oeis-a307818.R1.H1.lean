import OMAReductions.R_oeis_a307818_R1
/-! Verified prime-sieve toolkit by @LordMike, copied unchanged from closed PR #120807,
head 66346618e942d779031f6101b4d238b9a8f4d4c3. Goldbach coverage redesign: OpenAI Codex/@follperson. -/

namespace R2W

/-! The prime sieve on one big `Nat` is the project kernel toolkit (`KT_Tools`, @LordMike). -/

def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => p n && allBelow p n

theorem allBelow_spec (p : ℕ → Bool) (n : ℕ) :
    allBelow p n = true ↔ ∀ x < n, p x = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ x hx
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h | h
      · exact h2 x h
      · exact h ▸ h1
    · intro h
      exact ⟨h n (Nat.lt_succ_self n), fun x hx => h x (Nat.lt_succ_of_lt hx)⟩

/-- Bits at the multiples of `p` below `p * 2 ^ j`. -/
def dbl (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => dbl p j ||| (dbl p j <<< (p * 2 ^ j))

theorem dbl_testBit (p : ℕ) (hp : 0 < p) (j i : ℕ) :
    (dbl p j).testBit i = decide (p ∣ i ∧ i < p * 2 ^ j) := by
  induction j generalizing i with
  | zero =>
    show (2 ^ 0).testBit i = _
    rw [Nat.testBit_two_pow, decide_eq_decide]
    constructor
    · rintro rfl
      exact ⟨dvd_zero p, by simpa using hp⟩
    · rintro ⟨⟨k, rfl⟩, h⟩
      have : k = 0 := by
        by_contra hk
        have : p * 1 ≤ p * k := Nat.mul_le_mul_left p (Nat.pos_of_ne_zero hk)
        simp at h
        omega
      simp [this]
  | succ j ih =>
    rw [dbl, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    have h2 : p * 2 ^ (j + 1) = 2 * (p * 2 ^ j) := by rw [pow_succ]; ring
    have hd : p ∣ p * 2 ^ j := ⟨2 ^ j, rfl⟩
    rw [h2]
    generalize p * 2 ^ j = s at hd ⊢
    constructor
    · rintro (⟨h1, h3⟩ | ⟨h1, h3, h4⟩)
      · exact ⟨h1, by omega⟩
      · refine ⟨?_, by omega⟩
        have : p ∣ (i - s) + s := dvd_add h3 hd
        rwa [Nat.sub_add_cancel h1] at this
    · rintro ⟨h1, h3⟩
      by_cases h : i < s
      · left; exact ⟨h1, h⟩
      · right; exact ⟨by omega, Nat.dvd_sub h1 hd, by omega⟩

def pj (N p : ℕ) : ℕ := Nat.log2 (N / p) + 1

def pm (N p : ℕ) : ℕ := dbl p (pj N p) <<< (2 * p)

theorem pm_testBit (N p : ℕ) (hp : 0 < p) (i : ℕ) :
    (pm N p).testBit i = decide (2 * p ≤ i ∧ p ∣ i ∧ i < 2 * p + p * 2 ^ pj N p) := by
  rw [pm, Nat.testBit_shiftLeft, dbl_testBit p hp, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  have hd : p ∣ 2 * p := ⟨2, by ring⟩
  generalize p * 2 ^ pj N p = T
  generalize 2 * p = u at hd ⊢
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, by omega⟩
    have : p ∣ (i - u) + u := dvd_add h2 hd
    rwa [Nat.sub_add_cancel h1] at this
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, Nat.dvd_sub h2 hd, by omega⟩

/-- The composite mask. -/
def cm (N : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: L => pm N p ||| cm N L

theorem cm_testBit (N : ℕ) (L : List ℕ) (hL : ∀ p ∈ L, 0 < p) (i : ℕ) :
    (cm N L).testBit i = true ↔
      ∃ p ∈ L, 2 * p ≤ i ∧ p ∣ i ∧ i < 2 * p + p * 2 ^ pj N p := by
  induction L with
  | nil => simp [cm]
  | cons p L ih =>
    rw [cm, Nat.testBit_or, Bool.or_eq_true, pm_testBit N p (hL p (by simp)),
      ih (fun q hq => hL q (by simp [hq]))]
    simp

/-- Evaluate `m` once in the kernel and hand `f` the resulting literal. -/
def withVal {α : Type} (m : ℕ) (f : ℕ → α) : α :=
  match m + 1 with
  | 0 => f m
  | k + 1 => f k

theorem withVal_eq {α : Type} (m : ℕ) (f : ℕ → α) : withVal m f = f m := rfl

def sieveOK (N B : ℕ) (L : List ℕ) : Bool :=
  decide (N ≤ (B + 1) ^ 2) &&
  L.all (fun p => decide (2 ≤ p) && decide (N ≤ p * 2 ^ pj N p)) &&
  withVal (cm N L) fun m => allBelow (fun d => decide (d < 2) || m.testBit d || L.contains d) (B + 1)

theorem sieve_spec (N B : ℕ) (L : List ℕ) (h : sieveOK N B L = true) (i : ℕ) (h2 : 2 ≤ i)
    (hi : i < N) : (cm N L).testBit i = false ↔ i.Prime := by
  simp only [sieveOK, withVal_eq, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, allBelow_spec,
    Bool.or_eq_true, List.contains_iff_mem] at h
  obtain ⟨⟨hB, hL⟩, hA⟩ := h
  have hpos : ∀ p ∈ L, 0 < p := fun p hp => by have := (hL p hp).1; omega
  have sound : ∀ k, (cm N L).testBit k = true → ¬ k.Prime := by
    intro k hk hpr
    obtain ⟨p, hp, h1, h3, -⟩ := (cm_testBit N L hpos k).1 hk
    have := (hL p hp).1
    rcases (Nat.dvd_prime hpr).1 h3 with h | h <;> omega
  constructor
  · intro hf
    by_contra hnp
    have hq := Nat.minFac_prime (show i ≠ 1 by omega)
    have hqd := Nat.minFac_dvd i
    have hsq := Nat.minFac_sq_le_self (show 0 < i by omega) hnp
    generalize i.minFac = q at hq hqd hsq
    have hqB : q < B + 1 := by
      by_contra hc
      have : (B + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hqL : q ∈ L := by
      rcases hA q hqB with (h | h) | h
      · have := hq.two_le; omega
      · exact absurd hq (sound q h)
      · exact h
    have hne : q ≠ i := fun e => hnp (e ▸ hq)
    obtain ⟨m, hm⟩ := hqd
    have hm2 : 2 * q ≤ i := by
      rcases m with _ | _ | m
      · simp at hm; omega
      · simp at hm; omega
      · rw [hm]; nlinarith [hq.two_le]
    have hN := (hL q hqL).2
    have : (cm N L).testBit i = true :=
      (cm_testBit N L hpos i).2 ⟨q, hqL, hm2, ⟨m, hm⟩, by omega⟩
    rw [hf] at this
    cases this
  · intro hpr
    by_contra hc
    exact sound i (by simpa using hc) hpr


end R2W


/-! A bit-parallel Goldbach cover: one shifted prime mask replaces every individual witness.
Prime-sieve foundation: @LordMike, PR #120807. Coverage method: OpenAI Codex/@follperson. -/
namespace GoldbachCoverage

def primeMask (N : ℕ) (L : List ℕ) : ℕ := ((2^N-1) ^^^ R2W.cm N L) % 2^N

theorem primeMask_spec (N B : ℕ) (L : List ℕ) (h : R2W.sieveOK N B L = true)
    (i : ℕ) (h2 : 2 ≤ i) (hi : i < N) :
    (primeMask N L).testBit i = true ↔ i.Prime := by
  simpa [primeMask, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, hi] using
    R2W.sieve_spec N B L h i h2 hi

def clippedShift (G p : ℕ) : ℕ := ((G <<< p) >>> (p*p+3)) <<< (p*p+3)

theorem clippedShift_spec (G p i : ℕ) :
    (clippedShift G p).testBit i = true ↔
      p*p+3 ≤ i ∧ p ≤ i ∧ G.testBit (i-p) = true := by
  by_cases h : p*p+3 ≤ i
  · have he : p*p+3+(i-(p*p+3)) = i := by omega
    simp only [clippedShift, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      Bool.and_eq_true, decide_eq_true_eq]
    rw [he]
  · simp [clippedShift, Nat.testBit_shiftLeft, h]

def cover (G : ℕ) : List ℕ → ℕ
  | [] => 0
  | p::ps => clippedShift G p ||| cover G ps

theorem cover_sound (G : ℕ) (ps : List ℕ) (i : ℕ)
    (h : (cover G ps).testBit i = true) :
    ∃ p ∈ ps, p*p+3 ≤ i ∧ p ≤ i ∧ G.testBit (i-p) = true := by
  induction ps with
  | nil => simp [cover] at h
  | cons p ps ih =>
    rw [cover, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨p, List.mem_cons_self, (clippedShift_spec G p i).1 h⟩
    · obtain ⟨q, hq, hh⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, hh⟩

def required : ℕ := R2W.dbl 2 15 % 2^56726

theorem required_bit (n : ℕ) (hn : 31638 ≤ n) (hu : n ≤ 60000) :
    required.testBit (2*n-63276) = true := by
  rw [required, Nat.testBit_mod_two_pow]
  simp only [Bool.and_eq_true, decide_eq_true_eq, R2W.dbl_testBit 2 (by omega), pow_succ,
    decide_eq_true_eq]
  refine ⟨by omega, ⟨?_, by norm_num; omega⟩⟩
  exact ⟨n-31638, by omega⟩

theorem covered_of_check (G : ℕ)
    (h : ((cover G ps >>> 63276) &&& required) = required)
    (n : ℕ) (hn : 31638 ≤ n) (hu : n ≤ 60000) :
    ∃ p ∈ ps, p*p+3 ≤ 2*n ∧ p ≤ 2*n ∧ G.testBit (2*n-p) = true := by
  have hh := congrArg (fun x : ℕ => x.testBit (2*n-63276)) h
  rw [Nat.testBit_and, required_bit n hn hu, Bool.and_true, Nat.testBit_shiftRight,
    show 63276+(2*n-63276)=2*n by omega] at hh
  exact cover_sound G ps (2*n) hh

end GoldbachCoverage


/-! Bit-parallel certificate for A307818's finite range.
Prime sieve and original finite-range proof: @LordMike, closed PR #120807.
Coverage redesign: OpenAI Codex and @follperson. -/
namespace GoldbachCoverage

def PL : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337]

theorem sieve_checked : R2W.sieveOK 120008 346 PL = true := by decide +kernel

theorem primes_checked : ∀ p ∈ PL, p.Prime := by decide +kernel

theorem covered_checked0 : R2W.withVal (primeMask 120008 PL) (fun G =>
    decide (((cover G PL >>> 63276) &&& required) = required)) = true := by decide +kernel

theorem covered_checked :
    ((cover (primeMask 120008 PL) PL >>> 63276) &&& required) = required := by
  have h := covered_checked0
  rw [R2W.withVal_eq] at h
  exact of_decide_eq_true h

end GoldbachCoverage

theorem OMA.solution : OMA.R_oeis_a307818_R1.H1 := by
  intro n hn hu
  obtain ⟨p, hp, hcut, hpi, hbit⟩ := GoldbachCoverage.covered_of_check
    (GoldbachCoverage.primeMask 120008 GoldbachCoverage.PL) GoldbachCoverage.covered_checked
    n (by omega) hu
  have hprime := GoldbachCoverage.primes_checked p hp
  have hpadd : p+2 ≤ 2*n := by nlinarith [hprime.two_le]
  have h2 : 2 ≤ 2*n-p := by omega
  have hq : (2*n-p).Prime :=
    (GoldbachCoverage.primeMask_spec 120008 346 GoldbachCoverage.PL
      GoldbachCoverage.sieve_checked _ h2 (by omega)).1 hbit
  refine ⟨p, 2*n-p, hprime, hq, by omega, ?_⟩
  have hb : p*p < 2*n-2 := by omega
  simpa only [pow_two] using hb

