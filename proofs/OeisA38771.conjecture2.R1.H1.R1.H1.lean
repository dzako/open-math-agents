import OMAReductions.R_OeisA38771_conjecture2_R1_H1_R1

/-!
# OeisA38771.conjecture2.R1.H1.R1.H1

For each `n ≤ 82` an explicit composite `c = d * e` (both factors primes `≥ p_n`, so `c < p_n ^ 3`)
makes `p_0 ⋯ p_(n-1) + c` prime (up to 172 digits). Each such prime, and every large prime used along
the way, is proved prime by Pocklington's criterion or the Brillhart–Lehmer–Selfridge cube-root test
(both proved below), with the modular powers evaluated by the kernel; primes below `10 ^ 6` are proved
by `norm_num` or trial division. The prime `p_0 ⋯ p_(n-1) + c` itself is never written out: the kernel
computes it from the prime table. `Nat.nth Nat.Prime j` for `j ≤ 82` is read off a table of prime counts
that the kernel checks against trial division. Certificates found with yafu (AVX-512 ECM).
-/

namespace PfA38771H1

/-- The first 83 primes. -/
def P : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431]

/-- `CT.getD m 0` is the number of primes below `m`, for `m ≤ 432`. -/
def CT : List ℕ := [0, 0, 0, 1, 2, 2, 3, 3, 4, 4, 4, 4, 5, 5, 6, 6, 6, 6, 7, 7, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 10, 10, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 13, 13, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 23, 23, 23, 23, 23, 23, 24, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 26, 26, 27, 27, 27, 27, 28, 28, 29, 29, 29, 29, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 30, 31, 31, 31, 31, 32, 32, 32, 32, 32, 32, 33, 33, 34, 34, 34, 34, 34, 34, 34, 34, 34, 34, 35, 35, 36, 36, 36, 36, 36, 36, 37, 37, 37, 37, 37, 37, 38, 38, 38, 38, 39, 39, 39, 39, 39, 39, 40, 40, 40, 40, 40, 40, 41, 41, 42, 42, 42, 42, 42, 42, 42, 42, 42, 42, 43, 43, 44, 44, 44, 44, 45, 45, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 46, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 47, 48, 48, 48, 48, 49, 49, 50, 50, 50, 50, 51, 51, 51, 51, 51, 51, 52, 52, 53, 53, 53, 53, 53, 53, 53, 53, 53, 53, 54, 54, 54, 54, 54, 54, 55, 55, 55, 55, 55, 55, 56, 56, 56, 56, 56, 56, 57, 57, 58, 58, 58, 58, 58, 58, 59, 59, 59, 59, 60, 60, 61, 61, 61, 61, 61, 61, 61, 61, 61, 61, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 62, 63, 63, 63, 63, 64, 64, 65, 65, 65, 65, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 66, 67, 67, 67, 67, 67, 67, 68, 68, 68, 68, 68, 68, 68, 68, 68, 68, 69, 69, 70, 70, 70, 70, 71, 71, 71, 71, 71, 71, 72, 72, 72, 72, 72, 72, 72, 72, 73, 73, 73, 73, 73, 73, 74, 74, 74, 74, 74, 74, 75, 75, 75, 75, 76, 76, 76, 76, 76, 76, 77, 77, 77, 77, 77, 77, 77, 77, 78, 78, 78, 78, 79, 79, 79, 79, 79, 79, 79, 79, 80, 80, 80, 80, 80, 80, 80, 80, 80, 80, 81, 81, 82, 82, 82, 82, 82, 82, 82, 82, 82, 82, 83]

end PfA38771H1

namespace PfA38771H1

open Finset

-- Modular exponentiation the kernel can evaluate

/-- `b ^ e % m` by binary exponentiation with fuel `k` (correct when `e < 2 ^ k`). -/
noncomputable def pm (k : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ m => 1 % m)
    (fun _ ih b e m =>
      bif Nat.beq e 0 then 1 % m
      else bif Nat.beq (e % 2) 1 then b * ih (b * b % m) (e / 2) m % m
      else ih (b * b % m) (e / 2) m) k

theorem pm_eq (k : ℕ) : ∀ b e m : ℕ, e < 2 ^ k → pm k b e m = b ^ e % m := by
  induction k with
  | zero =>
    intro b e m he
    have : e = 0 := by simpa using he
    subst this
    rfl
  | succ k ih =>
    intro b e m he
    show (bif Nat.beq e 0 then 1 % m
      else bif Nat.beq (e % 2) 1 then b * pm k (b * b % m) (e / 2) m % m
      else pm k (b * b % m) (e / 2) m) = b ^ e % m
    have he2 : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
    have key : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
      rw [← Nat.pow_mod, ← sq, ← pow_mul]
    rw [ih _ _ _ he2, key]
    cases h0 : Nat.beq e 0
    · cases h1 : Nat.beq (e % 2) 1
      · have hev : e % 2 = 0 := by
          have : e % 2 ≠ 1 := fun h => by rw [h] at h1; exact absurd h1 (by decide)
          omega
        simp only [cond_false]
        rw [show 2 * (e / 2) = e by omega]
      · have hod : e % 2 = 1 := by simpa using h1
        simp only [cond_false, cond_true]
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
    · have : e = 0 := by simpa using h0
      subst this
      simp

-- Pocklington's and the Brillhart–Lehmer–Selfridge criteria

/-- The factored part `∏ q ^ e`. -/
def fprod (fs : List (ℕ × ℕ)) : ℕ := (fs.map fun p => p.1 ^ p.2).prod

/-- All first components are prime. -/
def AllPrime : List (ℕ × ℕ) → Prop
  | [] => True
  | p :: l => p.1.Prime ∧ AllPrime l

theorem mem_of_dvd_fprod (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (q : ℕ) (hq : q.Prime)
    (hd : q ∣ fprod fs) : ∃ p ∈ fs, q = p.1 := by
  induction fs with
  | nil =>
    simp only [fprod, List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    exact absurd hd hq.one_lt.ne'
  | cons p l ih =>
    obtain ⟨hp, hl⟩ := hfs
    simp only [fprod, List.map_cons, List.prod_cons] at hd
    rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
    · exact ⟨p, List.mem_cons_self .., (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)⟩
    · obtain ⟨r, hr, e⟩ := ih hl h
      exact ⟨r, List.mem_cons_of_mem _ hr, e⟩

theorem cast_mod_zmod (x N p : ℕ) (hp : p ∣ N) : ((x % N : ℕ) : ZMod p) = (x : ZMod p) := by
  conv_rhs => rw [← Nat.mod_add_div x N]
  push_cast
  rw [(ZMod.natCast_eq_zero_iff N p).mpr hp, zero_mul, add_zero]

/-- Under Pocklington's hypotheses every prime factor `p` of `N` satisfies `p ≡ 1 (mod F)`. -/
theorem pock_dvd (N R a : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1)
    (p : ℕ) (hp : p.Prime) (hpN : p ∣ N) : fprod fs ∣ p - 1 := by
  set F := fprod fs with hFdef
  have := Fact.mk hp
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · rw [h, zero_mul] at hFR; omega
    · exact h
  set x : ZMod p := (a : ZMod p)
  set y : ZMod p := x ^ R
  have hx : x ^ (N - 1) = 1 := by
    have := cast_mod_zmod (a ^ (N - 1)) N p hpN
    rw [ha] at this
    simpa [x] using this.symm
  have hy : y ^ F = 1 := by
    rw [← pow_mul, mul_comm, ← hFR, hx]
  have hord : orderOf y = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hF hy
    intro q hq hqF heq
    obtain ⟨r, hr, rfl⟩ := mem_of_dvd_fprod fs hfs q hq hqF
    have hdiv : (N - 1) / r.1 = R * (F / r.1) := by
      rw [hFR, mul_comm, Nat.mul_div_assoc _ hqF]
    have hx1 : x ^ ((N - 1) / r.1) = 1 := by
      rw [hdiv, pow_mul]
      exact heq
    have hcast : ((a ^ ((N - 1) / r.1) % N + N - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, cast_mod_zmod _ N p hpN,
        (ZMod.natCast_eq_zero_iff N p).mpr hpN]
      push_cast
      rw [show (a : ZMod p) = x from rfl, hx1]
      ring
    have hdvd : p ∣ a ^ ((N - 1) / r.1) % N + N - 1 :=
      (ZMod.natCast_eq_zero_iff _ p).mp hcast
    have := Nat.dvd_gcd hdvd hpN
    rw [hg r hr] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow hF.ne'] at hy
    exact zero_ne_one hy
  have hfer : y ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hy0
  exact hord ▸ orderOf_dvd_of_pow_eq_one hfer

theorem le_of_pock_dvd {F p : ℕ} (hp : p.Prime) (h : F ∣ p - 1) : F + 1 ≤ p := by
  have h2 := hp.two_le
  have := Nat.le_of_dvd (by omega) h
  omega

/-- Pocklington: if `N - 1 = F * R` with `N < (F + 1) ^ 2`, `a ^ (N - 1) ≡ 1`, and
`gcd (a ^ ((N - 1) / q) - 1, N) = 1` for every prime `q ∣ F`, then `N` is prime. -/
theorem pocklington (N R a : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (hsq : N < (fprod fs + 1) ^ 2)
    (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1) : N.Prime := by
  by_contra hN
  have hp : N.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq2 : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hN
  have hFle := le_of_pock_dvd hp
    (pock_dvd N R a fs hfs h1 hFR ha hg _ hp (Nat.minFac_dvd N))
  have : (fprod fs + 1) ^ 2 ≤ N.minFac ^ 2 := Nat.pow_le_pow_left hFle 2
  omega

/-- Brillhart–Lehmer–Selfridge: the same hypotheses with only `N < F ^ 3`, plus: writing
`R = c₂ F + c₁` with `0 < c₁ < F`, `c₁ ^ 2 - 4 c₂` is not a perfect square. -/
theorem bls (N R a s : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs) (h1 : 1 < N)
    (hFR : N - 1 = fprod fs * R) (hcube : N < fprod fs ^ 3)
    (ha : a ^ (N - 1) % N = 1)
    (hg : ∀ p ∈ fs, Nat.gcd (a ^ ((N - 1) / p.1) % N + N - 1) N = 1)
    (hc1 : 0 < R % fprod fs)
    (hd : (R % fprod fs) ^ 2 < 4 * (R / fprod fs) ∨
      (s ^ 2 < (R % fprod fs) ^ 2 - 4 * (R / fprod fs) ∧
        (R % fprod fs) ^ 2 - 4 * (R / fprod fs) < (s + 1) ^ 2)) : N.Prime := by
  have hD := pock_dvd N R a fs hfs h1 hFR ha hg
  set F := fprod fs with hFdef
  have hF : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h | h
    · rw [h, zero_mul] at hFR; omega
    · exact h
  by_contra hN
  have hp : N.minFac.Prime := Nat.minFac_prime (by omega)
  have hpd : N.minFac ∣ N := Nat.minFac_dvd N
  generalize N.minFac = p at hp hpd
  obtain ⟨y, hy⟩ := hpd
  have hy1 : y ≠ 1 := fun h => hN (by rw [hy, h, mul_one]; exact hp)
  have hy0 : y ≠ 0 := by rintro rfl; rw [mul_zero] at hy; omega
  have hq : y.minFac.Prime := Nat.minFac_prime hy1
  have hqd : y.minFac ∣ y := Nat.minFac_dvd y
  generalize y.minFac = q at hq hqd
  obtain ⟨z, hz⟩ := hqd
  have hqN : q ∣ N := ⟨p * z, by rw [hy, hz]; ring⟩
  have hp1 := hD p hp ⟨y, hy⟩
  have hq1 := hD q hq hqN
  have hpF := le_of_pock_dvd hp hp1
  have hqF := le_of_pock_dvd hq hq1
  have hz1 : z = 1 := by
    by_contra hz1
    have hz0 : z ≠ 0 := by rintro rfl; rw [mul_zero] at hz; exact hy0 hz
    have hr : z.minFac.Prime := Nat.minFac_prime hz1
    have hrz : z.minFac ≤ z := Nat.minFac_le (by omega)
    have hrd : z.minFac ∣ z := Nat.minFac_dvd z
    generalize z.minFac = r at hr hrz hrd
    obtain ⟨t, ht⟩ := hrd
    have hrN : r ∣ N := ⟨p * q * t, by rw [hy, hz, ht]; ring⟩
    have hrF := le_of_pock_dvd hr (hD r hr hrN)
    have h3 : (F + 1) ^ 3 ≤ N := by
      rw [hy, hz]
      calc (F + 1) ^ 3 = (F + 1) * ((F + 1) * (F + 1)) := by ring
        _ ≤ p * (q * z) := Nat.mul_le_mul hpF (Nat.mul_le_mul hqF (le_trans hrF hrz))
    have : F ^ 3 < (F + 1) ^ 3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    omega
  rw [hz1, mul_one] at hz
  obtain ⟨u, hu⟩ := hp1
  obtain ⟨v, hv⟩ := hq1
  have hpe : p = F * u + 1 := by have := hp.two_le; omega
  have hqe : q = F * v + 1 := by have := hq.two_le; omega
  have hNe : N = (F * u + 1) * (F * v + 1) := by rw [hy, hz, hpe, hqe]
  have hR : R = F * (u * v) + (u + v) := by
    have h2 : F * R = F * (F * (u * v) + (u + v)) := by
      rw [← hFR, hNe]
      have : (F * u + 1) * (F * v + 1) = F * (F * (u * v) + (u + v)) + 1 := by ring
      omega
    exact Nat.eq_of_mul_eq_mul_left hF h2
  have hu1 : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · rw [h, mul_zero] at hpe; omega
    · exact h
  have hv1 : 1 ≤ v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · rw [h, mul_zero] at hqe; omega
    · exact h
  have huv : u * v < F := by
    by_contra hc
    have : F ^ 3 ≤ N := by
      rw [hNe]
      calc F ^ 3 = F * F * F := by ring
        _ ≤ F * F * (u * v) := Nat.mul_le_mul_left _ (by omega)
        _ = (F * u) * (F * v) := by ring
        _ ≤ (F * u + 1) * (F * v + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    omega
  have hsum : u + v < F := by
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 1 := ⟨u - 1, by omega⟩
    obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
    have e : (u' + 1) * (v' + 1) + 1 = u' * v' + (u' + 1 + (v' + 1)) := by ring
    have h2 : u' + 1 + (v' + 1) ≤ (u' + 1) * (v' + 1) + 1 := by
      rw [e]; exact Nat.le_add_left _ _
    rcases Nat.lt_or_ge (u' + 1 + (v' + 1)) F with h | h
    · exact h
    · have hEq : u' + 1 + (v' + 1) = F := by omega
      have : R % F = 0 := by rw [hR, hEq]; simp
      omega
  have hc1' : R % F = u + v := by
    rw [hR, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hsum
  have hc2' : R / F = u * v := by
    rw [hR, Nat.mul_add_div hF, Nat.div_eq_of_lt hsum, add_zero]
  rw [hc1', hc2'] at hd
  -- (u + v) ^ 2 - 4 u v is the square of the gap between u and v
  obtain ⟨m, M, w, hmM, hsq⟩ : ∃ m M w : ℕ, M = m + w ∧
      (u + v) ^ 2 = 4 * (u * v) + w ^ 2 := by
    rcases Nat.le_total u v with h | h
    · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨u, u + w, w, rfl, by ring⟩
    · obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le h
      exact ⟨v, v + w, w, rfl, by ring⟩
  have hsub : (u + v) ^ 2 - 4 * (u * v) = w ^ 2 := by
    rw [hsq]; exact Nat.add_sub_cancel_left _ _
  rcases hd with hd | ⟨h1, h2⟩
  · rw [hsq] at hd; omega
  · rw [hsub] at h1 h2
    have := (Nat.pow_lt_pow_iff_left (by norm_num : (2 : ℕ) ≠ 0)).mp h1
    have := (Nat.pow_lt_pow_iff_left (by norm_num : (2 : ℕ) ≠ 0)).mp h2
    omega

-- The kernel-checkable forms

/-- Everything in Pocklington's criterion except the primality of the `q`s, as one Boolean,
with modular powers computed by `pm` (fuel `k`, needs `N - 1 < 2 ^ k`). -/
noncomputable def pockB (N R a k : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.blt 1 N && Nat.beq (N - 1) (fprod fs * R) && Nat.blt N ((fprod fs + 1) ^ 2) &&
    Nat.blt (N - 1) (2 ^ k) && Nat.beq (pm k a (N - 1) N) 1 &&
    fs.all (fun p => Nat.beq (Nat.gcd (pm k a ((N - 1) / p.1) N + N - 1) N) 1)

theorem pock_of (N R a k : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : pockB N R a k fs = true) : N.Prime := by
  simp only [pockB, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, hFR⟩, hsq⟩, hk⟩, ha⟩, hg⟩ := h
  refine pocklington N R a fs hfs h1 hFR hsq ?_ ?_
  · rw [← pm_eq k _ _ _ hk]; exact ha
  · intro p hp
    have := hg p hp
    rw [← pm_eq k _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hk)]
    exact this

/-- The Brillhart–Lehmer–Selfridge test as one Boolean (`s` is an integer square root witness). -/
noncomputable def blsB (N R a k s : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  Nat.blt 1 N && Nat.beq (N - 1) (fprod fs * R) && Nat.blt N (fprod fs ^ 3) &&
    Nat.blt (N - 1) (2 ^ k) && Nat.beq (pm k a (N - 1) N) 1 &&
    fs.all (fun p => Nat.beq (Nat.gcd (pm k a ((N - 1) / p.1) N + N - 1) N) 1) &&
    Nat.blt 0 (R % fprod fs) &&
    (Nat.blt ((R % fprod fs) ^ 2) (4 * (R / fprod fs)) ||
      (Nat.blt (s ^ 2) ((R % fprod fs) ^ 2 - 4 * (R / fprod fs)) &&
        Nat.blt ((R % fprod fs) ^ 2 - 4 * (R / fprod fs)) ((s + 1) ^ 2)))

theorem bls_of (N R a k s : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : blsB N R a k s fs = true) : N.Prime := by
  simp only [blsB, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, hFR⟩, hcube⟩, hk⟩, ha⟩, hg⟩, hc1⟩, hd⟩ := h
  refine bls N R a s fs hfs h1 hFR hcube ?_ ?_ hc1 hd
  · rw [← pm_eq k _ _ _ hk]; exact ha
  · intro p hp
    have := hg p hp
    rw [← pm_eq k _ _ _ (lt_of_le_of_lt (Nat.div_le_self _ _) hk)]
    exact this

end PfA38771H1

namespace PfA38771H1

open Finset

-- Small primes by trial division (used only below 432)

def isPrimeB (n : ℕ) : Bool :=
  Nat.ble 2 n && (List.range (Nat.sqrt n + 1)).all (fun m => Nat.blt m 2 || Nat.blt 0 (n % m))

theorem isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ n.Prime := by
  simp only [isPrimeB, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Nat.blt_eq]
  constructor
  · rintro ⟨h2, h⟩
    by_contra hp
    have hm := Nat.minFac_prime (show n ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (by omega) hp
    have hle : n.minFac ≤ Nat.sqrt n := Nat.le_sqrt'.mpr hsq
    have h0 : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    rcases h n.minFac (by omega) with h | h
    · exact absurd hm.two_le (by omega)
    · omega
  · intro hp
    refine ⟨hp.two_le, fun m hm => ?_⟩
    by_cases h2 : m < 2
    · exact Or.inl h2
    · right
      by_contra h0
      have hd : m ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
      rcases hp.eq_one_or_self_of_dvd m hd with h | h
      · omega
      · have := Nat.sqrt_lt_self (show 1 < n by have := hp.two_le; omega)
        omega

-- Counting primes below 432 against the table CT

/-- Consecutive entries of a count table differ by the primality of their index. -/
def ctOK : List ℕ → ℕ → Bool
  | a :: b :: rest, m => Nat.beq b (a + cond (isPrimeB m) 1 0) && ctOK (b :: rest) (m + 1)
  | _, _ => true

theorem ctOK_spec : ∀ (l : List ℕ) (m i : ℕ), ctOK l m = true → i + 1 < l.length →
    l.getD (i + 1) 0 = l.getD i 0 + cond (isPrimeB (m + i)) 1 0
  | [], _, _, _, h => by simp at h
  | [_], _, _, _, h => by simp at h
  | a :: b :: rest, m, i, hc, hi => by
    simp only [ctOK, Bool.and_eq_true, Nat.beq_eq] at hc
    cases i with
    | zero => simpa using hc.1
    | succ i =>
      have := ctOK_spec (b :: rest) (m + 1) i hc.2 (by simp at hi ⊢; omega)
      rw [show m + 1 + i = m + (i + 1) by omega] at this
      simpa using this

set_option maxHeartbeats 0 in
theorem ct_ok : ctOK CT 0 = true ∧ CT.length = 433 ∧ CT.getD 0 0 = 0 := by decide +kernel

theorem count_CT (m : ℕ) (hm : m ≤ 432) : Nat.count Nat.Prime m = CT.getD m 0 := by
  obtain ⟨hc, hl, h0⟩ := ct_ok
  induction m with
  | zero => rw [Nat.count_zero]; exact h0.symm
  | succ m ih =>
    rw [Nat.count_succ, ih (by omega), ctOK_spec CT 0 m hc (by omega), zero_add]
    congr 1
    cases hb : isPrimeB m
    · have : ¬ m.Prime := fun hp => by rw [(isPrimeB_iff m).mpr hp] at hb; exact absurd hb (by decide)
      simp [this]
    · simp [(isPrimeB_iff m).mp hb]

noncomputable def pB : Bool :=
  (List.range 83).all (fun j =>
    isPrimeB (P.getD j 0) && Nat.beq (CT.getD (P.getD j 0) 0) j && Nat.ble (P.getD j 0) 432)

set_option maxHeartbeats 0 in
theorem pB_ok : pB = true := by decide +kernel

theorem nth_P (j : ℕ) (hj : j < 83) : Nat.nth Nat.Prime j = P.getD j 0 := by
  have h := pB_ok
  simp only [pB, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hp, hc⟩, hle⟩ := h j hj
  have hc' : Nat.count Nat.Prime (P.getD j 0) = j := by rw [count_CT _ hle]; exact hc
  conv_lhs => rw [← hc']
  exact Nat.nth_count ((isPrimeB_iff _).mp hp)

/-- The primorial `p_0 ⋯ p_(n-1)`, computed from the table. -/
def Qf (n : ℕ) : ℕ := ∏ j ∈ range n, P.getD j 0

theorem prod_nth (n : ℕ) (hn : n ≤ 82) : ∏ j ∈ range n, Nat.nth Nat.Prime j = Qf n :=
  Finset.prod_congr rfl fun j hj => nth_P j (by simp at hj; omega)

/-- The same primorial as a running product over the list `P` (cheap for the kernel). -/
def Ql : List ℕ → ℕ → ℕ → ℕ
  | _, 0, acc => acc
  | [], _ + 1, acc => acc
  | p :: l, k + 1, acc => Ql l k (acc * p)

theorem Ql_eq (l : List ℕ) (k acc : ℕ) (hk : k ≤ l.length) :
    Ql l k acc = acc * ∏ j ∈ range k, l.getD j 0 := by
  induction l generalizing k acc with
  | nil =>
    cases k with
    | zero => simp [Ql]
    | succ k => simp at hk
  | cons p l ih =>
    cases k with
    | zero => simp [Ql]
    | succ k =>
      rw [Ql, ih k _ (by simp at hk; omega), Finset.prod_range_succ']
      simp [mul_comm, mul_left_comm, mul_assoc]

theorem Qf_eq (n : ℕ) (hn : n ≤ 83) : Qf n = Ql P n 1 := by
  rw [Ql_eq P n 1 (by rw [show P.length = 83 by rfl]; exact hn), one_mul, Qf]

end PfA38771H1

namespace PfA38771H1

-- Certificates with the cofactor R = (N - 1) / F computed by the kernel
theorem pk (N a k : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : pockB N ((N - 1) / fprod fs) a k fs = true) : N.Prime := pock_of N _ a k fs hfs h

theorem bk (N a k s : ℕ) (fs : List (ℕ × ℕ)) (hfs : AllPrime fs)
    (h : blsB N ((N - 1) / fprod fs) a k s fs = true) : N.Prime := bls_of N _ a k s fs hfs h

-- Witnesses: c = Wc[n], with the factor Wd[n]

def Wc : List ℕ := [6, 15, 91, 133, 1273, 1633, 2323, 4867, 7967, 13213, 18769, 35647, 64291, 15403, 91643, 141203, 182069, 185879, 190163, 302369, 374513, 55687, 339113, 560603, 226781, 970631, 152591, 1110691, 764479, 1389197, 1217231, 1338829, 1590089, 2676041, 3301453, 3020093, 2882431, 4088459, 2951633, 2080811, 3824789, 1622317, 4331317, 6650341, 5674861, 4565389, 1708901, 9874849, 9877789, 6776381, 9993853, 11442371, 7456919, 8639933, 16916323, 16414681, 17916247, 18319487, 5557693, 16213619, 5956453, 15682937, 12018119, 22101217, 23074951, 28822247, 29608871, 26571109, 40209527, 40160657, 34280303, 45766223, 24813797, 49696421, 52679087, 54900299, 57355559, 38375969, 37525933, 56785271, 57987649, 58151651, 53274491]

def Wd : List ℕ := [2, 3, 7, 7, 19, 23, 23, 31, 31, 73, 137, 43, 239, 73, 113, 337, 97, 269, 397, 83, 239, 233, 113, 439, 241, 311, 331, 1039, 467, 857, 853, 769, 937, 1021, 1811, 1609, 1613, 2017, 1481, 1187, 1601, 1091, 1553, 2549, 1451, 887, 653, 3083, 2777, 2287, 1753, 3167, 1361, 2797, 857, 2309, 2857, 3329, 541, 3527, 1523, 907, 2663, 4289, 2213, 4651, 859, 5101, 5297, 3259, 4463, 6569, 2143, 4001, 2749, 6521, 499, 1399, 1423, 3499, 7591, 7561, 4519]

noncomputable def wB : Bool :=
  (List.range 83).all (fun n =>
    Nat.blt 1 (Wc.getD n 0) && Nat.ble 2 (Wd.getD n 0) && Nat.blt (Wd.getD n 0) (Wc.getD n 0) &&
      Nat.beq (Wc.getD n 0 % Wd.getD n 0) 0 && Nat.blt (Wc.getD n 0) (P.getD n 0 ^ 3))

theorem wB_ok : wB = true := by decide +kernel

-- Primality certificates

theorem s0 : Nat.Prime 7537 := by norm_num

theorem s1 : Nat.Prime 76511 := by norm_num

theorem c2 : Nat.Prime 37184347 :=
  pk _ 2 26 [(76511, 1)] ⟨s1, trivial⟩ (by decide +kernel)

theorem s3 : Nat.Prime 11443 := by norm_num

theorem s4 : Nat.Prime 18523 := by norm_num

theorem c5 : Nat.Prime 107137033 :=
  pk _ 2 27 [(18523, 1)] ⟨s4, trivial⟩ (by decide +kernel)

theorem s6 : Nat.Prime 1583 := by norm_num

theorem c7 : Nat.Prime 39388207 :=
  bk _ 2 26 1136 [(1583, 1)] ⟨s6, trivial⟩ (by decide +kernel)

theorem c8 : Nat.Prime 24735793997 :=
  pk _ 2 35 [(39388207, 1)] ⟨c7, trivial⟩ (by decide +kernel)

theorem s9 : Nat.Prime 3557 := by norm_num

theorem s10 : Nat.Prime 2 := by norm_num

theorem c11 : Nat.Prime 165713651167 :=
  bk _ 3 38 2780 [(3557, 1), (2, 1)] ⟨s9, s10, trivial⟩ (by decide +kernel)

theorem s12 : Nat.Prime 2731 := by norm_num

theorem c13 : Nat.Prime 4112887 :=
  pk _ 2 22 [(2731, 1)] ⟨s12, trivial⟩ (by decide +kernel)

theorem c14 : Nat.Prime 123386611 :=
  pk _ 2 27 [(4112887, 1)] ⟨c13, trivial⟩ (by decide +kernel)

theorem c15 : Nat.Prime 20700571727471 :=
  pk _ 2 45 [(123386611, 1)] ⟨c14, trivial⟩ (by decide +kernel)

theorem s16 : Nat.Prime 3547 := by norm_num

theorem c17 : Nat.Prime 9420833 :=
  pk _ 2 24 [(3547, 1)] ⟨s16, trivial⟩ (by decide +kernel)

theorem s18 : Nat.Prime 10627 := by norm_num

theorem c19 : Nat.Prime 69500581 :=
  pk _ 2 27 [(10627, 1)] ⟨s18, trivial⟩ (by decide +kernel)

theorem s20 : Nat.Prime 328513 := by norm_num

theorem c21 : Nat.Prime 619256860390001 :=
  bk _ 2 50 22405 [(328513, 1)] ⟨s20, trivial⟩ (by decide +kernel)

theorem s22 : Nat.Prime 509 := by norm_num

theorem c23 : Nat.Prime 1079081 :=
  bk _ 2 21 83 [(509, 1)] ⟨s22, trivial⟩ (by decide +kernel)

theorem c24 : Nat.Prime 10876850115642383 :=
  bk _ 2 54 39000 [(1079081, 1)] ⟨c23, trivial⟩ (by decide +kernel)

theorem s25 : Nat.Prime 14449 := by norm_num

theorem c26 : Nat.Prime 3578411626819 :=
  bk _ 2 42 1103 [(14449, 1), (2, 1)] ⟨s25, s10, trivial⟩ (by decide +kernel)

theorem c27 : Nat.Prime 45624784026058518191 :=
  pk _ 2 66 [(3578411626819, 1)] ⟨c26, trivial⟩ (by decide +kernel)

theorem s28 : Nat.Prime 41507 := by norm_num

theorem c29 : Nat.Prime 20881839976057 :=
  bk _ 2 45 27167 [(41507, 1)] ⟨s28, trivial⟩ (by decide +kernel)

theorem c30 : Nat.Prime 65056077771327067967 :=
  pk _ 2 66 [(20881839976057, 1)] ⟨c29, trivial⟩ (by decide +kernel)

theorem s31 : Nat.Prime 42839 := by norm_num

theorem c32 : Nat.Prime 235186111 :=
  pk _ 2 28 [(42839, 1)] ⟨s31, trivial⟩ (by decide +kernel)

theorem c33 : Nat.Prime 3103639319615836147 :=
  bk _ 2 62 26102469 [(235186111, 1)] ⟨c32, trivial⟩ (by decide +kernel)

theorem s34 : Nat.Prime 6269 := by norm_num

theorem c35 : Nat.Prime 98485991 :=
  bk _ 2 27 3171 [(6269, 1)] ⟨s34, trivial⟩ (by decide +kernel)

theorem c36 : Nat.Prime 90791871439117 :=
  pk _ 2 47 [(98485991, 1)] ⟨c35, trivial⟩ (by decide +kernel)

theorem c37 : Nat.Prime 500626379115291139 :=
  pk _ 2 59 [(90791871439117, 1)] ⟨c36, trivial⟩ (by decide +kernel)

theorem s38 : Nat.Prime 11261 := by norm_num

theorem c39 : Nat.Prime 23738189 :=
  pk _ 2 25 [(11261, 1)] ⟨s38, trivial⟩ (by decide +kernel)

theorem c40 : Nat.Prime 18563263799 :=
  pk _ 2 35 [(23738189, 1)] ⟨c39, trivial⟩ (by decide +kernel)

theorem c41 : Nat.Prime 70039208458834014839 :=
  pk _ 2 66 [(18563263799, 1)] ⟨c40, trivial⟩ (by decide +kernel)

theorem s42 : Nat.Prime 47123 := by norm_num

theorem c43 : Nat.Prime 296686409 :=
  pk _ 2 29 [(47123, 1)] ⟨s42, trivial⟩ (by decide +kernel)

theorem c44 : Nat.Prime 2189545698421 :=
  pk _ 2 41 [(296686409, 1)] ⟨c43, trivial⟩ (by decide +kernel)

theorem s45 : Nat.Prime 634597 := by norm_num

theorem c46 : Nat.Prime 2922953783 :=
  pk _ 2 32 [(634597, 1)] ⟨s45, trivial⟩ (by decide +kernel)

theorem c47 : Nat.Prime 35075445397 :=
  pk _ 2 36 [(2922953783, 1)] ⟨c46, trivial⟩ (by decide +kernel)

theorem c48 : Nat.Prime 60221172503890889 :=
  pk _ 2 56 [(35075445397, 1)] ⟨c47, trivial⟩ (by decide +kernel)

theorem s49 : Nat.Prime 397 := by norm_num

theorem c50 : Nat.Prime 8448161 :=
  bk _ 2 24 238 [(397, 1)] ⟨s49, trivial⟩ (by decide +kernel)

theorem c51 : Nat.Prime 16896323 :=
  pk _ 2 25 [(8448161, 1)] ⟨c50, trivial⟩ (by decide +kernel)

theorem c52 : Nat.Prime 2585644308691 :=
  pk _ 2 42 [(16896323, 1)] ⟨c51, trivial⟩ (by decide +kernel)

theorem c53 : Nat.Prime 15170756023671321683 :=
  pk _ 2 64 [(2585644308691, 1)] ⟨c52, trivial⟩ (by decide +kernel)

theorem c54 : Nat.Prime 28762572765197882527471932737383 :=
  pk _ 2 105 [(15170756023671321683, 1)] ⟨c53, trivial⟩ (by decide +kernel)

theorem s55 : Nat.Prime 4153 := by norm_num

theorem c56 : Nat.Prime 768346531 :=
  bk _ 2 30 2277 [(4153, 1)] ⟨s55, trivial⟩ (by decide +kernel)

theorem c57 : Nat.Prime 242170984814464229 :=
  pk _ 2 58 [(768346531, 1)] ⟨c56, trivial⟩ (by decide +kernel)

theorem c58 : Nat.Prime 210688756788583879231 :=
  pk _ 2 68 [(242170984814464229, 1)] ⟨c57, trivial⟩ (by decide +kernel)

theorem c59 : Nat.Prime 738318717301802373827985611 :=
  pk _ 2 90 [(210688756788583879231, 1)] ⟨c58, trivial⟩ (by decide +kernel)

theorem s60 : Nat.Prime 21937 := by norm_num

theorem c61 : Nat.Prime 1272347 :=
  pk _ 2 21 [(21937, 1)] ⟨s60, trivial⟩ (by decide +kernel)

theorem c62 : Nat.Prime 175496862931202713 :=
  bk _ 2 58 283066 [(1272347, 1)] ⟨c61, trivial⟩ (by decide +kernel)

theorem c63 : Nat.Prime 979669469060061519076807 :=
  pk _ 2 80 [(175496862931202713, 1)] ⟨c62, trivial⟩ (by decide +kernel)

theorem c64 : Nat.Prime 174362009035892949952727618115923 :=
  pk _ 2 108 [(979669469060061519076807, 1)] ⟨c63, trivial⟩ (by decide +kernel)

theorem s65 : Nat.Prime 561101 := by norm_num

theorem c66 : Nat.Prime 3335003669479 :=
  bk _ 2 42 332667 [(561101, 1)] ⟨s65, trivial⟩ (by decide +kernel)

theorem c67 : Nat.Prime 3635153999732111 :=
  pk _ 2 52 [(3335003669479, 1)] ⟨c66, trivial⟩ (by decide +kernel)

theorem c68 : Nat.Prime 29081231997856889 :=
  pk _ 2 55 [(3635153999732111, 1)] ⟨c67, trivial⟩ (by decide +kernel)

theorem c69 : Nat.Prime 59907337915585191341 :=
  pk _ 2 66 [(29081231997856889, 1)] ⟨c68, trivial⟩ (by decide +kernel)

theorem s70 : Nat.Prime 4159 := by norm_num

theorem c71 : Nat.Prime 56637263 :=
  bk _ 2 26 1140 [(4159, 1)] ⟨s70, trivial⟩ (by decide +kernel)

theorem c72 : Nat.Prime 802832537084061647 :=
  bk _ 2 60 15672491 [(56637263, 1)] ⟨c71, trivial⟩ (by decide +kernel)

theorem c73 : Nat.Prime 56446526143602871050259296949185111595135543 :=
  bk _ 2 146 338945071633627105 [(802832537084061647, 1)] ⟨c72, trivial⟩ (by decide +kernel)

theorem c74 : Nat.Prime 225786104574411484201037187796740446380542173 :=
  pk _ 2 148 [(56446526143602871050259296949185111595135543, 1)] ⟨c73, trivial⟩ (by decide +kernel)

theorem s75 : Nat.Prime 8221 := by norm_num

theorem c76 : Nat.Prime 66935383 :=
  pk _ 2 26 [(8221, 1)] ⟨s75, trivial⟩ (by decide +kernel)

theorem c77 : Nat.Prime 57002067238508119883 :=
  bk _ 2 66 46489927 [(66935383, 1)] ⟨c76, trivial⟩ (by decide +kernel)

theorem c78 : Nat.Prime 1179461323381395600588179178853109719 :=
  pk _ 2 120 [(57002067238508119883, 1)] ⟨c77, trivial⟩ (by decide +kernel)

theorem c79 : Nat.Prime 1999000588242371282492070775845762182369399 :=
  pk _ 2 141 [(1179461323381395600588179178853109719, 1)] ⟨c78, trivial⟩ (by decide +kernel)

theorem s80 : Nat.Prime 929 := by norm_num

theorem c81 : Nat.Prime 3719717 :=
  bk _ 2 22 287 [(929, 1)] ⟨s80, trivial⟩ (by decide +kernel)

theorem c82 : Nat.Prime 222989594717 :=
  pk _ 2 38 [(3719717, 1)] ⟨c81, trivial⟩ (by decide +kernel)

theorem c83 : Nat.Prime 227449386611341 :=
  pk _ 2 48 [(222989594717, 1)] ⟨c82, trivial⟩ (by decide +kernel)

theorem s84 : Nat.Prime 5087 := by norm_num

theorem s85 : Nat.Prime 7393 := by norm_num

theorem c86 : Nat.Prime 23361881 :=
  pk _ 2 25 [(7393, 1)] ⟨s85, trivial⟩ (by decide +kernel)

theorem s87 : Nat.Prime 3 := by norm_num

theorem c88 : Nat.Prime 841627346602400313907879 :=
  bk _ 6 80 951856476 [(23361881, 1), (2, 1), (3, 3)] ⟨c86, s10, s87, trivial⟩ (by decide +kernel)

theorem s89 : Nat.Prime 38329 := by norm_num

theorem c90 : Nat.Prime 2759689 :=
  pk _ 2 22 [(38329, 1)] ⟨s89, trivial⟩ (by decide +kernel)

theorem c91 : Nat.Prime 81275031073680902519 :=
  bk _ 17 67 5369298 [(2759689, 1), (2, 1)] ⟨c90, s10, trivial⟩ (by decide +kernel)

theorem c92 : Nat.Prime 184930279803934873079241917 :=
  pk _ 2 88 [(81275031073680902519, 1)] ⟨c91, trivial⟩ (by decide +kernel)

theorem c93 : Nat.Prime 8135742292905804062060515195886029437877 :=
  pk _ 2 133 [(184930279803934873079241917, 1)] ⟨c92, trivial⟩ (by decide +kernel)

theorem c94 : Nat.Prime 1692234396924407244908587160744294123078417 :=
  pk _ 2 141 [(8135742292905804062060515195886029437877, 1)] ⟨c93, trivial⟩ (by decide +kernel)

theorem s95 : Nat.Prime 80809 := by norm_num

theorem c96 : Nat.Prime 8653189339 :=
  bk _ 2 34 26272 [(80809, 1)] ⟨s95, trivial⟩ (by decide +kernel)

theorem c97 : Nat.Prime 72095733881765900032169 :=
  bk _ 2 76 7326801793 [(8653189339, 1)] ⟨c96, trivial⟩ (by decide +kernel)

theorem c98 : Nat.Prime 4179280677573541884068552532333305515611629286347 :=
  bk _ 2 162 3517864702370986061557 [(72095733881765900032169, 1)] ⟨c97, trivial⟩ (by decide +kernel)

theorem s99 : Nat.Prime 5953 := by norm_num

theorem c100 : Nat.Prime 12203651 :=
  pk _ 2 24 [(5953, 1)] ⟨s99, trivial⟩ (by decide +kernel)

theorem c101 : Nat.Prime 439331437 :=
  pk _ 2 29 [(12203651, 1)] ⟨c100, trivial⟩ (by decide +kernel)

theorem c102 : Nat.Prime 34257692985850813 :=
  pk _ 2 55 [(439331437, 1)] ⟨c101, trivial⟩ (by decide +kernel)

theorem c103 : Nat.Prime 9920836407725489540690293411 :=
  pk _ 2 94 [(34257692985850813, 1)] ⟨c102, trivial⟩ (by decide +kernel)

theorem c104 : Nat.Prime 878219218205398757292381246895118413084907 :=
  pk _ 2 140 [(9920836407725489540690293411, 1)] ⟨c103, trivial⟩ (by decide +kernel)

theorem c105 : Nat.Prime 34853179978998823993381136091800235946350426363356837 :=
  pk _ 2 175 [(878219218205398757292381246895118413084907, 1)] ⟨c104, trivial⟩ (by decide +kernel)

theorem s106 : Nat.Prime 70621 := by norm_num

theorem c107 : Nat.Prime 2634328553141 :=
  bk _ 2 42 14451 [(70621, 1)] ⟨s106, trivial⟩ (by decide +kernel)

theorem c108 : Nat.Prime 15404760525212098176033540463 :=
  bk _ 2 94 2123970697102 [(2634328553141, 1)] ⟨c107, trivial⟩ (by decide +kernel)

theorem s109 : Nat.Prime 269 := by norm_num

theorem c110 : Nat.Prime 2763169 :=
  bk _ 2 22 48 [(269, 1)] ⟨s109, trivial⟩ (by decide +kernel)

theorem c111 : Nat.Prime 31947759979 :=
  pk _ 2 35 [(2763169, 1)] ⟨c110, trivial⟩ (by decide +kernel)

theorem c112 : Nat.Prime 826169073056941 :=
  pk _ 2 50 [(31947759979, 1)] ⟨c111, trivial⟩ (by decide +kernel)

theorem c113 : Nat.Prime 94430477834521799621492815411 :=
  pk _ 2 97 [(826169073056941, 1)] ⟨c112, trivial⟩ (by decide +kernel)

theorem c114 : Nat.Prime 2832914335035653988644784462331 :=
  pk _ 2 102 [(94430477834521799621492815411, 1)] ⟨c113, trivial⟩ (by decide +kernel)

theorem s115 : Nat.Prime 275783 := by norm_num

theorem c116 : Nat.Prime 13789151 :=
  pk _ 2 24 [(275783, 1)] ⟨s115, trivial⟩ (by decide +kernel)

theorem c117 : Nat.Prime 694228596247 :=
  pk _ 2 40 [(13789151, 1)] ⟨c116, trivial⟩ (by decide +kernel)

theorem c118 : Nat.Prime 68037179346590989 :=
  pk _ 2 56 [(694228596247, 1)] ⟨c117, trivial⟩ (by decide +kernel)

theorem c119 : Nat.Prime 3153668022035834921978143171950988739821358573551889 :=
  bk _ 3 172 406963257533218036 [(68037179346590989, 1), (2, 4)] ⟨c118, s10, trivial⟩ (by decide +kernel)

theorem s120 : Nat.Prime 421 := by norm_num

theorem c121 : Nat.Prime 9907780321 :=
  bk _ 7 34 7946 [(421, 1), (2, 5)] ⟨s120, s10, trivial⟩ (by decide +kernel)

theorem c122 : Nat.Prime 652561188249986711 :=
  pk _ 2 60 [(9907780321, 1)] ⟨c121, trivial⟩ (by decide +kernel)

theorem c123 : Nat.Prime 7023735814323496260180822377426174151888827441 :=
  bk _ 2 153 285420478676705007 [(652561188249986711, 1)] ⟨c122, trivial⟩ (by decide +kernel)

theorem c124 : Nat.Prime 1990872129011684012387335713883810064185386981757638617 :=
  pk _ 2 181 [(7023735814323496260180822377426174151888827441, 1)] ⟨c123, trivial⟩ (by decide +kernel)

theorem s125 : Nat.Prime 313 := by norm_num

theorem c126 : Nat.Prime 17322047 :=
  bk _ 2 25 252 [(313, 1)] ⟨s125, trivial⟩ (by decide +kernel)

theorem c127 : Nat.Prime 30763955473 :=
  pk _ 2 35 [(17322047, 1)] ⟨c126, trivial⟩ (by decide +kernel)

theorem c128 : Nat.Prime 38024248964629 :=
  pk _ 2 46 [(30763955473, 1)] ⟨c127, trivial⟩ (by decide +kernel)

theorem c129 : Nat.Prime 85566516135017198296471 :=
  pk _ 2 77 [(38024248964629, 1)] ⟨c128, trivial⟩ (by decide +kernel)

theorem c130 : Nat.Prime 187648396682286336070540460653 :=
  pk _ 2 98 [(85566516135017198296471, 1)] ⟨c129, trivial⟩ (by decide +kernel)

theorem c131 : Nat.Prime 8228955327304915368487330073346925843402121078430643 :=
  pk _ 2 173 [(187648396682286336070540460653, 1)] ⟨c130, trivial⟩ (by decide +kernel)

theorem c132 : Nat.Prime 42159871479816448327540094087372549998622237327806101963254726347 :=
  pk _ 2 215 [(8228955327304915368487330073346925843402121078430643, 1)] ⟨c131, trivial⟩ (by decide +kernel)

theorem s133 : Nat.Prime 138581 := by norm_num

theorem c134 : Nat.Prime 147230671697 :=
  bk _ 2 38 92348 [(138581, 1)] ⟨s133, trivial⟩ (by decide +kernel)

theorem c135 : Nat.Prime 703456359716179484870662913 :=
  bk _ 2 90 137396700748 [(147230671697, 1)] ⟨c134, trivial⟩ (by decide +kernel)

theorem c136 : Nat.Prime 27414674533495615471105019746613069039077588813195738759330710387077 :=
  bk _ 2 225 449100781050466138515168917 [(703456359716179484870662913, 1)] ⟨c135, trivial⟩ (by decide +kernel)

theorem c137 : Nat.Prime 2876869 :=
  bk _ 2 22 52 [(509, 1)] ⟨s22, trivial⟩ (by decide +kernel)

theorem c138 : Nat.Prime 897835818519339727 :=
  bk _ 2 60 2209264 [(2876869, 1)] ⟨c137, trivial⟩ (by decide +kernel)

theorem c139 : Nat.Prime 34052116044293135652994191393027803 :=
  pk _ 2 115 [(897835818519339727, 1)] ⟨c138, trivial⟩ (by decide +kernel)

theorem c140 : Nat.Prime 15321613405665519214522124440527287848639 :=
  pk _ 2 134 [(34052116044293135652994191393027803, 1)] ⟨c139, trivial⟩ (by decide +kernel)

theorem c141 : Nat.Prime 7997882197757401029980548957955244256989559 :=
  pk _ 2 143 [(15321613405665519214522124440527287848639, 1)] ⟨c140, trivial⟩ (by decide +kernel)

theorem s142 : Nat.Prime 160001 := by norm_num

theorem c143 : Nat.Prime 474296428800072913 :=
  bk _ 5 59 2526636 [(160001, 1), (2, 4)] ⟨s142, s10, trivial⟩ (by decide +kernel)

theorem c144 : Nat.Prime 372796993036857309619 :=
  pk _ 2 69 [(474296428800072913, 1)] ⟨c143, trivial⟩ (by decide +kernel)

theorem c145 : Nat.Prime 2441644344210701981354309833 :=
  pk _ 2 91 [(372796993036857309619, 1)] ⟨c144, trivial⟩ (by decide +kernel)

theorem c146 : Nat.Prime 2023754228203696648584364383607937938695194445497388637 :=
  pk _ 2 181 [(2441644344210701981354309833, 1)] ⟨c145, trivial⟩ (by decide +kernel)

theorem s147 : Nat.Prime 233 := by norm_num

theorem c148 : Nat.Prime 8716531 :=
  bk _ 2 24 127 [(233, 1)] ⟨s147, trivial⟩ (by decide +kernel)

theorem c149 : Nat.Prime 87165311 :=
  pk _ 2 27 [(8716531, 1)] ⟨c148, trivial⟩ (by decide +kernel)

theorem c150 : Nat.Prime 89084614166083622887 :=
  bk _ 2 67 5845350 [(87165311, 1)] ⟨c149, trivial⟩ (by decide +kernel)

theorem c151 : Nat.Prime 122924854956456911361362625533252171 :=
  pk _ 2 117 [(89084614166083622887, 1)] ⟨c150, trivial⟩ (by decide +kernel)

theorem c152 : Nat.Prime 26551768670594692854054327115182468937 :=
  pk _ 2 125 [(122924854956456911361362625533252171, 1)] ⟨c151, trivial⟩ (by decide +kernel)

theorem c153 : Nat.Prime 65958732758667441863219105096465199676108924046755641101 :=
  pk _ 2 186 [(26551768670594692854054327115182468937, 1)] ⟨c152, trivial⟩ (by decide +kernel)

theorem c154 : Nat.Prime 6068203413797404651416157668874798370202021012301518981293 :=
  pk _ 2 192 [(65958732758667441863219105096465199676108924046755641101, 1)] ⟨c153, trivial⟩ (by decide +kernel)

theorem s155 : Nat.Prime 46769 := by norm_num

theorem s156 : Nat.Prime 11 := by norm_num

theorem s157 : Nat.Prime 28961 := by norm_num

theorem c158 : Nat.Prime 819562730556753868379667677 :=
  bk _ 2 90 40318173160 [(46769, 1), (2, 2), (11, 1), (28961, 1)] ⟨s155, s10, s156, s157, trivial⟩ (by decide +kernel)

theorem s159 : Nat.Prime 5 := by norm_num

theorem s160 : Nat.Prime 270461 := by norm_num

theorem s161 : Nat.Prime 7 := by norm_num

theorem s162 : Nat.Prime 353 := by norm_num

theorem c163 : Nat.Prime 300805918498061793067656193761673 :=
  bk _ 5 108 19598733516202 [(270461, 1), (2, 3), (3, 4), (7, 3), (353, 1)] ⟨s160, s10, s87, s161, s162, trivial⟩ (by decide +kernel)

theorem c164 : Nat.Prime 59663500243731524494729589440322206425946735957383089171 :=
  pk _ 2 186 [(300805918498061793067656193761673, 1)] ⟨c163, trivial⟩ (by decide +kernel)

theorem c165 : Nat.Prime 27197849911280751449248978006097655549799708873338762306393851375933 :=
  pk _ 2 225 [(59663500243731524494729589440322206425946735957383089171, 1)] ⟨c164, trivial⟩ (by decide +kernel)

theorem s166 : Nat.Prime 70877 := by norm_num

theorem c167 : Nat.Prime 5528407 :=
  pk _ 2 23 [(70877, 1)] ⟨s166, trivial⟩ (by decide +kernel)

theorem c168 : Nat.Prime 33170443 :=
  pk _ 2 25 [(5528407, 1)] ⟨c167, trivial⟩ (by decide +kernel)

theorem c169 : Nat.Prime 530727089 :=
  pk _ 2 29 [(33170443, 1)] ⟨c168, trivial⟩ (by decide +kernel)

theorem c170 : Nat.Prime 24482448370771822574491 :=
  bk _ 2 75 277490707 [(530727089, 1)] ⟨c169, trivial⟩ (by decide +kernel)

theorem c171 : Nat.Prime 753221771150476493997163486546597 :=
  pk _ 2 110 [(24482448370771822574491, 1)] ⟨c170, trivial⟩ (by decide +kernel)

theorem c172 : Nat.Prime 3624147060804433982335259466607688865864679679264339235594451 :=
  pk _ 2 202 [(753221771150476493997163486546597, 1)] ⟨c171, trivial⟩ (by decide +kernel)

theorem s173 : Nat.Prime 1913 := by norm_num

theorem c174 : Nat.Prime 14875489 :=
  bk _ 2 24 123 [(1913, 1)] ⟨s173, trivial⟩ (by decide +kernel)

theorem c175 : Nat.Prime 773525429 :=
  pk _ 2 30 [(14875489, 1)] ⟨c174, trivial⟩ (by decide +kernel)

theorem c176 : Nat.Prime 3950024620747939 :=
  pk _ 2 52 [(773525429, 1)] ⟨c175, trivial⟩ (by decide +kernel)

theorem c177 : Nat.Prime 471497422272615296308789 :=
  pk _ 2 79 [(3950024620747939, 1)] ⟨c176, trivial⟩ (by decide +kernel)

theorem c178 : Nat.Prime 4513791415736310165840581869970413 :=
  pk _ 2 112 [(471497422272615296308789, 1)] ⟨c177, trivial⟩ (by decide +kernel)

theorem c179 : Nat.Prime 87293355424973870337328168933919924910472612277296421 :=
  pk _ 2 176 [(4513791415736310165840581869970413, 1)] ⟨c178, trivial⟩ (by decide +kernel)

theorem c180 : Nat.Prime 640627259909773304896726636098195827343075628868078921364711598132577584843 :=
  pk _ 2 249 [(87293355424973870337328168933919924910472612277296421, 1)] ⟨c179, trivial⟩ (by decide +kernel)

theorem s181 : Nat.Prime 67 := by norm_num

theorem c182 : Nat.Prime 1515541 :=
  bk _ 2 21 25 [(67, 1), (2, 2)] ⟨s181, s10, trivial⟩ (by decide +kernel)

theorem c183 : Nat.Prime 5255896189 :=
  pk _ 2 33 [(1515541, 1)] ⟨c182, trivial⟩ (by decide +kernel)

theorem c184 : Nat.Prime 247881088383996343 :=
  pk _ 2 58 [(5255896189, 1)] ⟨c183, trivial⟩ (by decide +kernel)

theorem s185 : Nat.Prime 759457 := by norm_num

theorem c186 : Nat.Prime 3037829 :=
  pk _ 2 22 [(759457, 1)] ⟨s185, trivial⟩ (by decide +kernel)

theorem s187 : Nat.Prime 57853 := by norm_num

theorem c188 : Nat.Prime 73473311 :=
  pk _ 2 27 [(57853, 1)] ⟨s187, trivial⟩ (by decide +kernel)

theorem s189 : Nat.Prime 105701 := by norm_num

theorem c190 : Nat.Prime 438905644733 :=
  bk _ 2 39 29992 [(105701, 1)] ⟨s189, trivial⟩ (by decide +kernel)

theorem c191 : Nat.Prime 18344300889413312614267 :=
  pk _ 2 74 [(438905644733, 1)] ⟨c190, trivial⟩ (by decide +kernel)

theorem c192 : Nat.Prime 103670626215763395434409395346116711120835072437985230775749 :=
  bk _ 2 197 11572284883337742709194 [(18344300889413312614267, 1)] ⟨c191, trivial⟩ (by decide +kernel)

theorem c193 : Nat.Prime 5551769375106561352303491939575242113942959799198985078502910449 :=
  pk _ 2 212 [(103670626215763395434409395346116711120835072437985230775749, 1)] ⟨c192, trivial⟩ (by decide +kernel)

theorem c194 : Nat.Prime 29323270797786675972723756987510018593663031680173533784436651485753468998619 :=
  pk _ 2 255 [(5551769375106561352303491939575242113942959799198985078502910449, 1)] ⟨c193, trivial⟩ (by decide +kernel)

theorem s195 : Nat.Prime 967 := by norm_num

theorem s196 : Nat.Prime 29 := by norm_num

theorem s197 : Nat.Prime 71 := by norm_num

theorem s198 : Nat.Prime 677 := by norm_num

theorem c199 : Nat.Prime 1532474794720206742783663 :=
  bk _ 5 81 17686952926 [(967, 1), (2, 1), (3, 3), (29, 1), (71, 1), (677, 1)] ⟨s195, s10, s87, s196, s197, s198, trivial⟩ (by decide +kernel)

theorem c200 : Nat.Prime 219063083507203085953533790493653430202954992353559407686388974751577 :=
  bk _ 2 228 976885066732536203354036 [(1532474794720206742783663, 1)] ⟨c199, trivial⟩ (by decide +kernel)

theorem c201 : Nat.Prime 312491297992190130081856416801291681650213267042428959470557008593377074731 :=
  pk _ 2 248 [(219063083507203085953533790493653430202954992353559407686388974751577, 1)] ⟨c200, trivial⟩ (by decide +kernel)

theorem s202 : Nat.Prime 6917 := by norm_num

theorem s203 : Nat.Prime 443 := by norm_num

theorem c204 : Nat.Prime 325967971567379759297094033734052001 :=
  bk _ 31 118 895086462708 [(6917, 1), (2, 5), (3, 1), (5, 3), (7, 2), (443, 1)] ⟨s202, s10, s87, s159, s161, s203, trivial⟩ (by decide +kernel)

theorem c205 : Nat.Prime 435765592957575118085412379524756342615931610800586591 :=
  pk _ 2 179 [(325967971567379759297094033734052001, 1)] ⟨c204, trivial⟩ (by decide +kernel)

theorem c206 : Nat.Prime 93130347896126385803014732716538613768413491547730417043496057 :=
  pk _ 2 206 [(435765592957575118085412379524756342615931610800586591, 1)] ⟨c205, trivial⟩ (by decide +kernel)

theorem s207 : Nat.Prime 3347 := by norm_num

theorem c208 : Nat.Prime 142401463 :=
  bk _ 2 28 2381 [(3347, 1)] ⟨s207, trivial⟩ (by decide +kernel)

theorem c209 : Nat.Prime 833113208814203 :=
  pk _ 2 50 [(142401463, 1)] ⟨c208, trivial⟩ (by decide +kernel)

theorem c210 : Nat.Prime 1491750850759282722523 :=
  pk _ 2 71 [(833113208814203, 1)] ⟨c209, trivial⟩ (by decide +kernel)

theorem c211 : Nat.Prime 35802020418222785340553 :=
  pk _ 2 75 [(1491750850759282722523, 1)] ⟨c210, trivial⟩ (by decide +kernel)

theorem c212 : Nat.Prime 222638711116035640201505674148569323211151932439292531955789 :=
  bk _ 2 198 34369876270454300407713 [(35802020418222785340553, 1)] ⟨c211, trivial⟩ (by decide +kernel)

theorem c213 : Nat.Prime 664400544377067492038401484724051446010627952890949400874638238555482579093688614370091 :=
  pk _ 2 289 [(222638711116035640201505674148569323211151932439292531955789, 1)] ⟨c212, trivial⟩ (by decide +kernel)

theorem s214 : Nat.Prime 877 := by norm_num

theorem c215 : Nat.Prime 680864213 :=
  bk _ 2 30 1148 [(877, 1), (2, 2)] ⟨s214, s10, trivial⟩ (by decide +kernel)

theorem c216 : Nat.Prime 24416518538364438113 :=
  bk _ 2 65 456129947 [(680864213, 1)] ⟨c215, trivial⟩ (by decide +kernel)

theorem s217 : Nat.Prime 37 := by norm_num

theorem s218 : Nat.Prime 181 := by norm_num

theorem c219 : Nat.Prime 64468219 :=
  bk _ 3 26 718 [(181, 1), (2, 1), (3, 1)] ⟨s218, s10, s87, trivial⟩ (by decide +kernel)

theorem s220 : Nat.Prime 7187 := by norm_num

theorem c221 : Nat.Prime 1311225029 :=
  bk _ 2 31 2768 [(7187, 1)] ⟨s220, trivial⟩ (by decide +kernel)

theorem s222 : Nat.Prime 77201 := by norm_num

theorem c223 : Nat.Prime 14967528760432459 :=
  bk _ 7 54 938832 [(77201, 1), (2, 1), (3, 3)] ⟨s222, s10, s87, trivial⟩ (by decide +kernel)

theorem c224 : Nat.Prime 62514183126929735981080386630929 :=
  pk _ 2 106 [(14967528760432459, 1)] ⟨c223, trivial⟩ (by decide +kernel)

theorem c225 : Nat.Prime 94896529986679339219280026905750223 :=
  pk _ 2 117 [(62514183126929735981080386630929, 1)] ⟨c224, trivial⟩ (by decide +kernel)

theorem c226 : Nat.Prime 65292798285094825915111868272286194933367 :=
  pk _ 2 136 [(94896529986679339219280026905750223, 1)] ⟨c225, trivial⟩ (by decide +kernel)

theorem c227 : Nat.Prime 23400833362544743983627998987374762536701491401837265016813 :=
  pk _ 2 194 [(65292798285094825915111868272286194933367, 1)] ⟨c226, trivial⟩ (by decide +kernel)

theorem c228 : Nat.Prime 2625917958190349963869897986306042203670890972364735976837507236828755606336357191 :=
  pk _ 2 271 [(23400833362544743983627998987374762536701491401837265016813, 1)] ⟨c227, trivial⟩ (by decide +kernel)

theorem s229 : Nat.Prime 457 := by norm_num

theorem c230 : Nat.Prime 4167841 :=
  bk _ 2 22 436 [(457, 1)] ⟨s229, trivial⟩ (by decide +kernel)

theorem c231 : Nat.Prime 1103435404609081 :=
  bk _ 2 50 2175896 [(4167841, 1)] ⟨c230, trivial⟩ (by decide +kernel)

theorem c232 : Nat.Prime 13241224855308973 :=
  pk _ 2 54 [(1103435404609081, 1)] ⟨c231, trivial⟩ (by decide +kernel)

theorem c233 : Nat.Prime 176387977871988345011671102371023 :=
  bk _ 2 108 79897608770840 [(13241224855308973, 1)] ⟨c232, trivial⟩ (by decide +kernel)

theorem c234 : Nat.Prime 8258658418405500485425551853116728963021261398170687581 :=
  pk _ 2 183 [(176387977871988345011671102371023, 1)] ⟨c233, trivial⟩ (by decide +kernel)

theorem c235 : Nat.Prime 3521757837971191409434530010683702104586833427099385825094982892879819953890741642843155644329 :=
  pk _ 2 311 [(8258658418405500485425551853116728963021261398170687581, 1)] ⟨c234, trivial⟩ (by decide +kernel)

theorem s236 : Nat.Prime 40903 := by norm_num

theorem c237 : Nat.Prime 29204743 :=
  pk _ 2 25 [(40903, 1)] ⟨s236, trivial⟩ (by decide +kernel)

theorem c238 : Nat.Prime 149236236731 :=
  pk _ 2 38 [(29204743, 1)] ⟨c237, trivial⟩ (by decide +kernel)

theorem c239 : Nat.Prime 22196634699935861371067 :=
  pk _ 2 75 [(149236236731, 1)] ⟨c238, trivial⟩ (by decide +kernel)

theorem c240 : Nat.Prime 57118418691620424987327419340064090166551882322989 :=
  bk _ 2 166 13771015052400070435786 [(22196634699935861371067, 1)] ⟨c239, trivial⟩ (by decide +kernel)

theorem c241 : Nat.Prime 49866934205196877620717705158911699307837252007654532367022141021668211407209100452798690087739 :=
  pk _ 2 315 [(57118418691620424987327419340064090166551882322989, 1)] ⟨c240, trivial⟩ (by decide +kernel)

theorem s242 : Nat.Prime 16033 := by norm_num

theorem c243 : Nat.Prime 22285871 :=
  pk _ 2 25 [(16033, 1)] ⟨s242, trivial⟩ (by decide +kernel)

theorem c244 : Nat.Prime 44571743 :=
  pk _ 2 26 [(22285871, 1)] ⟨c243, trivial⟩ (by decide +kernel)

theorem c245 : Nat.Prime 274719899137193 :=
  pk _ 2 48 [(44571743, 1)] ⟨c244, trivial⟩ (by decide +kernel)

theorem c246 : Nat.Prime 63670476933996905364213018711643 :=
  bk _ 2 106 176196046829894 [(274719899137193, 1)] ⟨c245, trivial⟩ (by decide +kernel)

theorem c247 : Nat.Prime 89344760282450720708422318528487695488692964824938818766783843517 :=
  bk _ 2 216 2486369884694370243136595570465 [(63670476933996905364213018711643, 1)] ⟨c246, trivial⟩ (by decide +kernel)

theorem s248 : Nat.Prime 25391 := by norm_num

theorem c249 : Nat.Prime 84403492651 :=
  bk _ 2 37 23319 [(25391, 1)] ⟨s248, trivial⟩ (by decide +kernel)

theorem s250 : Nat.Prime 75659 := by norm_num

theorem s251 : Nat.Prime 29443 := by norm_num

theorem c252 : Nat.Prime 5214414187 :=
  bk _ 2 33 443 [(29443, 1)] ⟨s251, trivial⟩ (by decide +kernel)

theorem c253 : Nat.Prime 787607692001457883978082175605652047994908626559229366661154130522170222449584613 :=
  bk _ 5 269 1012452495395650430213338510 [(84403492651, 1), (2, 2), (3, 1), (7, 1), (75659, 1), (5214414187, 1)] ⟨c249, s10, s87, s161, s250, c252, trivial⟩ (by decide +kernel)

theorem s254 : Nat.Prime 62423 := by norm_num

theorem c255 : Nat.Prime 7615607 :=
  pk _ 2 23 [(62423, 1)] ⟨s254, trivial⟩ (by decide +kernel)

theorem c256 : Nat.Prime 496923215507267 :=
  bk _ 2 49 4325781 [(7615607, 1)] ⟨c255, trivial⟩ (by decide +kernel)

theorem c257 : Nat.Prime 39694200832217243719214554874229830921 :=
  bk _ 2 125 205036092682200 [(496923215507267, 1)] ⟨c256, trivial⟩ (by decide +kernel)

theorem c258 : Nat.Prime 66100211661319302410968556431539218484344723107 :=
  pk _ 2 156 [(39694200832217243719214554874229830921, 1)] ⟨c257, trivial⟩ (by decide +kernel)

theorem c259 : Nat.Prime 586632508927908939393875722062632487618427422598033730852214548153188718197359767019014939 :=
  pk _ 2 299 [(66100211661319302410968556431539218484344723107, 1)] ⟨c258, trivial⟩ (by decide +kernel)

theorem s260 : Nat.Prime 172829 := by norm_num

theorem c261 : Nat.Prime 2695095427 :=
  pk _ 2 32 [(172829, 1)] ⟨s260, trivial⟩ (by decide +kernel)

theorem c262 : Nat.Prime 1293645804961 :=
  pk _ 2 41 [(2695095427, 1)] ⟨c261, trivial⟩ (by decide +kernel)

theorem c263 : Nat.Prime 87737103375038492528987759 :=
  bk _ 2 87 551998854905 [(1293645804961, 1)] ⟨c262, trivial⟩ (by decide +kernel)

theorem c264 : Nat.Prime 2944732547294548715269890624016637491422246899 :=
  pk _ 2 152 [(87737103375038492528987759, 1)] ⟨c263, trivial⟩ (by decide +kernel)

theorem c265 : Nat.Prime 16291401533118313801134104452247187309268823830129186376670963610762266002287949418051533749793347069 :=
  bk _ 2 333 1889544659269091966416742177131716944084530759 [(2944732547294548715269890624016637491422246899, 1)] ⟨c264, trivial⟩ (by decide +kernel)

theorem s266 : Nat.Prime 3329 := by norm_num

theorem c267 : Nat.Prime 92868054379 :=
  bk _ 2 37 6488 [(3329, 1), (2, 1)] ⟨s266, s10, trivial⟩ (by decide +kernel)

theorem c268 : Nat.Prime 494496757985166397 :=
  pk _ 2 59 [(92868054379, 1)] ⟨c267, trivial⟩ (by decide +kernel)

theorem c269 : Nat.Prime 51452307103955759148570267967 :=
  pk _ 2 96 [(494496757985166397, 1)] ⟨c268, trivial⟩ (by decide +kernel)

theorem c270 : Nat.Prime 29772075081279944166097949494061019475782814950313 :=
  pk _ 2 165 [(51452307103955759148570267967, 1)] ⟨c269, trivial⟩ (by decide +kernel)

theorem c271 : Nat.Prime 4424116311943550049848041444098365528175877402049228557343228216468707 :=
  pk _ 2 232 [(29772075081279944166097949494061019475782814950313, 1)] ⟨c270, trivial⟩ (by decide +kernel)

theorem c272 : Nat.Prime 565156331590108379040543354588720611390468766599028781176807341797917133355253888155784797067061 :=
  pk _ 2 319 [(4424116311943550049848041444098365528175877402049228557343228216468707, 1)] ⟨c271, trivial⟩ (by decide +kernel)

theorem s273 : Nat.Prime 151 := by norm_num

theorem c274 : Nat.Prime 1311628583 :=
  bk _ 5 31 2834 [(151, 1), (2, 1), (11, 1)] ⟨s273, s10, s156, trivial⟩ (by decide +kernel)

theorem c275 : Nat.Prime 2623257167 :=
  pk _ 2 32 [(1311628583, 1)] ⟨c274, trivial⟩ (by decide +kernel)

theorem c276 : Nat.Prime 36552465364979 :=
  pk _ 2 46 [(2623257167, 1)] ⟨c275, trivial⟩ (by decide +kernel)

theorem c277 : Nat.Prime 81219578040983339 :=
  pk _ 2 57 [(36552465364979, 1)] ⟨c276, trivial⟩ (by decide +kernel)

theorem c278 : Nat.Prime 3545826102198776033681029824114966538308117427 :=
  bk _ 2 152 26095264526570455 [(81219578040983339, 1)] ⟨c277, trivial⟩ (by decide +kernel)

theorem c279 : Nat.Prime 353785374918387460070584984268536510790966874796063588158208029305520057652421462955164087702856481 :=
  bk _ 2 328 1994684436617300891782780831419663145280139438 [(3545826102198776033681029824114966538308117427, 1)] ⟨c278, trivial⟩ (by decide +kernel)

theorem s280 : Nat.Prime 22279 := by norm_num

theorem c281 : Nat.Prime 1871437 :=
  pk _ 2 21 [(22279, 1)] ⟨s280, trivial⟩ (by decide +kernel)

theorem c282 : Nat.Prime 999347359 :=
  pk _ 2 30 [(1871437, 1)] ⟨c281, trivial⟩ (by decide +kernel)

theorem c283 : Nat.Prime 1906754760973 :=
  pk _ 2 41 [(999347359, 1)] ⟨c282, trivial⟩ (by decide +kernel)

theorem c284 : Nat.Prime 92537434078868868904027 :=
  pk _ 2 77 [(1906754760973, 1)] ⟨c283, trivial⟩ (by decide +kernel)

theorem s285 : Nat.Prime 2887 := by norm_num

theorem c286 : Nat.Prime 4937664971 :=
  bk _ 2 33 1205 [(2887, 1)] ⟨s285, trivial⟩ (by decide +kernel)

theorem c287 : Nat.Prime 9875329943 :=
  pk _ 2 34 [(4937664971, 1)] ⟨c286, trivial⟩ (by decide +kernel)

theorem c288 : Nat.Prime 13959489898186397 :=
  pk _ 2 54 [(9875329943, 1)] ⟨c287, trivial⟩ (by decide +kernel)

theorem c289 : Nat.Prime 1049837397283006172783 :=
  pk _ 2 70 [(13959489898186397, 1)] ⟨c288, trivial⟩ (by decide +kernel)

theorem s290 : Nat.Prime 657617 := by norm_num

theorem c291 : Nat.Prime 565550621 :=
  pk _ 2 30 [(657617, 1)] ⟨s290, trivial⟩ (by decide +kernel)

theorem c292 : Nat.Prime 910492050781974369509 :=
  bk _ 2 70 364338381 [(565550621, 1)] ⟨c291, trivial⟩ (by decide +kernel)

theorem s293 : Nat.Prime 13177 := by norm_num

theorem s294 : Nat.Prime 1283 := by norm_num

theorem c295 : Nat.Prime 13217467 :=
  bk _ 2 24 37 [(1283, 1)] ⟨s294, trivial⟩ (by decide +kernel)

theorem s296 : Nat.Prime 437159 := by norm_num

theorem c297 : Nat.Prime 283279033 :=
  pk _ 2 29 [(437159, 1)] ⟨s296, trivial⟩ (by decide +kernel)

theorem c298 : Nat.Prime 11331161321 :=
  pk _ 2 34 [(283279033, 1)] ⟨c297, trivial⟩ (by decide +kernel)

theorem s299 : Nat.Prime 503317 := by norm_num

theorem c300 : Nat.Prime 213406409 :=
  pk _ 2 28 [(503317, 1)] ⟨s299, trivial⟩ (by decide +kernel)

theorem c301 : Nat.Prime 2560876909 :=
  pk _ 2 32 [(213406409, 1)] ⟨c300, trivial⟩ (by decide +kernel)

theorem c302 : Nat.Prime 1217292351677879 :=
  pk _ 2 51 [(2560876909, 1)] ⟨c301, trivial⟩ (by decide +kernel)

theorem c303 : Nat.Prime 440659831307392199 :=
  pk _ 2 59 [(1217292351677879, 1)] ⟨c302, trivial⟩ (by decide +kernel)

theorem s304 : Nat.Prime 28921 := by norm_num

theorem s305 : Nat.Prime 83933 := by norm_num

theorem s306 : Nat.Prime 631 := by norm_num

theorem c307 : Nat.Prime 1366747 :=
  bk _ 2 21 272 [(631, 1)] ⟨s306, trivial⟩ (by decide +kernel)

theorem c308 : Nat.Prime 12073733658241 :=
  bk _ 2 44 633437 [(1366747, 1)] ⟨c307, trivial⟩ (by decide +kernel)

theorem s309 : Nat.Prime 11867 := by norm_num

theorem c310 : Nat.Prime 465661081 :=
  bk _ 2 29 3638 [(11867, 1)] ⟨s309, trivial⟩ (by decide +kernel)

theorem c311 : Nat.Prime 58673296207 :=
  pk _ 2 36 [(465661081, 1)] ⟨c310, trivial⟩ (by decide +kernel)

theorem c312 : Nat.Prime 101270109253283 :=
  pk _ 2 47 [(58673296207, 1)] ⟨c311, trivial⟩ (by decide +kernel)

theorem s313 : Nat.Prime 548693 := by norm_num

theorem s314 : Nat.Prime 23269 := by norm_num

theorem c315 : Nat.Prime 206665297901034854238813950267 :=
  bk _ 2 98 4102106916 [(548693, 1), (2, 1), (23269, 1)] ⟨s313, s10, s314, trivial⟩ (by decide +kernel)

theorem c316 : Nat.Prime 16533223832082788339105116021361 :=
  pk _ 2 104 [(206665297901034854238813950267, 1)] ⟨c315, trivial⟩ (by decide +kernel)

theorem c317 : Nat.Prime 61735057752240428245818028350171431696070836597271256986137 :=
  pk _ 2 196 [(16533223832082788339105116021361, 1)] ⟨c316, trivial⟩ (by decide +kernel)

theorem c318 : Nat.Prime 2798162729480164180949018696373272600596914117139109184209062756129 :=
  pk _ 2 221 [(61735057752240428245818028350171431696070836597271256986137, 1)] ⟨c317, trivial⟩ (by decide +kernel)

theorem c319 : Nat.Prime 1689309848793800681130736883701731505868212222495193553792306639482277895346997874177616580427213 :=
  pk _ 2 320 [(2798162729480164180949018696373272600596914117139109184209062756129, 1)] ⟨c318, trivial⟩ (by decide +kernel)

theorem c320 : Nat.Prime 2054537 :=
  bk _ 2 21 100 [(631, 1)] ⟨s306, trivial⟩ (by decide +kernel)

theorem c321 : Nat.Prime 497752346155007 :=
  bk _ 2 49 1889008 [(2054537, 1)] ⟨c320, trivial⟩ (by decide +kernel)

theorem c322 : Nat.Prime 41169232756019868767514218542325479 :=
  bk _ 2 115 259537640731184 [(497752346155007, 1)] ⟨c321, trivial⟩ (by decide +kernel)

theorem c323 : Nat.Prime 11484647373885817393219193301066884732203621831914106365194647 :=
  pk _ 2 203 [(41169232756019868767514218542325479, 1)] ⟨c322, trivial⟩ (by decide +kernel)

theorem c324 : Nat.Prime 66320801699103372371726807424679890413288151882874574876567117972713962312725799922258438508666263044713 :=
  pk _ 2 345 [(11484647373885817393219193301066884732203621831914106365194647, 1)] ⟨c323, trivial⟩ (by decide +kernel)

theorem s325 : Nat.Prime 178249 := by norm_num

theorem c326 : Nat.Prime 69160613 :=
  pk _ 2 27 [(178249, 1)] ⟨s325, trivial⟩ (by decide +kernel)

theorem c327 : Nat.Prime 72203679973 :=
  pk _ 2 37 [(69160613, 1)] ⟨c326, trivial⟩ (by decide +kernel)

theorem c328 : Nat.Prime 15595994874169 :=
  pk _ 2 44 [(72203679973, 1)] ⟨c327, trivial⟩ (by decide +kernel)

theorem c329 : Nat.Prime 12672026563170047543 :=
  pk _ 2 64 [(15595994874169, 1)] ⟨c328, trivial⟩ (by decide +kernel)

theorem s330 : Nat.Prime 1231 := by norm_num

theorem c331 : Nat.Prime 2144783611 :=
  bk _ 2 31 2068 [(1231, 1), (2, 1)] ⟨s330, s10, trivial⟩ (by decide +kernel)

theorem s332 : Nat.Prime 9173 := by norm_num

theorem c333 : Nat.Prime 1339259 :=
  pk _ 2 21 [(9173, 1)] ⟨s332, trivial⟩ (by decide +kernel)

theorem c334 : Nat.Prime 2678519 :=
  pk _ 2 22 [(1339259, 1)] ⟨c333, trivial⟩ (by decide +kernel)

theorem c335 : Nat.Prime 67150471331 :=
  pk _ 2 36 [(2678519, 1)] ⟨c334, trivial⟩ (by decide +kernel)

theorem s336 : Nat.Prime 279121 := by norm_num

theorem c337 : Nat.Prime 28401119993 :=
  pk _ 2 35 [(279121, 1)] ⟨s336, trivial⟩ (by decide +kernel)

theorem c338 : Nat.Prime 3578541119119 :=
  pk _ 2 42 [(28401119993, 1)] ⟨c337, trivial⟩ (by decide +kernel)

theorem c339 : Nat.Prime 14314164476477 :=
  pk _ 2 44 [(3578541119119, 1)] ⟨c338, trivial⟩ (by decide +kernel)

theorem s340 : Nat.Prime 1223 := by norm_num

theorem c341 : Nat.Prime 92911268419 :=
  bk _ 2 37 3610 [(1223, 1), (2, 1), (3, 1)] ⟨s340, s10, s87, trivial⟩ (by decide +kernel)

theorem c342 : Nat.Prime 23152831334815763264762861 :=
  bk _ 2 85 4909472181 [(92911268419, 1)] ⟨c341, trivial⟩ (by decide +kernel)

theorem c343 : Nat.Prime 2035111678075207098023769639245725381122720013918515978059593143631247423 :=
  bk _ 2 241 8270955614591679736769577 [(23152831334815763264762861, 1)] ⟨c342, trivial⟩ (by decide +kernel)

theorem c344 : Nat.Prime 13882630033698769151591073366949823947084759597626256667117472385052689851866115121033 :=
  pk _ 2 283 [(2035111678075207098023769639245725381122720013918515978059593143631247423, 1)] ⟨c343, trivial⟩ (by decide +kernel)

theorem c345 : Nat.Prime 21495045725561991309767209704450614867764157649121106927610192777577075696617941381510947567473949279 :=
  pk _ 2 334 [(13882630033698769151591073366949823947084759597626256667117472385052689851866115121033, 1)] ⟨c344, trivial⟩ (by decide +kernel)

theorem s346 : Nat.Prime 95311 := by norm_num

theorem c347 : Nat.Prime 1203334733851 :=
  bk _ 2 41 44297 [(95311, 1)] ⟨s346, trivial⟩ (by decide +kernel)

theorem s348 : Nat.Prime 19087 := by norm_num

theorem c349 : Nat.Prime 3626531 :=
  pk _ 2 22 [(19087, 1)] ⟨s348, trivial⟩ (by decide +kernel)

theorem s350 : Nat.Prime 64499 := by norm_num

theorem c351 : Nat.Prime 5030923 :=
  pk _ 2 23 [(64499, 1)] ⟨s350, trivial⟩ (by decide +kernel)

theorem s352 : Nat.Prime 2707 := by norm_num

theorem c353 : Nat.Prime 1276068973 :=
  bk _ 2 31 377 [(2707, 1)] ⟨s352, trivial⟩ (by decide +kernel)

theorem s354 : Nat.Prime 12893 := by norm_num

theorem c355 : Nat.Prime 2971475497 :=
  bk _ 2 32 11290 [(12893, 1)] ⟨s354, trivial⟩ (by decide +kernel)

theorem s356 : Nat.Prime 84827 := by norm_num

theorem c357 : Nat.Prime 8930247253 :=
  bk _ 2 34 20448 [(84827, 1)] ⟨s356, trivial⟩ (by decide +kernel)

theorem s358 : Nat.Prime 143141 := by norm_num

theorem c359 : Nat.Prime 21919231429351 :=
  bk _ 2 45 112620 [(143141, 1)] ⟨s358, trivial⟩ (by decide +kernel)

theorem c360 : Nat.Prime 1268034322443471153704014777697 :=
  bk _ 2 101 5457769502806 [(21919231429351, 1)] ⟨c359, trivial⟩ (by decide +kernel)

theorem c361 : Nat.Prime 66918815406801349404741125852175446340009828282074377275652950187232548921553 :=
  bk _ 2 256 6979314143710978619520753884 [(1268034322443471153704014777697, 1)] ⟨c360, trivial⟩ (by decide +kernel)

theorem c362 : Nat.Prime 12385002640088749371422438295430417120859802757645434233884063916361601258021151096914311168389909237057557822826582642161 :=
  pk _ 2 403 [(66918815406801349404741125852175446340009828282074377275652950187232548921553, 1)] ⟨c361, trivial⟩ (by decide +kernel)

theorem s363 : Nat.Prime 1747 := by norm_num

theorem c364 : Nat.Prime 1140820468397 :=
  bk _ 2 41 38014 [(1747, 1), (2, 2), (7, 1)] ⟨s363, s10, s161, trivial⟩ (by decide +kernel)

theorem c365 : Nat.Prime 12635157100735472510184391111 :=
  bk _ 2 94 414895435553 [(1140820468397, 1)] ⟨c364, trivial⟩ (by decide +kernel)

theorem s366 : Nat.Prime 277 := by norm_num

theorem s367 : Nat.Prime 112979 := by norm_num

theorem c368 : Nat.Prime 2259581 :=
  pk _ 2 22 [(112979, 1)] ⟨s367, trivial⟩ (by decide +kernel)

theorem c369 : Nat.Prime 3004271110171 :=
  pk _ 2 42 [(2259581, 1)] ⟨c368, trivial⟩ (by decide +kernel)

theorem c370 : Nat.Prime 1772554805718772873535756468474779581203849763007355393031354073912126048010494308785617955845302561701598609493733 :=
  bk _ 2 380 17329590891631300927487248130903322166632148 [(12635157100735472510184391111, 1), (2, 2), (277, 1), (3004271110171, 1)] ⟨c365, s10, s366, c369, trivial⟩ (by decide +kernel)

theorem s371 : Nat.Prime 33377 := by norm_num

theorem c372 : Nat.Prime 753786169 :=
  pk _ 2 30 [(33377, 1)] ⟨s371, trivial⟩ (by decide +kernel)

theorem c373 : Nat.Prime 3015144677 :=
  pk _ 2 32 [(753786169, 1)] ⟨c372, trivial⟩ (by decide +kernel)

theorem c374 : Nat.Prime 1646268993643 :=
  pk _ 2 41 [(3015144677, 1)] ⟨c373, trivial⟩ (by decide +kernel)

theorem c375 : Nat.Prime 71705241296141160317 :=
  pk _ 2 66 [(1646268993643, 1)] ⟨c374, trivial⟩ (by decide +kernel)

theorem c376 : Nat.Prime 2427486494240520486754475809930277946408253681 :=
  bk _ 2 151 60873015803739990365 [(71705241296141160317, 1)] ⟨c375, trivial⟩ (by decide +kernel)

theorem c377 : Nat.Prime 27554153239498033670731988319172574866043551067676106573694689 :=
  pk _ 2 205 [(2427486494240520486754475809930277946408253681, 1)] ⟨c376, trivial⟩ (by decide +kernel)

theorem c378 : Nat.Prime 15524282663365888849378623254221226639921257856470875913338747417263167557705578356019682009050311 :=
  pk _ 2 323 [(27554153239498033670731988319172574866043551067676106573694689, 1)] ⟨c377, trivial⟩ (by decide +kernel)

theorem s379 : Nat.Prime 261619 := by norm_num

theorem c380 : Nat.Prime 7325333 :=
  pk _ 2 23 [(261619, 1)] ⟨s379, trivial⟩ (by decide +kernel)

theorem c381 : Nat.Prime 4664772054401 :=
  pk _ 2 43 [(7325333, 1)] ⟨c380, trivial⟩ (by decide +kernel)

theorem c382 : Nat.Prime 9329544108803 :=
  pk _ 2 44 [(4664772054401, 1)] ⟨c381, trivial⟩ (by decide +kernel)

theorem c383 : Nat.Prime 1175522557709179 :=
  pk _ 2 51 [(9329544108803, 1)] ⟨c382, trivial⟩ (by decide +kernel)

theorem c384 : Nat.Prime 35775887447484379634243026756763 :=
  bk _ 2 105 1045964917765802 [(1175522557709179, 1)] ⟨c383, trivial⟩ (by decide +kernel)

theorem c385 : Nat.Prime 2530213219869911210533370407970824790267 :=
  pk _ 2 131 [(35775887447484379634243026756763, 1)] ⟨c384, trivial⟩ (by decide +kernel)

theorem c386 : Nat.Prime 30537388336889157455135929864146325967622981123970535741398231834303 :=
  pk _ 2 225 [(2530213219869911210533370407970824790267, 1)] ⟨c385, trivial⟩ (by decide +kernel)

theorem c387 : Nat.Prime 1089454006076616227253734744768322970351633074514193323902913138789169726864245777012153523584897885835821 :=
  pk _ 2 349 [(30537388336889157455135929864146325967622981123970535741398231834303, 1)] ⟨c386, trivial⟩ (by decide +kernel)

theorem s388 : Nat.Prime 2633 := by norm_num

theorem c389 : Nat.Prime 21880231 :=
  bk _ 2 25 410 [(2633, 1)] ⟨s388, trivial⟩ (by decide +kernel)

theorem c390 : Nat.Prime 5382536827 :=
  pk _ 2 33 [(21880231, 1)] ⟨c389, trivial⟩ (by decide +kernel)

theorem c391 : Nat.Prime 9010366648399 :=
  pk _ 2 44 [(5382536827, 1)] ⟨c390, trivial⟩ (by decide +kernel)

theorem c392 : Nat.Prime 1313143919813013274148694677 :=
  bk _ 2 91 1571146452539 [(9010366648399, 1)] ⟨c391, trivial⟩ (by decide +kernel)

theorem c393 : Nat.Prime 96668362618750838911524118391974883801 :=
  pk _ 2 127 [(1313143919813013274148694677, 1)] ⟨c392, trivial⟩ (by decide +kernel)

theorem c394 : Nat.Prime 3614250831777054949108841804371605533026901066159 :=
  pk _ 2 162 [(96668362618750838911524118391974883801, 1)] ⟨c393, trivial⟩ (by decide +kernel)

theorem c395 : Nat.Prime 120255794577440506420274716286494820684448551460256318045040490938567743025337124616817268645031 :=
  pk _ 2 316 [(3614250831777054949108841804371605533026901066159, 1)] ⟨c394, trivial⟩ (by decide +kernel)

theorem c396 : Nat.Prime 6233451603441437809182020327222070209682266798275634572251202519383872969801641395590208471065058639521196623952395672567360438211073 :=
  pk _ 2 442 [(120255794577440506420274716286494820684448551460256318045040490938567743025337124616817268645031, 1)] ⟨c395, trivial⟩ (by decide +kernel)

theorem s397 : Nat.Prime 293 := by norm_num

theorem c398 : Nat.Prime 2686811 :=
  bk _ 2 22 86 [(293, 1)] ⟨s397, trivial⟩ (by decide +kernel)

theorem c399 : Nat.Prime 3675557449 :=
  pk _ 2 32 [(2686811, 1)] ⟨c398, trivial⟩ (by decide +kernel)

theorem c400 : Nat.Prime 110266723471 :=
  pk _ 2 37 [(3675557449, 1)] ⟨c399, trivial⟩ (by decide +kernel)

theorem c401 : Nat.Prime 82542951329422535838796963 :=
  bk _ 2 87 84833017473 [(110266723471, 1)] ⟨c400, trivial⟩ (by decide +kernel)

theorem c402 : Nat.Prime 161003328286091833055007028210021 :=
  pk _ 2 107 [(82542951329422535838796963, 1)] ⟨c401, trivial⟩ (by decide +kernel)

theorem c403 : Nat.Prime 3761620423544883858333693224959896134155286140469909491741751662498397 :=
  bk _ 2 232 104048957548915153808252375553523 [(161003328286091833055007028210021, 1)] ⟨c402, trivial⟩ (by decide +kernel)

theorem c404 : Nat.Prime 1393018643752154710337107269830674703221076238372257493228439067351186443635746007583 :=
  pk _ 2 280 [(3761620423544883858333693224959896134155286140469909491741751662498397, 1)] ⟨c403, trivial⟩ (by decide +kernel)

theorem c405 : Nat.Prime 441364020161342201383311940001163129728720384640488544864219934844400283861587722991980079175410274047009517670921538934756751149 :=
  pk _ 2 428 [(1393018643752154710337107269830674703221076238372257493228439067351186443635746007583, 1)] ⟨c404, trivial⟩ (by decide +kernel)

theorem s406 : Nat.Prime 1667 := by norm_num

theorem c407 : Nat.Prime 126677960527 :=
  bk _ 6 37 2730 [(1667, 1), (2, 1), (3, 1)] ⟨s406, s10, s87, trivial⟩ (by decide +kernel)

theorem s408 : Nat.Prime 8419 := by norm_num

theorem c409 : Nat.Prime 4731479 :=
  pk _ 2 23 [(8419, 1)] ⟨s408, trivial⟩ (by decide +kernel)

theorem s410 : Nat.Prime 3067 := by norm_num

theorem c411 : Nat.Prime 9311413 :=
  pk _ 2 24 [(3067, 1)] ⟨s410, trivial⟩ (by decide +kernel)

theorem s412 : Nat.Prime 161881 := by norm_num

theorem c413 : Nat.Prime 161881001 :=
  pk _ 2 28 [(161881, 1)] ⟨s412, trivial⟩ (by decide +kernel)

theorem s414 : Nat.Prime 86209 := by norm_num

theorem c415 : Nat.Prime 240867947 :=
  pk _ 2 28 [(86209, 1)] ⟨s414, trivial⟩ (by decide +kernel)

theorem c416 : Nat.Prime 21671421333037390561942031824878456490039261557161590373850019364860225857863605117887227084733437747265917622180920244611927485231 :=
  bk _ 7 433 3985540329482192893898811319398267009292694130 [(126677960527, 1), (2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (37, 1), (4731479, 1), (9311413, 1), (161881001, 1), (240867947, 1)] ⟨c407, s10, s87, s159, s161, s156, s217, c409, c411, c413, c415, trivial⟩ (by decide +kernel)

theorem s417 : Nat.Prime 113041 := by norm_num

theorem c418 : Nat.Prime 65091310675321477 :=
  bk _ 2 56 92486 [(113041, 1), (2, 2)] ⟨s417, s10, trivial⟩ (by decide +kernel)

theorem c419 : Nat.Prime 53360742566454306185827300211 :=
  pk _ 2 96 [(65091310675321477, 1)] ⟨c418, trivial⟩ (by decide +kernel)

theorem c420 : Nat.Prime 1313634760500972109682696476594399 :=
  pk _ 2 111 [(53360742566454306185827300211, 1)] ⟨c419, trivial⟩ (by decide +kernel)

theorem c421 : Nat.Prime 165476380825362766756616606600298083985793261341173665688801 :=
  pk _ 2 197 [(1313634760500972109682696476594399, 1)] ⟨c420, trivial⟩ (by decide +kernel)

theorem c422 : Nat.Prime 20906252531534434073822588069226103050562443893521284285368413153663814714093321512400647877 :=
  pk _ 2 304 [(165476380825362766756616606600298083985793261341173665688801, 1)] ⟨c421, trivial⟩ (by decide +kernel)

theorem c423 : Nat.Prime 1837396726552731074517054043134021410252713999394914846462986521522021092345057736545611391479545629421035582370381 :=
  pk _ 2 380 [(20906252531534434073822588069226103050562443893521284285368413153663814714093321512400647877, 1)] ⟨c422, trivial⟩ (by decide +kernel)

theorem s424 : Nat.Prime 3581 := by norm_num

theorem c425 : Nat.Prime 482346377 :=
  bk _ 2 29 2198 [(3581, 1)] ⟨s424, trivial⟩ (by decide +kernel)

theorem c426 : Nat.Prime 344395313179 :=
  pk _ 2 39 [(482346377, 1)] ⟨c425, trivial⟩ (by decide +kernel)

theorem c427 : Nat.Prime 77739090443027013095483 :=
  pk _ 2 77 [(344395313179, 1)] ⟨c426, trivial⟩ (by decide +kernel)

theorem c428 : Nat.Prime 1274454648722984852687348303 :=
  pk _ 2 91 [(77739090443027013095483, 1)] ⟨c427, trivial⟩ (by decide +kernel)

theorem s429 : Nat.Prime 911327 := by norm_num

theorem c430 : Nat.Prime 340836299 :=
  pk _ 2 29 [(911327, 1)] ⟨s429, trivial⟩ (by decide +kernel)

theorem c431 : Nat.Prime 6135053383 :=
  pk _ 2 33 [(340836299, 1)] ⟨c430, trivial⟩ (by decide +kernel)

theorem s432 : Nat.Prime 719699 := by norm_num

theorem c433 : Nat.Prime 10075787 :=
  pk _ 2 24 [(719699, 1)] ⟨s432, trivial⟩ (by decide +kernel)

theorem c434 : Nat.Prime 8300070602269 :=
  pk _ 2 43 [(10075787, 1)] ⟨c433, trivial⟩ (by decide +kernel)

theorem s435 : Nat.Prime 1861 := by norm_num

theorem c436 : Nat.Prime 3368411 :=
  pk _ 2 22 [(1861, 1)] ⟨s435, trivial⟩ (by decide +kernel)

theorem c437 : Nat.Prime 303156991 :=
  pk _ 2 29 [(3368411, 1)] ⟨c436, trivial⟩ (by decide +kernel)

theorem c438 : Nat.Prime 33597676684567 :=
  pk _ 2 45 [(303156991, 1)] ⟨c437, trivial⟩ (by decide +kernel)

theorem s439 : Nat.Prime 142903 := by norm_num

theorem c440 : Nat.Prime 22292869 :=
  pk _ 2 25 [(142903, 1)] ⟨s439, trivial⟩ (by decide +kernel)

theorem c441 : Nat.Prime 5497192993492751 :=
  bk _ 2 53 1368190 [(22292869, 1)] ⟨c440, trivial⟩ (by decide +kernel)

theorem c442 : Nat.Prime 2244610990223810715736080718837 :=
  pk _ 2 101 [(5497192993492751, 1)] ⟨c441, trivial⟩ (by decide +kernel)

theorem c443 : Nat.Prime 659915631125800350426407731338079 :=
  pk _ 2 110 [(2244610990223810715736080718837, 1)] ⟨c442, trivial⟩ (by decide +kernel)

theorem c444 : Nat.Prime 227437158878720739059003618228410841920244449 :=
  pk _ 2 148 [(659915631125800350426407731338079, 1)] ⟨c443, trivial⟩ (by decide +kernel)

theorem c445 : Nat.Prime 356448098569921857825664180353354248859986618301073081367662393025116038833 :=
  pk _ 2 248 [(227437158878720739059003618228410841920244449, 1)] ⟨c444, trivial⟩ (by decide +kernel)

theorem c446 : Nat.Prime 1096389377746304332946674108949126742985811545354281727954258546054983147082618848255318959657277541 :=
  pk _ 2 330 [(356448098569921857825664180353354248859986618301073081367662393025116038833, 1)] ⟨c445, trivial⟩ (by decide +kernel)

theorem c447 : Nat.Prime 179963545242033885818532981591127561847177078677542511389867906266557043728435222990324564676064850134823 :=
  pk _ 2 347 [(1096389377746304332946674108949126742985811545354281727954258546054983147082618848255318959657277541, 1)] ⟨c446, trivial⟩ (by decide +kernel)

theorem c448 : Nat.Prime 7758049839301831854375224815275217357155530668146289441586105280390946991296541568995108667931990935533472025523375100235961 :=
  pk _ 2 412 [(179963545242033885818532981591127561847177078677542511389867906266557043728435222990324564676064850134823, 1)] ⟨c447, trivial⟩ (by decide +kernel)

theorem c449 : Nat.Prime 168770419275510192306971421563966765241262097228806461832675396296499827708128579400079106397343117498911416861437840897109927426096426666821787 :=
  pk _ 2 476 [(7758049839301831854375224815275217357155530668146289441586105280390946991296541568995108667931990935533472025523375100235961, 1)] ⟨c448, trivial⟩ (by decide +kernel)


-- The primes p_0 ⋯ p_(n-1) + c

theorem t0 : (Ql P 0 1 + Wc.getD 0 0).Prime := (isPrimeB_iff _).1 (by decide +kernel)

theorem t1 : (Ql P 1 1 + Wc.getD 1 0).Prime := (isPrimeB_iff _).1 (by decide +kernel)

theorem t2 : (Ql P 2 1 + Wc.getD 2 0).Prime := (isPrimeB_iff _).1 (by decide +kernel)

theorem t3 : (Ql P 3 1 + Wc.getD 3 0).Prime := (isPrimeB_iff _).1 (by decide +kernel)

theorem t4 : (Ql P 4 1 + Wc.getD 4 0).Prime := (isPrimeB_iff _).1 (by decide +kernel)

theorem t5 : (Ql P 5 1 + Wc.getD 5 0).Prime := (isPrimeB_iff _).1 (by decide +kernel)

theorem t6 : (Ql P 6 1 + Wc.getD 6 0).Prime := (isPrimeB_iff _).1 (by decide +kernel)

theorem t7 : (Ql P 7 1 + Wc.getD 7 0).Prime := (isPrimeB_iff _).1 (by decide +kernel)

theorem t8 : (Ql P 8 1 + Wc.getD 8 0).Prime :=
  pk _ 2 24 [(7537, 1)] ⟨s0, trivial⟩ (by decide +kernel)

theorem t9 : (Ql P 9 1 + Wc.getD 9 0).Prime :=
  pk _ 2 28 [(37184347, 1)] ⟨c2, trivial⟩ (by decide +kernel)

theorem t10 : (Ql P 10 1 + Wc.getD 10 0).Prime :=
  bk _ 2 33 4678 [(11443, 1)] ⟨s3, trivial⟩ (by decide +kernel)

theorem t11 : (Ql P 11 1 + Wc.getD 11 0).Prime :=
  pk _ 2 38 [(107137033, 1)] ⟨c5, trivial⟩ (by decide +kernel)

theorem t12 : (Ql P 12 1 + Wc.getD 12 0).Prime :=
  pk _ 2 43 [(24735793997, 1)] ⟨c8, trivial⟩ (by decide +kernel)

theorem t13 : (Ql P 13 1 + Wc.getD 13 0).Prime :=
  pk _ 2 49 [(165713651167, 1)] ⟨c11, trivial⟩ (by decide +kernel)

theorem t14 : (Ql P 14 1 + Wc.getD 14 0).Prime :=
  pk _ 2 54 [(20700571727471, 1)] ⟨c15, trivial⟩ (by decide +kernel)

theorem t15 : (Ql P 15 1 + Wc.getD 15 0).Prime :=
  bk _ 2 60 1621139 [(9420833, 1)] ⟨c17, trivial⟩ (by decide +kernel)

theorem t16 : (Ql P 16 1 + Wc.getD 16 0).Prime :=
  bk _ 2 65 53915731 [(69500581, 1)] ⟨c19, trivial⟩ (by decide +kernel)

theorem t17 : (Ql P 17 1 + Wc.getD 17 0).Prime :=
  pk _ 2 71 [(619256860390001, 1)] ⟨c21, trivial⟩ (by decide +kernel)

theorem t18 : (Ql P 18 1 + Wc.getD 18 0).Prime :=
  pk _ 2 77 [(10876850115642383, 1)] ⟨c24, trivial⟩ (by decide +kernel)

theorem t19 : (Ql P 19 1 + Wc.getD 19 0).Prime :=
  pk _ 2 83 [(45624784026058518191, 1)] ⟨c27, trivial⟩ (by decide +kernel)

theorem t20 : (Ql P 20 1 + Wc.getD 20 0).Prime :=
  pk _ 2 89 [(65056077771327067967, 1)] ⟨c30, trivial⟩ (by decide +kernel)

theorem t21 : (Ql P 21 1 + Wc.getD 21 0).Prime :=
  pk _ 2 96 [(3103639319615836147, 1)] ⟨c33, trivial⟩ (by decide +kernel)

theorem t22 : (Ql P 22 1 + Wc.getD 22 0).Prime :=
  pk _ 2 102 [(500626379115291139, 1)] ⟨c37, trivial⟩ (by decide +kernel)

theorem t23 : (Ql P 23 1 + Wc.getD 23 0).Prime :=
  pk _ 2 108 [(70039208458834014839, 1)] ⟨c41, trivial⟩ (by decide +kernel)

theorem t24 : (Ql P 24 1 + Wc.getD 24 0).Prime :=
  bk _ 2 115 59995467216 [(2189545698421, 1)] ⟨c44, trivial⟩ (by decide +kernel)

theorem t25 : (Ql P 25 1 + Wc.getD 25 0).Prime :=
  bk _ 2 121 44561680998425784 [(60221172503890889, 1)] ⟨c48, trivial⟩ (by decide +kernel)

theorem t26 : (Ql P 26 1 + Wc.getD 26 0).Prime :=
  pk _ 2 128 [(28762572765197882527471932737383, 1)] ⟨c54, trivial⟩ (by decide +kernel)

theorem t27 : (Ql P 27 1 + Wc.getD 27 0).Prime :=
  pk _ 2 135 [(738318717301802373827985611, 1)] ⟨c59, trivial⟩ (by decide +kernel)

theorem t28 : (Ql P 28 1 + Wc.getD 28 0).Prime :=
  pk _ 2 141 [(174362009035892949952727618115923, 1)] ⟨c64, trivial⟩ (by decide +kernel)

theorem t29 : (Ql P 29 1 + Wc.getD 29 0).Prime :=
  bk _ 2 148 43767445940704134281 [(59907337915585191341, 1)] ⟨c69, trivial⟩ (by decide +kernel)

theorem t30 : (Ql P 30 1 + Wc.getD 30 0).Prime :=
  pk _ 2 155 [(225786104574411484201037187796740446380542173, 1)] ⟨c74, trivial⟩ (by decide +kernel)

theorem t31 : (Ql P 31 1 + Wc.getD 31 0).Prime :=
  pk _ 2 162 [(1999000588242371282492070775845762182369399, 1)] ⟨c79, trivial⟩ (by decide +kernel)

theorem t32 : (Ql P 32 1 + Wc.getD 32 0).Prime :=
  bk _ 7 169 888961977850008420 [(227449386611341, 1), (2, 1), (5087, 1)] ⟨c83, s10, s84, trivial⟩ (by decide +kernel)

theorem t33 : (Ql P 33 1 + Wc.getD 33 0).Prime :=
  bk _ 2 176 82767164843130462231043 [(841627346602400313907879, 1)] ⟨c88, trivial⟩ (by decide +kernel)

theorem t34 : (Ql P 34 1 + Wc.getD 34 0).Prime :=
  pk _ 2 183 [(1692234396924407244908587160744294123078417, 1)] ⟨c94, trivial⟩ (by decide +kernel)

theorem t35 : (Ql P 35 1 + Wc.getD 35 0).Prime :=
  pk _ 2 190 [(4179280677573541884068552532333305515611629286347, 1)] ⟨c98, trivial⟩ (by decide +kernel)

theorem t36 : (Ql P 36 1 + Wc.getD 36 0).Prime :=
  pk _ 2 198 [(34853179978998823993381136091800235946350426363356837, 1)] ⟨c105, trivial⟩ (by decide +kernel)

theorem t37 : (Ql P 37 1 + Wc.getD 37 0).Prime :=
  bk _ 2 205 6650934600513745804690535908 [(15404760525212098176033540463, 1)] ⟨c108, trivial⟩ (by decide +kernel)

theorem t38 : (Ql P 38 1 + Wc.getD 38 0).Prime :=
  bk _ 2 212 1381056193088965581910754156723 [(2832914335035653988644784462331, 1)] ⟨c114, trivial⟩ (by decide +kernel)

theorem t39 : (Ql P 39 1 + Wc.getD 39 0).Prime :=
  pk _ 2 220 [(3153668022035834921978143171950988739821358573551889, 1)] ⟨c119, trivial⟩ (by decide +kernel)

theorem t40 : (Ql P 40 1 + Wc.getD 40 0).Prime :=
  pk _ 2 227 [(1990872129011684012387335713883810064185386981757638617, 1)] ⟨c124, trivial⟩ (by decide +kernel)

theorem t41 : (Ql P 41 1 + Wc.getD 41 0).Prime :=
  pk _ 2 235 [(42159871479816448327540094087372549998622237327806101963254726347, 1)] ⟨c132, trivial⟩ (by decide +kernel)

theorem t42 : (Ql P 42 1 + Wc.getD 42 0).Prime :=
  pk _ 2 242 [(27414674533495615471105019746613069039077588813195738759330710387077, 1)] ⟨c136, trivial⟩ (by decide +kernel)

theorem t43 : (Ql P 43 1 + Wc.getD 43 0).Prime :=
  pk _ 2 250 [(7997882197757401029980548957955244256989559, 1)] ⟨c141, trivial⟩ (by decide +kernel)

theorem t44 : (Ql P 44 1 + Wc.getD 44 0).Prime :=
  pk _ 2 257 [(2023754228203696648584364383607937938695194445497388637, 1)] ⟨c146, trivial⟩ (by decide +kernel)

theorem t45 : (Ql P 45 1 + Wc.getD 45 0).Prime :=
  pk _ 2 265 [(6068203413797404651416157668874798370202021012301518981293, 1)] ⟨c154, trivial⟩ (by decide +kernel)

theorem t46 : (Ql P 46 1 + Wc.getD 46 0).Prime :=
  bk _ 17 273 128854996870560534394181841 [(819562730556753868379667677, 1), (2, 1), (5, 1)] ⟨c158, s10, s159, trivial⟩ (by decide +kernel)

theorem t47 : (Ql P 47 1 + Wc.getD 47 0).Prime :=
  pk _ 2 280 [(27197849911280751449248978006097655549799708873338762306393851375933, 1)] ⟨c165, trivial⟩ (by decide +kernel)

theorem t48 : (Ql P 48 1 + Wc.getD 48 0).Prime :=
  pk _ 2 288 [(3624147060804433982335259466607688865864679679264339235594451, 1)] ⟨c172, trivial⟩ (by decide +kernel)

theorem t49 : (Ql P 49 1 + Wc.getD 49 0).Prime :=
  pk _ 2 296 [(640627259909773304896726636098195827343075628868078921364711598132577584843, 1)] ⟨c180, trivial⟩ (by decide +kernel)

theorem t50 : (Ql P 50 1 + Wc.getD 50 0).Prime :=
  bk _ 2 304 2621327433811378650183589233258244 [(247881088383996343, 1), (2, 1), (3, 1), (11, 1), (3037829, 1), (73473311, 1)] ⟨c184, s10, s87, s156, c186, c188, trivial⟩ (by decide +kernel)

theorem t51 : (Ql P 51 1 + Wc.getD 51 0).Prime :=
  pk _ 2 312 [(29323270797786675972723756987510018593663031680173533784436651485753468998619, 1)] ⟨c194, trivial⟩ (by decide +kernel)

theorem t52 : (Ql P 52 1 + Wc.getD 52 0).Prime :=
  pk _ 2 319 [(312491297992190130081856416801291681650213267042428959470557008593377074731, 1)] ⟨c201, trivial⟩ (by decide +kernel)

theorem t53 : (Ql P 53 1 + Wc.getD 53 0).Prime :=
  pk _ 2 327 [(93130347896126385803014732716538613768413491547730417043496057, 1)] ⟨c206, trivial⟩ (by decide +kernel)

theorem t54 : (Ql P 54 1 + Wc.getD 54 0).Prime :=
  pk _ 2 335 [(664400544377067492038401484724051446010627952890949400874638238555482579093688614370091, 1)] ⟨c213, trivial⟩ (by decide +kernel)

theorem t55 : (Ql P 55 1 + Wc.getD 55 0).Prime :=
  bk _ 3 343 1093868888084270311519086668390637325030 [(24416518538364438113, 1), (2, 1), (3, 2), (5, 1), (37, 1), (64468219, 1), (1311225029, 1)] ⟨c216, s10, s87, s159, s217, c219, c221, trivial⟩ (by decide +kernel)

theorem t56 : (Ql P 56 1 + Wc.getD 56 0).Prime :=
  pk _ 2 351 [(2625917958190349963869897986306042203670890972364735976837507236828755606336357191, 1)] ⟨c228, trivial⟩ (by decide +kernel)

theorem t57 : (Ql P 57 1 + Wc.getD 57 0).Prime :=
  pk _ 2 359 [(3521757837971191409434530010683702104586833427099385825094982892879819953890741642843155644329, 1)] ⟨c235, trivial⟩ (by decide +kernel)

theorem t58 : (Ql P 58 1 + Wc.getD 58 0).Prime :=
  pk _ 2 368 [(49866934205196877620717705158911699307837252007654532367022141021668211407209100452798690087739, 1)] ⟨c241, trivial⟩ (by decide +kernel)

theorem t59 : (Ql P 59 1 + Wc.getD 59 0).Prime :=
  pk _ 2 376 [(89344760282450720708422318528487695488692964824938818766783843517, 1)] ⟨c247, trivial⟩ (by decide +kernel)

theorem t60 : (Ql P 60 1 + Wc.getD 60 0).Prime :=
  pk _ 2 384 [(787607692001457883978082175605652047994908626559229366661154130522170222449584613, 1)] ⟨c253, trivial⟩ (by decide +kernel)

theorem t61 : (Ql P 61 1 + Wc.getD 61 0).Prime :=
  pk _ 2 392 [(586632508927908939393875722062632487618427422598033730852214548153188718197359767019014939, 1)] ⟨c259, trivial⟩ (by decide +kernel)

theorem t62 : (Ql P 62 1 + Wc.getD 62 0).Prime :=
  pk _ 2 400 [(16291401533118313801134104452247187309268823830129186376670963610762266002287949418051533749793347069, 1)] ⟨c265, trivial⟩ (by decide +kernel)

theorem t63 : (Ql P 63 1 + Wc.getD 63 0).Prime :=
  pk _ 2 408 [(565156331590108379040543354588720611390468766599028781176807341797917133355253888155784797067061, 1)] ⟨c272, trivial⟩ (by decide +kernel)

theorem t64 : (Ql P 64 1 + Wc.getD 64 0).Prime :=
  pk _ 2 417 [(353785374918387460070584984268536510790966874796063588158208029305520057652421462955164087702856481, 1)] ⟨c279, trivial⟩ (by decide +kernel)

theorem t65 : (Ql P 65 1 + Wc.getD 65 0).Prime :=
  bk _ 3 425 386559617353317707720804146889073593156840352 [(92537434078868868904027, 1), (2, 3), (1049837397283006172783, 1)] ⟨c284, s10, c289, trivial⟩ (by decide +kernel)

theorem t66 : (Ql P 66 1 + Wc.getD 66 0).Prime :=
  bk _ 3 433 148529656058495891053344537358655114553593578 [(910492050781974369509, 1), (2, 5), (5, 1), (13177, 1), (13217467, 1), (11331161321, 1)] ⟨c292, s10, s159, s293, c295, c298, trivial⟩ (by decide +kernel)

theorem t67 : (Ql P 67 1 + Wc.getD 67 0).Prime :=
  bk _ 2 442 5972953440841054584255545826129716810340827092893302182 [(440659831307392199, 1), (2, 1), (3, 2), (28921, 1), (83933, 1), (12073733658241, 1), (101270109253283, 1)] ⟨c303, s10, s87, s304, s305, c308, c312, trivial⟩ (by decide +kernel)

theorem t68 : (Ql P 68 1 + Wc.getD 68 0).Prime :=
  pk _ 2 450 [(1689309848793800681130736883701731505868212222495193553792306639482277895346997874177616580427213, 1)] ⟨c319, trivial⟩ (by decide +kernel)

theorem t69 : (Ql P 69 1 + Wc.getD 69 0).Prime :=
  pk _ 2 459 [(66320801699103372371726807424679890413288151882874574876567117972713962312725799922258438508666263044713, 1)] ⟨c324, trivial⟩ (by decide +kernel)

theorem t70 : (Ql P 70 1 + Wc.getD 70 0).Prime :=
  bk _ 3 467 1124864863829615909105638727158775208609977735382332286 [(12672026563170047543, 1), (2, 4), (7, 1), (2144783611, 1), (67150471331, 1), (14314164476477, 1)] ⟨c329, s10, s161, c331, c335, c339, trivial⟩ (by decide +kernel)

theorem t71 : (Ql P 71 1 + Wc.getD 71 0).Prime :=
  pk _ 2 475 [(21495045725561991309767209704450614867764157649121106927610192777577075696617941381510947567473949279, 1)] ⟨c345, trivial⟩ (by decide +kernel)

theorem t72 : (Ql P 72 1 + Wc.getD 72 0).Prime :=
  bk _ 2 484 7457903684608704578174834444815929350848598338281396080 [(1203334733851, 1), (2, 1), (7, 1), (3626531, 1), (5030923, 1), (1276068973, 1), (2971475497, 1), (8930247253, 1)] ⟨c347, s10, s161, c349, c351, c353, c355, c357, trivial⟩ (by decide +kernel)

theorem t73 : (Ql P 73 1 + Wc.getD 73 0).Prime :=
  pk _ 2 492 [(12385002640088749371422438295430417120859802757645434233884063916361601258021151096914311168389909237057557822826582642161, 1)] ⟨c362, trivial⟩ (by decide +kernel)

theorem t74 : (Ql P 74 1 + Wc.getD 74 0).Prime :=
  pk _ 2 501 [(1772554805718772873535756468474779581203849763007355393031354073912126048010494308785617955845302561701598609493733, 1)] ⟨c370, trivial⟩ (by decide +kernel)

theorem t75 : (Ql P 75 1 + Wc.getD 75 0).Prime :=
  pk _ 2 510 [(15524282663365888849378623254221226639921257856470875913338747417263167557705578356019682009050311, 1)] ⟨c378, trivial⟩ (by decide +kernel)

theorem t76 : (Ql P 76 1 + Wc.getD 76 0).Prime :=
  pk _ 2 518 [(1089454006076616227253734744768322970351633074514193323902913138789169726864245777012153523584897885835821, 1)] ⟨c387, trivial⟩ (by decide +kernel)

theorem t77 : (Ql P 77 1 + Wc.getD 77 0).Prime :=
  pk _ 2 527 [(6233451603441437809182020327222070209682266798275634572251202519383872969801641395590208471065058639521196623952395672567360438211073, 1)] ⟨c396, trivial⟩ (by decide +kernel)

theorem t78 : (Ql P 78 1 + Wc.getD 78 0).Prime :=
  pk _ 2 535 [(441364020161342201383311940001163129728720384640488544864219934844400283861587722991980079175410274047009517670921538934756751149, 1)] ⟨c405, trivial⟩ (by decide +kernel)

theorem t79 : (Ql P 79 1 + Wc.getD 79 0).Prime :=
  pk _ 2 544 [(21671421333037390561942031824878456490039261557161590373850019364860225857863605117887227084733437747265917622180920244611927485231, 1)] ⟨c416, trivial⟩ (by decide +kernel)

theorem t80 : (Ql P 80 1 + Wc.getD 80 0).Prime :=
  pk _ 2 553 [(1837396726552731074517054043134021410252713999394914846462986521522021092345057736545611391479545629421035582370381, 1)] ⟨c423, trivial⟩ (by decide +kernel)

theorem t81 : (Ql P 81 1 + Wc.getD 81 0).Prime :=
  bk _ 3 561 20884519182213977150129518262766184791948880248290632391979155512 [(1274454648722984852687348303, 1), (2, 3), (5, 1), (6135053383, 1), (8300070602269, 1), (33597676684567, 1)] ⟨c428, s10, s159, c431, c434, c438, trivial⟩ (by decide +kernel)

theorem t82 : (Ql P 82 1 + Wc.getD 82 0).Prime :=
  pk _ 2 570 [(168770419275510192306971421563966765241262097228806461832675396296499827708128579400079106397343117498911416861437840897109927426096426666821787, 1)] ⟨c449, trivial⟩ (by decide +kernel)


set_option maxRecDepth 10000 in
theorem top (n : ℕ) (h : n ≤ 82) : (Qf n + Wc.getD n 0).Prime := by
  rw [Qf_eq n (by omega)]
  interval_cases n
  · exact t0
  · exact t1
  · exact t2
  · exact t3
  · exact t4
  · exact t5
  · exact t6
  · exact t7
  · exact t8
  · exact t9
  · exact t10
  · exact t11
  · exact t12
  · exact t13
  · exact t14
  · exact t15
  · exact t16
  · exact t17
  · exact t18
  · exact t19
  · exact t20
  · exact t21
  · exact t22
  · exact t23
  · exact t24
  · exact t25
  · exact t26
  · exact t27
  · exact t28
  · exact t29
  · exact t30
  · exact t31
  · exact t32
  · exact t33
  · exact t34
  · exact t35
  · exact t36
  · exact t37
  · exact t38
  · exact t39
  · exact t40
  · exact t41
  · exact t42
  · exact t43
  · exact t44
  · exact t45
  · exact t46
  · exact t47
  · exact t48
  · exact t49
  · exact t50
  · exact t51
  · exact t52
  · exact t53
  · exact t54
  · exact t55
  · exact t56
  · exact t57
  · exact t58
  · exact t59
  · exact t60
  · exact t61
  · exact t62
  · exact t63
  · exact t64
  · exact t65
  · exact t66
  · exact t67
  · exact t68
  · exact t69
  · exact t70
  · exact t71
  · exact t72
  · exact t73
  · exact t74
  · exact t75
  · exact t76
  · exact t77
  · exact t78
  · exact t79
  · exact t80
  · exact t81
  · exact t82

end PfA38771H1

theorem OMA.solution : OMA.R_OeisA38771_conjecture2_R1_H1_R1.H1 := by
  intro n hn
  have hw := PfA38771H1.wB_ok
  simp only [PfA38771H1.wB, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, List.all_eq_true,
    List.mem_range] at hw
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hw n (by omega)
  refine ⟨PfA38771H1.Wc.getD n 0, h1,
    Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero h4) h2 h3, ?_, ?_⟩
  · rw [PfA38771H1.prod_nth n hn]
    exact PfA38771H1.top n hn
  · rw [PfA38771H1.nth_P n (by omega)]
    exact h5
