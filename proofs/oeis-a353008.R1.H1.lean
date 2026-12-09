import OMAReductions.R_oeis_a353008_R1

-- Step oeis-a353008.R1.H1: hypothesis H1 of reduction oeis-a353008.R1
-- Credit: @koolkao
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 32 → ∃ k : ℕ, IsWitness n k
-- Proof: for each n a witness k with the prime factorization of k ^ 2 + 1 (own computation). For the
-- primes n = 13, 17, 19, 23, 29, 31 the witness is an even k with k ^ 2 + 1 = 5 ^ (n - 1) * p, p prime,
-- found from a square root of -1 modulo 5 ^ (n - 1). The divisor count of a product of powers of
-- distinct primes is the product of the exponents plus one. Primes below 1025 ^ 2 are checked by trial
-- division over the numbers 6 j ± 1; larger ones by Lucas certificates (a primitive root and the
-- factorization of p - 1, `lucas_primality`), with modular powers by repeated squaring.

namespace OMA.P_oeis_a353008_R1_H1

/-- Trial division of `n` by `d, d + 2, d + 6, d + 8, ...` (at most `f` pairs) while `d * d ≤ n`. -/
def noDiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, d => if n < d * d then true else if n % d = 0 then false else
      if n % (d + 2) = 0 then false else noDiv n f (d + 6)

lemma noDiv_spec (n : ℕ) : ∀ (f d : ℕ), noDiv n f d = true →
    ∀ j : ℕ, j < f → (d + 6 * j) * (d + 6 * j) ≤ n →
      ¬ (d + 6 * j) ∣ n ∧ ¬ (d + 6 * j + 2) ∣ n := by
  intro f
  induction f with
  | zero => intro d _ j hj; omega
  | succ f ih =>
    intro d h j hj hsq
    unfold noDiv at h
    split_ifs at h with ha hb hc
    · exfalso
      have : d * d ≤ (d + 6 * j) * (d + 6 * j) := Nat.mul_le_mul (by omega) (by omega)
      omega
    · cases j with
      | zero =>
        exact ⟨fun hd => hb (Nat.mod_eq_zero_of_dvd (by simpa using hd)),
          fun hd => hc (Nat.mod_eq_zero_of_dvd (by simpa using hd))⟩
      | succ j =>
        have e : d + 6 + 6 * j = d + 6 * (j + 1) := by ring
        have := ih (d + 6) h j (by omega) (by rw [e]; exact hsq)
        rwa [e] at this

lemma prime_of_noDiv (n f : ℕ) (h2 : 2 ≤ n) (hm2 : n % 2 ≠ 0) (hm3 : n % 3 ≠ 0)
    (hf : n < (5 + 6 * f) * (5 + 6 * f)) (h : noDiv n f 5 = true) : n.Prime := by
  by_contra hp
  have hsq := Nat.minFac_sq_le_self (by omega) hp
  have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd := Nat.minFac_dvd n
  generalize n.minFac = m at hsq hmp hdvd
  have h2' : ¬ 2 ∣ m := fun hd => by
    have : 2 = m := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hmp).mp hd
    rw [← this] at hdvd
    omega
  have h3' : ¬ 3 ∣ m := fun hd => by
    have : 3 = m := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hmp).mp hd
    rw [← this] at hdvd
    omega
  have hm2' := hmp.two_le
  have hmm : m * m ≤ n := by rw [← sq]; exact hsq
  have hlt : m < 5 + 6 * f := by
    by_contra hge
    have : (5 + 6 * f) * (5 + 6 * f) ≤ m * m := Nat.mul_le_mul (by omega) (by omega)
    omega
  rcases (by omega : m % 6 = 5 ∨ m % 6 = 1) with h5 | h1
  · have e : 5 + 6 * ((m - 5) / 6) = m := by omega
    have := noDiv_spec n f 5 h ((m - 5) / 6) (by omega) (by rw [e]; exact hmm)
    rw [e] at this
    exact this.1 hdvd
  · have e : 5 + 6 * ((m - 7) / 6) = m - 2 := by omega
    have := noDiv_spec n f 5 h ((m - 7) / 6) (by omega)
      (by rw [e]; exact le_trans (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)) hmm)
    rw [e, show m - 2 + 2 = m by omega] at this
    exact this.2 hdvd

/-- Trial division test, valid for `n < (5 + 6 * F) ^ 2`. -/
def isPc (F n : ℕ) : Bool :=
  decide (n = 2) || decide (n = 3) || (decide (2 ≤ n) && decide (n % 2 ≠ 0) && decide (n % 3 ≠ 0) &&
    decide (n < (5 + 6 * F) * (5 + 6 * F)) && noDiv n F 5)

lemma isPc_prime (F n : ℕ) (h : isPc F n = true) : n.Prime := by
  simp only [isPc, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (rfl | rfl) | ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩
  · exact Nat.prime_two
  · exact Nat.prime_three
  · exact prime_of_noDiv n F a b c d e

/-- Primality test by trial division (the `match` makes the kernel evaluate the argument once). -/
def isP (F v : ℕ) : Bool :=
  match v with
  | 0 => false
  | k + 1 => isPc F (k + 1)

lemma isP_prime (F n : ℕ) (h : isP F n = true) : n.Prime := by
  cases n with
  | zero => simp [isP] at h
  | succ k => exact isPc_prime F (k + 1) h

/-- `sqm m c x = x * x % m * c % m` (the `match` makes the kernel evaluate `x` once). -/
def sqm (m c : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => (k + 1) * (k + 1) % m * c % m

lemma sqm_eq (m c x : ℕ) : sqm m c x = x * x % m * c % m := by
  cases x <;> simp [sqm]

/-- `a ^ e % m` by repeated squaring, for `e < 2 ^ f`. -/
def pm (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | f + 1, e => if e = 0 then 1 % m else sqm m (if e % 2 = 0 then 1 else a) (pm a m f (e / 2))

lemma pm_eq (a m : ℕ) : ∀ (f e : ℕ), e < 2 ^ f → pm a m f e = a ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro e he
    have : e = 0 := by simpa using he
    subst this
    simp [pm]
  | succ f ih =>
    intro e he
    unfold pm
    split_ifs with h0 hpar
    · subst h0; simp
    · rw [sqm_eq, ih (e / 2) (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at he))]
      have h1 : a ^ (e / 2) % m * (a ^ (e / 2) % m) ≡ a ^ (e / 2) * a ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
      have h2 : a ^ (e / 2) % m * (a ^ (e / 2) % m) % m * 1 ≡ a ^ (e / 2) * a ^ (e / 2) * 1 [MOD m] :=
        ((Nat.mod_modEq _ _).trans h1).mul_right 1
      have h3 : a ^ e = a ^ (e / 2) * a ^ (e / 2) * 1 := by
        rw [mul_one, ← pow_add]
        congr 1
        omega
      rw [h3]
      exact h2
    · rw [sqm_eq, ih (e / 2) (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at he))]
      have h1 : a ^ (e / 2) % m * (a ^ (e / 2) % m) ≡ a ^ (e / 2) * a ^ (e / 2) [MOD m] :=
        (Nat.mod_modEq _ _).mul (Nat.mod_modEq _ _)
      have h2 : a ^ (e / 2) % m * (a ^ (e / 2) % m) % m * a ≡ a ^ (e / 2) * a ^ (e / 2) * a [MOD m] :=
        ((Nat.mod_modEq _ _).trans h1).mul_right a
      have h3 : a ^ e = a ^ (e / 2) * a ^ (e / 2) * a := by
        rw [← pow_add, ← pow_succ]
        congr 1
        omega
      rw [h3]
      exact h2

/-- Lucas test from a primitive root `g` and the prime factors `qs` of `p - 1` (with multiplicity). -/
lemma lucas (p g f : ℕ) (qs : List ℕ) (hp2 : 2 ≤ p) (hf : p < 2 ^ f) (h1 : pm g p f (p - 1) = 1)
    (hprod : qs.prod = p - 1) (hqs : ∀ q ∈ qs, q.Prime ∧ pm g p f ((p - 1) / q) ≠ 1) : p.Prime := by
  apply lucas_primality p (g : ZMod p)
  · rw [pm_eq g p f (p - 1) (by omega)] at h1
    have h : ((g ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by rw [h1, Nat.mod_eq_of_lt (by omega)])
    simpa using h
  · intro q hq hdvd hpow
    rw [← hprod] at hdvd
    obtain ⟨a, ha, hqa⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    have hqa' : q = a := (Nat.prime_dvd_prime_iff_eq hq (hqs a ha).1).mp hqa
    subst hqa'
    apply (hqs q ha).2
    rw [pm_eq g p f ((p - 1) / q) (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
    have h : ((g ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      push_cast
      exact hpow
    have h' := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
    rw [h', Nat.mod_eq_of_lt (by omega)]

/-- One certificate row `(p, g, qs)` checked against the primes `P` certified so far. -/
def rowOk (P : List ℕ) (g : ℕ) (qs : List ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => decide (2 ≤ k + 1) && decide (k + 1 < 2 ^ 100) && decide (pm g (k + 1) 100 k = 1) &&
      decide (qs.prod = k) &&
      qs.all (fun q => (isP 170 q || P.contains q) && decide (pm g (k + 1) 100 (k / q) ≠ 1))

lemma rowOk_prime (P : List ℕ) (hP : ∀ q ∈ P, q.Prime) (g : ℕ) (qs : List ℕ) (p : ℕ)
    (h : rowOk P g qs p = true) : p.Prime := by
  cases p with
  | zero => simp [rowOk] at h
  | succ k =>
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := h
    refine lucas (k + 1) g 100 qs a b (by simpa using c) (by simpa using d) ?_
    intro q hq
    obtain ⟨h1, h2⟩ := e q hq
    refine ⟨?_, by simpa using h2⟩
    rcases h1 with h1 | h1
    · exact isP_prime _ _ h1
    · exact hP q (by simpa using h1)

/-- Rows `(p, g, qs)` in order; later rows may use earlier `p` as certified primes. -/
def chkAll : List (ℕ × ℕ × List ℕ) → List ℕ → Bool
  | [], _ => true
  | e :: es, P => rowOk P e.2.1 e.2.2 e.1 && chkAll es (e.1 :: P)

lemma chkAll_sound : ∀ (es : List (ℕ × ℕ × List ℕ)) (P : List ℕ), (∀ q ∈ P, q.Prime) →
    chkAll es P = true → ∀ e ∈ es, e.1.Prime := by
  intro es
  induction es with
  | nil => intro P _ _ e he; simp at he
  | cons e es ih =>
    intro P hP h x hx
    simp only [chkAll, Bool.and_eq_true] at h
    have he := rowOk_prime P hP _ _ _ h.1
    rcases List.mem_cons.mp hx with rfl | hx
    · exact he
    · refine ih (e.1 :: P) ?_ h.2 x hx
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact he
      · exact hP q hq

/-- Lucas certificates `(p, primitive root, prime factors of p - 1)`. -/
def Certs : List (ℕ × ℕ × List ℕ) := [
  (25904621, 2, [2, 2, 5, 7, 41, 4513]),
  (13751767793, 3, [2, 2, 2, 2, 7, 8219, 14939]),
  (1309207, 3, [2, 3, 23, 53, 179]),
  (426984770981, 2, [2, 2, 5, 23, 709, 1309207]),
  (33055551181, 6, [2, 2, 3, 3, 5, 211, 870341]),
  (361644277, 2, [2, 2, 3, 7, 43, 59, 1697]),
  (191126551339456157, 2, [2, 2, 127, 227, 4583, 361644277]),
  (4598837, 2, [2, 2, 11, 19, 5501]),
  (1161343, 3, [2, 3, 3, 7, 13, 709]),
  (27872233, 5, [2, 2, 2, 3, 1161343]),
  (167233399, 11, [2, 3, 27872233]),
  (4013601577, 7, [2, 2, 2, 3, 167233399]),
  (64217625233, 3, [2, 2, 2, 2, 4013601577]),
  (265604097963689, 3, [2, 2, 2, 11, 47, 64217625233]),
  (25922377757073309993713, 3, [2, 2, 2, 2, 7, 7, 11, 11317, 265604097963689]),
  (19492072997, 2, [2, 2, 11, 12841, 34499]),
  (10642671856363, 2, [2, 3, 7, 13, 19492072997]),
  (90845846965914569, 3, [2, 2, 2, 11, 97, 10642671856363]),
  (6416623862896477837609, 11, [2, 2, 2, 3, 3, 3, 3, 109, 90845846965914569])]

lemma certs_ok : chkAll Certs [] = true := by
  decide +kernel

/-- Primality test: trial division below `1025 ^ 2`, the certificate table above it. -/
def isPB (v : ℕ) : Bool := isP 170 v || Certs.any (fun e => e.1 == v)

lemma isPB_prime (v : ℕ) (h : isPB v = true) : v.Prime := by
  simp only [isPB, Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨e, he, rfl⟩
  · exact isP_prime _ _ h
  · exact chkAll_sound Certs [] (by simp) certs_ok e he

/-- The divisor count of a product of powers of distinct primes. -/
lemma card_divisors_prod : ∀ F : List (ℕ × ℕ), (F.map Prod.fst).Nodup → (∀ y ∈ F, y.1.Prime) →
    ((F.map (fun y : ℕ × ℕ => y.1 ^ y.2)).prod).divisors.card =
      (F.map (fun y : ℕ × ℕ => y.2 + 1)).prod := by
  intro F
  induction F with
  | nil => intro _ _; simp
  | cons y F ih =>
    intro hnd hp
    simp only [List.map_cons, List.prod_cons, List.nodup_cons] at hnd ⊢
    have hy : y.1.Prime := hp y (by simp)
    have hcop : Nat.Coprime (y.1 ^ y.2) ((F.map (fun z : ℕ × ℕ => z.1 ^ z.2)).prod) := by
      apply Nat.Coprime.pow_left
      rw [Nat.coprime_list_prod_right_iff]
      intro m hm
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hm
      apply Nat.Coprime.pow_right
      have hzp : z.1.Prime := hp z (List.mem_cons_of_mem _ hz)
      rw [Nat.coprime_primes hy hzp]
      intro heq
      exact hnd.1 (List.mem_map.mpr ⟨z, hz, heq.symm⟩)
    rw [hcop.card_divisors_mul, ih hnd.2 (fun z hz => hp z (List.mem_cons_of_mem _ hz))]
    congr 1
    rw [Nat.divisors_prime_pow hy]
    simp

/-- Rows `(n, k, prime factorization of k ^ 2 + 1)`. -/
def W : List (ℕ × ℕ × List (ℕ × ℕ)) := [
  (1, 1, [(2, 1)]),
  (2, 3, [(2, 1), (5, 1)]),
  (3, 7, [(2, 1), (5, 2)]),
  (4, 13, [(2, 1), (5, 1), (17, 1)]),
  (5, 182, [(5, 4), (53, 1)]),
  (6, 43, [(2, 1), (5, 2), (37, 1)]),
  (7, 1068, [(5, 6), (73, 1)]),
  (8, 47, [(2, 1), (5, 1), (13, 1), (17, 1)]),
  (9, 268, [(5, 2), (13, 2), (17, 1)]),
  (10, 443, [(2, 1), (5, 4), (157, 1)]),
  (11, 15905182, [(5, 10), (25904621, 1)]),
  (12, 157, [(2, 1), (5, 2), (17, 1), (29, 1)]),
  (13, 1832311432, [(5, 12), (13751767793, 1)]),
  (14, 14557, [(2, 1), (5, 6), (6781, 1)]),
  (15, 16432, [(5, 4), (41, 2), (257, 1)]),
  (16, 307, [(2, 1), (5, 3), (13, 1), (29, 1)]),
  (17, 255250280182, [(5, 16), (426984770981, 1)]),
  (18, 1407, [(2, 1), (5, 2), (17, 2), (137, 1)]),
  (19, 355101282318, [(5, 18), (33055551181, 1)]),
  (20, 3307, [(2, 1), (5, 4), (13, 1), (673, 1)]),
  (21, 92682, [(5, 6), (13, 2), (3253, 1)]),
  (22, 3626068, [(5, 10), (37, 1), (36389, 1)]),
  (23, 21346690797155182, [(5, 22), (191126551339456157, 1)]),
  (24, 993, [(2, 1), (5, 2), (13, 1), (37, 1), (41, 1)]),
  (25, 313932, [(5, 4), (13, 4), (5521, 1)]),
  (26, 120813568, [(5, 12), (13, 1), (4598837, 1)]),
  (27, 51982, [(5, 2), (13, 2), (17, 2), (2213, 1)]),
  (28, 16693, [(2, 1), (5, 6), (37, 1), (241, 1)]),
  (29, 982692130687379186432, [(5, 28), (25922377757073309993713, 1)]),
  (30, 2943, [(2, 1), (5, 4), (13, 2), (41, 1)]),
  (31, 2444574943897581751068, [(5, 30), (6416623862896477837609, 1)]),
  (32, 2163, [(2, 1), (5, 1), (13, 1), (17, 1), (29, 1), (73, 1)])]

def chk (x : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  decide (0 < x.2.1) && decide ((x.2.2.map (fun y : ℕ × ℕ => y.1 ^ y.2)).prod = x.2.1 ^ 2 + 1) &&
    decide ((x.2.2.map (fun y : ℕ × ℕ => y.2 + 1)).prod = 2 * x.1) && decide ((x.2.2.map Prod.fst).Nodup) &&
    x.2.2.all (fun y => isPB y.1)

lemma table : W.all chk = true := by
  decide +kernel

lemma cover : ∀ n < 33, 1 ≤ n → ∃ x ∈ W, x.1 = n := by
  decide +kernel

end OMA.P_oeis_a353008_R1_H1

open OMA.P_oeis_a353008_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a353008_R1.H1 := by
  intro n h1 h32
  obtain ⟨x, hx, rfl⟩ := cover n (by omega) h1
  have hk := List.all_eq_true.mp table x hx
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hk
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := hk
  refine ⟨x.2.1, a, ?_⟩
  rw [← b, card_divisors_prod x.2.2 d (fun y hy => isPB_prime _ (e y hy)), c]
