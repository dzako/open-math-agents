import OMAReductions.R_oeis_a398403_R1

-- Step oeis-a398403.R1.H1: hypothesis H1 of reduction oeis-a398403.R1
-- Credit: @YevhenDiachenko0
-- One witness serves every bound ≤ 104850: r = 104851 (found by own search). With
-- u = (r^2+1)/2, s = (r^2+2)/3, v = (s^2+1)/2, t = (s^2+2)/3 all prime, the semiprime runs are
-- r*r, 2*u, 3*s and s*s, 2*v, 3*t. The 10- and 19-digit primes get Lucas certificates
-- (Mathlib's `lucas_primality`) with a verified binary modular power checked by `decide +kernel`.

namespace OMA.F1A398403
open OMA.S_oeis_a398403

/-- Binary modular exponentiation with fuel `f` (enough when the exponent is below `2 ^ f`). -/
def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, b, e =>
    if e = 0 then 1 % m else ((if e % 2 = 1 then b else 1) * pm m f (b * b % m) (e / 2)) % m

theorem pm_eq (m : ℕ) : ∀ f b e, e < 2 ^ f → pm m f b e = b ^ e % m := by
  intro f
  induction f with
  | zero =>
    intro b e he
    obtain rfl : e = 0 := by simpa using he
    simp [pm]
  | succ f ih =>
    intro b e he
    by_cases h0 : e = 0
    · subst h0; simp [pm]
    have hhalf : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    have hsplit : b ^ e = b ^ (e % 2) * (b * b) ^ (e / 2) := by
      conv_lhs => rw [← Nat.mod_add_div e 2]
      rw [pow_add, pow_mul, sq]
    have key : (b * b % m) ^ (e / 2) % m = (b * b) ^ (e / 2) % m := (Nat.pow_mod _ _ _).symm
    simp only [pm, if_neg h0, ih _ _ hhalf]
    rw [Nat.mul_mod, key, ← Nat.mul_mod, hsplit]
    rcases Nat.mod_two_eq_zero_or_one e with h | h <;> simp [h]

/-- A prime dividing a product of prime powers is one of the primes. -/
theorem prime_dvd_prod_pow (L : List (ℕ × ℕ)) (hL : ∀ x ∈ L, x.1.Prime) (q : ℕ) (hq : q.Prime)
    (h : q ∣ (L.map fun x => x.1 ^ x.2).prod) : ∃ x ∈ L, q = x.1 := by
  induction L with
  | nil => simp only [List.map_nil, List.prod_nil] at h; exact absurd h hq.not_dvd_one
  | cons x L ih =>
    simp only [List.map_cons, List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).1 h with h1 | h1
    · exact ⟨x, List.mem_cons_self .., (Nat.prime_dvd_prime_iff_eq hq
        (hL x List.mem_cons_self)).1 (hq.dvd_of_dvd_pow h1)⟩
    · obtain ⟨y, hy, rfl⟩ := ih (fun y hy => hL y (List.mem_cons_of_mem _ hy)) h1
      exact ⟨y, List.mem_cons_of_mem _ hy, rfl⟩

/-- Lucas certificate check: `L` is the factorization of `p - 1`, `a` the witness. -/
def lucasChk (p a : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  decide (1 < p) && decide (p < 2 ^ 64) && decide (p - 1 = (L.map fun x => x.1 ^ x.2).prod) &&
    decide (pm p 64 a (p - 1) = 1) && L.all fun x => decide (pm p 64 a ((p - 1) / x.1) ≠ 1)

theorem lucas_ok (p a : ℕ) (L : List (ℕ × ℕ)) (hL : ∀ x ∈ L, x.1.Prime)
    (h : lucasChk p a L = true) : p.Prime := by
  simp only [lucasChk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hp, hp64⟩, hprod⟩, h1⟩, hd⟩ := h
  have : Fact (1 < p) := ⟨hp⟩
  have hlt : ∀ k, k ≤ p - 1 → k < 2 ^ 64 := fun k hk => by omega
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← pm_eq p 64 a _ (hlt _ le_rfl), h1, Nat.cast_one]
  · intro q hq hqd hpow
    obtain ⟨x, hx, rfl⟩ := prime_dvd_prod_pow L hL q hq (hprod ▸ hqd)
    apply hd x hx
    rw [pm_eq p 64 a _ (hlt _ (Nat.div_le_self _ _))]
    rw [← Nat.cast_pow, ← ZMod.natCast_mod] at hpow
    have := congrArg ZMod.val hpow
    rwa [ZMod.val_natCast, ZMod.val_one, Nat.mod_mod] at this

theorem prime_s : Nat.Prime 3664577401 :=
  lucas_ok 3664577401 23 [(2, 3), (3, 1), (5, 2), (11, 1), (233, 1), (2383, 1)]
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num)
    (by decide +kernel)

theorem prime_u : Nat.Prime 5496866101 :=
  lucas_ok 5496866101 7 [(2, 2), (3, 2), (5, 2), (11, 1), (233, 1), (2383, 1)]
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num)
    (by decide +kernel)

theorem prime_t : Nat.Prime 4476375842639971601 :=
  lucas_ok 4476375842639971601 3
    [(2, 4), (5, 2), (11, 1), (29, 1), (233, 1), (463, 1), (2383, 1), (136463, 1)]
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num)
    (by decide +kernel)

theorem prime_v : Nat.Prime 6714563763959957401 :=
  lucas_ok 6714563763959957401 14
    [(2, 3), (3, 1), (5, 2), (11, 1), (29, 1), (233, 1), (463, 1), (2383, 1), (136463, 1)]
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; norm_num)
    (by decide +kernel)

theorem prime_r : Nat.Prime 104851 := by norm_num

theorem run_r : BeginsSemiprimeRun 104851 :=
  ⟨⟨104851, 104851, prime_r, prime_r, by norm_num⟩,
    ⟨2, 5496866101, Nat.prime_two, prime_u, by norm_num⟩,
    ⟨3, 3664577401, Nat.prime_three, prime_s, by norm_num⟩⟩

theorem run_s : BeginsSemiprimeRun 3664577401 :=
  ⟨⟨3664577401, 3664577401, prime_s, prime_s, by norm_num⟩,
    ⟨2, 6714563763959957401, Nat.prime_two, prime_v, by norm_num⟩,
    ⟨3, 4476375842639971601, Nat.prime_three, prime_t, by norm_num⟩⟩

theorem H1_holds : ∀ bound : ℕ, bound ≤ 104850 → ∃ r s : ℕ,
    bound < r ∧ r.Prime ∧ 3 * s = r ^ 2 + 2 ∧ BeginsSemiprimeRun r ∧ BeginsSemiprimeRun s :=
  fun _ hb => ⟨104851, 3664577401, by omega, prime_r, by norm_num, run_r, run_s⟩

end OMA.F1A398403

theorem OMA.solution : OMA.R_oeis_a398403_R1.H1 := OMA.F1A398403.H1_holds
