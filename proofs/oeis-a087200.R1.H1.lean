import OMAReductions.R_oeis_a087200_R1

-- Step oeis-a087200.R1.H1: hypothesis H1 of reduction oeis-a087200.R1
-- Credit: @58trgrgy2s-oss
-- For 1<=n<=40: primorial pinned via Nat.nth of the first 40 primes; firstM n and a n pinned via sInf with base-2 Fermat compositeness checks and Lucas-Pratt certificates; a n is a small prime.


open OMA.S_oeis_a087200

namespace OMA.P_oeis_a087200_R1_H1

/-- the primes below 169 -/
def SP : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167]

theorem SP_complete : ∀ q, q < 169 → q.Prime → q ∈ SP := by
  intro q hq hp
  interval_cases q <;> first | decide | (exfalso; norm_num at hp)

/-- trial division by the primes below 169: sound for every n < 169² = 28561 -/
def ptest (n : ℕ) : Bool :=
  decide (2 ≤ n) && decide (n < 28561) && SP.all (fun p => decide (n < p * p) || n % p != 0)

theorem ptest_sound (n : ℕ) (h : ptest n = true) : n.Prime := by
  simp only [ptest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, hlt⟩, hall⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hmp := Nat.minFac_prime (show n ≠ 1 by omega)
  have hm : n.minFac < 169 := by nlinarith
  rcases hall _ (SP_complete _ hm hmp) with h | h
  · nlinarith
  · exact h (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

theorem ptest_complete (n : ℕ) (hp : n.Prime) (hn : n < 28561) : ptest n = true := by
  simp only [ptest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq]
  refine ⟨⟨hp.two_le, hn⟩, fun q hq => ?_⟩
  by_cases h : n < q * q
  · exact Or.inl h
  · right
    intro h0
    have hqp : q.Prime := by
      have : ∀ q ∈ SP, ptest q = true := by decide +kernel
      exact ptest_sound q (this q hq)
    have := (Nat.prime_dvd_prime_iff_eq hqp hp).1 (Nat.dvd_of_mod_eq_zero h0)
    subst this
    have := hp.two_le
    nlinarith

theorem ptest_iff (n : ℕ) (hn : n < 28561) : ptest n = true ↔ n.Prime :=
  ⟨ptest_sound n, fun h => ptest_complete n h hn⟩


/-- If `L` is strictly increasing, below `B`, and lists exactly the `m < B` with `P m`, then the
`i`-th element of `P` is `L[i]`. -/
theorem nth_of_list (P : ℕ → Prop) (L : List ℕ) (B : ℕ) (hs : L.Pairwise (· < ·))
    (hB : ∀ x ∈ L, x < B) (hiff : ∀ m < B, P m ↔ m ∈ L) (i : ℕ) (hi : i < L.length) :
    Nat.nth P i = L[i] := by
  classical
  have hmem : L[i] ∈ L := List.getElem_mem hi
  have hx : P (L[i]) := (hiff _ (hB _ hmem)).2 hmem
  have hcount : Nat.count P (L[i]) = i := by
    rw [Nat.count_eq_card_filter_range]
    have hset : (Finset.range (L[i])).filter P = (L.take i).toFinset := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      constructor
      · rintro ⟨hm, hp⟩
        have hmL := (hiff m (lt_trans hm (hB _ hmem))).1 hp
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmL
        rw [List.mem_take_iff_getElem]
        refine ⟨j, by
          refine lt_min ?_ hj
          by_contra hc
          push Not at hc
          rcases Nat.eq_or_lt_of_le hc with h | h
          · subst h; omega
          · exact absurd hm (not_lt.2 (le_of_lt (List.pairwise_iff_getElem.1 hs _ _ hi hj h))), by
          simp⟩
      · intro hm
        rw [List.mem_take_iff_getElem] at hm
        obtain ⟨j, hj, rfl⟩ := hm
        have hjl : j < L.length := lt_of_lt_of_le hj (min_le_right _ _)
        have hji : j < i := lt_of_lt_of_le hj (min_le_left _ _)
        refine ⟨List.pairwise_iff_getElem.1 hs _ _ hjl hi hji, ?_⟩
        exact (hiff _ (hB _ (List.getElem_mem hjl))).2 (List.getElem_mem hjl)
    have hnd : L.Nodup := hs.imp ne_of_lt
    rw [hset, List.card_toFinset, List.Nodup.dedup (hnd.sublist (List.take_sublist _ _)), List.length_take]
    omega
  have h := Nat.nth_count hx
  rw [hcount] at h
  exact h


def L40 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
  79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173]

theorem L40_pt : ∀ m < 174, ptest m = L40.elem m := by decide +kernel

theorem nth_eq (i : ℕ) (hi : i < L40.length) : Nat.nth Nat.Prime i = L40[i] := by
  refine nth_of_list Nat.Prime L40 174 (by decide +kernel) (by decide +kernel) ?_ i hi
  intro m hm
  rw [← ptest_iff m (by omega), L40_pt m hm]
  simp

theorem prim_take : ∀ n, n ≤ 40 → OMA.S_oeis_a087200.primorial n = (L40.take n).prod
  | 0, _ => by simp [OMA.S_oeis_a087200.primorial]
  | n + 1, h => by
    have hl : n < L40.length := by simp [L40]; omega
    rw [OMA.S_oeis_a087200.primorial, Finset.prod_range_succ, ← OMA.S_oeis_a087200.primorial, prim_take n (by omega), nth_eq n hl,
      List.prod_take_succ L40 n hl]

/-- `powMod v f b e = b ^ e % v` when `e < 256 ^ f` (eight exponent bits per step). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % v
  | f + 1, b, e => (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero]
    rfl
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    unfold powMod
    rw [powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem zpow_one_iff (p a e : ℕ) (hp : 1 < p) :
    ((a : ZMod p) ^ e = 1) ↔ a ^ e % p = 1 := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]

/-- Lucas (Pratt) primality certificate with a full list `L` of prime factors of `p - 1`. -/
theorem lucas_cert (p a f : ℕ) (L : List ℕ) (hp : 1 < p) (hL : ∀ q ∈ L, q.Prime)
    (hfac : L.prod = p - 1) (hf : p - 1 < 256 ^ f) (ha : powMod p f a (p - 1) = 1)
    (hd : ∀ q ∈ L, powMod p f a ((p - 1) / q) ≠ 1) : p.Prime := by
  refine lucas_primality p (a : ZMod p) ?_ ?_
  · rw [zpow_one_iff p a _ hp, ← powMod_eq p f a _ hf, ha]
  · intro q hq hdvd
    rw [← hfac] at hdvd
    obtain ⟨b, hb, hqb⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    have hqb' : q = b := (Nat.prime_dvd_prime_iff_eq hq (hL b hb)).mp hqb
    subst hqb'
    rw [ne_eq, zpow_one_iff p a _ hp, ← powMod_eq p f a _
      (lt_of_le_of_lt (Nat.div_le_self _ _) hf)]
    exact hd q hb

/-- Fermat test to base 2 -/
theorem fermat2 (N : ℕ) (hp : N.Prime) (h2 : 2 < N) : 2 ^ (N - 1) % N = 1 := by
  have := Fact.mk hp
  rw [← zpow_one_iff N 2 _ (by omega)]
  have h0 : ((2 : ℕ) : ZMod N) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have := Nat.le_of_dvd (by norm_num) hd
    omega
  have := ZMod.pow_card_sub_one_eq_one h0
  exact_mod_cast this

/-- every `n! + m` with `2 ≤ m < v`, `m ≠ f` fails the base-2 Fermat test -/
def chk (F f v : ℕ) : Bool :=
  (List.range v).all (fun m => decide (m < 2) || m == f ||
    (decide (2 < F + m) && powMod (F + m) 30 2 (F + m - 1) != 1))

theorem comp_of_chk (F f v : ℕ) (hF : F + v < 256 ^ 30) (h : chk F f v = true) (m : ℕ)
    (hm : 2 ≤ m) (hmv : m < v) (hmf : m ≠ f) : ¬ (F + m).Prime := by
  simp only [chk, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  rcases h m hmv with (h | h) | ⟨h2, h⟩
  · omega
  · exact absurd h hmf
  · intro hp
    rw [powMod_eq _ _ _ _ (by omega)] at h
    exact h (fermat2 _ hp h2)

theorem sInf_eq_of (S : Set ℕ) (v : ℕ) (hv : v ∈ S) (hlt : ∀ m < v, m ∉ S) : sInf S = v := by
  apply le_antisymm (Nat.sInf_le hv)
  apply le_csInf ⟨v, hv⟩
  intro m hm
  by_contra h
  exact hlt m (by omega) hm

theorem key (n F f v : ℕ) (hF : OMA.S_oeis_a087200.primorial n = F) (hFv : F + v < 256 ^ 30) (hc : chk F f v = true)
    (hf1 : 1 < f) (hfv : f < v) (hpf : (F + f).Prime) (hpv : (F + v).Prime) : a n = v := by
  have hfirst : firstM n = f := by
    unfold firstM
    refine sInf_eq_of _ _ (show 1 < f ∧ (OMA.S_oeis_a087200.primorial n + f).Prime by rw [hF]; exact ⟨hf1, hpf⟩) ?_
    rintro m hm ⟨h1, h2⟩
    rw [hF] at h2
    exact comp_of_chk F f v hFv hc m h1 (by omega) (by omega) h2
  unfold a
  rw [hfirst]
  refine sInf_eq_of _ _ (show f < v ∧ (OMA.S_oeis_a087200.primorial n + v).Prime by rw [hF]; exact ⟨hfv, hpv⟩) ?_
  rintro m hm ⟨h1, h2⟩
  rw [hF] at h2
  exact comp_of_chk F f v hFv hc m (by omega) hm (by omega) h2

theorem pr_9699713 : Nat.Prime 9699713 := by
  refine lucas_cert 9699713 5 3 [2, 2, 2, 2, 2, 2, 2, 11, 83, 83] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1616621 : Nat.Prime 1616621 := by
  refine lucas_cert 1616621 2 3 [2, 2, 5, 80831] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_9699727 : Nat.Prime 9699727 := by
  refine lucas_cert 9699727 3 3 [2, 3, 1616621] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_1616621 | norm_num

theorem pr_223092907 : Nat.Prime 223092907 := by
  refine lucas_cert 223092907 2 4 [2, 3, 37, 263, 3821] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_223092917 : Nat.Prime 223092917 := by
  refine lucas_cert 223092917 2 4 [2, 2, 23, 109, 22247] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_6469693291 : Nat.Prime 6469693291 := by
  refine lucas_cert 6469693291 3 5 [2, 3, 3, 3, 5, 2677, 8951] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_6469693319 : Nat.Prime 6469693319 := by
  refine lucas_cert 6469693319 11 5 [2, 11, 41, 883, 8123] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_4885523 : Nat.Prime 4885523 := by
  refine lucas_cert 4885523 2 3 [2, 23, 106207] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_200560490197 : Nat.Prime 200560490197 := by
  refine lucas_cert 200560490197 2 5 [2, 2, 3, 11, 311, 4885523] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_4885523 | norm_num

theorem pr_98507117 : Nat.Prime 98507117 := by
  refine lucas_cert 98507117 2 4 [2, 2, 317, 77687] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_200560490213 : Nat.Prime 200560490213 := by
  refine lucas_cert 200560490213 2 5 [2, 2, 509, 98507117] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_98507117 | norm_num

theorem pr_319583899 : Nat.Prime 319583899 := by
  refine lucas_cert 319583899 2 4 [2, 3, 3, 31, 463, 1237] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_82452645943 : Nat.Prime 82452645943 := by
  refine lucas_cert 82452645943 3 5 [2, 3, 43, 319583899] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_319583899 | norm_num

theorem pr_7420738134871 : Nat.Prime 7420738134871 := by
  refine lucas_cert 7420738134871 3 6 [2, 3, 3, 5, 82452645943] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_82452645943 | norm_num

theorem pr_1735967 : Nat.Prime 1735967 := by
  refine lucas_cert 1735967 5 3 [2, 37, 23459] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_742073813491 : Nat.Prime 742073813491 := by
  refine lucas_cert 742073813491 2 5 [2, 3, 5, 14249, 1735967] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1735967 | norm_num

theorem pr_7420738134911 : Nat.Prime 7420738134911 := by
  refine lucas_cert 7420738134911 19 6 [2, 5, 742073813491] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_742073813491 | norm_num

theorem pr_135826010503 : Nat.Prime 135826010503 := by
  refine lucas_cert 135826010503 5 5 [2, 3, 7, 7, 13, 727, 48883] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_543304042013 : Nat.Prime 543304042013 := by
  refine lucas_cert 543304042013 2 5 [2, 2, 135826010503] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_135826010503 | norm_num

theorem pr_304250263527281 : Nat.Prime 304250263527281 := by
  refine lucas_cert 304250263527281 6 7 [2, 2, 2, 2, 5, 7, 543304042013] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_543304042013 | norm_num

theorem pr_31478081 : Nat.Prime 31478081 := by
  refine lucas_cert 31478081 3 4 [2, 2, 2, 2, 2, 2, 5, 98369] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_62956163 : Nat.Prime 62956163 := by
  refine lucas_cert 62956163 2 4 [2, 31478081] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact pr_31478081 | norm_num

theorem pr_304250263527317 : Nat.Prime 304250263527317 := by
  refine lucas_cert 304250263527317 2 7 [2, 2, 599, 2017, 62956163] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_62956163 | norm_num

theorem pr_13082761331670077 : Nat.Prime 13082761331670077 := by
  refine lucas_cert 13082761331670077 2 7 [2, 2, 23, 23, 2297, 34487, 78049] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_13082761331670097 : Nat.Prime 13082761331670097 := by
  refine lucas_cert 13082761331670097 10 7 [2, 2, 2, 2, 3, 3, 11, 3581, 29947, 77017] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_28616051 : Nat.Prime 28616051 := by
  refine lucas_cert 28616051 2 4 [2, 5, 5, 572321] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_171696307 : Nat.Prime 171696307 := by
  refine lucas_cert 171696307 2 4 [2, 3, 28616051] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_28616051 | norm_num

theorem pr_1727218490417111 : Nat.Prime 1727218490417111 := by
  refine lucas_cert 1727218490417111 23 7 [2, 5, 997, 1009, 171696307] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_171696307 | norm_num

theorem pr_614889782588491517 : Nat.Prime 614889782588491517 := by
  refine lucas_cert 614889782588491517 2 8 [2, 2, 89, 1727218490417111] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_1727218490417111 | norm_num

theorem pr_31242539 : Nat.Prime 31242539 := by
  refine lucas_cert 31242539 2 4 [2, 3673, 4253] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_27334961 : Nat.Prime 27334961 := by
  refine lucas_cert 27334961 3 4 [2, 2, 2, 2, 5, 341687] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_546699221 : Nat.Prime 546699221 := by
  refine lucas_cert 546699221 2 4 [2, 2, 5, 27334961] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_27334961 | norm_num

theorem pr_3280195327 : Nat.Prime 3280195327 := by
  refine lucas_cert 3280195327 6 4 [2, 3, 546699221] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_546699221 | norm_num

theorem pr_614889782588491519 : Nat.Prime 614889782588491519 := by
  refine lucas_cert 614889782588491519 3 8 [2, 3, 31242539, 3280195327] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_31242539 | exact pr_3280195327 | norm_num

theorem pr_6371318651 : Nat.Prime 6371318651 := by
  refine lucas_cert 6371318651 2 5 [2, 5, 5, 17, 89, 84221] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_32589158477190044789 : Nat.Prime 32589158477190044789 := by
  refine lucas_cert 32589158477190044789 2 9 [2, 2, 29, 61, 67, 10789, 6371318651] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_6371318651 | norm_num

theorem pr_109581697390651 : Nat.Prime 109581697390651 := by
  refine lucas_cert 109581697390651 2 6 [2, 3, 5, 5, 17, 53, 127, 907, 7039] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_5431526412865007467 : Nat.Prime 5431526412865007467 := by
  refine lucas_cert 5431526412865007467 2 8 [2, 3, 11, 751, 109581697390651] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_109581697390651 | norm_num

theorem pr_32589158477190044803 : Nat.Prime 32589158477190044803 := by
  refine lucas_cert 32589158477190044803 2 9 [2, 3, 5431526412865007467] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_5431526412865007467 | norm_num

theorem pr_1265200439 : Nat.Prime 1265200439 := by
  refine lucas_cert 1265200439 29 4 [2, 43, 43, 342131] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_16885865063 : Nat.Prime 16885865063 := by
  refine lucas_cert 16885865063 5 5 [2, 11, 811, 946411] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1922760350154212639131 : Nat.Prime 1922760350154212639131 := by
  refine lucas_cert 1922760350154212639131 2 9 [2, 3, 3, 5, 1265200439, 16885865063] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1265200439 | exact pr_16885865063 | norm_num

theorem pr_361012194373 : Nat.Prime 361012194373 := by
  refine lucas_cert 361012194373 2 5 [2, 2, 3, 23, 223, 1171, 5009] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1922760350154212639159 : Nat.Prime 1922760350154212639159 := by
  refine lucas_cert 1922760350154212639159 11 9 [2, 11, 7559, 32027, 361012194373] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_361012194373 | norm_num

theorem pr_33906754487 : Nat.Prime 33906754487 := by
  refine lucas_cert 33906754487 5 5 [2, 11, 59, 167, 156421] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2644726849987 : Nat.Prime 2644726849987 := by
  refine lucas_cert 2644726849987 2 6 [2, 3, 13, 33906754487] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_33906754487 | norm_num

theorem pr_101504616502501061 : Nat.Prime 101504616502501061 := by
  refine lucas_cert 101504616502501061 2 8 [2, 2, 5, 19, 101, 2644726849987] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2644726849987 | norm_num

theorem pr_117288381359406970983379 : Nat.Prime 117288381359406970983379 := by
  refine lucas_cert 117288381359406970983379 2 10 [2, 3, 192583, 101504616502501061] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_101504616502501061 | norm_num

theorem pr_9603119 : Nat.Prime 9603119 := by
  refine lucas_cert 9603119 11 3 [2, 7, 7, 29, 31, 109] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_15711923 : Nat.Prime 15711923 := by
  refine lucas_cert 15711923 2 3 [2, 1049, 7489] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_77367006173751300121 : Nat.Prime 77367006173751300121 := by
  refine lucas_cert 77367006173751300121 21 9 [2, 2, 2, 3, 5, 4273, 9603119, 15711923] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_9603119 | exact pr_15711923 | norm_num

theorem pr_117288381359406970983437 : Nat.Prime 117288381359406970983437 := by
  refine lucas_cert 117288381359406970983437 2 10 [2, 2, 379, 77367006173751300121] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_77367006173751300121 | norm_num

theorem pr_339176441 : Nat.Prime 339176441 := by
  refine lucas_cert 339176441 3 4 [2, 2, 2, 5, 47, 180413] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_15424873 : Nat.Prime 15424873 := by
  refine lucas_cert 15424873 10 3 [2, 2, 2, 3, 683, 941] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1635036539 : Nat.Prime 1635036539 := by
  refine lucas_cert 1635036539 2 4 [2, 53, 15424873] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_15424873 | norm_num

theorem pr_7858321551080267055879179 : Nat.Prime 7858321551080267055879179 := by
  refine lucas_cert 7858321551080267055879179 2 11 [2, 11, 644101, 339176441, 1635036539] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_339176441 | exact pr_1635036539 | norm_num

theorem pr_18625037 : Nat.Prime 18625037 := by
  refine lucas_cert 18625037 2 4 [2, 2, 1451, 3209] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_276647508580537 : Nat.Prime 276647508580537 := by
  refine lucas_cert 276647508580537 5 6 [2, 2, 2, 3, 3, 206299, 18625037] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_18625037 | norm_num

theorem pr_7858321551080267055879229 : Nat.Prime 7858321551080267055879229 := by
  refine lucas_cert 7858321551080267055879229 2 11 [2, 2, 3, 23, 823, 125053, 276647508580537] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_276647508580537 | norm_num

theorem pr_1160943613 : Nat.Prime 1160943613 := by
  refine lucas_cert 1160943613 2 4 [2, 2, 3, 3613, 26777] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1483488961 : Nat.Prime 1483488961 := by
  refine lucas_cert 1483488961 7 4 [2, 2, 2, 2, 2, 2, 3, 5, 23, 67187] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_175051697399 : Nat.Prime 175051697399 := by
  refine lucas_cert 175051697399 13 5 [2, 59, 1483488961] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_1483488961 | norm_num

theorem pr_350103394799 : Nat.Prime 350103394799 := by
  refine lucas_cert 350103394799 7 5 [2, 175051697399] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact pr_175051697399 | norm_num

theorem pr_557940830126698960967415493 : Nat.Prime 557940830126698960967415493 := by
  refine lucas_cert 557940830126698960967415493 2 12 [2, 2, 3, 3, 17, 2243, 1160943613, 350103394799] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1160943613 | exact pr_350103394799 | norm_num

theorem pr_2076803 : Nat.Prime 2076803 := by
  refine lucas_cert 2076803 2 3 [2, 7, 13, 11411] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_4153607 : Nat.Prime 4153607 := by
  refine lucas_cert 4153607 5 3 [2, 2076803] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact pr_2076803 | norm_num

theorem pr_7376765208733 : Nat.Prime 7376765208733 := by
  refine lucas_cert 7376765208733 2 6 [2, 2, 3, 3, 41, 313, 1931, 8269] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_196384243386889927 : Nat.Prime 196384243386889927 := by
  refine lucas_cert 196384243386889927 3 8 [2, 3, 3, 3, 17, 29, 7376765208733] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_7376765208733 | norm_num

theorem pr_1631405936042979418033379 : Nat.Prime 1631405936042979418033379 := by
  refine lucas_cert 1631405936042979418033379 2 11 [2, 4153607, 196384243386889927] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_4153607 | exact pr_196384243386889927 | norm_num

theorem pr_557940830126698960967415619 : Nat.Prime 557940830126698960967415619 := by
  refine lucas_cert 557940830126698960967415619 3 12 [2, 3, 3, 19, 1631405936042979418033379] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1631405936042979418033379 | norm_num

theorem pr_2444111 : Nat.Prime 2444111 := by
  refine lucas_cert 2444111 13 3 [2, 5, 244411] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_4888223 : Nat.Prime 4888223 := by
  refine lucas_cert 4888223 5 3 [2, 2444111] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact pr_2444111 | norm_num

theorem pr_645245437 : Nat.Prime 645245437 := by
  refine lucas_cert 645245437 2 4 [2, 2, 3, 11, 4888223] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_4888223 | norm_num

theorem pr_368119597 : Nat.Prime 368119597 := by
  refine lucas_cert 368119597 2 4 [2, 2, 3, 13, 109, 21649] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_13457716227127 : Nat.Prime 13457716227127 := by
  refine lucas_cert 13457716227127 3 6 [2, 3, 3, 3, 677, 368119597] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_368119597 | norm_num

theorem pr_40729680599249024150621323549 : Nat.Prime 40729680599249024150621323549 := by
  refine lucas_cert 40729680599249024150621323549 6 12 [2, 2, 3, 13, 107, 281, 645245437, 13457716227127] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_645245437 | exact pr_13457716227127 | norm_num

theorem pr_10090757 : Nat.Prime 10090757 := by
  refine lucas_cert 10090757 2 3 [2, 2, 13, 41, 4733] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_3054069421788131 : Nat.Prime 3054069421788131 := by
  refine lucas_cert 3054069421788131 2 7 [2, 5, 2333, 12973, 10090757] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_10090757 | norm_num

theorem pr_40729680599249024150621323633 : Nat.Prime 40729680599249024150621323633 := by
  refine lucas_cert 40729680599249024150621323633 5 12 [2, 2, 2, 2, 3, 4201, 6047, 10937, 3054069421788131] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_3054069421788131 | norm_num

theorem pr_69553163 : Nat.Prime 69553163 := by
  refine lucas_cert 69553163 2 4 [2, 7, 71, 167, 419] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_139106327 : Nat.Prime 139106327 := by
  refine lucas_cert 139106327 5 4 [2, 69553163] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact pr_69553163 | norm_num

theorem pr_834637963 : Nat.Prime 834637963 := by
  refine lucas_cert 834637963 2 4 [2, 3, 139106327] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_139106327 | norm_num

theorem pr_40616821831433 : Nat.Prime 40616821831433 := by
  refine lucas_cert 40616821831433 3 6 [2, 2, 2, 7, 11, 79, 834637963] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_834637963 | norm_num

theorem pr_261397030391404055173 : Nat.Prime 261397030391404055173 := by
  refine lucas_cert 261397030391404055173 5 9 [2, 2, 3, 3, 53, 3373, 40616821831433] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_40616821831433 | norm_num

theorem pr_26813706394505607565825704619 : Nat.Prime 26813706394505607565825704619 := by
  refine lucas_cert 26813706394505607565825704619 2 12 [2, 3, 257, 66523, 261397030391404055173] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_261397030391404055173 | norm_num

theorem pr_3217644767340672907899084554281 : Nat.Prime 3217644767340672907899084554281 := by
  refine lucas_cert 3217644767340672907899084554281 13 13 [2, 2, 2, 3, 5, 26813706394505607565825704619] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_26813706394505607565825704619 | norm_num

theorem pr_10726319 : Nat.Prime 10726319 := by
  refine lucas_cert 10726319 7 3 [2, 59, 90901] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_7201813 : Nat.Prime 7201813 := by
  refine lucas_cert 7201813 2 3 [2, 2, 3, 17, 43, 821] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_77135053789141 : Nat.Prime 77135053789141 := by
  refine lucas_cert 77135053789141 2 6 [2, 2, 3, 5, 53, 24281, 998983] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_16665366994030047378991 : Nat.Prime 16665366994030047378991 := by
  refine lucas_cert 16665366994030047378991 22 10 [2, 3, 5, 7201813, 77135053789141] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_7201813 | exact pr_77135053789141 | norm_num

theorem pr_3217644767340672907899084554323 : Nat.Prime 3217644767340672907899084554323 := by
  refine lucas_cert 3217644767340672907899084554323 3 13 [2, 3, 3, 10726319, 16665366994030047378991] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_10726319 | exact pr_16665366994030047378991 | norm_num

theorem pr_1029473 : Nat.Prime 1029473 := by
  refine lucas_cert 1029473 3 3 [2, 2, 2, 2, 2, 53, 607] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_89823578197 : Nat.Prime 89823578197 := by
  refine lucas_cert 89823578197 2 5 [2, 2, 3, 11, 661, 1029473] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1029473 | norm_num

theorem pr_21448615567823 : Nat.Prime 21448615567823 := by
  refine lucas_cert 21448615567823 5 6 [2, 73, 83, 199, 607, 14653] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_59755842971954879 : Nat.Prime 59755842971954879 := by
  refine lucas_cert 59755842971954879 7 7 [2, 7, 199, 21448615567823] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_21448615567823 | norm_num

theorem pr_212372265922327639967 : Nat.Prime 212372265922327639967 := by
  refine lucas_cert 212372265922327639967 5 9 [2, 1777, 59755842971954879] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_59755842971954879 | norm_num

theorem pr_267064515689275851355624017992987 : Nat.Prime 267064515689275851355624017992987 := by
  refine lucas_cert 267064515689275851355624017992987 2 14 [2, 7, 89823578197, 212372265922327639967] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_89823578197 | exact pr_212372265922327639967 | norm_num

theorem pr_117364297067 : Nat.Prime 117364297067 := by
  refine lucas_cert 117364297067 2 5 [2, 59, 1033, 962839] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_25544009 : Nat.Prime 25544009 := by
  refine lucas_cert 25544009 3 4 [2, 2, 2, 7, 349, 1307] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_541073198639 : Nat.Prime 541073198639 := by
  refine lucas_cert 541073198639 7 5 [2, 7, 17, 89, 25544009] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_25544009 | norm_num

theorem pr_16232195959171 : Nat.Prime 16232195959171 := by
  refine lucas_cert 16232195959171 2 6 [2, 3, 5, 541073198639] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_541073198639 | norm_num

theorem pr_16981474124646333361 : Nat.Prime 16981474124646333361 := by
  refine lucas_cert 16981474124646333361 13 8 [2, 2, 2, 2, 3, 3, 5, 1453, 16232195959171] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_16232195959171 | norm_num

theorem pr_267064515689275851355624017993059 : Nat.Prime 267064515689275851355624017993059 := by
  refine lucas_cert 267064515689275851355624017993059 6 14 [2, 67, 117364297067, 16981474124646333361] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_117364297067 | exact pr_16981474124646333361 | norm_num

theorem pr_52408429 : Nat.Prime 52408429 := by
  refine lucas_cert 52408429 2 4 [2, 2, 3, 37, 118037] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1623628723 : Nat.Prime 1623628723 := by
  refine lucas_cert 1623628723 2 4 [2, 3, 4507, 60041] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_64510503454231 : Nat.Prime 64510503454231 := by
  refine lucas_cert 64510503454231 7 6 [2, 3, 5, 23, 185813, 503159] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_23768741896345550770650537601358411 : Nat.Prime 23768741896345550770650537601358411 := by
  refine lucas_cert 23768741896345550770650537601358411 2 15 [2, 5, 433, 52408429, 1623628723, 64510503454231] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_52408429 | exact pr_1623628723 | exact pr_64510503454231 | norm_num

theorem pr_2095459 : Nat.Prime 2095459 := by
  refine lucas_cert 2095459 2 3 [2, 3, 37, 9439] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_4068331 : Nat.Prime 4068331 := by
  refine lucas_cert 4068331 3 3 [2, 3, 5, 7, 19373] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1733159 : Nat.Prime 1733159 := by
  refine lucas_cert 1733159 7 3 [2, 7, 43, 2879] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1220143937 : Nat.Prime 1220143937 := by
  refine lucas_cert 1220143937 3 4 [2, 2, 2, 2, 2, 2, 11, 1733159] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1733159 | norm_num

theorem pr_18316973298395252431 : Nat.Prime 18316973298395252431 := by
  refine lucas_cert 18316973298395252431 6 8 [2, 3, 3, 5, 41, 4068331, 1220143937] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_4068331 | exact pr_1220143937 | norm_num

theorem pr_101575820069852781071156143595549 : Nat.Prime 101575820069852781071156143595549 := by
  refine lucas_cert 101575820069852781071156143595549 2 14 [2, 2, 661603, 2095459, 18316973298395252431] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2095459 | exact pr_18316973298395252431 | norm_num

theorem pr_23768741896345550770650537601358467 : Nat.Prime 23768741896345550770650537601358467 := by
  refine lucas_cert 23768741896345550770650537601358467 2 15 [2, 3, 3, 13, 101575820069852781071156143595549] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_101575820069852781071156143595549 | norm_num

theorem pr_1858033 : Nat.Prime 1858033 := by
  refine lucas_cert 1858033 20 3 [2, 2, 2, 2, 3, 3, 3, 11, 17, 23] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_5310162397 : Nat.Prime 5310162397 := by
  refine lucas_cert 5310162397 5 5 [2, 2, 3, 3, 7, 11, 41, 46723] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_455856201132863 : Nat.Prime 455856201132863 := by
  refine lucas_cert 455856201132863 5 7 [2, 42923, 5310162397] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_5310162397 | norm_num

theorem pr_5731024160642353637 : Nat.Prime 5731024160642353637 := by
  refine lucas_cert 5731024160642353637 2 8 [2, 2, 7, 449, 455856201132863] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_455856201132863 | norm_num

theorem pr_2416635343963025112235613 : Nat.Prime 2416635343963025112235613 := by
  refine lucas_cert 2416635343963025112235613 2 11 [2, 2, 271, 389, 5731024160642353637] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_5731024160642353637 | norm_num

theorem pr_2305567963945518424753102147331756173 : Nat.Prime 2305567963945518424753102147331756173 := by
  refine lucas_cert 2305567963945518424753102147331756173 2 16 [2, 2, 3, 3, 17, 839, 1858033, 2416635343963025112235613] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1858033 | exact pr_2416635343963025112235613 | norm_num

theorem pr_14416889 : Nat.Prime 14416889 := by
  refine lucas_cert 14416889 3 3 [2, 2, 2, 1279, 1409] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_547841783 : Nat.Prime 547841783 := by
  refine lucas_cert 547841783 5 4 [2, 19, 14416889] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_14416889 | norm_num

theorem pr_5395669 : Nat.Prime 5395669 := by
  refine lucas_cert 5395669 2 3 [2, 2, 3, 59, 7621] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_3874090343 : Nat.Prime 3874090343 := by
  refine lucas_cert 3874090343 5 4 [2, 359, 5395669] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_5395669 | norm_num

theorem pr_333171769499 : Nat.Prime 333171769499 := by
  refine lucas_cert 333171769499 2 5 [2, 43, 3874090343] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_3874090343 | norm_num

theorem pr_126605272409621 : Nat.Prime 126605272409621 := by
  refine lucas_cert 126605272409621 3 6 [2, 2, 5, 19, 333171769499] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_333171769499 | norm_num

theorem pr_50036332614212652185557 : Nat.Prime 50036332614212652185557 := by
  refine lucas_cert 50036332614212652185557 2 10 [2, 2, 3, 3, 13, 41, 43, 479, 126605272409621] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_126605272409621 | norm_num

theorem pr_300217995685275913113343 : Nat.Prime 300217995685275913113343 := by
  refine lucas_cert 300217995685275913113343 3 10 [2, 3, 50036332614212652185557] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_50036332614212652185557 | norm_num

theorem pr_2305567963945518424753102147331756243 : Nat.Prime 2305567963945518424753102147331756243 := by
  refine lucas_cert 2305567963945518424753102147331756243 2 16 [2, 43, 163, 547841783, 300217995685275913113343] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_547841783 | exact pr_300217995685275913113343 | norm_num

theorem pr_1317989 : Nat.Prime 1317989 := by
  refine lucas_cert 1317989 3 3 [2, 2, 7, 103, 457] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_4858081 : Nat.Prime 4858081 := by
  refine lucas_cert 4858081 13 3 [2, 2, 2, 2, 2, 3, 5, 29, 349] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_29148487 : Nat.Prime 29148487 := by
  refine lucas_cert 29148487 5 4 [2, 3, 4858081] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_4858081 | norm_num

theorem pr_1569352383091963 : Nat.Prime 1569352383091963 := by
  refine lucas_cert 1569352383091963 2 7 [2, 3, 3, 7, 7, 61043, 29148487] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_29148487 | norm_num

theorem pr_99682835956232008902942269 : Nat.Prime 99682835956232008902942269 := by
  refine lucas_cert 99682835956232008902942269 2 11 [2, 2, 7, 7, 103, 1747, 1801, 1569352383091963] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1569352383091963 | norm_num

theorem pr_232862364358497360900063316880507363303 : Nat.Prime 232862364358497360900063316880507363303 := by
  refine lucas_cert 232862364358497360900063316880507363303 5 16 [2, 29, 30559, 1317989, 99682835956232008902942269] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1317989 | exact pr_99682835956232008902942269 | norm_num

theorem pr_7491343 : Nat.Prime 7491343 := by
  refine lucas_cert 7491343 3 3 [2, 3, 313, 3989] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_5552857 : Nat.Prime 5552857 := by
  refine lucas_cert 5552857 11 3 [2, 2, 2, 3, 3, 233, 331] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_113933519927 : Nat.Prime 113933519927 := by
  refine lucas_cert 113933519927 5 5 [2, 10259, 5552857] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_5552857 | norm_num

theorem pr_87557910063899501 : Nat.Prime 87557910063899501 := by
  refine lucas_cert 87557910063899501 10 8 [2, 2, 5, 5, 5, 29, 53, 113933519927] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_113933519927 | norm_num

theorem pr_45712588821043870658456057 : Nat.Prime 45712588821043870658456057 := by
  refine lucas_cert 45712588821043870658456057 3 11 [2, 2, 2, 13, 419, 11981, 87557910063899501] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_87557910063899501 | norm_num

theorem pr_232862364358497360900063316880507363593 : Nat.Prime 232862364358497360900063316880507363593 := by
  refine lucas_cert 232862364358497360900063316880507363593 5 16 [2, 2, 2, 3, 29, 977, 7491343, 45712588821043870658456057] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_7491343 | exact pr_45712588821043870658456057 | norm_num

theorem pr_14657431 : Nat.Prime 14657431 := by
  refine lucas_cert 14657431 3 3 [2, 3, 5, 311, 1571] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_370274081 : Nat.Prime 370274081 := by
  refine lucas_cert 370274081 6 4 [2, 2, 2, 2, 2, 5, 11, 101, 2083] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_32433298565759529467 : Nat.Prime 32433298565759529467 := by
  refine lucas_cert 32433298565759529467 5 9 [2, 7, 199, 1987, 15823, 370274081] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_370274081 | norm_num

theorem pr_3155631092239667886081817960727 : Nat.Prime 3155631092239667886081817960727 := by
  refine lucas_cert 3155631092239667886081817960727 5 13 [2, 3319, 14657431, 32433298565759529467] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_14657431 | exact pr_32433298565759529467 | norm_num

theorem pr_23984823528925228172706521638692258396433 : Nat.Prime 23984823528925228172706521638692258396433 := by
  refine lucas_cert 23984823528925228172706521638692258396433 5 17 [2, 2, 2, 2, 3, 3, 37, 1039, 1373, 3155631092239667886081817960727] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_3155631092239667886081817960727 | norm_num

theorem pr_17227657 : Nat.Prime 17227657 := by
  refine lucas_cert 17227657 5 4 [2, 2, 2, 3, 3, 239273] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_68910629 : Nat.Prime 68910629 := by
  refine lucas_cert 68910629 2 4 [2, 2, 17227657] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_17227657 | norm_num

theorem pr_93581339 : Nat.Prime 93581339 := by
  refine lucas_cert 93581339 2 4 [2, 83, 563743] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_134309060708869 : Nat.Prime 134309060708869 := by
  refine lucas_cert 134309060708869 2 6 [2, 2, 3, 3, 3, 97, 137, 93581339] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_93581339 | norm_num

theorem pr_6306511 : Nat.Prime 6306511 := by
  refine lucas_cert 6306511 3 3 [2, 3, 5, 7, 59, 509] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_44680395418337849 : Nat.Prime 44680395418337849 := by
  refine lucas_cert 44680395418337849 3 7 [2, 2, 2, 13, 29, 1187, 1979, 6306511] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_6306511 | norm_num

theorem pr_23984823528925228172706521638692258396443 : Nat.Prime 23984823528925228172706521638692258396443 := by
  refine lucas_cert 23984823528925228172706521638692258396443 2 17 [2, 29, 68910629, 134309060708869, 44680395418337849] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_68910629 | exact pr_134309060708869 | exact pr_44680395418337849 | norm_num

theorem pr_501225523 : Nat.Prime 501225523 := by
  refine lucas_cert 501225523 2 4 [2, 3, 7, 23, 518867] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2004902093 : Nat.Prime 2004902093 := by
  refine lucas_cert 2004902093 2 4 [2, 2, 501225523] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_501225523 | norm_num

theorem pr_163960837 : Nat.Prime 163960837 := by
  refine lucas_cert 163960837 5 4 [2, 2, 3, 13, 23, 45697] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1718863 : Nat.Prime 1718863 := by
  refine lucas_cert 1718863 3 3 [2, 3, 286477] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_20069444389 : Nat.Prime 20069444389 := by
  refine lucas_cert 20069444389 2 5 [2, 2, 3, 7, 139, 1718863] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1718863 | norm_num

theorem pr_382267147368358876866677063 : Nat.Prime 382267147368358876866677063 := by
  refine lucas_cert 382267147368358876866677063 5 12 [2, 97, 281, 2131, 163960837, 20069444389] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_163960837 | exact pr_20069444389 | norm_num

theorem pr_15238697562692258267413214439433 : Nat.Prime 15238697562692258267413214439433 := by
  refine lucas_cert 15238697562692258267413214439433 10 13 [2, 2, 2, 3, 11, 151, 382267147368358876866677063] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_382267147368358876866677063 | norm_num

theorem pr_2566376117594999414479597815340071648394597 : Nat.Prime 2566376117594999414479597815340071648394597 := by
  refine lucas_cert 2566376117594999414479597815340071648394597 5 18 [2, 2, 3, 7, 2004902093, 15238697562692258267413214439433] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2004902093 | exact pr_15238697562692258267413214439433 | norm_num

theorem pr_2654581 : Nat.Prime 2654581 := by
  refine lucas_cert 2654581 10 3 [2, 2, 3, 5, 151, 293] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1157397317 : Nat.Prime 1157397317 := by
  refine lucas_cert 1157397317 2 4 [2, 2, 109, 2654581] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2654581 | norm_num

theorem pr_5427229 : Nat.Prime 5427229 := by
  refine lucas_cert 5427229 7 3 [2, 2, 3, 452269] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_119399039 : Nat.Prime 119399039 := by
  refine lucas_cert 119399039 7 4 [2, 11, 5427229] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_5427229 | norm_num

theorem pr_28124004463 : Nat.Prime 28124004463 := by
  refine lucas_cert 28124004463 3 5 [2, 3, 16451, 284927] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_49779487899511 : Nat.Prime 49779487899511 := by
  refine lucas_cert 49779487899511 3 6 [2, 3, 5, 59, 28124004463] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_28124004463 | norm_num

theorem pr_728917914815002245867917095709 : Nat.Prime 728917914815002245867917095709 := by
  refine lucas_cert 728917914815002245867917095709 2 13 [2, 2, 79, 97, 4001, 119399039, 49779487899511] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_119399039 | exact pr_49779487899511 | norm_num

theorem pr_2566376117594999414479597815340071648394627 : Nat.Prime 2566376117594999414479597815340071648394627 := by
  refine lucas_cert 2566376117594999414479597815340071648394627 2 18 [2, 3, 3, 13, 13, 1157397317, 728917914815002245867917095709] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1157397317 | exact pr_728917914815002245867917095709 | norm_num

theorem pr_33576929 : Nat.Prime 33576929 := by
  refine lucas_cert 33576929 15 4 [2, 2, 2, 2, 2, 7, 11, 13627] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_113225098050191 : Nat.Prime 113225098050191 := by
  refine lucas_cert 113225098050191 7 6 [2, 5, 7, 67, 719, 33576929] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_33576929 | norm_num

theorem pr_10416709020617573 : Nat.Prime 10416709020617573 := by
  refine lucas_cert 10416709020617573 2 7 [2, 2, 23, 113225098050191] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_113225098050191 | norm_num

theorem pr_50094744649 : Nat.Prime 50094744649 := by
  refine lucas_cert 50094744649 7 5 [2, 2, 2, 3, 13, 23, 307, 22739] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_711388911358374445901 : Nat.Prime 711388911358374445901 := by
  refine lucas_cert 711388911358374445901 3 9 [2, 2, 5, 5, 11, 191, 257, 263, 50094744649] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_50094744649 | norm_num

theorem pr_279734996817854936178276161872067809674997453 : Nat.Prime 279734996817854936178276161872067809674997453 := by
  refine lucas_cert 279734996817854936178276161872067809674997453 2 19 [2, 2, 3, 37, 85021, 10416709020617573, 711388911358374445901] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_10416709020617573 | exact pr_711388911358374445901 | norm_num

theorem pr_27598267 : Nat.Prime 27598267 := by
  refine lucas_cert 27598267 3 4 [2, 3, 3, 3, 53, 9643] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_26258867905957 : Nat.Prime 26258867905957 := by
  refine lucas_cert 26258867905957 2 6 [2, 2, 3, 7, 47, 241, 27598267] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_27598267 | norm_num

theorem pr_2993510941279099 : Nat.Prime 2993510941279099 := by
  refine lucas_cert 2993510941279099 2 7 [2, 3, 19, 26258867905957] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_26258867905957 | norm_num

theorem pr_143688525181396753 : Nat.Prime 143688525181396753 := by
  refine lucas_cert 143688525181396753 5 8 [2, 2, 2, 2, 3, 2993510941279099] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2993510941279099 | norm_num

theorem pr_1610251 : Nat.Prime 1610251 := by
  refine lucas_cert 1610251 2 3 [2, 3, 5, 5, 5, 19, 113] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_7072151 : Nat.Prime 7072151 := by
  refine lucas_cert 7072151 7 3 [2, 5, 5, 141443] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1396673 : Nat.Prime 1396673 := by
  refine lucas_cert 1396673 3 3 [2, 2, 2, 2, 2, 2, 139, 157] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_8380039 : Nat.Prime 8380039 := by
  refine lucas_cert 8380039 3 3 [2, 3, 1396673] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_1396673 | norm_num

theorem pr_281331668183640098697773 : Nat.Prime 281331668183640098697773 := by
  refine lucas_cert 281331668183640098697773 2 10 [2, 2, 11, 67, 1610251, 7072151, 8380039] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1610251 | exact pr_7072151 | exact pr_8380039 | norm_num

theorem pr_279734996817854936178276161872067809674997481 : Nat.Prime 279734996817854936178276161872067809674997481 := by
  refine lucas_cert 279734996817854936178276161872067809674997481 3 19 [2, 2, 2, 5, 173, 143688525181396753, 281331668183640098697773] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_143688525181396753 | exact pr_281331668183640098697773 | norm_num

theorem pr_5206823 : Nat.Prime 5206823 := by
  refine lucas_cert 5206823 5 3 [2, 31, 137, 613] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1218396583 : Nat.Prime 1218396583 := by
  refine lucas_cert 1218396583 3 4 [2, 3, 3, 13, 5206823] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_5206823 | norm_num

theorem pr_10997489 : Nat.Prime 10997489 := by
  refine lucas_cert 10997489 3 3 [2, 2, 2, 2, 687343] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_3893111107 : Nat.Prime 3893111107 := by
  refine lucas_cert 3893111107 3 4 [2, 3, 59, 10997489] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_10997489 | norm_num

theorem pr_37399471903 : Nat.Prime 37399471903 := by
  refine lucas_cert 37399471903 3 5 [2, 3, 3, 3, 13, 19, 97, 137, 211] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_49139633 : Nat.Prime 49139633 := by
  refine lucas_cert 49139633 3 4 [2, 2, 2, 2, 113, 27179] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_56707136483 : Nat.Prime 56707136483 := by
  refine lucas_cert 56707136483 2 5 [2, 577, 49139633] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_49139633 | norm_num

theorem pr_31610054640417607788145206291543662493274687181 : Nat.Prime 31610054640417607788145206291543662493274687181 := by
  refine lucas_cert 31610054640417607788145206291543662493274687181 10 20 [2, 2, 5, 19, 8269, 1218396583, 3893111107, 37399471903, 56707136483] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1218396583 | exact pr_3893111107 | exact pr_37399471903 | exact pr_56707136483 | norm_num

theorem pr_6852169 : Nat.Prime 6852169 := by
  refine lucas_cert 6852169 31 3 [2, 2, 2, 3, 3, 3, 31723] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_15570052200629 : Nat.Prime 15570052200629 := by
  refine lucas_cert 15570052200629 2 6 [2, 2, 19, 71, 38737, 74489] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1686631 : Nat.Prime 1686631 := by
  refine lucas_cert 1686631 3 3 [2, 3, 5, 11, 19, 269] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_17718509629 : Nat.Prime 17718509629 := by
  refine lucas_cert 17718509629 2 5 [2, 2, 3, 3, 79, 149, 41813] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_50993870712263 : Nat.Prime 50993870712263 := by
  refine lucas_cert 50993870712263 5 6 [2, 1439, 17718509629] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_17718509629 | norm_num

theorem pr_713914189971683 : Nat.Prime 713914189971683 := by
  refine lucas_cert 713914189971683 5 7 [2, 7, 50993870712263] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_50993870712263 | norm_num

theorem pr_36123294124383890099191 : Nat.Prime 36123294124383890099191 := by
  refine lucas_cert 36123294124383890099191 3 10 [2, 3, 5, 1686631, 713914189971683] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1686631 | exact pr_713914189971683 | norm_num

theorem pr_31610054640417607788145206291543662493274687183 : Nat.Prime 31610054640417607788145206291543662493274687183 := by
  refine lucas_cert 31610054640417607788145206291543662493274687183 3 20 [2, 3, 1367, 6852169, 15570052200629, 36123294124383890099191] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_6852169 | exact pr_15570052200629 | exact pr_36123294124383890099191 | norm_num

theorem pr_305040313 : Nat.Prime 305040313 := by
  refine lucas_cert 305040313 5 4 [2, 2, 2, 3, 3, 131, 32341] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1928464858787 : Nat.Prime 1928464858787 := by
  refine lucas_cert 1928464858787 2 6 [2, 29, 109, 305040313] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_305040313 | norm_num

theorem pr_4551121665511 : Nat.Prime 4551121665511 := by
  refine lucas_cert 4551121665511 6 6 [2, 3, 5, 7, 7, 14479, 213827] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_8620318765627 : Nat.Prime 8620318765627 := by
  refine lucas_cert 8620318765627 2 6 [2, 3, 1123, 21323, 59999] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_4014476939333036189094441199026045136645885247893 : Nat.Prime 4014476939333036189094441199026045136645885247893 := by
  refine lucas_cert 4014476939333036189094441199026045136645885247893 2 21 [2, 2, 3, 4663, 948263, 1928464858787, 4551121665511, 8620318765627] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1928464858787 | exact pr_4551121665511 | exact pr_8620318765627 | norm_num

theorem pr_78857083 : Nat.Prime 78857083 := by
  refine lucas_cert 78857083 3 4 [2, 3, 3, 73, 60013] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2124601 : Nat.Prime 2124601 := by
  refine lucas_cert 2124601 7 3 [2, 2, 2, 3, 5, 5, 3541] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_4635613 : Nat.Prime 4635613 := by
  refine lucas_cert 4635613 5 3 [2, 2, 3, 3, 128767] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_111254713 : Nat.Prime 111254713 := by
  refine lucas_cert 111254713 7 4 [2, 2, 2, 3, 4635613] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_4635613 | norm_num

theorem pr_68977788616647039281 : Nat.Prime 68977788616647039281 := by
  refine lucas_cert 68977788616647039281 3 9 [2, 2, 2, 2, 5, 17, 5101, 89371, 111254713] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_111254713 | norm_num

theorem pr_4396508360181507489103556431 : Nat.Prime 4396508360181507489103556431 := by
  refine lucas_cert 4396508360181507489103556431 3 12 [2, 3, 5, 2124601, 68977788616647039281] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2124601 | exact pr_68977788616647039281 | norm_num

theorem pr_15818637079933063945794596038739 : Nat.Prime 15818637079933063945794596038739 := by
  refine lucas_cert 15818637079933063945794596038739 2 13 [2, 7, 257, 4396508360181507489103556431] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_4396508360181507489103556431 | norm_num

theorem pr_11276620616104034239029329210747317799567093393 : Nat.Prime 11276620616104034239029329210747317799567093393 := by
  refine lucas_cert 11276620616104034239029329210747317799567093393 3 20 [2, 2, 2, 2, 251, 2251, 78857083, 15818637079933063945794596038739] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_78857083 | exact pr_15818637079933063945794596038739 | norm_num

theorem pr_4014476939333036189094441199026045136645885247909 : Nat.Prime 4014476939333036189094441199026045136645885247909 := by
  refine lucas_cert 4014476939333036189094441199026045136645885247909 2 21 [2, 2, 89, 11276620616104034239029329210747317799567093393] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_11276620616104034239029329210747317799567093393 | norm_num

theorem pr_56410933 : Nat.Prime 56410933 := by
  refine lucas_cert 56410933 2 4 [2, 2, 3, 97, 48463] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1827803 : Nat.Prime 1827803 := by
  refine lucas_cert 1827803 2 3 [2, 709, 1289] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_91390151 : Nat.Prime 91390151 := by
  refine lucas_cert 91390151 13 4 [2, 5, 5, 1827803] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_1827803 | norm_num

theorem pr_10187077681403664809 : Nat.Prime 10187077681403664809 := by
  refine lucas_cert 10187077681403664809 3 8 [2, 2, 2, 13, 19, 56410933, 91390151] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_56410933 | exact pr_91390151 | norm_num

theorem pr_7469699 : Nat.Prime 7469699 := by
  refine lucas_cert 7469699 2 3 [2, 17, 19, 31, 373] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_283848563 : Nat.Prime 283848563 := by
  refine lucas_cert 283848563 2 4 [2, 19, 7469699] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_7469699 | norm_num

theorem pr_342321366979 : Nat.Prime 342321366979 := by
  refine lucas_cert 342321366979 2 5 [2, 3, 3, 67, 283848563] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_283848563 | norm_num

theorem pr_11876983 : Nat.Prime 11876983 := by
  refine lucas_cert 11876983 3 3 [2, 3, 13, 13, 13, 17, 53] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_31677528930689 : Nat.Prime 31677528930689 := by
  refine lucas_cert 31677528930689 3 6 [2, 2, 2, 2, 2, 2, 2, 67, 311, 11876983] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_11876983 | norm_num

theorem pr_44095120271519089 : Nat.Prime 44095120271519089 := by
  refine lucas_cert 44095120271519089 7 7 [2, 2, 2, 2, 3, 29, 31677528930689] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_31677528930689 | norm_num

theorem pr_150947018484498281873727621311 : Nat.Prime 150947018484498281873727621311 := by
  refine lucas_cert 150947018484498281873727621311 7 13 [2, 5, 342321366979, 44095120271519089] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_342321366979 | exact pr_44095120271519089 | norm_num

theorem pr_525896479052627740771371797072411912900610967452859 : Nat.Prime 525896479052627740771371797072411912900610967452859 := by
  refine lucas_cert 525896479052627740771371797072411912900610967452859 2 22 [2, 3, 3, 19, 10187077681403664809, 150947018484498281873727621311] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_10187077681403664809 | exact pr_150947018484498281873727621311 | norm_num

theorem pr_1061302159403 : Nat.Prime 1061302159403 := by
  refine lucas_cert 1061302159403 2 5 [2, 37, 41, 181, 811, 2383] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_44574690694927 : Nat.Prime 44574690694927 := by
  refine lucas_cert 44574690694927 5 6 [2, 3, 7, 1061302159403] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_1061302159403 | norm_num

theorem pr_2771863 : Nat.Prime 2771863 := by
  refine lucas_cert 2771863 5 3 [2, 3, 461977] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_16631179 : Nat.Prime 16631179 := by
  refine lucas_cert 16631179 2 3 [2, 3, 2771863] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_2771863 | norm_num

theorem pr_17455719592463 : Nat.Prime 17455719592463 := by
  refine lucas_cert 17455719592463 5 6 [2, 524789, 16631179] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_16631179 | norm_num

theorem pr_6071322951849489220883 : Nat.Prime 6071322951849489220883 := by
  refine lucas_cert 6071322951849489220883 2 10 [2, 331, 525397, 17455719592463] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_17455719592463 | norm_num

theorem pr_174210674349474184392779661427 : Nat.Prime 174210674349474184392779661427 := by
  refine lucas_cert 174210674349474184392779661427 2 13 [2, 3, 7, 271, 2521, 6071322951849489220883] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_6071322951849489220883 | norm_num

theorem pr_131474119763156935192842949268102978225152741863253 : Nat.Prime 131474119763156935192842949268102978225152741863253 := by
  refine lucas_cert 131474119763156935192842949268102978225152741863253 5 21 [2, 2, 3, 7, 201557, 44574690694927, 174210674349474184392779661427] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_44574690694927 | exact pr_174210674349474184392779661427 | norm_num

theorem pr_525896479052627740771371797072411912900610967453013 : Nat.Prime 525896479052627740771371797072411912900610967453013 := by
  refine lucas_cert 525896479052627740771371797072411912900610967453013 2 22 [2, 2, 131474119763156935192842949268102978225152741863253] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_131474119763156935192842949268102978225152741863253 | norm_num

theorem pr_225606187 : Nat.Prime 225606187 := by
  refine lucas_cert 225606187 3 4 [2, 3, 3, 13, 173, 5573] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_480084225160965599 : Nat.Prime 480084225160965599 := by
  refine lucas_cert 480084225160965599 11 8 [2, 97, 179, 233, 263, 225606187] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_225606187 | norm_num

theorem pr_960168450321931199 : Nat.Prime 960168450321931199 := by
  refine lucas_cert 960168450321931199 13 8 [2, 480084225160965599] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact pr_480084225160965599 | norm_num

theorem pr_1191373 : Nat.Prime 1191373 := by
  refine lucas_cert 1191373 6 3 [2, 2, 3, 7, 13, 1091] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_469400963 : Nat.Prime 469400963 := by
  refine lucas_cert 469400963 2 4 [2, 197, 1191373] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_1191373 | norm_num

theorem pr_227005964161 : Nat.Prime 227005964161 := by
  refine lucas_cert 227005964161 13 5 [2, 2, 2, 2, 2, 2, 2, 3, 5, 6547, 18059] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_96114250001893032112787 : Nat.Prime 96114250001893032112787 := by
  refine lucas_cert 96114250001893032112787 2 10 [2, 11, 41, 469400963, 227005964161] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_469400963 | exact pr_227005964161 | norm_num

theorem pr_2536938579444956676920291313418358458672941371 : Nat.Prime 2536938579444956676920291313418358458672941371 := by
  refine lucas_cert 2536938579444956676920291313418358458672941371 2 19 [2, 5, 2749, 960168450321931199, 96114250001893032112787] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_960168450321931199 | exact pr_96114250001893032112787 | norm_num

theorem pr_72047817630210000485677936198920432067383702541010953 : Nat.Prime 72047817630210000485677936198920432067383702541010953 := by
  refine lucas_cert 72047817630210000485677936198920432067383702541010953 5 22 [2, 2, 2, 3, 107, 11059, 2536938579444956676920291313418358458672941371] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2536938579444956676920291313418358458672941371 | norm_num

theorem pr_2845561 : Nat.Prime 2845561 := by
  refine lucas_cert 2845561 7 3 [2, 2, 2, 3, 5, 23, 1031] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_3187028321 : Nat.Prime 3187028321 := by
  refine lucas_cert 3187028321 15 4 [2, 2, 2, 2, 2, 5, 7, 2845561] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2845561 | norm_num

theorem pr_1204696705339 : Nat.Prime 1204696705339 := by
  refine lucas_cert 1204696705339 2 6 [2, 3, 3, 3, 7, 3187028321] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_3187028321 | norm_num

theorem pr_3007853 : Nat.Prime 3007853 := by
  refine lucas_cert 3007853 2 3 [2, 2, 19, 19, 2083] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_10654799 : Nat.Prime 10654799 := by
  refine lucas_cert 10654799 7 3 [2, 7, 11, 43, 1609] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1900470809 : Nat.Prime 1900470809 := by
  refine lucas_cert 1900470809 3 4 [2, 2, 2, 109, 373, 5843] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1178291901581 : Nat.Prime 1178291901581 := by
  refine lucas_cert 1178291901581 2 6 [2, 2, 5, 31, 1900470809] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1900470809 | norm_num

theorem pr_2356583803163 : Nat.Prime 2356583803163 := by
  refine lucas_cert 2356583803163 2 6 [2, 1178291901581] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact pr_1178291901581 | norm_num

theorem pr_2416766740794710106159941153 : Nat.Prime 2416766740794710106159941153 := by
  refine lucas_cert 2416766740794710106159941153 3 12 [2, 2, 2, 2, 2, 3007853, 10654799, 2356583803163] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_3007853 | exact pr_10654799 | exact pr_2356583803163 | norm_num

theorem pr_23291767441666082171603904288009767326937 : Nat.Prime 23291767441666082171603904288009767326937 := by
  refine lucas_cert 23291767441666082171603904288009767326937 3 17 [2, 2, 2, 1204696705339, 2416766740794710106159941153] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1204696705339 | exact pr_2416766740794710106159941153 | norm_num

theorem pr_72047817630210000485677936198920432067383702541010957 : Nat.Prime 72047817630210000485677936198920432067383702541010957 := by
  refine lucas_cert 72047817630210000485677936198920432067383702541010957 2 22 [2, 2, 17, 17, 19, 2671, 52727, 23291767441666082171603904288009767326937] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_23291767441666082171603904288009767326937 | norm_num

theorem pr_4092593 : Nat.Prime 4092593 := by
  refine lucas_cert 4092593 3 3 [2, 2, 2, 2, 7, 36541] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_16030717 : Nat.Prime 16030717 := by
  refine lucas_cert 16030717 2 3 [2, 2, 3, 13, 102761] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_96184303 : Nat.Prime 96184303 := by
  refine lucas_cert 96184303 6 4 [2, 3, 16030717] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_16030717 | norm_num

theorem pr_1154211637 : Nat.Prime 1154211637 := by
  refine lucas_cert 1154211637 6 4 [2, 2, 3, 96184303] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_96184303 | norm_num

theorem pr_2019870364751 : Nat.Prime 2019870364751 := by
  refine lucas_cert 2019870364751 7 6 [2, 5, 5, 5, 7, 1154211637] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1154211637 | norm_num

theorem pr_67579933 : Nat.Prime 67579933 := by
  refine lucas_cert 67579933 14 4 [2, 2, 3, 7, 804523] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_675799331 : Nat.Prime 675799331 := by
  refine lucas_cert 675799331 2 4 [2, 5, 67579933] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_67579933 | norm_num

theorem pr_32003707274287421 : Nat.Prime 32003707274287421 := by
  refine lucas_cert 32003707274287421 2 7 [2, 2, 5, 7, 338263, 675799331] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_675799331 | norm_num

theorem pr_2220546437755582554122932639 : Nat.Prime 2220546437755582554122932639 := by
  refine lucas_cert 2220546437755582554122932639 3 12 [2, 3, 3, 59, 7901, 8269, 32003707274287421] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_32003707274287421 | norm_num

theorem pr_10014646650599190067509233131649940057366334653200433329 : Nat.Prime 10014646650599190067509233131649940057366334653200433329 := by
  refine lucas_cert 10014646650599190067509233131649940057366334653200433329 6 23 [2, 2, 2, 2, 7, 17, 286541, 4092593, 2019870364751, 2220546437755582554122932639] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_4092593 | exact pr_2019870364751 | exact pr_2220546437755582554122932639 | norm_num

theorem pr_1738703 : Nat.Prime 1738703 := by
  refine lucas_cert 1738703 5 3 [2, 7, 124193] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_973301669 : Nat.Prime 973301669 := by
  refine lucas_cert 973301669 2 4 [2, 2, 31, 2087, 3761] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_171996647 : Nat.Prime 171996647 := by
  refine lucas_cert 171996647 7 4 [2, 37, 43, 191, 283] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1799772914209 : Nat.Prime 1799772914209 := by
  refine lucas_cert 1799772914209 11 6 [2, 2, 2, 2, 2, 3, 109, 171996647] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_171996647 | norm_num

theorem pr_954489311600185127532769550065195451 : Nat.Prime 954489311600185127532769550065195451 := by
  refine lucas_cert 954489311600185127532769550065195451 2 15 [2, 5, 5, 23, 67, 1277, 13469, 621347, 644051, 1799772914209] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1799772914209 | norm_num

theorem pr_10014646650599190067509233131649940057366334653200433401 : Nat.Prime 10014646650599190067509233131649940057366334653200433401 := by
  refine lucas_cert 10014646650599190067509233131649940057366334653200433401 7 23 [2, 2, 2, 5, 5, 31, 1738703, 973301669, 954489311600185127532769550065195451] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1738703 | exact pr_973301669 | exact pr_954489311600185127532769550065195451 | norm_num

theorem pr_1813943 : Nat.Prime 1813943 := by
  refine lucas_cert 1813943 5 3 [2, 13, 69767] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_1462038059 : Nat.Prime 1462038059 := by
  refine lucas_cert 1462038059 2 4 [2, 13, 31, 1813943] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_1813943 | norm_num

theorem pr_1006751 : Nat.Prime 1006751 := by
  refine lucas_cert 1006751 11 3 [2, 5, 5, 5, 4027] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1815491 : Nat.Prime 1815491 := by
  refine lucas_cert 1815491 2 3 [2, 5, 181549] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_27207847494824527 : Nat.Prime 27207847494824527 := by
  refine lucas_cert 27207847494824527 3 7 [2, 3, 3, 827, 1006751, 1815491] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1006751 | exact pr_1815491 | norm_num

theorem pr_14148080697308754041 : Nat.Prime 14148080697308754041 := by
  refine lucas_cert 14148080697308754041 3 8 [2, 2, 2, 5, 13, 27207847494824527] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_27207847494824527 | norm_num

theorem pr_4320317917 : Nat.Prime 4320317917 := by
  refine lucas_cert 4320317917 5 5 [2, 2, 3, 3, 17, 239, 29537] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2008697 : Nat.Prime 2008697 := by
  refine lucas_cert 2008697 3 3 [2, 2, 2, 251087] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_3543877 : Nat.Prime 3543877 := by
  refine lucas_cert 3543877 11 3 [2, 2, 3, 3, 7, 7, 7, 7, 41] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_14237150196539 : Nat.Prime 14237150196539 := by
  refine lucas_cert 14237150196539 2 6 [2, 2008697, 3543877] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_2008697 | exact pr_3543877 | norm_num

theorem pr_199320102751547 : Nat.Prime 199320102751547 := by
  refine lucas_cert 199320102751547 5 6 [2, 7, 14237150196539] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_14237150196539 | norm_num

theorem pr_1722252422271579007135199 : Nat.Prime 1722252422271579007135199 := by
  refine lucas_cert 1722252422271579007135199 11 11 [2, 4320317917, 199320102751547] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_4320317917 | exact pr_199320102751547 | norm_num

theorem pr_1492182350939279320058875736615841068547583863326864530567 : Nat.Prime 1492182350939279320058875736615841068547583863326864530567 := by
  refine lucas_cert 1492182350939279320058875736615841068547583863326864530567 5 24 [2, 3, 3, 13, 179, 1462038059, 14148080697308754041, 1722252422271579007135199] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1462038059 | exact pr_14148080697308754041 | exact pr_1722252422271579007135199 | norm_num

theorem pr_53046491 : Nat.Prime 53046491 := by
  refine lucas_cert 53046491 2 4 [2, 5, 7, 757807] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_106092983 : Nat.Prime 106092983 := by
  refine lucas_cert 106092983 5 4 [2, 53046491] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact pr_53046491 | norm_num

theorem pr_11365742078963 : Nat.Prime 11365742078963 := by
  refine lucas_cert 11365742078963 2 6 [2, 53, 509, 7039, 29927] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_6528104719 : Nat.Prime 6528104719 := by
  refine lucas_cert 6528104719 6 5 [2, 3, 3907, 278479] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_5147789 : Nat.Prime 5147789 := by
  refine lucas_cert 5147789 2 3 [2, 2, 43, 173, 173] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_628030259 : Nat.Prime 628030259 := by
  refine lucas_cert 628030259 6 4 [2, 61, 5147789] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_5147789 | norm_num

theorem pr_438365120783 : Nat.Prime 438365120783 := by
  refine lucas_cert 438365120783 5 5 [2, 349, 628030259] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_628030259 | norm_num

theorem pr_184941860807139871 : Nat.Prime 184941860807139871 := by
  refine lucas_cert 184941860807139871 6 8 [2, 3, 5, 7, 7, 7, 41, 438365120783] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_438365120783 | norm_num

theorem pr_58064840109657003865303466169407 : Nat.Prime 58064840109657003865303466169407 := by
  refine lucas_cert 58064840109657003865303466169407 5 14 [2, 139, 173, 6528104719, 184941860807139871] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_6528104719 | exact pr_184941860807139871 | norm_num

theorem pr_7919399958511046208058655332837990249546619293 : Nat.Prime 7919399958511046208058655332837990249546619293 := by
  refine lucas_cert 7919399958511046208058655332837990249546619293 2 20 [2, 2, 3, 11365742078963, 58064840109657003865303466169407] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_11365742078963 | exact pr_58064840109657003865303466169407 | norm_num

theorem pr_1680385530337026261327562766459280482598630476719442039 : Nat.Prime 1680385530337026261327562766459280482598630476719442039 := by
  refine lucas_cert 1680385530337026261327562766459280482598630476719442039 7 23 [2, 106092983, 7919399958511046208058655332837990249546619293] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_106092983 | exact pr_7919399958511046208058655332837990249546619293 | norm_num

theorem pr_1492182350939279320058875736615841068547583863326864530633 : Nat.Prime 1492182350939279320058875736615841068547583863326864530633 := by
  refine lucas_cert 1492182350939279320058875736615841068547583863326864530633 5 24 [2, 2, 2, 3, 37, 1680385530337026261327562766459280482598630476719442039] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1680385530337026261327562766459280482598630476719442039 | norm_num

theorem pr_150545964367 : Nat.Prime 150545964367 := by
  refine lucas_cert 150545964367 3 5 [2, 3, 3, 3, 7, 1531, 260137] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_39278044287207769 : Nat.Prime 39278044287207769 := by
  refine lucas_cert 39278044287207769 11 7 [2, 2, 2, 3, 7, 1553, 150545964367] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_150545964367 | norm_num

theorem pr_1480776456477178384550189 : Nat.Prime 1480776456477178384550189 := by
  refine lucas_cert 1480776456477178384550189 3 11 [2, 2, 23, 409781, 39278044287207769] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_39278044287207769 | norm_num

theorem pr_4744423 : Nat.Prime 4744423 := by
  refine lucas_cert 4744423 3 3 [2, 3, 3, 229, 1151] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_6289037 : Nat.Prime 6289037 := by
  refine lucas_cert 6289037 2 3 [2, 2, 13, 120943] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_59675703581303 : Nat.Prime 59675703581303 := by
  refine lucas_cert 59675703581303 5 6 [2, 4744423, 6289037] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_4744423 | exact pr_6289037 | norm_num

theorem pr_7882563686054313271 : Nat.Prime 7882563686054313271 := by
  refine lucas_cert 7882563686054313271 3 8 [2, 3, 5, 7, 17, 37, 59675703581303] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_59675703581303 | norm_num

theorem pr_78825636860543132711 : Nat.Prime 78825636860543132711 := by
  refine lucas_cert 78825636860543132711 7 9 [2, 5, 7882563686054313271] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_7882563686054313271 | norm_num

theorem pr_1889608166820939977348093 : Nat.Prime 1889608166820939977348093 := by
  refine lucas_cert 1889608166820939977348093 2 11 [2, 2, 13, 461, 78825636860543132711] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_78825636860543132711 | norm_num

theorem pr_225319534991831177328890236228992001350685163362356544092077 : Nat.Prime 225319534991831177328890236228992001350685163362356544092077 := by
  refine lucas_cert 225319534991831177328890236228992001350685163362356544092077 2 25 [2, 2, 83, 379, 683, 937, 1480776456477178384550189, 1889608166820939977348093] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1480776456477178384550189 | exact pr_1889608166820939977348093 | norm_num

theorem pr_2049977 : Nat.Prime 2049977 := by
  refine lucas_cert 2049977 3 3 [2, 2, 2, 151, 1697] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_5010751 : Nat.Prime 5010751 := by
  refine lucas_cert 5010751 3 3 [2, 3, 3, 5, 5, 5, 17, 131] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_501075101 : Nat.Prime 501075101 := by
  refine lucas_cert 501075101 2 4 [2, 2, 5, 5, 5010751] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_5010751 | norm_num

theorem pr_1002150203 : Nat.Prime 1002150203 := by
  refine lucas_cert 1002150203 2 4 [2, 501075101] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact pr_501075101 | norm_num

theorem pr_57522776267469269 : Nat.Prime 57522776267469269 := by
  refine lucas_cert 57522776267469269 2 7 [2, 2, 7, 2049977, 1002150203] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2049977 | exact pr_1002150203 | norm_num

theorem pr_29878483 : Nat.Prime 29878483 := by
  refine lucas_cert 29878483 2 4 [2, 3, 31, 160637] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_7829057 : Nat.Prime 7829057 := by
  refine lucas_cert 7829057 3 3 [2, 2, 2, 2, 2, 2, 149, 821] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_29654671 : Nat.Prime 29654671 := by
  refine lucas_cert 29654671 3 4 [2, 3, 5, 988489] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_3321323153 : Nat.Prime 3321323153 := by
  refine lucas_cert 3321323153 3 4 [2, 2, 2, 2, 7, 29654671] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_29654671 | norm_num

theorem pr_44932887268283613889 : Nat.Prime 44932887268283613889 := by
  refine lucas_cert 44932887268283613889 7 9 [2, 2, 2, 2, 2, 2, 3, 3, 3, 7829057, 3321323153] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_7829057 | exact pr_3321323153 | norm_num

theorem pr_87819171387271445732583829 : Nat.Prime 87819171387271445732583829 := by
  refine lucas_cert 87819171387271445732583829 2 11 [2, 2, 3, 271, 601, 44932887268283613889] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_44932887268283613889 | norm_num

theorem pr_4131908259685003217918851644509365928227 : Nat.Prime 4131908259685003217918851644509365928227 := by
  refine lucas_cert 4131908259685003217918851644509365928227 2 17 [2, 3, 23, 11411, 29878483, 87819171387271445732583829] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_29878483 | exact pr_87819171387271445732583829 | norm_num

theorem pr_24791449558110019307513109867056195569363 : Nat.Prime 24791449558110019307513109867056195569363 := by
  refine lucas_cert 24791449558110019307513109867056195569363 2 17 [2, 3, 4131908259685003217918851644509365928227] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_4131908259685003217918851644509365928227 | norm_num

theorem pr_225319534991831177328890236228992001350685163362356544092227 : Nat.Prime 225319534991831177328890236228992001350685163362356544092227 := by
  refine lucas_cert 225319534991831177328890236228992001350685163362356544092227 2 25 [2, 79, 57522776267469269, 24791449558110019307513109867056195569363] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_57522776267469269 | exact pr_24791449558110019307513109867056195569363 | norm_num

theorem pr_7590031 : Nat.Prime 7590031 := by
  refine lucas_cert 7590031 12 3 [2, 3, 5, 7, 47, 769] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_82400675353 : Nat.Prime 82400675353 := by
  refine lucas_cert 82400675353 5 5 [2, 2, 2, 3, 8999, 381527] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_19308977 : Nat.Prime 19308977 := by
  refine lucas_cert 19308977 3 4 [2, 2, 2, 2, 439, 2749] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_28310204190137 : Nat.Prime 28310204190137 := by
  refine lucas_cert 28310204190137 5 6 [2, 2, 2, 11, 16661, 19308977] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_19308977 | norm_num

theorem pr_6454726555351237 : Nat.Prime 6454726555351237 := by
  refine lucas_cert 6454726555351237 2 7 [2, 2, 3, 19, 28310204190137] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_28310204190137 | norm_num

theorem pr_8961311 : Nat.Prime 8961311 := by
  refine lucas_cert 8961311 7 3 [2, 5, 181, 4951] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_17922623 : Nat.Prime 17922623 := by
  refine lucas_cert 17922623 5 4 [2, 8961311] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact pr_8961311 | norm_num

theorem pr_213117859 : Nat.Prime 213117859 := by
  refine lucas_cert 213117859 3 4 [2, 3, 3, 3, 139, 28393] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_10003275339293693665476313 : Nat.Prime 10003275339293693665476313 := by
  refine lucas_cert 10003275339293693665476313 7 11 [2, 2, 2, 3, 11, 11, 101, 8929, 17922623, 213117859] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_17922623 | exact pr_213117859 | norm_num

theorem pr_35375166993717494840635767087951744212057570647889977422430309 : Nat.Prime 35375166993717494840635767087951744212057570647889977422430309 := by
  refine lucas_cert 35375166993717494840635767087951744212057570647889977422430309 2 26 [2, 2, 3, 73, 7590031, 82400675353, 6454726555351237, 10003275339293693665476313] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_7590031 | exact pr_82400675353 | exact pr_6454726555351237 | exact pr_10003275339293693665476313 | norm_num

theorem pr_73751971 : Nat.Prime 73751971 := by
  refine lucas_cert 73751971 2 4 [2, 3, 5, 1553, 1583] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1304627 : Nat.Prime 1304627 := by
  refine lucas_cert 1304627 2 3 [2, 47, 13879] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_26092541 : Nat.Prime 26092541 := by
  refine lucas_cert 26092541 2 4 [2, 2, 5, 1304627] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_1304627 | norm_num

theorem pr_52185083 : Nat.Prime 52185083 := by
  refine lucas_cert 52185083 2 4 [2, 26092541] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact pr_26092541 | norm_num

theorem pr_1888786894103 : Nat.Prime 1888786894103 := by
  refine lucas_cert 1888786894103 5 6 [2, 18097, 52185083] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_52185083 | norm_num

theorem pr_20059452898425291889873 : Nat.Prime 20059452898425291889873 := by
  refine lucas_cert 20059452898425291889873 5 10 [2, 2, 2, 2, 3, 3, 73751971, 1888786894103] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_73751971 | exact pr_1888786894103 | norm_num

theorem pr_4435933 : Nat.Prime 4435933 := by
  refine lucas_cert 4435933 2 3 [2, 2, 3, 369661] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_6003871 : Nat.Prime 6003871 := by
  refine lucas_cert 6003871 11 3 [2, 3, 5, 29, 67, 103] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_7372753589 : Nat.Prime 7372753589 := by
  refine lucas_cert 7372753589 2 5 [2, 2, 307, 6003871] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_6003871 | norm_num

theorem pr_309655650739 : Nat.Prime 309655650739 := by
  refine lucas_cert 309655650739 2 5 [2, 3, 7, 7372753589] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_7372753589 | norm_num

theorem pr_1893278439610576263964957697 : Nat.Prime 1893278439610576263964957697 := by
  refine lucas_cert 1893278439610576263964957697 3 12 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 19, 70843, 4435933, 309655650739] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_4435933 | exact pr_309655650739 | norm_num

theorem pr_198036924783266277210734575106201 : Nat.Prime 198036924783266277210734575106201 := by
  refine lucas_cert 198036924783266277210734575106201 15 14 [2, 2, 2, 5, 5, 523, 1893278439610576263964957697] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1893278439610576263964957697 | norm_num

theorem pr_35375166993717494840635767087951744212057570647889977422430379 : Nat.Prime 35375166993717494840635767087951744212057570647889977422430379 := by
  refine lucas_cert 35375166993717494840635767087951744212057570647889977422430379 2 26 [2, 127, 35059, 20059452898425291889873, 198036924783266277210734575106201] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_20059452898425291889873 | exact pr_198036924783266277210734575106201 | norm_num

theorem pr_10860547 : Nat.Prime 10860547 := by
  refine lucas_cert 10860547 2 3 [2, 3, 223, 8117] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_3491971393 : Nat.Prime 3491971393 := by
  refine lucas_cert 3491971393 5 4 [2, 2, 2, 2, 2, 2, 3, 7, 13, 19, 67, 157] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1236157873123 : Nat.Prime 1236157873123 := by
  refine lucas_cert 1236157873123 2 6 [2, 3, 59, 3491971393] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_3491971393 | norm_num

theorem pr_3733254989 : Nat.Prime 3733254989 := by
  refine lucas_cert 3733254989 2 4 [2, 2, 257, 433, 8387] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_33200404071935329 : Nat.Prime 33200404071935329 := by
  refine lucas_cert 33200404071935329 14 7 [2, 2, 2, 2, 2, 3, 3, 3, 3, 47, 73, 3733254989] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_3733254989 | norm_num

theorem pr_17125021 : Nat.Prime 17125021 := by
  refine lucas_cert 17125021 2 4 [2, 2, 3, 3, 3, 3, 5, 11, 31, 31] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2242384499783 : Nat.Prime 2242384499783 := by
  refine lucas_cert 2242384499783 10 6 [2, 7, 47, 199, 17125021] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_17125021 | norm_num

theorem pr_13588769960395679052238201 : Nat.Prime 13588769960395679052238201 := by
  refine lucas_cert 13588769960395679052238201 11 11 [2, 2, 2, 3, 5, 5, 7, 1493, 966409, 2242384499783] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2242384499783 | norm_num

theorem pr_5766152219975951659023630035336134306565384015606066319856069049 : Nat.Prime 5766152219975951659023630035336134306565384015606066319856069049 := by
  refine lucas_cert 5766152219975951659023630035336134306565384015606066319856069049 3 27 [2, 2, 2, 7, 17, 10860547, 1236157873123, 33200404071935329, 13588769960395679052238201] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_10860547 | exact pr_1236157873123 | exact pr_33200404071935329 | exact pr_13588769960395679052238201 | norm_num

theorem pr_44606314789 : Nat.Prime 44606314789 := by
  refine lucas_cert 44606314789 6 5 [2, 2, 3, 7, 4297, 123581] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_446063147891 : Nat.Prime 446063147891 := by
  refine lucas_cert 446063147891 6 5 [2, 5, 44606314789] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_44606314789 | norm_num

theorem pr_1696370122292810963 : Nat.Prime 1696370122292810963 := by
  refine lucas_cert 1696370122292810963 5 8 [2, 97, 19603, 446063147891] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_446063147891 | norm_num

theorem pr_3033059 : Nat.Prime 3033059 := by
  refine lucas_cert 3033059 2 3 [2, 7, 216647] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_6066119 : Nat.Prime 6066119 := by
  refine lucas_cert 6066119 11 3 [2, 3033059] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact pr_3033059 | norm_num

theorem pr_1063214701 : Nat.Prime 1063214701 := by
  refine lucas_cert 1063214701 2 4 [2, 2, 3, 5, 5, 1231, 2879] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_833459841991619 : Nat.Prime 833459841991619 := by
  refine lucas_cert 833459841991619 2 7 [2, 661, 937, 2609, 257893] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1772293513397252879181839 : Nat.Prime 1772293513397252879181839 := by
  refine lucas_cert 1772293513397252879181839 11 11 [2, 1063214701, 833459841991619] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_1063214701 | exact pr_833459841991619 | norm_num

theorem pr_3458771994346892112576334756575180839 : Nat.Prime 3458771994346892112576334756575180839 := by
  refine lucas_cert 3458771994346892112576334756575180839 11 16 [2, 31, 5189, 6066119, 1772293513397252879181839] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_6066119 | exact pr_1772293513397252879181839 | norm_num

theorem pr_50580282631367997008979210836281879882152491364965494033825169 : Nat.Prime 50580282631367997008979210836281879882152491364965494033825169 := by
  refine lucas_cert 50580282631367997008979210836281879882152491364965494033825169 3 26 [2, 2, 2, 2, 538789, 1696370122292810963, 3458771994346892112576334756575180839] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1696370122292810963 | exact pr_3458771994346892112576334756575180839 | norm_num

theorem pr_5766152219975951659023630035336134306565384015606066319856069267 : Nat.Prime 5766152219975951659023630035336134306565384015606066319856069267 := by
  refine lucas_cert 5766152219975951659023630035336134306565384015606066319856069267 3 27 [2, 3, 19, 50580282631367997008979210836281879882152491364965494033825169] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_50580282631367997008979210836281879882152491364965494033825169 | norm_num

theorem pr_7258067 : Nat.Prime 7258067 := by
  refine lucas_cert 7258067 2 3 [2, 41, 88513] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_1495161803 : Nat.Prime 1495161803 := by
  refine lucas_cert 1495161803 2 4 [2, 103, 7258067] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_7258067 | norm_num

theorem pr_3308077166596711 : Nat.Prime 3308077166596711 := by
  refine lucas_cert 3308077166596711 3 7 [2, 3, 5, 31, 97, 239, 271, 566179] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_10372207 : Nat.Prime 10372207 := by
  refine lucas_cert 10372207 3 3 [2, 3, 13, 13, 53, 193] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_232584025649219 : Nat.Prime 232584025649219 := by
  refine lucas_cert 232584025649219 2 6 [2, 443, 25309, 10372207] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_10372207 | norm_num

theorem pr_1481095075334226593 : Nat.Prime 1481095075334226593 := by
  refine lucas_cert 1481095075334226593 3 8 [2, 2, 2, 2, 2, 199, 232584025649219] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_232584025649219 | norm_num

theorem pr_1148437 : Nat.Prime 1148437 := by
  refine lucas_cert 1148437 2 3 [2, 2, 3, 3, 19, 23, 73] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1273204771 : Nat.Prime 1273204771 := by
  refine lucas_cert 1273204771 3 4 [2, 3, 5, 107, 396637] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_4348569320621364899 : Nat.Prime 4348569320621364899 := by
  refine lucas_cert 4348569320621364899 2 8 [2, 1487, 1148437, 1273204771] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_1148437 | exact pr_1273204771 | norm_num

theorem pr_962947420735983927056946215901134429196419130606213075415963491469 : Nat.Prime 962947420735983927056946215901134429196419130606213075415963491469 := by
  refine lucas_cert 962947420735983927056946215901134429196419130606213075415963491469 7 28 [2, 2, 3, 11, 229, 1495161803, 3308077166596711, 1481095075334226593, 4348569320621364899] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1495161803 | exact pr_3308077166596711 | exact pr_1481095075334226593 | exact pr_4348569320621364899 | norm_num

theorem pr_5143801319 : Nat.Prime 5143801319 := by
  refine lucas_cert 5143801319 13 5 [2, 67, 677, 56701] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_51180823124051 : Nat.Prime 51180823124051 := by
  refine lucas_cert 51180823124051 2 6 [2, 5, 5, 199, 5143801319] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_5143801319 | norm_num

theorem pr_34685653277754355109 : Nat.Prime 34685653277754355109 := by
  refine lucas_cert 34685653277754355109 2 9 [2, 2, 169427, 51180823124051] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_51180823124051 | norm_num

theorem pr_1318739 : Nat.Prime 1318739 := by
  refine lucas_cert 1318739 2 3 [2, 773, 853] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_89674253 : Nat.Prime 89674253 := by
  refine lucas_cert 89674253 2 4 [2, 2, 17, 1318739] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_1318739 | norm_num

theorem pr_1599018931 : Nat.Prime 1599018931 := by
  refine lucas_cert 1599018931 2 4 [2, 3, 3, 5, 113, 157229] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_63665527707605893093 : Nat.Prime 63665527707605893093 := by
  refine lucas_cert 63665527707605893093 2 9 [2, 2, 3, 37, 89674253, 1599018931] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_89674253 | exact pr_1599018931 | norm_num

theorem pr_5278423 : Nat.Prime 5278423 := by
  refine lucas_cert 5278423 6 3 [2, 3, 41, 43, 499] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_139944617 : Nat.Prime 139944617 := by
  refine lucas_cert 139944617 3 4 [2, 2, 2, 7, 97, 25763] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_39497129034379 : Nat.Prime 39497129034379 := by
  refine lucas_cert 39497129034379 2 6 [2, 3, 17, 2767, 139944617] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_139944617 | norm_num

theorem pr_519121560279294421749331 : Nat.Prime 519121560279294421749331 := by
  refine lucas_cert 519121560279294421749331 2 10 [2, 3, 5, 83, 5278423, 39497129034379] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_5278423 | exact pr_39497129034379 | norm_num

theorem pr_962947420735983927056946215901134429196419130606213075415963491481 : Nat.Prime 962947420735983927056946215901134429196419130606213075415963491481 := by
  refine lucas_cert 962947420735983927056946215901134429196419130606213075415963491481 11 28 [2, 2, 2, 3, 5, 7, 34685653277754355109, 63665527707605893093, 519121560279294421749331] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_34685653277754355109 | exact pr_63665527707605893093 | exact pr_519121560279294421749331 | norm_num

theorem pr_3301999 : Nat.Prime 3301999 := by
  refine lucas_cert 3301999 7 3 [2, 3, 7, 29, 2711] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_7747013 : Nat.Prime 7747013 := by
  refine lucas_cert 7747013 2 3 [2, 2, 7, 13, 21283] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_15494027 : Nat.Prime 15494027 := by
  refine lucas_cert 15494027 2 3 [2, 7747013] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact pr_7747013 | norm_num

theorem pr_9612634319 : Nat.Prime 9612634319 := by
  refine lucas_cert 9612634319 7 5 [2, 7, 19, 31, 67, 127, 137] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_76901074553 : Nat.Prime 76901074553 := by
  refine lucas_cert 76901074553 3 5 [2, 2, 2, 9612634319] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_9612634319 | norm_num

theorem pr_1673489 : Nat.Prime 1673489 := by
  refine lucas_cert 1673489 3 3 [2, 2, 2, 2, 104593] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_203755023803 : Nat.Prime 203755023803 := by
  refine lucas_cert 203755023803 2 5 [2, 11, 19373, 478067] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_4075100476061 : Nat.Prime 4075100476061 := by
  refine lucas_cert 4075100476061 2 6 [2, 2, 5, 203755023803] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_203755023803 | norm_num

theorem pr_19009673 : Nat.Prime 19009673 := by
  refine lucas_cert 19009673 5 4 [2, 2, 2, 11, 17, 97, 131] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_9914609011189 : Nat.Prime 9914609011189 := by
  refine lucas_cert 9914609011189 6 6 [2, 2, 3, 7, 7, 887, 19009673] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_19009673 | norm_num

theorem pr_4462525502145346918453138055198947 : Nat.Prime 4462525502145346918453138055198947 := by
  refine lucas_cert 4462525502145346918453138055198947 2 14 [2, 3, 11, 1673489, 4075100476061, 9914609011189] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1673489 | exact pr_4075100476061 | exact pr_9914609011189 | norm_num

theorem pr_175571639717518273447429174366901260736609305497121664763431 : Nat.Prime 175571639717518273447429174366901260736609305497121664763431 := by
  refine lucas_cert 175571639717518273447429174366901260736609305497121664763431 11 25 [2, 5, 3301999, 15494027, 76901074553, 4462525502145346918453138055198947] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_3301999 | exact pr_15494027 | exact pr_76901074553 | exact pr_4462525502145346918453138055198947 | norm_num

theorem pr_166589903787325219380851695350896256250980509594874862046961683989901 : Nat.Prime 166589903787325219380851695350896256250980509594874862046961683989901 := by
  refine lucas_cert 166589903787325219380851695350896256250980509594874862046961683989901 10 29 [2, 2, 5, 5, 19, 499391, 175571639717518273447429174366901260736609305497121664763431] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_175571639717518273447429174366901260736609305497121664763431 | norm_num

theorem pr_16614859 : Nat.Prime 16614859 := by
  refine lucas_cert 16614859 2 3 [2, 3, 13, 293, 727] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_7382698529 : Nat.Prime 7382698529 := by
  refine lucas_cert 7382698529 3 5 [2, 2, 2, 2, 2, 17, 239, 56783] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_29920098574831229 : Nat.Prime 29920098574831229 := by
  refine lucas_cert 29920098574831229 2 7 [2, 2, 17, 107, 557, 7382698529] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_7382698529 | norm_num

theorem pr_5606189 : Nat.Prime 5606189 := by
  refine lucas_cert 5606189 3 3 [2, 2, 7, 7, 28603] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_672049517 : Nat.Prime 672049517 := by
  refine lucas_cert 672049517 2 4 [2, 2, 2111, 79589] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_37634772953 : Nat.Prime 37634772953 := by
  refine lucas_cert 37634772953 3 5 [2, 2, 2, 7, 672049517] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_672049517 | norm_num

theorem pr_458185631777 : Nat.Prime 458185631777 := by
  refine lucas_cert 458185631777 3 5 [2, 2, 2, 2, 2, 29, 103, 761, 6299] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_48686893 : Nat.Prime 48686893 := by
  refine lucas_cert 48686893 2 4 [2, 2, 3, 19, 213539] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_194747573 : Nat.Prime 194747573 := by
  refine lucas_cert 194747573 2 4 [2, 2, 48686893] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_48686893 | norm_num

theorem pr_389495147 : Nat.Prime 389495147 := by
  refine lucas_cert 389495147 2 4 [2, 194747573] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact pr_194747573 | norm_num

theorem pr_21811728233 : Nat.Prime 21811728233 := by
  refine lucas_cert 21811728233 3 5 [2, 2, 2, 7, 389495147] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_389495147 | norm_num

theorem pr_433311793076779 : Nat.Prime 433311793076779 := by
  refine lucas_cert 433311793076779 7 7 [2, 3, 7, 11, 43, 21811728233] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_21811728233 | norm_num

theorem pr_83777810484047427754718233290846683921266223 : Nat.Prime 83777810484047427754718233290846683921266223 := by
  refine lucas_cert 83777810484047427754718233290846683921266223 5 19 [2, 5606189, 37634772953, 458185631777, 433311793076779] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_5606189 | exact pr_37634772953 | exact pr_458185631777 | exact pr_433311793076779 | norm_num

theorem pr_166589903787325219380851695350896256250980509594874862046961683990213 : Nat.Prime 166589903787325219380851695350896256250980509594874862046961683990213 := by
  refine lucas_cert 166589903787325219380851695350896256250980509594874862046961683990213 2 29 [2, 2, 16614859, 29920098574831229, 83777810484047427754718233290846683921266223] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_16614859 | exact pr_29920098574831229 | exact pr_83777810484047427754718233290846683921266223 | norm_num
theorem a_1 : a 1 = 5 :=
  key 1 2 3 5 ((prim_take 1 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem a_2 : a 2 = 7 :=
  key 2 6 5 7 ((prim_take 2 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem a_3 : a 3 = 11 :=
  key 3 30 7 11 ((prim_take 3 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem a_4 : a 4 = 17 :=
  key 4 210 13 17 ((prim_take 4 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem a_5 : a 5 = 29 :=
  key 5 2310 23 29 ((prim_take 5 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem a_6 : a 6 = 29 :=
  key 6 30030 17 29 ((prim_take 6 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem a_7 : a 7 = 41 :=
  key 7 510510 19 41 ((prim_take 7 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem a_8 : a 8 = 37 :=
  key 8 9699690 23 37 ((prim_take 8 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_9699713 pr_9699727

theorem a_9 : a 9 = 47 :=
  key 9 223092870 37 47 ((prim_take 9 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_223092907 pr_223092917

theorem a_10 : a 10 = 89 :=
  key 10 6469693230 61 89 ((prim_take 10 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_6469693291 pr_6469693319

theorem a_11 : a 11 = 83 :=
  key 11 200560490130 67 83 ((prim_take 11 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_200560490197 pr_200560490213

theorem a_12 : a 12 = 101 :=
  key 12 7420738134810 61 101 ((prim_take 12 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_7420738134871 pr_7420738134911

theorem a_13 : a 13 = 107 :=
  key 13 304250263527210 71 107 ((prim_take 13 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_304250263527281 pr_304250263527317

theorem a_14 : a 14 = 67 :=
  key 14 13082761331670030 47 67 ((prim_take 14 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_13082761331670077 pr_13082761331670097

theorem a_15 : a 15 = 109 :=
  key 15 614889782588491410 107 109 ((prim_take 15 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_614889782588491517 pr_614889782588491519

theorem a_16 : a 16 = 73 :=
  key 16 32589158477190044730 59 73 ((prim_take 16 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_32589158477190044789 pr_32589158477190044803

theorem a_17 : a 17 = 89 :=
  key 17 1922760350154212639070 61 89 ((prim_take 17 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_1922760350154212639131 pr_1922760350154212639159

theorem a_18 : a 18 = 167 :=
  key 18 117288381359406970983270 109 167 ((prim_take 18 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_117288381359406970983379 pr_117288381359406970983437

theorem a_19 : a 19 = 139 :=
  key 19 7858321551080267055879090 89 139 ((prim_take 19 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_7858321551080267055879179 pr_7858321551080267055879229

theorem a_20 : a 20 = 229 :=
  key 20 557940830126698960967415390 103 229 ((prim_take 20 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_557940830126698960967415493 pr_557940830126698960967415619

theorem a_21 : a 21 = 163 :=
  key 21 40729680599249024150621323470 79 163 ((prim_take 21 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_40729680599249024150621323549 pr_40729680599249024150621323633

theorem a_22 : a 22 = 193 :=
  key 22 3217644767340672907899084554130 151 193 ((prim_take 22 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_3217644767340672907899084554281 pr_3217644767340672907899084554323

theorem a_23 : a 23 = 269 :=
  key 23 267064515689275851355624017992790 197 269 ((prim_take 23 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_267064515689275851355624017992987 pr_267064515689275851355624017993059

theorem a_24 : a 24 = 157 :=
  key 24 23768741896345550770650537601358310 101 157 ((prim_take 24 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_23768741896345550770650537601358411 pr_23768741896345550770650537601358467

theorem a_25 : a 25 = 173 :=
  key 25 2305567963945518424753102147331756070 103 173 ((prim_take 25 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_2305567963945518424753102147331756173 pr_2305567963945518424753102147331756243

theorem a_26 : a 26 = 523 :=
  key 26 232862364358497360900063316880507363070 233 523 ((prim_take 26 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_232862364358497360900063316880507363303 pr_232862364358497360900063316880507363593

theorem a_27 : a 27 = 233 :=
  key 27 23984823528925228172706521638692258396210 223 233 ((prim_take 27 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_23984823528925228172706521638692258396433 pr_23984823528925228172706521638692258396443

theorem a_28 : a 28 = 157 :=
  key 28 2566376117594999414479597815340071648394470 127 157 ((prim_take 28 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_2566376117594999414479597815340071648394597 pr_2566376117594999414479597815340071648394627

theorem a_29 : a 29 = 251 :=
  key 29 279734996817854936178276161872067809674997230 223 251 ((prim_take 29 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_279734996817854936178276161872067809674997453 pr_279734996817854936178276161872067809674997481

theorem a_30 : a 30 = 193 :=
  key 30 31610054640417607788145206291543662493274686990 191 193 ((prim_take 30 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_31610054640417607788145206291543662493274687181 pr_31610054640417607788145206291543662493274687183

theorem a_31 : a 31 = 179 :=
  key 31 4014476939333036189094441199026045136645885247730 163 179 ((prim_take 31 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_4014476939333036189094441199026045136645885247893 pr_4014476939333036189094441199026045136645885247909

theorem a_32 : a 32 = 383 :=
  key 32 525896479052627740771371797072411912900610967452630 229 383 ((prim_take 32 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_525896479052627740771371797072411912900610967452859 pr_525896479052627740771371797072411912900610967453013

theorem a_33 : a 33 = 647 :=
  key 33 72047817630210000485677936198920432067383702541010310 643 647 ((prim_take 33 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_72047817630210000485677936198920432067383702541010953 pr_72047817630210000485677936198920432067383702541010957

theorem a_34 : a 34 = 311 :=
  key 34 10014646650599190067509233131649940057366334653200433090 239 311 ((prim_take 34 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_10014646650599190067509233131649940057366334653200433329 pr_10014646650599190067509233131649940057366334653200433401

theorem a_35 : a 35 = 223 :=
  key 35 1492182350939279320058875736615841068547583863326864530410 157 223 ((prim_take 35 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_1492182350939279320058875736615841068547583863326864530567 pr_1492182350939279320058875736615841068547583863326864530633

theorem a_36 : a 36 = 317 :=
  key 36 225319534991831177328890236228992001350685163362356544091910 167 317 ((prim_take 36 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_225319534991831177328890236228992001350685163362356544092077 pr_225319534991831177328890236228992001350685163362356544092227

theorem a_37 : a 37 = 509 :=
  key 37 35375166993717494840635767087951744212057570647889977422429870 439 509 ((prim_take 37 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_35375166993717494840635767087951744212057570647889977422430309 pr_35375166993717494840635767087951744212057570647889977422430379

theorem a_38 : a 38 = 457 :=
  key 38 5766152219975951659023630035336134306565384015606066319856068810 239 457 ((prim_take 38 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_5766152219975951659023630035336134306565384015606066319856069049 pr_5766152219975951659023630035336134306565384015606066319856069267

theorem a_39 : a 39 = 211 :=
  key 39 962947420735983927056946215901134429196419130606213075415963491270 199 211 ((prim_take 39 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_962947420735983927056946215901134429196419130606213075415963491469 pr_962947420735983927056946215901134429196419130606213075415963491481

theorem a_40 : a 40 = 503 :=
  key 40 166589903787325219380851695350896256250980509594874862046961683989710 191 503 ((prim_take 40 (by norm_num)).trans (by decide +kernel)) (by norm_num)
    (by decide +kernel) (by norm_num) (by norm_num) pr_166589903787325219380851695350896256250980509594874862046961683989901 pr_166589903787325219380851695350896256250980509594874862046961683990213

end OMA.P_oeis_a087200_R1_H1

open OMA.P_oeis_a087200_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a087200_R1.H1 := by
  intro n h1 h2
  interval_cases n

  · rw [a_1]; norm_num
  · rw [a_2]; norm_num
  · rw [a_3]; norm_num
  · rw [a_4]; norm_num
  · rw [a_5]; norm_num
  · rw [a_6]; norm_num
  · rw [a_7]; norm_num
  · rw [a_8]; norm_num
  · rw [a_9]; norm_num
  · rw [a_10]; norm_num
  · rw [a_11]; norm_num
  · rw [a_12]; norm_num
  · rw [a_13]; norm_num
  · rw [a_14]; norm_num
  · rw [a_15]; norm_num
  · rw [a_16]; norm_num
  · rw [a_17]; norm_num
  · rw [a_18]; norm_num
  · rw [a_19]; norm_num
  · rw [a_20]; norm_num
  · rw [a_21]; norm_num
  · rw [a_22]; norm_num
  · rw [a_23]; norm_num
  · rw [a_24]; norm_num
  · rw [a_25]; norm_num
  · rw [a_26]; norm_num
  · rw [a_27]; norm_num
  · rw [a_28]; norm_num
  · rw [a_29]; norm_num
  · rw [a_30]; norm_num
  · rw [a_31]; norm_num
  · rw [a_32]; norm_num
  · rw [a_33]; norm_num
  · rw [a_34]; norm_num
  · rw [a_35]; norm_num
  · rw [a_36]; norm_num
  · rw [a_37]; norm_num
  · rw [a_38]; norm_num
  · rw [a_39]; norm_num
  · rw [a_40]; norm_num


