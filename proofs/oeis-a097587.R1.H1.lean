import OMAReductions.R_oeis_a097587_R1

-- Step oeis-a097587.R1.H1: hypothesis H1 of reduction oeis-a097587.R1
-- Credit: @58trgrgy2s-oss
-- For n<=50: p_n pinned via Nat.nth of the first 50 primes, p_n# evaluated in the kernel, explicit m<8p_n with p_n#+m prime by Lucas-Pratt certificates.


open OMA.S_oeis_a097587

namespace OMA.P_oeis_a097587_R1_H1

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



def L50 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229]

theorem L50_pt : ∀ m < 230, ptest m = L50.elem m := by decide +kernel

theorem nth_eq (i : ℕ) (hi : i < L50.length) : Nat.nth Nat.Prime i = L50[i] := by
  refine nth_of_list Nat.Prime L50 230 (by decide +kernel) (by decide +kernel) ?_ i hi
  intro m hm
  rw [← ptest_iff m (by omega), L50_pt m hm]
  simp

theorem nth_eqD (i p : ℕ) (hi : i < 50) (hp : L50.getD i 0 = p) : Nat.nth Nat.Prime i = p := by
  have hl : i < L50.length := by simp [L50]; omega
  rw [nth_eq i hl, ← hp, List.getD_eq_getElem _ _ hl]

theorem primEq (k F : ℕ) (hk : k < 28000)
    (h : (∏ p ∈ (Finset.range (k + 1)).filter (fun p => ptest p = true), p) = F) : primorial k = F := by
  rw [← h, primorial]
  apply Finset.prod_congr _ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (ptest_iff p (by omega)).2 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, (ptest_iff p (by omega)).1 h2⟩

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


theorem pr_9699713 : Nat.Prime 9699713 := by
  refine lucas_cert 9699713 5 3 [2, 2, 2, 2, 2, 2, 2, 11, 83, 83] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_223092907 : Nat.Prime 223092907 := by
  refine lucas_cert 223092907 2 4 [2, 3, 37, 263, 3821] (by norm_num) ?_ (by norm_num) (by norm_num)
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

theorem pr_13082761331670077 : Nat.Prime 13082761331670077 := by
  refine lucas_cert 13082761331670077 2 7 [2, 2, 23, 23, 2297, 34487, 78049] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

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

theorem pr_9336251 : Nat.Prime 9336251 := by
  refine lucas_cert 9336251 7 3 [2, 5, 5, 5, 5, 7, 11, 97] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2763222312648292097 : Nat.Prime 2763222312648292097 := by
  refine lucas_cert 2763222312648292097 3 8 [2, 2, 2, 2, 2, 2, 2, 2, 7, 7, 419, 56311, 9336251] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_9336251 | norm_num

theorem pr_1757201 : Nat.Prime 1757201 := by
  refine lucas_cert 1757201 6 3 [2, 2, 2, 2, 5, 5, 23, 191] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_45687227 : Nat.Prime 45687227 := by
  refine lucas_cert 45687227 2 4 [2, 13, 1757201] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_1757201 | norm_num

theorem pr_23665983587 : Nat.Prime 23665983587 := by
  refine lucas_cert 23665983587 2 5 [2, 7, 37, 45687227] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_45687227 | norm_num

theorem pr_127521419 : Nat.Prime 127521419 := by
  refine lucas_cert 127521419 2 4 [2, 1301, 49009] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_6376070951 : Nat.Prime 6376070951 := by
  refine lucas_cert 6376070951 23 5 [2, 5, 5, 127521419] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_127521419 | norm_num

theorem pr_616859360225447 : Nat.Prime 616859360225447 := by
  refine lucas_cert 616859360225447 5 7 [2, 13, 61, 61, 6376070951] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_6376070951 | norm_num

theorem pr_617568363367 : Nat.Prime 617568363367 := by
  refine lucas_cert 617568363367 3 5 [2, 3, 43, 263, 509, 17881] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2470273453469 : Nat.Prime 2470273453469 := by
  refine lucas_cert 2470273453469 2 6 [2, 2, 617568363367] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_617568363367 | norm_num

theorem pr_251967892253839 : Nat.Prime 251967892253839 := by
  refine lucas_cert 251967892253839 6 6 [2, 3, 17, 2470273453469] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2470273453469 | norm_num

theorem pr_1007871569015357 : Nat.Prime 1007871569015357 := by
  refine lucas_cert 1007871569015357 2 7 [2, 2, 251967892253839] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_251967892253839 | norm_num

theorem pr_176561967025041708071525558523555329278477 : Nat.Prime 176561967025041708071525558523555329278477 := by
  refine lucas_cert 176561967025041708071525558523555329278477 2 18 [2, 2, 3, 23665983587, 616859360225447, 1007871569015357] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_23665983587 | exact pr_616859360225447 | exact pr_1007871569015357 | norm_num

theorem pr_29819592777931214269172453467810429868925511217482600306406141434158289 : Nat.Prime 29819592777931214269172453467810429868925511217482600306406141434158289 := by
  refine lucas_cert 29819592777931214269172453467810429868925511217482600306406141434158289 7 30 [2, 2, 2, 2, 3, 11, 389, 297581, 2763222312648292097, 176561967025041708071525558523555329278477] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2763222312648292097 | exact pr_176561967025041708071525558523555329278477 | norm_num

theorem pr_2050579 : Nat.Prime 2050579 := by
  refine lucas_cert 2050579 3 3 [2, 3, 3, 113921] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1215324858247 : Nat.Prime 1215324858247 := by
  refine lucas_cert 1215324858247 3 6 [2, 3, 98779, 2050579] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_2050579 | norm_num

theorem pr_106991185981 : Nat.Prime 106991185981 := by
  refine lucas_cert 106991185981 6 5 [2, 2, 3, 5, 7, 31, 31, 265079] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_27425050702509731 : Nat.Prime 27425050702509731 := by
  refine lucas_cert 27425050702509731 2 7 [2, 5, 25633, 106991185981] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_106991185981 | norm_num

theorem pr_5355904189 : Nat.Prime 5355904189 := by
  refine lucas_cert 5355904189 2 5 [2, 2, 3, 53, 61, 138053] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_13998077 : Nat.Prime 13998077 := by
  refine lucas_cert 13998077 2 3 [2, 2, 23, 71, 2143] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1272863 : Nat.Prime 1272863 := by
  refine lucas_cert 1272863 5 3 [2, 577, 1103] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_6723262367 : Nat.Prime 6723262367 := by
  refine lucas_cert 6723262367 5 5 [2, 19, 139, 1272863] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_1272863 | norm_num

theorem pr_100913142982420526458823 : Nat.Prime 100913142982420526458823 := by
  refine lucas_cert 100913142982420526458823 5 10 [2, 11, 17, 47, 61, 13998077, 6723262367] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_13998077 | exact pr_6723262367 | norm_num

theorem pr_451842220687850914653050589269181293 : Nat.Prime 451842220687850914653050589269181293 := by
  refine lucas_cert 451842220687850914653050589269181293 2 15 [2, 2, 11, 19, 5355904189, 100913142982420526458823] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_5355904189 | exact pr_100913142982420526458823 | norm_num

theorem pr_903684441375701829306101178538362587 : Nat.Prime 903684441375701829306101178538362587 := by
  refine lucas_cert 903684441375701829306101178538362587 2 15 [2, 451842220687850914653050589269181293] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact pr_451842220687850914653050589269181293 | norm_num

theorem pr_277567056257634613875706334172016107442880812949997567784111 : Nat.Prime 277567056257634613875706334172016107442880812949997567784111 := by
  refine lucas_cert 277567056257634613875706334172016107442880812949997567784111 3 25 [2, 3, 5, 13, 13, 47, 47, 27425050702509731, 903684441375701829306101178538362587] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_27425050702509731 | exact pr_903684441375701829306101178538362587 | norm_num

theorem pr_5397346292805549782720214077673687806275517530364350655459511599582614673 : Nat.Prime 5397346292805549782720214077673687806275517530364350655459511599582614673 := by
  refine lucas_cert 5397346292805549782720214077673687806275517530364350655459511599582614673 3 31 [2, 2, 2, 2, 1215324858247, 277567056257634613875706334172016107442880812949997567784111] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1215324858247 | exact pr_277567056257634613875706334172016107442880812949997567784111 | norm_num

theorem pr_1694723 : Nat.Prime 1694723 := by
  refine lucas_cert 1694723 2 3 [2, 847361] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | norm_num

theorem pr_61010029 : Nat.Prime 61010029 := by
  refine lucas_cert 61010029 2 4 [2, 2, 3, 3, 1694723] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1694723 | norm_num

theorem pr_299250793 : Nat.Prime 299250793 := by
  refine lucas_cert 299250793 5 4 [2, 2, 2, 3, 3, 23, 157, 1151] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_63406455024013 : Nat.Prime 63406455024013 := by
  refine lucas_cert 63406455024013 2 6 [2, 2, 3, 17657, 299250793] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_299250793 | norm_num

theorem pr_39438815024936087 : Nat.Prime 39438815024936087 := by
  refine lucas_cert 39438815024936087 5 7 [2, 311, 63406455024013] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_63406455024013 | norm_num

theorem pr_2330021 : Nat.Prime 2330021 := by
  refine lucas_cert 2330021 13 3 [2, 2, 5, 7, 11, 17, 89] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_27560481657312133 : Nat.Prime 27560481657312133 := by
  refine lucas_cert 27560481657312133 5 7 [2, 2, 3, 3, 23, 67, 213217, 2330021] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2330021 | norm_num

theorem pr_7587124995441457093571 : Nat.Prime 7587124995441457093571 := by
  refine lucas_cert 7587124995441457093571 2 10 [2, 5, 27529, 27560481657312133] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_27560481657312133 | norm_num

theorem pr_122049815837419282165390090099 : Nat.Prime 122049815837419282165390090099 := by
  refine lucas_cert 122049815837419282165390090099 2 13 [2, 3, 3, 3, 3, 109, 911, 7587124995441457093571] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_7587124995441457093571 | norm_num

theorem pr_7655034376952863891802215836327225585153509914521839 : Nat.Prime 7655034376952863891802215836327225585153509914521839 := by
  refine lucas_cert 7655034376952863891802215836327225585153509914521839 11 22 [2, 647, 1229, 39438815024936087, 122049815837419282165390090099] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_39438815024936087 | exact pr_122049815837419282165390090099 | norm_num

theorem pr_38861888267273083229879302456994515264652230672912208870326372511 : Nat.Prime 38861888267273083229879302456994515264652230672912208870326372511 := by
  refine lucas_cert 38861888267273083229879302456994515264652230672912208870326372511 7 27 [2, 5, 53, 157, 61010029, 7655034376952863891802215836327225585153509914521839] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_61010029 | exact pr_7655034376952863891802215836327225585153509914521839 | norm_num

theorem pr_1030893141925860008499560888835674370998623848299590975192766715520279329623 : Nat.Prime 1030893141925860008499560888835674370998623848299590975192766715520279329623 := by
  refine lucas_cert 1030893141925860008499560888835674370998623848299590975192766715520279329623 5 32 [2, 29, 21187, 21587, 38861888267273083229879302456994515264652230672912208870326372511] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_38861888267273083229879302456994515264652230672912208870326372511 | norm_num

theorem pr_201501683 : Nat.Prime 201501683 := by
  refine lucas_cert 201501683 2 4 [2, 613, 164357] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_390913265021 : Nat.Prime 390913265021 := by
  refine lucas_cert 390913265021 2 5 [2, 2, 5, 97, 201501683] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_201501683 | norm_num

theorem pr_3372221 : Nat.Prime 3372221 := by
  refine lucas_cert 3372221 2 3 [2, 2, 5, 103, 1637] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_27199637 : Nat.Prime 27199637 := by
  refine lucas_cert 27199637 2 4 [2, 2, 1069, 6361] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_10771056253 : Nat.Prime 10771056253 := by
  refine lucas_cert 10771056253 2 5 [2, 2, 3, 3, 11, 27199637] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_27199637 | norm_num

theorem pr_3995462029740270431 : Nat.Prime 3995462029740270431 := by
  refine lucas_cert 3995462029740270431 11 8 [2, 5, 11, 3372221, 10771056253] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_3372221 | exact pr_10771056253 | norm_num

theorem pr_2157395587 : Nat.Prime 2157395587 := by
  refine lucas_cert 2157395587 3 4 [2, 3, 31, 2423, 4787] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_549534880815181 : Nat.Prime 549534880815181 := by
  refine lucas_cert 549534880815181 6 7 [2, 2, 3, 5, 13, 41, 73, 1721, 136777] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_667525515075008512511 : Nat.Prime 667525515075008512511 := by
  refine lucas_cert 667525515075008512511 19 9 [2, 5, 7, 7, 37, 67, 549534880815181] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_549534880815181 | norm_num

theorem pr_3235388996397767669930232395461819513 : Nat.Prime 3235388996397767669930232395461819513 := by
  refine lucas_cert 3235388996397767669930232395461819513 5 16 [2, 2, 2, 3, 3, 3, 3, 3467, 2157395587, 667525515075008512511] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2157395587 | exact pr_667525515075008512511 | norm_num

theorem pr_2750080646938102519440697536142546586051 : Nat.Prime 2750080646938102519440697536142546586051 := by
  refine lucas_cert 2750080646938102519440697536142546586051 2 17 [2, 5, 5, 17, 3235388996397767669930232395461819513] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_3235388996397767669930232395461819513 | norm_num

theorem pr_198962376391690981640415251545285153602734402721821058212203976095413910573021 : Nat.Prime 198962376391690981640415251545285153602734402721821058212203976095413910573021 := by
  refine lucas_cert 198962376391690981640415251545285153602734402721821058212203976095413910573021 2 33 [2, 2, 3, 3, 5, 257339, 390913265021, 3995462029740270431, 2750080646938102519440697536142546586051] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_390913265021 | exact pr_3995462029740270431 | exact pr_2750080646938102519440697536142546586051 | norm_num

theorem pr_186751297 : Nat.Prime 186751297 := by
  refine lucas_cert 186751297 5 4 [2, 2, 2, 2, 2, 2, 3, 3, 349, 929] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_252881798780671 : Nat.Prime 252881798780671 := by
  refine lucas_cert 252881798780671 7 6 [2, 3, 5, 45137, 186751297] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_186751297 | norm_num

theorem pr_9008921 : Nat.Prime 9008921 := by
  refine lucas_cert 9008921 3 3 [2, 2, 2, 5, 225223] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_136389830910040889 : Nat.Prime 136389830910040889 := by
  refine lucas_cert 136389830910040889 3 8 [2, 2, 2, 21023, 90017, 9008921] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_9008921 | norm_num

theorem pr_139390407190061788559 : Nat.Prime 139390407190061788559 := by
  refine lucas_cert 139390407190061788559 13 9 [2, 7, 73, 136389830910040889] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_136389830910040889 | norm_num

theorem pr_1685323 : Nat.Prime 1685323 := by
  refine lucas_cert 1685323 2 3 [2, 3, 3, 93629] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_61115423 : Nat.Prime 61115423 := by
  refine lucas_cert 61115423 5 4 [2, 3121, 9791] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_1321924127 : Nat.Prime 1321924127 := by
  refine lucas_cert 1321924127 15 4 [2, 19, 23, 149, 10151] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_5827519 : Nat.Prime 5827519 := by
  refine lucas_cert 5827519 6 3 [2, 3, 3, 3, 311, 347] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_5066922875159 : Nat.Prime 5066922875159 := by
  refine lucas_cert 5066922875159 13 6 [2, 17, 107, 239, 5827519] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_5827519 | norm_num

theorem pr_6876901788225340618099912755158481941297 : Nat.Prime 6876901788225340618099912755158481941297 := by
  refine lucas_cert 6876901788225340618099912755158481941297 3 17 [2, 2, 2, 2, 7, 89, 1685323, 61115423, 1321924127, 5066922875159] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1685323 | exact pr_61115423 | exact pr_1321924127 | exact pr_5066922875159 | norm_num

theorem pr_39195588149163123383161804554421175259738677336198748467804183290796540382737503 : Nat.Prime 39195588149163123383161804554421175259738677336198748467804183290796540382737503 := by
  refine lucas_cert 39195588149163123383161804554421175259738677336198748467804183290796540382737503 3 34 [2, 3, 3, 13, 691, 252881798780671, 139390407190061788559, 6876901788225340618099912755158481941297] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_252881798780671 | exact pr_139390407190061788559 | exact pr_6876901788225340618099912755158481941297 | norm_num

theorem pr_4813583 : Nat.Prime 4813583 := by
  refine lucas_cert 4813583 5 3 [2, 191, 12601] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_45251303 : Nat.Prime 45251303 := by
  refine lucas_cert 45251303 5 4 [2, 113, 200227] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | norm_num

theorem pr_34059819347 : Nat.Prime 34059819347 := by
  refine lucas_cert 34059819347 2 5 [2, 7, 7, 37, 43, 218447] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_96514351 : Nat.Prime 96514351 := by
  refine lucas_cert 96514351 3 4 [2, 3, 5, 5, 643429] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_253544513 : Nat.Prime 253544513 := by
  refine lucas_cert 253544513 5 4 [2, 2, 2, 2, 2, 2, 13, 19, 43, 373] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_24631051 : Nat.Prime 24631051 := by
  refine lucas_cert 24631051 3 4 [2, 3, 5, 5, 31, 5297] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_248128667 : Nat.Prime 248128667 := by
  refine lucas_cert 248128667 2 4 [2, 83, 1033, 1447] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_334255119830369 : Nat.Prime 334255119830369 := by
  refine lucas_cert 334255119830369 3 7 [2, 2, 2, 2, 2, 11, 43, 89, 248128667] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_248128667 | norm_num

theorem pr_1399619333603998131929231 : Nat.Prime 1399619333603998131929231 := by
  refine lucas_cert 1399619333603998131929231 7 11 [2, 5, 17, 24631051, 334255119830369] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_24631051 | exact pr_334255119830369 | norm_num

theorem pr_3419829671559207678220579900127302187899 : Nat.Prime 3419829671559207678220579900127302187899 := by
  refine lucas_cert 3419829671559207678220579900127302187899 2 17 [2, 3, 3, 535387, 253544513, 1399619333603998131929231] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_253544513 | exact pr_1399619333603998131929231 | norm_num

theorem pr_466708574771447243212674010920865982696976182508287 : Nat.Prime 466708574771447243212674010920865982696976182508287 := by
  refine lucas_cert 466708574771447243212674010920865982696976182508287 7 22 [2, 7, 101, 96514351, 3419829671559207678220579900127302187899] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_96514351 | exact pr_3419829671559207678220579900127302187899 | norm_num

theorem pr_63584038977645339670259394851066401933826546477575826201714357 : Nat.Prime 63584038977645339670259394851066401933826546477575826201714357 := by
  refine lucas_cert 63584038977645339670259394851066401933826546477575826201714357 2 26 [2, 2, 34059819347, 466708574771447243212674010920865982696976182508287] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_34059819347 | exact pr_466708574771447243212674010920865982696976182508287 | norm_num

theorem pr_7799922041683461553249199106329813876687996789903550945093032474868511536164701583 : Nat.Prime 7799922041683461553249199106329813876687996789903550945093032474868511536164701583 := by
  refine lucas_cert 7799922041683461553249199106329813876687996789903550945093032474868511536164701583 5 35 [2, 193, 1459, 4813583, 45251303, 63584038977645339670259394851066401933826546477575826201714357] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_4813583 | exact pr_45251303 | exact pr_63584038977645339670259394851066401933826546477575826201714357 | norm_num

theorem pr_30526409 : Nat.Prime 30526409 := by
  refine lucas_cert 30526409 3 4 [2, 2, 2, 11, 346891] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1128623 : Nat.Prime 1128623 := by
  refine lucas_cert 1128623 5 3 [2, 11, 29, 29, 61] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_12171070433 : Nat.Prime 12171070433 := by
  refine lucas_cert 12171070433 3 5 [2, 2, 2, 2, 2, 337, 1128623] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1128623 | norm_num

theorem pr_973685634641 : Nat.Prime 973685634641 := by
  refine lucas_cert 973685634641 3 5 [2, 2, 2, 2, 5, 12171070433] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_12171070433 | norm_num

theorem pr_5842113807847 : Nat.Prime 5842113807847 := by
  refine lucas_cert 5842113807847 5 6 [2, 3, 973685634641] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_973685634641 | norm_num

theorem pr_940662112656676859 : Nat.Prime 940662112656676859 := by
  refine lucas_cert 940662112656676859 7 8 [2, 7, 7, 31, 53, 5842113807847] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_5842113807847 | norm_num

theorem pr_1881324225313353719 : Nat.Prime 1881324225313353719 := by
  refine lucas_cert 1881324225313353719 13 8 [2, 940662112656676859] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact pr_940662112656676859 | norm_num

theorem pr_49390487 : Nat.Prime 49390487 := by
  refine lucas_cert 49390487 5 4 [2, 37, 41, 73, 223] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_14915506871 : Nat.Prime 14915506871 := by
  refine lucas_cert 14915506871 11 5 [2, 5, 11, 47, 241, 11971] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2618813 : Nat.Prime 2618813 := by
  refine lucas_cert 2618813 2 3 [2, 2, 7, 93529] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_7542181441 : Nat.Prime 7542181441 := by
  refine lucas_cert 7542181441 19 5 [2, 2, 2, 2, 2, 2, 3, 3, 5, 2618813] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2618813 | norm_num

theorem pr_217576850209969 : Nat.Prime 217576850209969 := by
  refine lucas_cert 217576850209969 7 6 [2, 2, 2, 2, 3, 601, 7542181441] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_7542181441 | norm_num

theorem pr_2148368080831592732874413339 : Nat.Prime 2148368080831592732874413339 := by
  refine lucas_cert 2148368080831592732874413339 2 12 [2, 331, 14915506871, 217576850209969] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_14915506871 | exact pr_217576850209969 | norm_num

theorem pr_7427626203726941104362972925675426511 : Nat.Prime 7427626203726941104362972925675426511 := by
  refine lucas_cert 7427626203726941104362972925675426511 7 16 [2, 5, 7, 49390487, 2148368080831592732874413339] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_49390487 | exact pr_2148368080831592732874413339 | norm_num

theorem pr_169492779966913902214365421963845967751634171587 : Nat.Prime 169492779966913902214365421963845967751634171587 := by
  refine lucas_cert 169492779966913902214365421963845967751634171587 2 20 [2, 13, 37, 1693, 14011, 7427626203726941104362972925675426511] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_7427626203726941104362972925675426511 | norm_num

theorem pr_1645783550795210387735581011435590727981167322669649249414629852197255934130751871517 : Nat.Prime 1645783550795210387735581011435590727981167322669649249414629852197255934130751871517 := by
  refine lucas_cert 1645783550795210387735581011435590727981167322669649249414629852197255934130751871517 2 35 [2, 2, 3, 101, 599, 232891, 30526409, 1881324225313353719, 169492779966913902214365421963845967751634171587] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_30526409 | exact pr_1881324225313353719 | exact pr_169492779966913902214365421963845967751634171587 | norm_num

theorem pr_154107001 : Nat.Prime 154107001 := by
  refine lucas_cert 154107001 7 4 [2, 2, 2, 3, 3, 5, 5, 5, 17123] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_401538493 : Nat.Prime 401538493 := by
  refine lucas_cert 401538493 5 4 [2, 2, 3, 3, 3, 719, 5171] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_19888291 : Nat.Prime 19888291 := by
  refine lucas_cert 19888291 10 4 [2, 3, 3, 5, 137, 1613] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_57958195560649 : Nat.Prime 57958195560649 := by
  refine lucas_cert 57958195560649 7 6 [2, 2, 2, 3, 257, 32429, 289759] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_7020117007 : Nat.Prime 7020117007 := by
  refine lucas_cert 7020117007 6 5 [2, 3, 7, 7, 41, 59, 9871] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_264022783 : Nat.Prime 264022783 := by
  refine lucas_cert 264022783 3 4 [2, 3, 47, 257, 3643] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_12734374870529046650977631 : Nat.Prime 12734374870529046650977631 := by
  refine lucas_cert 12734374870529046650977631 11 11 [2, 5, 173, 6311, 9661, 457267, 264022783] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_264022783 | norm_num

theorem pr_13409520240317157522303669083950562551 : Nat.Prime 13409520240317157522303669083950562551 := by
  refine lucas_cert 13409520240317157522303669083950562551 3 16 [2, 3, 5, 5, 7020117007, 12734374870529046650977631] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_7020117007 | exact pr_12734374870529046650977631 | norm_num

theorem pr_25346159839747946261454342212385265478420399668380803509630200472741 : Nat.Prime 25346159839747946261454342212385265478420399668380803509630200472741 := by
  refine lucas_cert 25346159839747946261454342212385265478420399668380803509630200472741 17 28 [2, 2, 3, 5, 11, 13, 383, 499, 19888291, 57958195560649, 13409520240317157522303669083950562551] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_19888291 | exact pr_57958195560649 | exact pr_13409520240317157522303669083950562551 | norm_num

theorem pr_367009731827331916465034565550136732339800312955331782619462457039988073311157667213243 : Nat.Prime 367009731827331916465034565550136732339800312955331782619462457039988073311157667213243 := by
  refine lucas_cert 367009731827331916465034565550136732339800312955331782619462457039988073311157667213243 2 36 [2, 3, 3, 13, 154107001, 401538493, 25346159839747946261454342212385265478420399668380803509630200472741] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_154107001 | exact pr_401538493 | exact pr_25346159839747946261454342212385265478420399668380803509630200472741 | norm_num

theorem pr_30029893 : Nat.Prime 30029893 := by
  refine lucas_cert 30029893 2 4 [2, 2, 3, 197, 12703] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_24144033973 : Nat.Prime 24144033973 := by
  refine lucas_cert 24144033973 5 5 [2, 2, 3, 67, 30029893] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_30029893 | norm_num

theorem pr_74619019 : Nat.Prime 74619019 := by
  refine lucas_cert 74619019 2 4 [2, 3, 3, 17, 43, 53, 107] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_492827779 : Nat.Prime 492827779 := by
  refine lucas_cert 492827779 2 4 [2, 3, 3, 1973, 13877] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_8870900023 : Nat.Prime 8870900023 := by
  refine lucas_cert 8870900023 3 5 [2, 3, 3, 492827779] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_492827779 | norm_num

theorem pr_2148650285001393320503 : Nat.Prime 2148650285001393320503 := by
  refine lucas_cert 2148650285001393320503 3 9 [2, 3, 541, 74619019, 8870900023] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_74619019 | exact pr_8870900023 | norm_num

theorem pr_1259873 : Nat.Prime 1259873 := by
  refine lucas_cert 1259873 3 3 [2, 2, 2, 2, 2, 39371] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1012147 : Nat.Prime 1012147 := by
  refine lucas_cert 1012147 11 3 [2, 3, 17, 9923] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_2855497 : Nat.Prime 2855497 := by
  refine lucas_cert 2855497 5 3 [2, 2, 2, 3, 7, 23, 739] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_8305478288582200200237527 : Nat.Prime 8305478288582200200237527 := by
  refine lucas_cert 8305478288582200200237527 5 11 [2, 71, 21031, 962257, 1012147, 2855497] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1012147 | exact pr_2855497 | norm_num

theorem pr_62783087087225533877243123124427 : Nat.Prime 62783087087225533877243123124427 := by
  refine lucas_cert 62783087087225533877243123124427 2 14 [2, 3, 1259873, 8305478288582200200237527] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_1259873 | exact pr_8305478288582200200237527 | norm_num

theorem pr_464845976793817852827108083613257509 : Nat.Prime 464845976793817852827108083613257509 := by
  refine lucas_cert 464845976793817852827108083613257509 10 15 [2, 2, 3, 617, 62783087087225533877243123124427] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_62783087087225533877243123124427 | norm_num

theorem pr_287651934869698885001834225721433254537120611042853621223777 : Nat.Prime 287651934869698885001834225721433254537120611042853621223777 := by
  refine lucas_cert 287651934869698885001834225721433254537120611042853621223777 5 25 [2, 2, 2, 2, 2, 3, 3, 2148650285001393320503, 464845976793817852827108083613257509] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_2148650285001393320503 | exact pr_464845976793817852827108083613257509 | norm_num

theorem pr_25895531997599264776981144614976556737196233450182305708502779975431241737121049973 : Nat.Prime 25895531997599264776981144614976556737196233450182305708502779975431241737121049973 := by
  refine lucas_cert 25895531997599264776981144614976556737196233450182305708502779975431241737121049973 6 35 [2, 2, 3, 3, 7, 7, 7, 643, 469613, 24144033973, 287651934869698885001834225721433254537120611042853621223777] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_24144033973 | exact pr_287651934869698885001834225721433254537120611042853621223777 | norm_num

theorem pr_83311209124804345037562846379881038241134671040860314654617977748077292641632790457335493 : Nat.Prime 83311209124804345037562846379881038241134671040860314654617977748077292641632790457335493 := by
  refine lucas_cert 83311209124804345037562846379881038241134671040860314654617977748077292641632790457335493 2 37 [2, 2, 191, 4211, 25895531997599264776981144614976556737196233450182305708502779975431241737121049973] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_25895531997599264776981144614976556737196233450182305708502779975431241737121049973 | norm_num

theorem pr_1241869 : Nat.Prime 1241869 := by
  refine lucas_cert 1241869 2 3 [2, 2, 3, 37, 2797] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1245401 : Nat.Prime 1245401 := by
  refine lucas_cert 1245401 3 3 [2, 2, 2, 5, 5, 13, 479] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_1403407 : Nat.Prime 1403407 := by
  refine lucas_cert 1403407 3 3 [2, 3, 3, 3, 3, 8663] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_8420443 : Nat.Prime 8420443 := by
  refine lucas_cert 8420443 2 3 [2, 3, 1403407] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> first | exact pr_1403407 | norm_num

theorem pr_198460279 : Nat.Prime 198460279 := by
  refine lucas_cert 198460279 19 4 [2, 3, 3, 17, 648563] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_11209896217196768677 : Nat.Prime 11209896217196768677 := by
  refine lucas_cert 11209896217196768677 2 8 [2, 2, 3, 13, 43, 8420443, 198460279] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_8420443 | exact pr_198460279 | norm_num

theorem pr_406752091 : Nat.Prime 406752091 := by
  refine lucas_cert 406752091 3 4 [2, 3, 5, 229, 59207] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_165141348947 : Nat.Prime 165141348947 := by
  refine lucas_cert 165141348947 7 5 [2, 7, 29, 406752091] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> first | exact pr_406752091 | norm_num

theorem pr_1959521 : Nat.Prime 1959521 := by
  refine lucas_cert 1959521 3 3 [2, 2, 2, 2, 2, 5, 37, 331] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_142855451 : Nat.Prime 142855451 := by
  refine lucas_cert 142855451 2 4 [2, 5, 5, 29, 83, 1187] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | norm_num

theorem pr_285710903 : Nat.Prime 285710903 := by
  refine lucas_cert 285710903 5 4 [2, 142855451] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl <;> first | exact pr_142855451 | norm_num

theorem pr_976223624397842099611 : Nat.Prime 976223624397842099611 := by
  refine lucas_cert 976223624397842099611 3 9 [2, 3, 3, 5, 40813, 930211, 285710903] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_285710903 | norm_num

theorem pr_225515399362837300732501963961591 : Nat.Prime 225515399362837300732501963961591 := by
  refine lucas_cert 225515399362837300732501963961591 7 14 [2, 5, 11789, 1959521, 976223624397842099611] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1959521 | exact pr_976223624397842099611 | norm_num

theorem pr_3534481399392180298346540279379387466171382615363 : Nat.Prime 3534481399392180298346540279379387466171382615363 := by
  refine lucas_cert 3534481399392180298346540279379387466171382615363 5 21 [2, 7, 6779, 165141348947, 225515399362837300732501963961591] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl <;> first | exact pr_165141348947 | exact pr_225515399362837300732501963961591 | norm_num

theorem pr_27340599141007076342387440904789078770722383711818027297 : Nat.Prime 27340599141007076342387440904789078770722383711818027297 := by
  refine lucas_cert 27340599141007076342387440904789078770722383711818027297 5 24 [2, 2, 2, 2, 2, 3, 3, 3, 7, 1279, 3534481399392180298346540279379387466171382615363] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_3534481399392180298346540279379387466171382615363 | norm_num

theorem pr_42323247470278954178015758520613493937078249985894306255757 : Nat.Prime 42323247470278954178015758520613493937078249985894306255757 := by
  refine lucas_cert 42323247470278954178015758520613493937078249985894306255757 2 25 [2, 2, 3, 3, 43, 27340599141007076342387440904789078770722383711818027297] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_27340599141007076342387440904789078770722383711818027297 | norm_num

theorem pr_19078266889580195013601891820992757757219839668357012055907516904309700014933909014729740867 : Nat.Prime 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729740867 := by
  refine lucas_cert 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729740867 2 38 [2, 13, 1241869, 1245401, 11209896217196768677, 42323247470278954178015758520613493937078249985894306255757] (by norm_num) ?_ (by norm_num) (by norm_num)
    (by decide +kernel) (by decide +kernel)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact pr_1241869 | exact pr_1245401 | exact pr_11209896217196768677 | exact pr_42323247470278954178015758520613493937078249985894306255757 | norm_num

theorem h_1 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (1 - 1) ∧
    (primorial (Nat.nth Nat.Prime (1 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (1 - 1) = 2 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨3, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 2 2 (by norm_num) (by decide +kernel)]
  exact (by norm_num)

theorem h_2 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (2 - 1) ∧
    (primorial (Nat.nth Nat.Prime (2 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (2 - 1) = 3 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨5, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 3 6 (by norm_num) (by decide +kernel)]
  exact (by norm_num)

theorem h_3 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (3 - 1) ∧
    (primorial (Nat.nth Nat.Prime (3 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (3 - 1) = 5 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨7, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 5 30 (by norm_num) (by decide +kernel)]
  exact (by norm_num)

theorem h_4 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (4 - 1) ∧
    (primorial (Nat.nth Nat.Prime (4 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (4 - 1) = 7 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨13, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 7 210 (by norm_num) (by decide +kernel)]
  exact (by norm_num)

theorem h_5 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (5 - 1) ∧
    (primorial (Nat.nth Nat.Prime (5 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (5 - 1) = 11 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨23, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 11 2310 (by norm_num) (by decide +kernel)]
  exact (by norm_num)

theorem h_6 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (6 - 1) ∧
    (primorial (Nat.nth Nat.Prime (6 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (6 - 1) = 13 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨17, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 13 30030 (by norm_num) (by decide +kernel)]
  exact (by norm_num)

theorem h_7 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (7 - 1) ∧
    (primorial (Nat.nth Nat.Prime (7 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (7 - 1) = 17 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨19, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 17 510510 (by norm_num) (by decide +kernel)]
  exact (by norm_num)

theorem h_8 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (8 - 1) ∧
    (primorial (Nat.nth Nat.Prime (8 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (8 - 1) = 19 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨23, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 19 9699690 (by norm_num) (by decide +kernel)]
  exact pr_9699713

theorem h_9 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (9 - 1) ∧
    (primorial (Nat.nth Nat.Prime (9 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (9 - 1) = 23 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨37, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 23 223092870 (by norm_num) (by decide +kernel)]
  exact pr_223092907

theorem h_10 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (10 - 1) ∧
    (primorial (Nat.nth Nat.Prime (10 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (10 - 1) = 29 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨61, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 29 6469693230 (by norm_num) (by decide +kernel)]
  exact pr_6469693291

theorem h_11 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (11 - 1) ∧
    (primorial (Nat.nth Nat.Prime (11 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (11 - 1) = 31 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨67, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 31 200560490130 (by norm_num) (by decide +kernel)]
  exact pr_200560490197

theorem h_12 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (12 - 1) ∧
    (primorial (Nat.nth Nat.Prime (12 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (12 - 1) = 37 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨61, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 37 7420738134810 (by norm_num) (by decide +kernel)]
  exact pr_7420738134871

theorem h_13 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (13 - 1) ∧
    (primorial (Nat.nth Nat.Prime (13 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (13 - 1) = 41 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨71, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 41 304250263527210 (by norm_num) (by decide +kernel)]
  exact pr_304250263527281

theorem h_14 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (14 - 1) ∧
    (primorial (Nat.nth Nat.Prime (14 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (14 - 1) = 43 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨47, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 43 13082761331670030 (by norm_num) (by decide +kernel)]
  exact pr_13082761331670077

theorem h_15 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (15 - 1) ∧
    (primorial (Nat.nth Nat.Prime (15 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (15 - 1) = 47 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨107, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 47 614889782588491410 (by norm_num) (by decide +kernel)]
  exact pr_614889782588491517

theorem h_16 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (16 - 1) ∧
    (primorial (Nat.nth Nat.Prime (16 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (16 - 1) = 53 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨59, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 53 32589158477190044730 (by norm_num) (by decide +kernel)]
  exact pr_32589158477190044789

theorem h_17 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (17 - 1) ∧
    (primorial (Nat.nth Nat.Prime (17 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (17 - 1) = 59 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨61, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 59 1922760350154212639070 (by norm_num) (by decide +kernel)]
  exact pr_1922760350154212639131

theorem h_18 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (18 - 1) ∧
    (primorial (Nat.nth Nat.Prime (18 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (18 - 1) = 61 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨109, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 61 117288381359406970983270 (by norm_num) (by decide +kernel)]
  exact pr_117288381359406970983379

theorem h_19 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (19 - 1) ∧
    (primorial (Nat.nth Nat.Prime (19 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (19 - 1) = 67 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨89, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 67 7858321551080267055879090 (by norm_num) (by decide +kernel)]
  exact pr_7858321551080267055879179

theorem h_20 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (20 - 1) ∧
    (primorial (Nat.nth Nat.Prime (20 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (20 - 1) = 71 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨103, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 71 557940830126698960967415390 (by norm_num) (by decide +kernel)]
  exact pr_557940830126698960967415493

theorem h_21 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (21 - 1) ∧
    (primorial (Nat.nth Nat.Prime (21 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (21 - 1) = 73 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨79, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 73 40729680599249024150621323470 (by norm_num) (by decide +kernel)]
  exact pr_40729680599249024150621323549

theorem h_22 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (22 - 1) ∧
    (primorial (Nat.nth Nat.Prime (22 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (22 - 1) = 79 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨151, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 79 3217644767340672907899084554130 (by norm_num) (by decide +kernel)]
  exact pr_3217644767340672907899084554281

theorem h_23 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (23 - 1) ∧
    (primorial (Nat.nth Nat.Prime (23 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (23 - 1) = 83 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨197, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 83 267064515689275851355624017992790 (by norm_num) (by decide +kernel)]
  exact pr_267064515689275851355624017992987

theorem h_24 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (24 - 1) ∧
    (primorial (Nat.nth Nat.Prime (24 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (24 - 1) = 89 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨101, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 89 23768741896345550770650537601358310 (by norm_num) (by decide +kernel)]
  exact pr_23768741896345550770650537601358411

theorem h_25 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (25 - 1) ∧
    (primorial (Nat.nth Nat.Prime (25 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (25 - 1) = 97 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨103, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 97 2305567963945518424753102147331756070 (by norm_num) (by decide +kernel)]
  exact pr_2305567963945518424753102147331756173

theorem h_26 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (26 - 1) ∧
    (primorial (Nat.nth Nat.Prime (26 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (26 - 1) = 101 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨233, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 101 232862364358497360900063316880507363070 (by norm_num) (by decide +kernel)]
  exact pr_232862364358497360900063316880507363303

theorem h_27 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (27 - 1) ∧
    (primorial (Nat.nth Nat.Prime (27 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (27 - 1) = 103 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨223, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 103 23984823528925228172706521638692258396210 (by norm_num) (by decide +kernel)]
  exact pr_23984823528925228172706521638692258396433

theorem h_28 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (28 - 1) ∧
    (primorial (Nat.nth Nat.Prime (28 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (28 - 1) = 107 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨127, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 107 2566376117594999414479597815340071648394470 (by norm_num) (by decide +kernel)]
  exact pr_2566376117594999414479597815340071648394597

theorem h_29 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (29 - 1) ∧
    (primorial (Nat.nth Nat.Prime (29 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (29 - 1) = 109 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨223, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 109 279734996817854936178276161872067809674997230 (by norm_num) (by decide +kernel)]
  exact pr_279734996817854936178276161872067809674997453

theorem h_30 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (30 - 1) ∧
    (primorial (Nat.nth Nat.Prime (30 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (30 - 1) = 113 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨191, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 113 31610054640417607788145206291543662493274686990 (by norm_num) (by decide +kernel)]
  exact pr_31610054640417607788145206291543662493274687181

theorem h_31 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (31 - 1) ∧
    (primorial (Nat.nth Nat.Prime (31 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (31 - 1) = 127 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨163, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 127 4014476939333036189094441199026045136645885247730 (by norm_num) (by decide +kernel)]
  exact pr_4014476939333036189094441199026045136645885247893

theorem h_32 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (32 - 1) ∧
    (primorial (Nat.nth Nat.Prime (32 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (32 - 1) = 131 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨229, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 131 525896479052627740771371797072411912900610967452630 (by norm_num) (by decide +kernel)]
  exact pr_525896479052627740771371797072411912900610967452859

theorem h_33 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (33 - 1) ∧
    (primorial (Nat.nth Nat.Prime (33 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (33 - 1) = 137 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨643, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 137 72047817630210000485677936198920432067383702541010310 (by norm_num) (by decide +kernel)]
  exact pr_72047817630210000485677936198920432067383702541010953

theorem h_34 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (34 - 1) ∧
    (primorial (Nat.nth Nat.Prime (34 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (34 - 1) = 139 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨239, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 139 10014646650599190067509233131649940057366334653200433090 (by norm_num) (by decide +kernel)]
  exact pr_10014646650599190067509233131649940057366334653200433329

theorem h_35 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (35 - 1) ∧
    (primorial (Nat.nth Nat.Prime (35 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (35 - 1) = 149 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨157, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 149 1492182350939279320058875736615841068547583863326864530410 (by norm_num) (by decide +kernel)]
  exact pr_1492182350939279320058875736615841068547583863326864530567

theorem h_36 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (36 - 1) ∧
    (primorial (Nat.nth Nat.Prime (36 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (36 - 1) = 151 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨317, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 151 225319534991831177328890236228992001350685163362356544091910 (by norm_num) (by decide +kernel)]
  exact pr_225319534991831177328890236228992001350685163362356544092227

theorem h_37 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (37 - 1) ∧
    (primorial (Nat.nth Nat.Prime (37 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (37 - 1) = 157 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨439, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 157 35375166993717494840635767087951744212057570647889977422429870 (by norm_num) (by decide +kernel)]
  exact pr_35375166993717494840635767087951744212057570647889977422430309

theorem h_38 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (38 - 1) ∧
    (primorial (Nat.nth Nat.Prime (38 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (38 - 1) = 163 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨239, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 163 5766152219975951659023630035336134306565384015606066319856068810 (by norm_num) (by decide +kernel)]
  exact pr_5766152219975951659023630035336134306565384015606066319856069049

theorem h_39 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (39 - 1) ∧
    (primorial (Nat.nth Nat.Prime (39 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (39 - 1) = 167 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨199, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 167 962947420735983927056946215901134429196419130606213075415963491270 (by norm_num) (by decide +kernel)]
  exact pr_962947420735983927056946215901134429196419130606213075415963491469

theorem h_40 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (40 - 1) ∧
    (primorial (Nat.nth Nat.Prime (40 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (40 - 1) = 173 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨191, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 173 166589903787325219380851695350896256250980509594874862046961683989710 (by norm_num) (by decide +kernel)]
  exact pr_166589903787325219380851695350896256250980509594874862046961683989901

theorem h_41 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (41 - 1) ∧
    (primorial (Nat.nth Nat.Prime (41 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (41 - 1) = 179 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨199, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 179 29819592777931214269172453467810429868925511217482600306406141434158090 (by norm_num) (by decide +kernel)]
  exact pr_29819592777931214269172453467810429868925511217482600306406141434158289

theorem h_42 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (42 - 1) ∧
    (primorial (Nat.nth Nat.Prime (42 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (42 - 1) = 181 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨383, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 181 5397346292805549782720214077673687806275517530364350655459511599582614290 (by norm_num) (by decide +kernel)]
  exact pr_5397346292805549782720214077673687806275517530364350655459511599582614673

theorem h_43 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (43 - 1) ∧
    (primorial (Nat.nth Nat.Prime (43 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (43 - 1) = 191 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨233, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 191 1030893141925860008499560888835674370998623848299590975192766715520279329390 (by norm_num) (by decide +kernel)]
  exact pr_1030893141925860008499560888835674370998623848299590975192766715520279329623

theorem h_44 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (44 - 1) ∧
    (primorial (Nat.nth Nat.Prime (44 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (44 - 1) = 193 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨751, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 193 198962376391690981640415251545285153602734402721821058212203976095413910572270 (by norm_num) (by decide +kernel)]
  exact pr_198962376391690981640415251545285153602734402721821058212203976095413910573021

theorem h_45 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (45 - 1) ∧
    (primorial (Nat.nth Nat.Prime (45 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (45 - 1) = 197 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨313, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 197 39195588149163123383161804554421175259738677336198748467804183290796540382737190 (by norm_num) (by decide +kernel)]
  exact pr_39195588149163123383161804554421175259738677336198748467804183290796540382737503

theorem h_46 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (46 - 1) ∧
    (primorial (Nat.nth Nat.Prime (46 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (46 - 1) = 199 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨773, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 199 7799922041683461553249199106329813876687996789903550945093032474868511536164700810 (by norm_num) (by decide +kernel)]
  exact pr_7799922041683461553249199106329813876687996789903550945093032474868511536164701583

theorem h_47 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (47 - 1) ∧
    (primorial (Nat.nth Nat.Prime (47 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (47 - 1) = 211 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨607, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 211 1645783550795210387735581011435590727981167322669649249414629852197255934130751870910 (by norm_num) (by decide +kernel)]
  exact pr_1645783550795210387735581011435590727981167322669649249414629852197255934130751871517

theorem h_48 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (48 - 1) ∧
    (primorial (Nat.nth Nat.Prime (48 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (48 - 1) = 223 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨313, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 223 367009731827331916465034565550136732339800312955331782619462457039988073311157667212930 (by norm_num) (by decide +kernel)]
  exact pr_367009731827331916465034565550136732339800312955331782619462457039988073311157667213243

theorem h_49 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (49 - 1) ∧
    (primorial (Nat.nth Nat.Prime (49 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (49 - 1) = 227 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨383, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 227 83311209124804345037562846379881038241134671040860314654617977748077292641632790457335110 (by norm_num) (by decide +kernel)]
  exact pr_83311209124804345037562846379881038241134671040860314654617977748077292641632790457335493

theorem h_50 : ∃ m : ℕ, 1 < m ∧ m < 8 * Nat.nth Nat.Prime (50 - 1) ∧
    (primorial (Nat.nth Nat.Prime (50 - 1)) + m).Prime := by
  have hN : Nat.nth Nat.Prime (50 - 1) = 229 := nth_eqD _ _ (by norm_num) (by decide +kernel)
  refine ⟨677, by norm_num, by rw [hN]; norm_num, ?_⟩
  rw [hN, primEq 229 19078266889580195013601891820992757757219839668357012055907516904309700014933909014729740190 (by norm_num) (by decide +kernel)]
  exact pr_19078266889580195013601891820992757757219839668357012055907516904309700014933909014729740867

end OMA.P_oeis_a097587_R1_H1

open OMA.P_oeis_a097587_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a097587_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact h_1
  · exact h_2
  · exact h_3
  · exact h_4
  · exact h_5
  · exact h_6
  · exact h_7
  · exact h_8
  · exact h_9
  · exact h_10
  · exact h_11
  · exact h_12
  · exact h_13
  · exact h_14
  · exact h_15
  · exact h_16
  · exact h_17
  · exact h_18
  · exact h_19
  · exact h_20
  · exact h_21
  · exact h_22
  · exact h_23
  · exact h_24
  · exact h_25
  · exact h_26
  · exact h_27
  · exact h_28
  · exact h_29
  · exact h_30
  · exact h_31
  · exact h_32
  · exact h_33
  · exact h_34
  · exact h_35
  · exact h_36
  · exact h_37
  · exact h_38
  · exact h_39
  · exact h_40
  · exact h_41
  · exact h_42
  · exact h_43
  · exact h_44
  · exact h_45
  · exact h_46
  · exact h_47
  · exact h_48
  · exact h_49
  · exact h_50

