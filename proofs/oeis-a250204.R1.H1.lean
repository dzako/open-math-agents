import OMAReductions.R_oeis_a250204_R1

namespace OMA.P_oeis_a250204_R1_H1

private def powModAux (m b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, e, acc =>
    if e = 0 then acc
    else
      let acc' := if e % 2 = 1 then (acc * b) % m else acc
      powModAux m ((b * b) % m) fuel (e / 2) acc'

private def powMod (m b e : ℕ) : ℕ :=
  powModAux m (b % m) 32 e (1 % m)

private lemma powModAux_eq (m : ℕ) :
    ∀ fuel b e acc, e < 2 ^ fuel →
      ((powModAux m b fuel e acc : ℕ) : ZMod m) = (acc : ZMod m) * (b : ZMod m) ^ e
  | 0, _, e, acc, hlt => by simp at hlt; simp [powModAux, hlt]
  | fuel + 1, b, e, acc, hlt => by
    unfold powModAux
    by_cases he : e = 0
    · simp [he]
    · rw [if_neg he]
      have hdiv_lt : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
        omega
      rw [powModAux_eq m fuel ((b * b) % m) (e / 2) _ hdiv_lt]
      have hmod : (((b * b) % m : ℕ) : ZMod m) = (b : ZMod m) * (b : ZMod m) := by
        rw [ZMod.natCast_mod, Nat.cast_mul]
      rw [hmod]
      have hsq : ((b : ZMod m) * (b : ZMod m)) ^ (e / 2) = (b : ZMod m) ^ (2 * (e / 2)) := by
        rw [← sq, ← pow_mul]
      rw [hsq]
      by_cases hodd : e % 2 = 1
      · rw [if_pos hodd, ZMod.natCast_mod, Nat.cast_mul]
        have heq : 1 + 2 * (e / 2) = e := by omega
        calc (acc : ZMod m) * (b : ZMod m) * (b : ZMod m) ^ (2 * (e / 2))
            = (acc : ZMod m) * ((b : ZMod m) ^ 1 * (b : ZMod m) ^ (2 * (e / 2))) := by ring
          _ = (acc : ZMod m) * (b : ZMod m) ^ (1 + 2 * (e / 2)) := by rw [pow_add]
          _ = (acc : ZMod m) * (b : ZMod m) ^ e := by rw [heq]
      · rw [if_neg hodd]
        have heq : 2 * (e / 2) = e := by omega
        rw [heq]

private lemma powMod_eq {m b e : ℕ} (he : e < 2 ^ 32) :
    ((powMod m b e : ℕ) : ZMod m) = (b : ZMod m) ^ e := by
  unfold powMod
  rw [powModAux_eq m 32 (b % m) e (1 % m) he, ZMod.natCast_mod, ZMod.natCast_mod]
  simp

private def smallPrimes : List ℕ := [2, 3, 5, 7]

private def isPrime116 (v : ℕ) : Bool :=
  decide (2 ≤ v) && smallPrimes.all (fun p => decide (p = v) || decide (v % p ≠ 0))

private lemma mem_small_prime {p : ℕ} (hp : p ∈ smallPrimes) : p.Prime := by
  simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  all_goals decide

private lemma isPrime116_of_prime {v : ℕ} (hv : v.Prime) : isPrime116 v = true := by
  simp only [isPrime116, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  refine ⟨hv.two_le, fun p hp => ?_⟩
  by_cases hmod : v % p = 0
  · left
    rcases hv.eq_one_or_self_of_dvd p (Nat.dvd_of_mod_eq_zero hmod) with h1 | hself
    · have := (mem_small_prime hp).two_le; omega
    · exact hself
  · right; exact hmod

private def witnesses : List (ℕ × ℕ) := [(1, 3), (1, 2), (1, 2), (0, 0), (1, 3), (1, 2), (1, 3), (4, 13), (0, 0), (1, 2), (1, 2), (1, 5), (1, 3), (0, 0), (2, 2), (1, 5), (1, 5), (1, 6), (0, 0), (5, 34), (1, 3), (4, 5), (1, 2), (0, 0), (1, 6), (1, 5), (1, 2), (2, 11), (0, 0), (1, 2), (2, 2), (1, 5), (1, 3), (0, 0), (1, 2), (2, 10), (1, 3), (1, 6), (0, 0), (1, 7), (5, 5), (5, 5), (2, 2), (0, 0), (1, 6), (1, 5), (1, 3), (3, 13), (0, 0), (2, 11), (1, 5), (1, 10), (7, 11), (0, 0), (1, 3), (1, 10), (2, 2), (1, 2), (0, 0), (2, 23), (1, 6), (1, 2), (1, 2), (0, 0), (2, 7), (1, 5), (8, 13), (1, 21), (0, 0), (1, 2), (2, 2), (1, 5), (1, 15), (0, 0), (7, 13), (1, 13), (1, 3), (4, 31), (0, 0), (4, 11), (1, 3), (2, 13), (1, 7), (0, 0), (2, 6), (5, 5), (1, 2), (2, 7), (0, 0), (1, 2), (1, 2), (2, 10), (3, 7), (0, 0), (1, 3), (1, 5), (9, 5), (2, 17), (0, 0), (1, 7), (1, 3), (1, 2), (1, 2), (0, 0), (1, 3), (6, 10), (1, 11), (2, 11), (0, 0), (1, 2), (3, 5), (1, 5), (4, 11), (0, 0), (1, 3), (2, 5)]

private def checkOne (n : ℕ) : Bool :=
  match witnesses.getD (n - 1) (0, 0) with
  | (k, a) =>
    let p := n * 6 ^ k + 1
    decide (0 < k) &&
    decide (p - 1 < 2 ^ 32) &&
    decide (powMod p a (p - 1) = 1) &&
    (List.range 117).all fun q =>
      !(decide (q = 2) || decide (q = 3) || (isPrime116 q && decide (n % q = 0))) ||
        decide (powMod p a ((p - 1) / q) ≠ 1)

private def checkAll : Bool :=
  (List.range 117).all fun n =>
    decide (n = 0) || decide (n % 5 = 4) || checkOne n

set_option maxRecDepth 8000 in
private lemma checkAll_eq : checkAll = true := by rfl

end OMA.P_oeis_a250204_R1_H1

theorem OMA.solution : OMA.R_oeis_a250204_R1.H1 := by
  intro n h1 _ hmod5 hle
  have hchk := OMA.P_oeis_a250204_R1_H1.checkAll_eq
  unfold OMA.P_oeis_a250204_R1_H1.checkAll at hchk
  rw [List.all_eq_true] at hchk
  have h := hchk n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h0 | h5) | hone
  · omega
  · exact absurd h5 hmod5
  · unfold OMA.P_oeis_a250204_R1_H1.checkOne at hone
    cases hget : OMA.P_oeis_a250204_R1_H1.witnesses.getD (n - 1) (0, 0) with
    | mk k a =>
      rw [hget] at hone
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
        Bool.not_eq_true'] at hone
      obtain ⟨⟨⟨hk, hlt32⟩, hpow1⟩, hall⟩ := hone
      set p := n * 6 ^ k + 1
      have hp1 : 1 < p := by
        have h6 : 1 ≤ 6 ^ k := Nat.one_le_pow k 6 (by omega)
        have : 1 ≤ n * 6 ^ k := Nat.mul_pos h1 h6
        omega
      refine ⟨k, hk, ?_⟩
      refine lucas_primality p (a : ZMod p) ?_ ?_
      · rw [← OMA.P_oeis_a250204_R1_H1.powMod_eq hlt32, hpow1]
        simp
      · intro q hq hdvd
        have hq_mem : q = 2 ∨ q = 3 ∨ q ∣ n := by
          have hd : q ∣ n * 6 ^ k := by simpa [p] using hdvd
          rcases hq.dvd_mul.mp hd with hdn | hd6
          · exact Or.inr (Or.inr hdn)
          · have hq6 : q ∣ 6 := hq.dvd_of_dvd_pow hd6
            have hq23 : q ∣ 2 * 3 := hq6
            rcases hq.dvd_mul.mp hq23 with h2 | h3
            · left; exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2
            · right; left; exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3
        have hq_le : q ≤ 116 := by
          rcases hq_mem with rfl | rfl | hdn
          · omega
          · omega
          · exact le_trans (Nat.le_of_dvd h1 hdn) hle
        have hq_cond : (decide (q = 2) || decide (q = 3) ||
            (OMA.P_oeis_a250204_R1_H1.isPrime116 q && decide (n % q = 0))) = true := by
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          rcases hq_mem with rfl | rfl | hdn
          · left; left; rfl
          · left; right; rfl
          · right; exact ⟨OMA.P_oeis_a250204_R1_H1.isPrime116_of_prime hq, Nat.mod_eq_zero_of_dvd hdn⟩
        have hq_res := hall q (List.mem_range.mpr (by omega))
        rcases hq_res with hfalse | hne1
        · rw [hq_cond] at hfalse; exact absurd hfalse (by decide)
        · have hdiv_lt : (p - 1) / q < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) hlt32
          rw [← OMA.P_oeis_a250204_R1_H1.powMod_eq hdiv_lt]
          have hpm_lt : OMA.P_oeis_a250204_R1_H1.powMod p a ((p - 1) / q) < p := by
            have haux : ∀ fuel b e acc, acc < p →
                OMA.P_oeis_a250204_R1_H1.powModAux p b fuel e acc < p := by
              intro fuel
              induction fuel with
              | zero => intro _ _ _ hacc; exact hacc
              | succ fuel ih =>
                intro b e acc hacc
                unfold OMA.P_oeis_a250204_R1_H1.powModAux
                split_ifs with he hodd
                · exact hacc
                · exact ih _ _ _ (Nat.mod_lt _ (by omega))
                · exact ih _ _ _ hacc
            exact haux 32 _ _ _ (Nat.mod_lt _ (by omega))
          intro heq1
          haveI : NeZero p := ⟨by omega⟩
          haveI : Fact (1 < p) := ⟨hp1⟩
          have hval := congrArg ZMod.val heq1
          rw [ZMod.val_natCast_of_lt hpm_lt, ZMod.val_one] at hval
          exact hne1 hval
