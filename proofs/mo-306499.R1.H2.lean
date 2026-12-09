import OMAReductions.R_mo_306499_R1

-- Step mo-306499.R1.H2: hypothesis H2 of reduction mo-306499.R1
-- Credit: @StefanSpengler
-- H2 := ∀ f : ℕ → ℕ, (∀ a g : ℕ, (∀ b k : ℕ, b ^ k = a → k = 1) → f (a ^ g) = ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x) → ∀ n : ℕ, 1 < n → (∃ K g : ℕ, ∀ k : ℕ, K ≤ k → ∃ a : ℕ, (∀ b j : ℕ, b ^ j = a → j = 1) ∧ f^[k] n = a ^ g) → ∃ k p : ℕ, 0 < p ∧ f^[k + p] n = f^[k] n

/-!
# No orbit of the exp-divisor game keeps one power forever without repeating

Suppose the orbit of `n` never repeats and from some point on every member is `a ^ g` with `a`
not a perfect power, for one fixed `g`. Then `g ≥ 2`, the members tend to infinity, so eventually
`g < a` and the one-step formula reads

  `a' ^ g = P * a ^ s`,  `P = ∏ d ∣ g, d`,  `s = σ(g) - g`

for consecutive roots `a`, `a'`.

* If `g ∣ s`, take a prime `q ∣ g`. Then `g` divides the exponent of `q` in `P`. But
  `P * P = g ^ τ(g)`, so that exponent is `τ(g) * v_q(g) / 2`, which lies strictly between `0`
  and `g` (write `g = q ^ k * m`; then `τ(g) * k ≤ (k + 1) * k * m < 2 * 2 ^ k * m ≤ 2 * g`).
* If `g ∤ s`, write `g = g' * d`, `s = s' * d` with `g'` and `s'` coprime and `g' ≥ 2`. For every
  prime `q` the differences `w i` of the exponents of `q` in consecutive roots satisfy
  `g' * w (i + 1) = s' * w i`, hence are divisible by every power of `g'`, hence vanish. So two
  consecutive roots are equal and the orbit repeats.
-/

namespace OMA.Aux_mo_306499_R1_H2

open Finset

theorem nonpow_two : ∀ b k : ℕ, b ^ k = 2 → k = 1 := fun _ _ h =>
  (Nat.prime_two.pow_eq_iff.mp h).2

/-- Without overlap the product over the union splits. -/
theorem prod_formula {a g : ℕ} (ha : 2 ≤ a) (h : g < a) :
    ∏ x ∈ g.divisors ∪ g.properDivisors.image (fun e => a ^ e), x
      = (∏ d ∈ g.divisors, d) * a ^ (∑ e ∈ g.properDivisors, e) := by
  have hdisj : Disjoint g.divisors (g.properDivisors.image (fun e => a ^ e)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx'
    have h1 : a ^ e ≤ g := Nat.divisor_le hx
    have h2 : 0 < e := Nat.pos_of_mem_properDivisors he
    have h3 : a ≤ a ^ e := Nat.le_self_pow h2.ne' a
    omega
  rw [Finset.prod_union hdisj,
    Finset.prod_image (fun x _ y _ hxy => Nat.pow_right_injective ha hxy),
    Finset.prod_pow_eq_pow_sum]

theorem mul_succ_lt_two_pow (k : ℕ) : k * (k + 1) < 2 ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h3 : k < 2 ^ k := Nat.lt_two_pow_self
    have h4 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have h5 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    nlinarith

theorem card_divisors_pow_mul_lt {q k m : ℕ} (hq : q.Prime) (hm : 0 < m)
    (hcop : Nat.Coprime (q ^ k) m) :
    (q ^ k * m).divisors.card * k < 2 * (q ^ k * m) := by
  have hcard : (q ^ k * m).divisors.card = (k + 1) * m.divisors.card := by
    rw [hcop.card_divisors_mul, Nat.divisors_prime_pow hq, card_map, card_range]
  have hle : m.divisors.card ≤ m := Nat.card_divisors_le_self m
  have h2 : 2 ^ k ≤ q ^ k := Nat.pow_le_pow_left hq.two_le k
  have h3 := mul_succ_lt_two_pow k
  rw [hcard]
  calc (k + 1) * m.divisors.card * k ≤ (k + 1) * m * k := by gcongr
    _ = k * (k + 1) * m := by ring
    _ < 2 ^ (k + 1) * m := Nat.mul_lt_mul_of_pos_right h3 hm
    _ = 2 * (2 ^ k * m) := by ring
    _ ≤ 2 * (q ^ k * m) := by gcongr

/-- `τ(g) * v_q(g) < 2 * g`. -/
theorem card_divisors_mul_factorization_lt {g q : ℕ} (hq : q.Prime) (hg : g ≠ 0) :
    g.divisors.card * g.factorization q < 2 * g := by
  have hgm : q ^ g.factorization q * (g / q ^ g.factorization q) = g :=
    Nat.ordProj_mul_ordCompl_eq_self g q
  have hcop : Nat.Coprime (q ^ g.factorization q) (g / q ^ g.factorization q) :=
    (Nat.coprime_ordCompl hq hg).pow_left _
  have hm0 : 0 < g / q ^ g.factorization q := by
    rcases Nat.eq_zero_or_pos (g / q ^ g.factorization q) with h | h
    · rw [h, mul_zero] at hgm
      exact absurd hgm.symm hg
    · exact h
  have h := card_divisors_pow_mul_lt hq hm0 hcop
  rwa [hgm] at h

theorem prod_divisors_sq (g : ℕ) :
    (∏ d ∈ g.divisors, d) * (∏ d ∈ g.divisors, d) = g ^ g.divisors.card := by
  have h := Nat.prod_div_divisors g (fun d => d)
  calc (∏ d ∈ g.divisors, d) * (∏ d ∈ g.divisors, d)
      = (∏ d ∈ g.divisors, g / d) * (∏ d ∈ g.divisors, d) := by rw [h]
    _ = ∏ d ∈ g.divisors, (g / d * d) := Finset.prod_mul_distrib.symm
    _ = ∏ _d ∈ g.divisors, g :=
        Finset.prod_congr rfl (fun d hd => Nat.div_mul_cancel (Nat.dvd_of_mem_divisors hd))
    _ = g ^ g.divisors.card := Finset.prod_const g

/-- For a prime `q ∣ g`, the exponent of `q` in the product of the divisors of `g` lies strictly
between `0` and `g`. -/
theorem factorization_prod_divisors {g q : ℕ} (hq : q.Prime) (hg : g ≠ 0) (hqg : q ∣ g) :
    0 < (∏ d ∈ g.divisors, d).factorization q ∧ (∏ d ∈ g.divisors, d).factorization q < g := by
  have hP0 : (∏ d ∈ g.divisors, d) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun d hd => (Nat.pos_of_mem_divisors hd).ne')
  have h := congrArg (fun x => x.factorization q) (prod_divisors_sq g)
  simp only [Nat.factorization_mul hP0 hP0, Nat.factorization_pow, Finsupp.add_apply,
    Finsupp.smul_apply, smul_eq_mul] at h
  have hv : 0 < g.factorization q := hq.factorization_pos_of_dvd hg hqg
  have hc : 0 < g.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hg⟩
  have hlt := card_divisors_mul_factorization_lt hq hg
  have hpos : 0 < g.divisors.card * g.factorization q := Nat.mul_pos hc hv
  generalize g.divisors.card * g.factorization q = X at h hlt hpos
  constructor <;> omega

/-- If `g ∣ s`, the recurrence `b1 ^ g = P * b0 ^ s` forces `g` to divide every exponent of
`P`. -/
theorem no_integer_ratio {g P s q b0 b1 : ℕ} (hgs : g ∣ s) (hb0 : b0 ≠ 0) (hP : P ≠ 0)
    (hpos : 0 < P.factorization q) (hlt : P.factorization q < g)
    (hrec : b1 ^ g = P * b0 ^ s) : False := by
  obtain ⟨m, rfl⟩ := hgs
  have h := congrArg (fun x => x.factorization q) hrec
  simp only [Nat.factorization_pow, Nat.factorization_mul hP (pow_ne_zero _ hb0),
    Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul] at h
  have h1 : g ∣ g * m * b0.factorization q := ⟨m * b0.factorization q, by ring⟩
  have h2 : g ∣ P.factorization q + g * m * b0.factorization q := ⟨b1.factorization q, h.symm⟩
  have h3 := Nat.dvd_sub h2 h1
  rw [Nat.add_sub_cancel] at h3
  exact absurd (Nat.le_of_dvd hpos h3) (not_le.mpr hlt)

/-- If `g ∤ s`, a sequence with `b (i + 1) ^ g = P * b i ^ s` for all `i` is constant. -/
theorem roots_stationary {g P s : ℕ} {b : ℕ → ℕ} (hg : g ≠ 0) (hP : P ≠ 0) (hgs : ¬ g ∣ s)
    (hb : ∀ i, b i ≠ 0) (hrec : ∀ i, b (i + 1) ^ g = P * b i ^ s) : b 1 = b 0 := by
  apply Nat.eq_of_factorization_eq (hb 1) (hb 0)
  intro q
  have hval : ∀ i, g * (b (i + 1)).factorization q
      = P.factorization q + s * (b i).factorization q := by
    intro i
    have h := congrArg (fun x => x.factorization q) (hrec i)
    simpa only [Nat.factorization_pow, Nat.factorization_mul hP (pow_ne_zero s (hb i)),
      Finsupp.smul_apply, Finsupp.add_apply, smul_eq_mul] using h
  obtain ⟨g', s', hcop, hg', hs'⟩ := Nat.exists_coprime g s
  have hd0 : Nat.gcd g s ≠ 0 := Nat.gcd_ne_zero_left hg
  have hg'2 : 2 ≤ g' := by
    by_contra h
    have h01 : g' = 0 ∨ g' = 1 := by omega
    rcases h01 with h0 | h1
    · rw [h0, zero_mul] at hg'
      exact hg hg'
    · rw [h1, one_mul] at hg'
      exact hgs (Dvd.dvd.trans (dvd_of_eq hg') (Nat.gcd_dvd_right g s))
  obtain ⟨w, hwdef⟩ : ∃ w : ℕ → ℤ,
      ∀ i, w i = ((b (i + 1)).factorization q : ℤ) - ((b i).factorization q : ℤ) :=
    ⟨_, fun _ => rfl⟩
  have hw : ∀ i, (g' : ℤ) * w (i + 1) = (s' : ℤ) * w i := by
    intro i
    have h1 : (g : ℤ) * ((b (i + 1 + 1)).factorization q : ℤ)
        = (P.factorization q : ℤ) + (s : ℤ) * ((b (i + 1)).factorization q : ℤ) := by
      exact_mod_cast hval (i + 1)
    have h2 : (g : ℤ) * ((b (i + 1)).factorization q : ℤ)
        = (P.factorization q : ℤ) + (s : ℤ) * ((b i).factorization q : ℤ) := by
      exact_mod_cast hval i
    have hgz : (g : ℤ) = (g' : ℤ) * ((Nat.gcd g s : ℕ) : ℤ) := by exact_mod_cast hg'
    have hsz : (s : ℤ) = (s' : ℤ) * ((Nat.gcd g s : ℕ) : ℤ) := by exact_mod_cast hs'
    have hdz : ((Nat.gcd g s : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hd0
    rw [hgz, hsz] at h1 h2
    apply mul_left_cancel₀ hdz
    rw [hwdef (i + 1), hwdef i]
    linear_combination h1 - h2
  have hdiv : ∀ m i, (g' : ℤ) ^ m ∣ w i := by
    intro m
    induction m with
    | zero =>
      intro i
      simp
    | succ m ih =>
      intro i
      have h1 : (g' : ℤ) ^ (m + 1) ∣ (s' : ℤ) * w i := by
        rw [← hw i, pow_succ']
        exact mul_dvd_mul_left _ (ih (i + 1))
      have hc : IsCoprime ((g' : ℤ) ^ (m + 1)) (s' : ℤ) :=
        (Nat.isCoprime_iff_coprime.mpr hcop).pow_left
      exact hc.dvd_of_dvd_mul_left h1
  have hw0 : w 0 = 0 := by
    by_contra hne
    have h1 := hdiv (w 0).natAbs 0
    have h2 : (w 0).natAbs < g' ^ (w 0).natAbs :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hg'2 _)
    have h3 := Int.natAbs_dvd_natAbs.mpr h1
    rw [Int.natAbs_pow, Int.natAbs_natCast] at h3
    have h5 := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) h3
    omega
  have h01 := hwdef 0
  rw [hw0] at h01
  have h02 : ((b (0 + 1)).factorization q : ℤ) = ((b 0).factorization q : ℤ) := by linarith
  exact_mod_cast h02

end OMA.Aux_mo_306499_R1_H2

open OMA.Aux_mo_306499_R1_H2

theorem OMA.solution : OMA.R_mo_306499_R1.H2 := by
  intro f hF n _ hK
  obtain ⟨K, g, hK⟩ := hK
  have hf1 : f 1 = 1 := by
    have h := hF 2 0 nonpow_two
    simpa using h
  by_contra hcon
  have hne : ∀ k p : ℕ, 0 < p → f^[k + p] n ≠ f^[k] n := fun k p hp h => hcon ⟨k, p, hp, h⟩
  -- the power is at least 2
  have hg2 : 2 ≤ g := by
    by_contra hg
    have hg01 : g = 0 ∨ g = 1 := by omega
    obtain ⟨a, ha, hfa⟩ := hK K le_rfl
    rcases hg01 with rfl | rfl
    · apply hne K 1 one_pos
      rw [Function.iterate_succ_apply', hfa, pow_zero, hf1]
    · have h1 : f^[K + 1] n = 1 := by
        rw [Function.iterate_succ_apply', hfa, hF a 1 ha]
        simp
      apply hne (K + 1) 1 one_pos
      rw [Function.iterate_succ_apply', h1, hf1]
  -- the orbit never repeats, so it leaves every bounded set
  have hinj : Function.Injective (fun k => f^[k] n) := by
    intro i j hij
    by_contra hne'
    rcases Nat.lt_or_gt_of_ne hne' with h | h
    · refine hne i (j - i) (by omega) ?_
      rw [Nat.add_sub_cancel' h.le]
      exact hij.symm
    · refine hne j (i - j) (by omega) ?_
      rw [Nat.add_sub_cancel' h.le]
      exact hij
  have hfin : {k | f^[k] n ≤ g ^ g}.Finite :=
    (Set.finite_Iic (g ^ g)).preimage hinj.injOn
  obtain ⟨M, hM⟩ := hfin.bddAbove
  have hroot : ∀ i, ∃ a, (∀ b j : ℕ, b ^ j = a → j = 1) ∧ f^[max K (M + 1) + i] n = a ^ g :=
    fun i => hK _ (le_trans (le_max_left _ _) (Nat.le_add_right _ _))
  choose b hbnp hbeq using hroot
  have hbig : ∀ i, g < b i := by
    intro i
    by_contra hle
    have h1 : f^[max K (M + 1) + i] n ≤ g ^ g := by
      rw [hbeq]
      exact Nat.pow_le_pow_left (not_lt.mp hle) g
    have h2 : max K (M + 1) + i ≤ M := hM h1
    have h3 : M + 1 ≤ max K (M + 1) := le_max_right _ _
    omega
  have hrec : ∀ i, b (i + 1) ^ g
      = (∏ d ∈ g.divisors, d) * b i ^ (∑ e ∈ g.properDivisors, e) := by
    intro i
    rw [← hbeq (i + 1), ← add_assoc, Function.iterate_succ_apply', hbeq i, hF (b i) g (hbnp i)]
    exact prod_formula (by have := hbig i; omega) (hbig i)
  have hP0 : (∏ d ∈ g.divisors, d) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun d hd => (Nat.pos_of_mem_divisors hd).ne')
  have hb0 : ∀ i, b i ≠ 0 := fun i => by
    have := hbig i
    omega
  by_cases hgs : g ∣ ∑ e ∈ g.properDivisors, e
  · obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd (show g ≠ 1 by omega)
    obtain ⟨hpos, hlt⟩ := factorization_prod_divisors hq (by omega) hqg
    exact no_integer_ratio hgs (hb0 0) hP0 hpos hlt (hrec 0)
  · have h10 := roots_stationary (by omega) hP0 hgs hb0 hrec
    apply hne (max K (M + 1)) 1 one_pos
    have e1 := hbeq 1
    have e0 := hbeq 0
    rw [add_zero] at e0
    rw [e1, h10, e0]
