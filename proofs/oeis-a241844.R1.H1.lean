import OMAReductions.R_oeis_a241844_R1

/-!
# Proof of OEIS A241844 reduction step H1 (1 < n <= 3000)

For each `2 <= n <= 3000`, provides an explicit witness `0 < k < n` such that
`L k + (n - k)` is prime, certified via verified `6k ± 1` trial division (`<= 100000`)
and Pratt primality certificates (`> 100000`).
-/

namespace OMA.P_oeis_a241844_R1

open OMA.S_oeis_a241844 OMA.R_oeis_a241844_R1

private inductive BinTree (α : Type) where
  | leaf : BinTree α
  | node : α → BinTree α → BinTree α → BinTree α

private def BinTree.get? {α : Type} : BinTree α → ℕ → Option α
  | .leaf, _ => none
  | .node x _ _, 0 => some x
  | .node _ l r, n + 1 =>
    if n % 2 == 0 then l.get? (n / 2) else r.get? (n / 2)

private def lucasFast : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | k + 1, a, b => lucasFast k b (a + b)

private lemma lucasFast_eq (k m : ℕ) : lucasFast k (L m) (L (m + 1)) = L (m + k) := by
  induction k generalizing m with
  | zero => simp [lucasFast]
  | succ k ih =>
    rw [lucasFast, show L m + L (m + 1) = L (m + 2) from rfl, ih (m + 1)]
    rw [show m + 1 + k = m + (k + 1) by omega]

private lemma lucasFast_zero (k : ℕ) : lucasFast k 2 1 = L k := by
  simpa [L] using lucasFast_eq k 0

private def checkDiv6 (n d : ℕ) : Bool :=
  if d * d > n then true
  else if n % d == 0 || n % (d + 2) == 0 then false
  else checkDiv6 n (d + 6)
termination_by n + 6 - d
decreasing_by
  have _hle : d * d ≤ n := Nat.le_of_not_lt ‹_›
  have hdn : d ≤ n := by nlinarith
  omega

private def isPrimeSmall (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 || n == 3 then true
  else if n % 2 == 0 || n % 3 == 0 then false
  else checkDiv6 n 5

private lemma checkDiv6_spec (n : ℕ) (hn2 : 2 ≤ n) (h2 : ¬ 2 ∣ n) (h3 : ¬ 3 ∣ n) :
    ∀ m d : ℕ, m = n + 6 - d → 5 ≤ d → d % 6 = 5 → (∀ k : ℕ, 2 ≤ k → k < d → ¬ k ∣ n) →
      (checkDiv6 n d = true ↔ n.Prime) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro d hm hd5 hdmod hprev
    rw [checkDiv6]
    split_ifs with hgt hdvd
    · have hp : n.Prime := by
        by_contra hnp
        have hmin_sq := Nat.minFac_sq_le_self (by omega) hnp
        have hmin_ge : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
        have hmin_lt : n.minFac < d := by nlinarith
        exact hprev n.minFac hmin_ge hmin_lt (Nat.minFac_dvd n)
      simp [hp]
    · have hle : d * d ≤ n := Nat.le_of_not_lt hgt
      have hnp : ¬ n.Prime := by
        intro hp
        rcases Bool.or_eq_true_iff.mp hdvd with h | h
        · have hd1 : d ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
          rcases hp.eq_one_or_self_of_dvd d hd1 with rfl | rfl <;> nlinarith
        · have hd2 : (d + 2) ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
          rcases hp.eq_one_or_self_of_dvd (d + 2) hd2 with h1 | h2e <;> nlinarith
      simp [hnp]
    · have hle : d * d ≤ n := Nat.le_of_not_lt hgt
      have hdn : d ≤ n := by nlinarith
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hdvd
      refine ih (n + 6 - (d + 6)) (by omega) (d + 6) rfl (by omega) (by omega) ?_
      intro k hk2 hklt
      rcases Nat.lt_or_ge k d with hlt | hge
      · exact hprev k hk2 hlt
      · have hcase : k = d ∨ k = d + 1 ∨ k = d + 2 ∨ k = d + 3 ∨ k = d + 4 ∨ k = d + 5 := by omega
        rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
        · exact fun h => hdvd.1 (Nat.mod_eq_zero_of_dvd h)
        · exact fun h => h2 (dvd_trans ⟨(d + 1) / 2, by omega⟩ h)
        · exact fun h => hdvd.2 (Nat.mod_eq_zero_of_dvd h)
        · exact fun h => h2 (dvd_trans ⟨(d + 3) / 2, by omega⟩ h)
        · exact fun h => h3 (dvd_trans ⟨(d + 4) / 3, by omega⟩ h)
        · exact fun h => h2 (dvd_trans ⟨(d + 5) / 2, by omega⟩ h)

private lemma isPrimeSmall_iff (n : ℕ) : isPrimeSmall n = true ↔ n.Prime := by
  unfold isPrimeSmall
  split_ifs with h0 h23 hmod
  · exact ⟨by simp, fun hp => by have := hp.two_le; omega⟩
  · rcases Bool.or_eq_true_iff.mp h23 with h | h
    · rw [beq_iff_eq.mp h]; simp [Nat.prime_two]
    · rw [beq_iff_eq.mp h]; simp [Nat.prime_three]
  · constructor
    · intro h; simp at h
    · intro hp
      have hn2 : 2 ≤ n := Nat.le_of_not_lt h0
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h23
      rcases Bool.or_eq_true_iff.mp hmod with h | h
      · have hd2 : 2 ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
        rcases hp.eq_one_or_self_of_dvd 2 hd2 with h1 | rfl <;> omega
      · have hd3 : 3 ∣ n := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h)
        rcases hp.eq_one_or_self_of_dvd 3 hd3 with h1 | rfl <;> omega
  · simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h23 hmod
    refine checkDiv6_spec n (by omega) (fun h => hmod.1 (Nat.mod_eq_zero_of_dvd h))
      (fun h => hmod.2 (Nat.mod_eq_zero_of_dvd h)) (n + 6 - 5) 5 rfl (by omega) (by omega) ?_
    intro k hk2 hk5
    have hk : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk with rfl | rfl | rfl
    · exact fun h => hmod.1 (Nat.mod_eq_zero_of_dvd h)
    · exact fun h => hmod.2 (Nat.mod_eq_zero_of_dvd h)
    · exact fun h => hmod.1 (Nat.mod_eq_zero_of_dvd (dvd_trans ⟨2, rfl⟩ h))

private def powMod (a e m : ℕ) : ℕ :=
  if m ≤ 1 then 0
  else match e with
    | 0 => 1
    | e + 1 =>
      let h := powMod ((a * a) % m) ((e + 1) / 2) m
      if (e + 1) % 2 == 0 then h else (a * h) % m
termination_by e

private lemma powMod_eq (a e m : ℕ) (hm : 1 < m) : powMod a e m = a ^ e % m := by
  induction e using Nat.strong_induction_on generalizing a with
  | h e ih =>
    cases e with
    | zero => simp [powMod, Nat.not_le.mpr hm, Nat.mod_eq_of_lt hm]
    | succ e =>
      have hm0 : ¬ m ≤ 1 := Nat.not_le.mpr hm
      rw [powMod]; simp only [hm0, ↓reduceIte]
      have hhalf : (e + 1) / 2 < e + 1 := Nat.div_lt_self (Nat.succ_pos e) (by omega)
      rw [ih _ hhalf ((a * a) % m)]
      have hsq : ((a * a) % m) ^ ((e + 1) / 2) % m = (a ^ 2) ^ ((e + 1) / 2) % m := by
        simp only [Nat.pow_mod, Nat.mod_mod, sq]
      rw [hsq, ← pow_mul]
      split_ifs with hev
      · have h2 : 2 * ((e + 1) / 2) = e + 1 := by have := beq_iff_eq.mp hev; omega
        rw [h2]
      · have hodd : 2 * ((e + 1) / 2) + 1 = e + 1 := by
          have : (e + 1) % 2 ≠ 0 := fun h => hev (beq_iff_eq.mpr h)
          omega
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← pow_succ', hodd]

private def prodFacs : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 1
  | (q, e, _) :: rest => q ^ e * prodFacs rest

private lemma mem_prodFacs_of_dvd {q : ℕ} (hq : q.Prime) (facs : List (ℕ × ℕ × ℕ))
    (hfacs : ∀ x ∈ facs, x.1.Prime) (hdvd : q ∣ prodFacs facs) :
    ∃ x ∈ facs, x.1 = q := by
  induction facs with
  | nil => simp [prodFacs] at hdvd; exact absurd hdvd hq.ne_one
  | cons x rest ih =>
    simp only [prodFacs] at hdvd
    rcases hq.dvd_mul.mp hdvd with h1 | h2
    · have hx : x.1.Prime := hfacs x (by simp)
      have hq' := hq.dvd_of_dvd_pow h1
      exact ⟨x, by simp, ((hx.eq_one_or_self_of_dvd q hq').resolve_left hq.ne_one).symm⟩
    · obtain ⟨y, hy, hyq⟩ := ih (fun z hz => hfacs z (by simp [hz])) h2
      exact ⟨y, by simp [hy], hyq⟩

private lemma prime_of_pratt {p a : ℕ} (hp1 : 1 < p)
    (hpow1 : a ^ (p - 1) % p = 1)
    (hneq : ∀ q : ℕ, q.Prime → q ∣ p - 1 → a ^ ((p - 1) / q) % p ≠ 1) :
    p.Prime := by
  have : NeZero p := ⟨by omega⟩
  have hp_pos : 0 < p - 1 := by omega
  have hcop : Nat.Coprime a p := by
    have he : p - 1 = (p - 2) + 1 := by omega
    have ha1 : (a * a ^ (p - 2)) % p = 1 := by rwa [← pow_succ', ← he]
    refine Nat.coprime_of_dvd' fun k hk hka hkp => ?_
    have hk_dvd : k ∣ a * a ^ (p - 2) := dvd_mul_of_dvd_left hka _
    have hdiv : p * ((a * a ^ (p - 2)) / p) + 1 = a * a ^ (p - 2) := by
      have := Nat.div_add_mod (a * a ^ (p - 2)) p
      rwa [ha1] at this
    have hkd : k ∣ p * ((a * a ^ (p - 2)) / p) := dvd_mul_of_dvd_left hkp _
    have hk1 : k ∣ 1 := by
      have := Nat.dvd_sub hk_dvd hkd
      rwa [show a * a ^ (p - 2) - p * ((a * a ^ (p - 2)) / p) = 1 by omega] at this
    exact hk1
  let u : (ZMod p)ˣ := ZMod.unitOfCoprime a hcop
  have hu_pow : u ^ (p - 1) = 1 := by
    ext
    simp only [Units.val_pow_eq_pow_val, u, ZMod.coe_unitOfCoprime, Units.val_one]
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, hpow1]
    simp
  have hord_dvd : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hord_eq : orderOf u = p - 1 := by
    by_contra hne
    have hlt : orderOf u < p - 1 := lt_of_le_of_ne (Nat.le_of_dvd hp_pos hord_dvd) hne
    obtain ⟨m, hm⟩ := hord_dvd
    have hm1 : 1 < m := by
      by_contra hmle
      have : m = 0 ∨ m = 1 := by omega
      rcases this with rfl | rfl <;> simp_all
    let q := m.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqm : q ∣ m := Nat.minFac_dvd m
    have hqp : q ∣ p - 1 := hm ▸ dvd_mul_of_dvd_right hqm (orderOf u)
    have hord_q : orderOf u ∣ (p - 1) / q := by
      obtain ⟨r, hr⟩ := hqm
      have hdiv_eq : (p - 1) / q = orderOf u * r := by
        rw [hm, hr]
        exact Nat.div_eq_of_eq_mul_left hq.pos (by ring)
      rw [hdiv_eq]
      exact dvd_mul_right _ _
    have huq : u ^ ((p - 1) / q) = 1 := orderOf_dvd_iff_pow_eq_one.mp hord_q
    have hza : ((a ^ ((p - 1) / q) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      have hz := congrArg Units.val huq
      simpa [u, ZMod.coe_unitOfCoprime] using hz
    have hmod : a ^ ((p - 1) / q) % p = 1 := by
      have hme := (ZMod.natCast_eq_natCast_iff _ _ p).mp hza
      change a ^ ((p - 1) / q) % p = 1 % p at hme
      rwa [Nat.mod_eq_of_lt hp1] at hme
    exact hneq q hq hqp hmod
  have hdiv_tot : p - 1 ∣ p.totient := by
    have hd := orderOf_dvd_card (x := u)
    rwa [hord_eq, ZMod.card_units_eq_totient] at hd
  have htot_pos : 0 < p.totient := Nat.totient_pos.mpr (by omega)
  by_contra hnp
  let q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hqp : q ∣ p := Nat.minFac_dvd p
  have hq_lt : q < p := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hqp) fun h => hnp (h ▸ hq)
  have hne0 : (q : ZMod p) ≠ 0 := by
    intro h0
    have : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h0
    have := Nat.le_of_dvd hq.pos this
    omega
  have hnot_u : ∀ x : (ZMod p)ˣ, x.val ≠ (q : ZMod p) := by
    intro x hx
    obtain ⟨r, hr⟩ := hqp
    have hxr : (x.val : ZMod p) * (r : ZMod p) = 0 := by
      rw [hx, ← Nat.cast_mul, ← hr, ZMod.natCast_self]
    have hr0 : (r : ZMod p) = 0 := by
      calc (r : ZMod p) = (x⁻¹.val : ZMod p) * (x.val * (r : ZMod p)) := by
            rw [← mul_assoc]; simp
        _ = 0 := by rw [hxr, mul_zero]
    have hpr : p ∣ r := (ZMod.natCast_eq_zero_iff r p).mp hr0
    have hr_pos : 0 < r := by nlinarith [hq.pos]
    have := Nat.le_of_dvd hr_pos hpr
    nlinarith [hq.two_le]
  have hzero_ne_one : (0 : ZMod p) ≠ 1 := by
    intro h01
    have hme := (ZMod.natCast_eq_natCast_iff 0 1 p).mp (by simpa using h01)
    change 0 % p = 1 % p at hme
    rw [Nat.zero_mod, Nat.mod_eq_of_lt hp1] at hme
    omega
  have hx_ne0 : ∀ x : (ZMod p)ˣ, x.val ≠ (0 : ZMod p) := by
    intro x h0
    apply hzero_ne_one
    calc (0 : ZMod p) = x.val * x⁻¹.val := by rw [h0, zero_mul]
      _ = 1 := by simp
  have hsub : Finset.univ.image (fun x : (ZMod p)ˣ => x.val) ⊆
      (Finset.univ.erase (0 : ZMod p)).erase (q : ZMod p) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨hnot_u x, Finset.mem_erase.mpr ⟨hx_ne0 x, Finset.mem_univ _⟩⟩
  have hcard1 : Fintype.card (ZMod p)ˣ ≤ Fintype.card (ZMod p) - 2 := by
    have himg := Finset.card_image_of_injective (Finset.univ : Finset (ZMod p)ˣ) Units.val_injective
    have hle := Finset.card_le_card hsub
    rw [himg, Finset.card_univ] at hle
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne0, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _)] at hle
    exact hle
  rw [ZMod.card_units_eq_totient, ZMod.card] at hcard1
  have hle_tot : p - 1 ≤ p.totient := Nat.le_of_dvd htot_pos hdiv_tot
  omega

private def witTree_s0 : BinTree (ℕ × ℕ) :=
  (.node (5,0) (.node (7,0) (.node (1,0) (.node (11,0) (.node (5,0) (.node (11,0) .leaf .leaf) .leaf) (.node (5,0) (.node (11,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (7,0) (.node (5,0) .leaf .leaf) .leaf) (.node (17,0) (.node (41,122) .leaf .leaf) .leaf))) (.node (6,0) (.node (1,0) (.node (1,0) (.node (18,0) .leaf .leaf) .leaf) (.node (24,44) (.node (1,0) .leaf .leaf) .leaf)) (.node (7,0) (.node (1,0) (.node (11,0) .leaf .leaf) .leaf) (.node (6,0) (.node (6,0) .leaf .leaf) .leaf)))) (.node (1,0) (.node (11,0) (.node (1,0) (.node (11,0) (.node (1,0) .leaf .leaf) .leaf) (.node (1,0) (.node (7,0) .leaf .leaf) .leaf)) (.node (5,0) (.node (7,0) (.node (6,0) .leaf .leaf) .leaf) (.node (7,0) (.node (5,0) .leaf .leaf) .leaf))) (.node (1,0) (.node (7,0) (.node (1,0) (.node (12,0) .leaf .leaf) .leaf) (.node (6,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (5,0) (.node (12,0) (.node (5,0) .leaf .leaf) .leaf) (.node (6,0) .leaf .leaf)))))

private def witTree_s1 : BinTree (ℕ × ℕ) :=
  (.node (1,0) (.node (5,0) (.node (7,0) (.node (6,0) (.node (5,0) (.node (1,0) .leaf .leaf) .leaf) (.node (12,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (7,0) (.node (5,0) (.node (12,0) .leaf .leaf) .leaf) (.node (5,0) (.node (6,0) .leaf .leaf) .leaf))) (.node (7,0) (.node (1,0) (.node (11,0) (.node (6,0) .leaf .leaf) .leaf) (.node (1,0) (.node (11,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (5,0) (.node (6,0) .leaf .leaf) .leaf) (.node (11,0) (.node (7,0) .leaf .leaf) .leaf)))) (.node (13,0) (.node (1,0) (.node (7,0) (.node (24,23) (.node (11,0) .leaf .leaf) .leaf) (.node (13,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (6,0) (.node (7,0) (.node (7,0) .leaf .leaf) .leaf) (.node (1,0) (.node (37,133) .leaf .leaf) .leaf))) (.node (5,0) (.node (5,0) (.node (1,0) (.node (1,0) .leaf .leaf) .leaf) (.node (7,0) (.node (5,0) .leaf .leaf) .leaf)) (.node (11,0) (.node (5,0) (.node (7,0) .leaf .leaf) .leaf) (.node (1,0) .leaf .leaf)))))

private def witTree_s2 : BinTree (ℕ × ℕ) :=
  (.node (7,0) (.node (5,0) (.node (11,0) (.node (6,0) (.node (7,0) (.node (7,0) .leaf .leaf) .leaf) (.node (1,0) (.node (12,0) .leaf .leaf) .leaf)) (.node (6,0) (.node (1,0) (.node (6,0) .leaf .leaf) .leaf) (.node (7,0) (.node (1,0) .leaf .leaf) .leaf))) (.node (1,0) (.node (12,0) (.node (6,0) (.node (11,0) .leaf .leaf) .leaf) (.node (6,0) (.node (5,0) .leaf .leaf) .leaf)) (.node (5,0) (.node (7,0) (.node (13,0) .leaf .leaf) .leaf) (.node (6,0) (.node (12,0) .leaf .leaf) .leaf)))) (.node (11,0) (.node (1,0) (.node (1,0) (.node (6,0) (.node (1,0) .leaf .leaf) .leaf) (.node (17,0) (.node (5,0) .leaf .leaf) .leaf)) (.node (31,10) (.node (1,0) (.node (17,0) .leaf .leaf) .leaf) (.node (1,0) (.node (1,0) .leaf .leaf) .leaf))) (.node (7,0) (.node (5,0) (.node (12,0) (.node (6,0) .leaf .leaf) .leaf) (.node (11,0) (.node (7,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (1,0) (.node (17,0) .leaf .leaf) .leaf) (.node (12,0) .leaf .leaf)))))

private def witTree_s3 : BinTree (ℕ × ℕ) :=
  (.node (1,0) (.node (7,0) (.node (5,0) (.node (13,0) (.node (18,0) (.node (17,0) .leaf .leaf) .leaf) (.node (6,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (5,0) (.node (24,31) (.node (12,0) .leaf .leaf) .leaf) (.node (5,0) (.node (7,0) .leaf .leaf) .leaf))) (.node (1,0) (.node (6,0) (.node (1,0) (.node (6,0) .leaf .leaf) .leaf) (.node (11,0) (.node (6,0) .leaf .leaf) .leaf)) (.node (7,0) (.node (17,0) (.node (7,0) .leaf .leaf) .leaf) (.node (13,0) (.node (5,0) .leaf .leaf) .leaf)))) (.node (1,0) (.node (11,0) (.node (5,0) (.node (12,0) (.node (1,0) .leaf .leaf) .leaf) (.node (19,0) (.node (11,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (5,0) (.node (1,0) .leaf .leaf) .leaf) (.node (24,72) (.node (18,0) .leaf .leaf) .leaf))) (.node (5,0) (.node (11,0) (.node (6,0) (.node (7,0) .leaf .leaf) .leaf) (.node (1,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (7,0) (.node (5,0) .leaf .leaf) .leaf) (.node (5,0) .leaf .leaf)))))

private def witTree_s4 : BinTree (ℕ × ℕ) :=
  (.node (1,0) (.node (1,0) (.node (5,0) (.node (1,0) (.node (1,0) (.node (5,0) .leaf .leaf) .leaf) (.node (7,0) (.node (7,0) .leaf .leaf) .leaf)) (.node (12,0) (.node (1,0) (.node (17,0) .leaf .leaf) .leaf) (.node (1,0) (.node (6,0) .leaf .leaf) .leaf))) (.node (17,0) (.node (6,0) (.node (12,0) (.node (7,0) .leaf .leaf) .leaf) (.node (11,0) (.node (7,0) .leaf .leaf) .leaf)) (.node (5,0) (.node (5,0) (.node (1,0) .leaf .leaf) .leaf) (.node (7,0) (.node (1,0) .leaf .leaf) .leaf)))) (.node (7,0) (.node (18,0) (.node (7,0) (.node (1,0) (.node (7,0) .leaf .leaf) .leaf) (.node (1,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (6,0) (.node (12,0) (.node (1,0) .leaf .leaf) .leaf) (.node (5,0) (.node (35,132) .leaf .leaf) .leaf))) (.node (1,0) (.node (5,0) (.node (5,0) (.node (11,0) .leaf .leaf) .leaf) (.node (7,0) (.node (5,0) .leaf .leaf) .leaf)) (.node (7,0) (.node (1,0) (.node (11,0) .leaf .leaf) .leaf) (.node (1,0) .leaf .leaf)))))

private def witTree_s5 : BinTree (ℕ × ℕ) :=
  (.node (7,0) (.node (6,0) (.node (12,0) (.node (12,0) (.node (7,0) (.node (1,0) .leaf .leaf) .leaf) (.node (5,0) (.node (11,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (1,0) (.node (5,0) .leaf .leaf) .leaf) (.node (12,0) (.node (1,0) .leaf .leaf) .leaf))) (.node (5,0) (.node (12,0) (.node (1,0) (.node (7,0) .leaf .leaf) .leaf) (.node (13,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (7,0) (.node (1,0) .leaf .leaf) .leaf) (.node (6,0) (.node (36,141) .leaf .leaf) .leaf)))) (.node (1,0) (.node (5,0) (.node (1,0) (.node (1,0) (.node (1,0) .leaf .leaf) .leaf) (.node (7,0) (.node (5,0) .leaf .leaf) .leaf)) (.node (11,0) (.node (42,37) (.node (12,0) .leaf .leaf) .leaf) (.node (12,0) (.node (5,0) .leaf .leaf) .leaf))) (.node (11,0) (.node (5,0) (.node (7,0) (.node (1,0) .leaf .leaf) .leaf) (.node (17,0) (.node (13,0) .leaf .leaf) .leaf)) (.node (6,0) (.node (12,0) (.node (5,0) .leaf .leaf) .leaf) (.node (11,0) .leaf .leaf)))))

private def witTree_s6 : BinTree (ℕ × ℕ) :=
  (.node (1,0) (.node (12,0) (.node (1,0) (.node (17,0) (.node (1,0) (.node (12,0) .leaf .leaf) .leaf) (.node (5,0) (.node (5,0) .leaf .leaf) .leaf)) (.node (12,0) (.node (7,0) (.node (6,0) .leaf .leaf) .leaf) (.node (5,0) (.node (31,126) .leaf .leaf) .leaf))) (.node (1,0) (.node (6,0) (.node (12,0) (.node (5,0) .leaf .leaf) .leaf) (.node (11,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (11,0) (.node (1,0) (.node (12,0) .leaf .leaf) .leaf) (.node (5,0) (.node (1,0) .leaf .leaf) .leaf)))) (.node (5,0) (.node (7,0) (.node (1,0) (.node (11,0) (.node (1,0) .leaf .leaf) .leaf) (.node (6,0) (.node (7,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (6,0) (.node (1,0) .leaf .leaf) .leaf) (.node (11,0) (.node (6,0) .leaf .leaf) .leaf))) (.node (5,0) (.node (7,0) (.node (11,0) (.node (7,0) .leaf .leaf) .leaf) (.node (1,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (5,0) (.node (17,0) (.node (1,0) .leaf .leaf) .leaf) (.node (17,0) .leaf .leaf)))))

private def witTree_s7 : BinTree (ℕ × ℕ) :=
  (.node (5,0) (.node (5,0) (.node (1,0) (.node (1,0) (.node (5,0) (.node (5,0) .leaf .leaf) .leaf) (.node (17,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (11,0) (.node (19,0) (.node (7,0) .leaf .leaf) .leaf) (.node (6,0) (.node (5,0) .leaf .leaf) .leaf))) (.node (7,0) (.node (6,0) (.node (7,0) (.node (5,0) .leaf .leaf) .leaf) (.node (1,0) (.node (7,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (5,0) (.node (11,0) .leaf .leaf) .leaf) (.node (7,0) .leaf .leaf)))) (.node (7,0) (.node (5,0) (.node (11,0) (.node (5,0) (.node (11,0) .leaf .leaf) .leaf) (.node (1,0) (.node (5,0) .leaf .leaf) .leaf)) (.node (7,0) (.node (7,0) (.node (6,0) .leaf .leaf) .leaf) (.node (1,0) (.node (17,0) .leaf .leaf) .leaf))) (.node (13,0) (.node (1,0) (.node (5,0) (.node (1,0) .leaf .leaf) .leaf) (.node (11,0) (.node (12,0) .leaf .leaf) .leaf)) (.node (7,0) (.node (19,0) (.node (11,0) .leaf .leaf) .leaf) (.node (6,0) .leaf .leaf)))))

private def witTree_s8 : BinTree (ℕ × ℕ) :=
  (.node (11,0) (.node (5,0) (.node (7,0) (.node (5,0) (.node (7,0) (.node (1,0) .leaf .leaf) .leaf) (.node (6,0) (.node (11,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (5,0) (.node (1,0) .leaf .leaf) .leaf) (.node (17,0) (.node (6,0) .leaf .leaf) .leaf))) (.node (1,0) (.node (13,0) (.node (5,0) (.node (7,0) .leaf .leaf) .leaf) (.node (1,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (5,0) (.node (11,0) (.node (1,0) .leaf .leaf) .leaf) (.node (5,0) (.node (7,0) .leaf .leaf) .leaf)))) (.node (1,0) (.node (5,0) (.node (5,0) (.node (1,0) (.node (6,0) .leaf .leaf) .leaf) (.node (7,0) (.node (12,0) .leaf .leaf) .leaf)) (.node (7,0) (.node (6,0) (.node (12,0) .leaf .leaf) .leaf) (.node (1,0) (.node (6,0) .leaf .leaf) .leaf))) (.node (11,0) (.node (1,0) (.node (11,0) (.node (5,0) .leaf .leaf) .leaf) (.node (1,0) (.node (12,0) .leaf .leaf) .leaf)) (.node (5,0) (.node (5,0) (.node (11,0) .leaf .leaf) .leaf) (.node (7,0) .leaf .leaf)))))

private def witTree_s9 : BinTree (ℕ × ℕ) :=
  (.node (1,0) (.node (11,0) (.node (1,0) (.node (7,0) (.node (1,0) (.node (11,0) .leaf .leaf) .leaf) (.node (5,0) (.node (6,0) .leaf .leaf) .leaf)) (.node (5,0) (.node (12,0) (.node (1,0) .leaf .leaf) .leaf) (.node (11,0) (.node (11,0) .leaf .leaf) .leaf))) (.node (1,0) (.node (1,0) (.node (6,0) (.node (1,0) .leaf .leaf) .leaf) (.node (7,0) (.node (5,0) .leaf .leaf) .leaf)) (.node (31,14) (.node (5,0) (.node (11,0) .leaf .leaf) .leaf) (.node (7,0) (.node (11,0) .leaf .leaf) .leaf)))) (.node (1,0) (.node (7,0) (.node (1,0) (.node (17,0) (.node (6,0) .leaf .leaf) .leaf) (.node (1,0) (.node (7,0) .leaf .leaf) .leaf)) (.node (6,0) (.node (1,0) (.node (5,0) .leaf .leaf) .leaf) (.node (11,0) (.node (1,0) .leaf .leaf) .leaf))) (.node (5,0) (.node (11,0) (.node (5,0) (.node (37,96) .leaf .leaf) .leaf) (.node (6,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (7,0) (.node (5,0) .leaf .leaf) .leaf) (.node (5,0) .leaf .leaf)))))

private def witTree_s10 : BinTree (ℕ × ℕ) :=
  (.node (6,0) (.node (1,0) (.node (1,0) (.node (25,5) (.node (5,0) (.node (1,0) .leaf .leaf) .leaf) (.node (7,0) (.node (6,0) .leaf .leaf) .leaf)) (.node (7,0) (.node (1,0) (.node (7,0) .leaf .leaf) .leaf) (.node (18,0) (.node (1,0) .leaf .leaf) .leaf))) (.node (11,0) (.node (1,0) (.node (11,0) (.node (5,0) .leaf .leaf) .leaf) (.node (6,0) (.node (7,0) .leaf .leaf) .leaf)) (.node (6,0) (.node (1,0) (.node (5,0) .leaf .leaf) .leaf) (.node (11,0) (.node (5,0) .leaf .leaf) .leaf)))) (.node (11,0) (.node (5,0) (.node (7,0) (.node (1,0) (.node (36,88) .leaf .leaf) .leaf) (.node (1,0) (.node (6,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (11,0) (.node (1,0) .leaf .leaf) .leaf) (.node (1,0) (.node (11,0) .leaf .leaf) .leaf))) (.node (7,0) (.node (23,0) (.node (1,0) (.node (5,0) .leaf .leaf) .leaf) (.node (17,0) (.node (12,0) .leaf .leaf) .leaf)) (.node (12,0) (.node (1,0) (.node (7,0) .leaf .leaf) .leaf) (.node (5,0) .leaf .leaf)))))

private def witTree_s11 : BinTree (ℕ × ℕ) :=
  (.node (7,0) (.node (1,0) (.node (7,0) (.node (5,0) (.node (36,22) (.node (6,0) .leaf .leaf) .leaf) (.node (6,0) (.node (11,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (19,0) (.node (1,0) .leaf .leaf) .leaf) (.node (7,0) (.node (18,0) .leaf .leaf) .leaf))) (.node (5,0) (.node (11,0) (.node (6,0) (.node (7,0) .leaf .leaf) .leaf) (.node (5,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (7,0) (.node (7,0) (.node (23,0) .leaf .leaf) .leaf) (.node (1,0) (.node (7,0) .leaf .leaf) .leaf)))) (.node (5,0) (.node (1,0) (.node (6,0) (.node (6,0) (.node (23,0) .leaf .leaf) .leaf) (.node (13,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (7,0) (.node (6,0) (.node (11,0) .leaf .leaf) .leaf) (.node (7,0) (.node (5,0) .leaf .leaf) .leaf))) (.node (7,0) (.node (1,0) (.node (7,0) (.node (1,0) .leaf .leaf) .leaf) (.node (5,0) (.node (13,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (5,0) (.node (1,0) .leaf .leaf) .leaf) (.node (12,0) .leaf .leaf)))))

private def witTree_s12 : BinTree (ℕ × ℕ) :=
  (.node (5,0) (.node (7,0) (.node (1,0) (.node (7,0) (.node (6,0) (.node (7,0) .leaf .leaf) .leaf) (.node (1,0) (.node (5,0) .leaf .leaf) .leaf)) (.node (5,0) (.node (11,0) (.node (7,0) .leaf .leaf) .leaf) (.node (5,0) (.node (7,0) .leaf .leaf) .leaf))) (.node (1,0) (.node (1,0) (.node (5,0) (.node (11,0) .leaf .leaf) .leaf) (.node (7,0) (.node (5,0) .leaf .leaf) .leaf)) (.node (11,0) (.node (5,0) (.node (7,0) .leaf .leaf) .leaf) (.node (1,0) (.node (1,0) .leaf .leaf) .leaf)))) (.node (5,0) (.node (11,0) (.node (6,0) (.node (7,0) (.node (5,0) .leaf .leaf) .leaf) (.node (1,0) (.node (7,0) .leaf .leaf) .leaf)) (.node (6,0) (.node (12,0) (.node (1,0) .leaf .leaf) .leaf) (.node (12,0) (.node (12,0) .leaf .leaf) .leaf))) (.node (1,0) (.node (7,0) (.node (1,0) (.node (11,0) .leaf .leaf) .leaf) (.node (1,0) (.node (6,0) .leaf .leaf) .leaf)) (.node (12,0) (.node (13,0) (.node (6,0) .leaf .leaf) .leaf) (.node (1,0) .leaf .leaf)))))

private def witTree_s13 : BinTree (ℕ × ℕ) :=
  (.node (1,0) (.node (1,0) (.node (5,0) (.node (1,0) (.node (1,0) (.node (5,0) .leaf .leaf) .leaf) (.node (13,0) (.node (6,0) .leaf .leaf) .leaf)) (.node (12,0) (.node (23,0) (.node (7,0) .leaf .leaf) .leaf) (.node (29,69) (.node (1,0) .leaf .leaf) .leaf))) (.node (11,0) (.node (5,0) (.node (17,0) (.node (1,0) .leaf .leaf) .leaf) (.node (1,0) (.node (17,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (1,0) (.node (1,0) .leaf .leaf) .leaf) (.node (7,0) (.node (6,0) .leaf .leaf) .leaf)))) (.node (12,0) (.node (17,0) (.node (7,0) (.node (11,0) (.node (7,0) .leaf .leaf) .leaf) (.node (6,0) (.node (11,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (12,0) (.node (19,0) .leaf .leaf) .leaf) (.node (1,0) (.node (13,0) .leaf .leaf) .leaf))) (.node (5,0) (.node (6,0) (.node (7,0) (.node (6,0) .leaf .leaf) .leaf) (.node (12,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (11,0) (.node (5,0) (.node (11,0) .leaf .leaf) .leaf) (.node (1,0) .leaf .leaf)))))

private def witTree_s14 : BinTree (ℕ × ℕ) :=
  (.node (11,0) (.node (1,0) (.node (7,0) (.node (1,0) (.node (24,19) (.node (5,0) .leaf .leaf) .leaf) (.node (5,0) (.node (11,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (6,0) (.node (1,0) .leaf .leaf) .leaf) (.node (12,0) (.node (5,0) .leaf .leaf) .leaf))) (.node (5,0) (.node (7,0) (.node (1,0) (.node (11,0) .leaf .leaf) .leaf) (.node (1,0) (.node (6,0) .leaf .leaf) .leaf)) (.node (6,0) (.node (7,0) (.node (5,0) .leaf .leaf) .leaf) (.node (1,0) (.node (85,139) .leaf .leaf) .leaf)))) (.node (5,0) (.node (1,0) (.node (6,0) (.node (1,0) (.node (1,0) .leaf .leaf) .leaf) (.node (13,0) (.node (5,0) .leaf .leaf) .leaf)) (.node (7,0) (.node (1,0) (.node (12,0) .leaf .leaf) .leaf) (.node (7,0) (.node (1,0) .leaf .leaf) .leaf))) (.node (7,0) (.node (1,0) (.node (11,0) (.node (1,0) .leaf .leaf) .leaf) (.node (18,0) (.node (7,0) .leaf .leaf) .leaf)) (.node (59,18) (.node (7,0) (.node (5,0) .leaf .leaf) .leaf) (.node (13,0) .leaf .leaf)))))

private def witTree_s15 : BinTree (ℕ × ℕ) :=
  (.node (5,0) (.node (7,0) (.node (1,0) (.node (11,0) (.node (5,0) (.node (7,0) .leaf .leaf) .leaf) (.node (1,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (24,34) (.node (5,0) .leaf .leaf) .leaf) (.node (17,0) (.node (12,0) .leaf .leaf) .leaf))) (.node (6,0) (.node (1,0) (.node (1,0) (.node (1,0) .leaf .leaf) .leaf) (.node (7,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (35,15) (.node (6,0) (.node (12,0) .leaf .leaf) .leaf) (.node (5,0) .leaf .leaf)))) (.node (12,0) (.node (11,0) (.node (5,0) (.node (7,0) (.node (5,0) .leaf .leaf) .leaf) (.node (5,0) (.node (7,0) .leaf .leaf) .leaf)) (.node (17,0) (.node (7,0) (.node (6,0) .leaf .leaf) .leaf) (.node (17,0) (.node (6,0) .leaf .leaf) .leaf))) (.node (1,0) (.node (7,0) (.node (1,0) (.node (31,97) .leaf .leaf) .leaf) (.node (1,0) (.node (5,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (11,0) (.node (1,0) .leaf .leaf) .leaf) (.node (43,80) .leaf .leaf)))))

private def witTree_s16 : BinTree (ℕ × ℕ) :=
  (.node (1,0) (.node (1,0) (.node (6,0) (.node (5,0) (.node (5,0) (.node (6,0) .leaf .leaf) .leaf) (.node (31,41) (.node (25,110) .leaf .leaf) .leaf)) (.node (13,0) (.node (1,0) (.node (12,0) .leaf .leaf) .leaf) (.node (5,0) (.node (1,0) .leaf .leaf) .leaf))) (.node (7,0) (.node (1,0) (.node (13,0) (.node (1,0) .leaf .leaf) .leaf) (.node (1,0) (.node (7,0) .leaf .leaf) .leaf)) (.node (6,0) (.node (6,0) (.node (5,0) .leaf .leaf) .leaf) (.node (11,0) (.node (5,0) .leaf .leaf) .leaf)))) (.node (11,0) (.node (17,0) (.node (7,0) (.node (1,0) (.node (7,0) .leaf .leaf) .leaf) (.node (5,0) (.node (5,0) .leaf .leaf) .leaf)) (.node (7,0) (.node (12,0) (.node (1,0) .leaf .leaf) .leaf) (.node (6,0) (.node (13,0) .leaf .leaf) .leaf))) (.node (5,0) (.node (6,0) (.node (6,0) (.node (1,0) .leaf .leaf) .leaf) (.node (7,0) (.node (6,0) .leaf .leaf) .leaf)) (.node (11,0) (.node (5,0) (.node (7,0) .leaf .leaf) .leaf) (.node (1,0) .leaf .leaf)))))

private def witTree_s17 : BinTree (ℕ × ℕ) :=
  (.node (12,0) (.node (1,0) (.node (7,0) (.node (1,0) (.node (13,0) (.node (1,0) .leaf .leaf) .leaf) (.node (1,0) (.node (7,0) .leaf .leaf) .leaf)) (.node (5,0) (.node (5,0) (.node (1,0) .leaf .leaf) .leaf) (.node (12,0) (.node (1,0) .leaf .leaf) .leaf))) (.node (1,0) (.node (11,0) (.node (1,0) (.node (11,0) .leaf .leaf) .leaf) (.node (1,0) (.node (5,0) .leaf .leaf) .leaf)) (.node (5,0) (.node (12,0) (.node (1,0) .leaf .leaf) .leaf) (.node (11,0) (.node (7,0) .leaf .leaf) .leaf)))) (.node (1,0) (.node (6,0) (.node (5,0) (.node (1,0) (.node (5,0) .leaf .leaf) .leaf) (.node (7,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (17,0) (.node (11,0) (.node (11,0) .leaf .leaf) .leaf) (.node (7,0) (.node (6,0) .leaf .leaf) .leaf))) (.node (13,0) (.node (1,0) (.node (11,0) (.node (5,0) .leaf .leaf) .leaf) (.node (11,0) (.node (37,119) .leaf .leaf) .leaf)) (.node (17,0) (.node (19,0) (.node (1,0) .leaf .leaf) .leaf) (.node (11,0) .leaf .leaf)))))

private def witTree_s18 : BinTree (ℕ × ℕ) :=
  (.node (1,0) (.node (12,0) (.node (5,0) (.node (11,0) (.node (5,0) (.node (7,0) .leaf .leaf) .leaf) (.node (6,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (7,0) (.node (12,0) .leaf .leaf) .leaf) (.node (1,0) (.node (7,0) .leaf .leaf) .leaf))) (.node (5,0) (.node (1,0) (.node (1,0) (.node (6,0) .leaf .leaf) .leaf) (.node (11,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (7,0) (.node (1,0) (.node (7,0) .leaf .leaf) .leaf) (.node (6,0) (.node (1,0) .leaf .leaf) .leaf)))) (.node (1,0) (.node (24,0) (.node (5,0) (.node (7,0) (.node (1,0) .leaf .leaf) .leaf) (.node (1,0) (.node (12,0) .leaf .leaf) .leaf)) (.node (5,0) (.node (13,0) (.node (5,0) .leaf .leaf) .leaf) (.node (11,0) (.node (12,0) .leaf .leaf) .leaf))) (.node (1,0) (.node (11,0) (.node (11,0) (.node (7,0) .leaf .leaf) .leaf) (.node (1,0) (.node (5,0) .leaf .leaf) .leaf)) (.node (6,0) (.node (12,0) (.node (5,0) .leaf .leaf) .leaf) (.node (1,0) .leaf .leaf)))))

private def witTree_s19 : BinTree (ℕ × ℕ) :=
  (.node (6,0) (.node (1,0) (.node (1,0) (.node (1,0) (.node (6,0) (.node (1,0) .leaf .leaf) .leaf) (.node (7,0) (.node (5,0) .leaf .leaf) .leaf)) (.node (12,0) (.node (25,33) (.node (7,0) .leaf .leaf) .leaf) (.node (12,0) (.node (6,0) .leaf .leaf) .leaf))) (.node (7,0) (.node (1,0) (.node (35,29) (.node (6,0) .leaf .leaf) .leaf) (.node (5,0) (.node (11,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (1,0) (.node (11,0) .leaf .leaf) .leaf) (.node (7,0) (.node (5,0) .leaf .leaf) .leaf)))) (.node (11,0) (.node (6,0) (.node (12,0) (.node (6,0) (.node (11,0) .leaf .leaf) .leaf) (.node (5,0) (.node (6,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (11,0) (.node (7,0) .leaf .leaf) .leaf) (.node (1,0) (.node (7,0) .leaf .leaf) .leaf))) (.node (1,0) (.node (5,0) (.node (6,0) (.node (5,0) .leaf .leaf) .leaf) (.node (7,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (7,0) (.node (1,0) (.node (12,0) .leaf .leaf) .leaf) (.node (13,0) .leaf .leaf)))))

private def witTree_s20 : BinTree (ℕ × ℕ) :=
  (.node (7,0) (.node (1,0) (.node (12,0) (.node (1,0) (.node (11,0) (.node (7,0) .leaf .leaf) .leaf) (.node (5,0) (.node (7,0) .leaf .leaf) .leaf)) (.node (11,0) (.node (1,0) (.node (11,0) .leaf .leaf) .leaf) (.node (12,0) (.node (5,0) .leaf .leaf) .leaf))) (.node (5,0) (.node (7,0) (.node (1,0) (.node (17,0) .leaf .leaf) .leaf) (.node (7,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (11,0) (.node (12,0) .leaf .leaf) .leaf) (.node (1,0) (.node (13,0) .leaf .leaf) .leaf)))) (.node (19,0) (.node (1,0) (.node (1,0) (.node (12,0) (.node (5,0) .leaf .leaf) .leaf) (.node (24,43) (.node (6,0) .leaf .leaf) .leaf)) (.node (11,0) (.node (5,0) (.node (12,0) .leaf .leaf) .leaf) (.node (1,0) (.node (5,0) .leaf .leaf) .leaf))) (.node (11,0) (.node (6,0) (.node (7,0) (.node (1,0) .leaf .leaf) .leaf) (.node (18,0) (.node (13,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (1,0) (.node (25,106) .leaf .leaf) .leaf) (.node (7,0) .leaf .leaf)))))

private def witTree_s21 : BinTree (ℕ × ℕ) :=
  (.node (1,0) (.node (7,0) (.node (6,0) (.node (7,0) (.node (17,0) (.node (7,0) .leaf .leaf) .leaf) (.node (1,0) (.node (5,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (11,0) (.node (1,0) .leaf .leaf) .leaf) (.node (6,0) (.node (12,0) .leaf .leaf) .leaf))) (.node (5,0) (.node (1,0) (.node (5,0) (.node (19,0) .leaf .leaf) .leaf) (.node (12,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (12,0) (.node (1,0) (.node (11,0) .leaf .leaf) .leaf) (.node (12,0) (.node (6,0) .leaf .leaf) .leaf)))) (.node (5,0) (.node (12,0) (.node (1,0) (.node (7,0) (.node (5,0) .leaf .leaf) .leaf) (.node (11,0) (.node (7,0) .leaf .leaf) .leaf)) (.node (5,0) (.node (6,0) (.node (1,0) .leaf .leaf) .leaf) (.node (11,0) (.node (19,0) .leaf .leaf) .leaf))) (.node (1,0) (.node (7,0) (.node (1,0) (.node (12,0) .leaf .leaf) .leaf) (.node (5,0) (.node (5,0) .leaf .leaf) .leaf)) (.node (5,0) (.node (24,40) (.node (1,0) .leaf .leaf) .leaf) (.node (1,0) .leaf .leaf)))))

private def witTree_s22 : BinTree (ℕ × ℕ) :=
  (.node (5,0) (.node (6,0) (.node (1,0) (.node (11,0) (.node (1,0) (.node (5,0) .leaf .leaf) .leaf) (.node (12,0) (.node (5,0) .leaf .leaf) .leaf)) (.node (11,0) (.node (1,0) (.node (31,100) .leaf .leaf) .leaf) (.node (6,0) (.node (1,0) .leaf .leaf) .leaf))) (.node (7,0) (.node (5,0) (.node (7,0) (.node (1,0) .leaf .leaf) .leaf) (.node (5,0) (.node (11,0) .leaf .leaf) .leaf)) (.node (5,0) (.node (6,0) (.node (1,0) .leaf .leaf) .leaf) (.node (17,0) (.node (1,0) .leaf .leaf) .leaf)))) (.node (7,0) (.node (1,0) (.node (17,0) (.node (11,0) (.node (7,0) .leaf .leaf) .leaf) (.node (1,0) (.node (5,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (11,0) (.node (7,0) .leaf .leaf) .leaf) (.node (5,0) (.node (12,0) .leaf .leaf) .leaf))) (.node (6,0) (.node (6,0) (.node (5,0) (.node (1,0) .leaf .leaf) .leaf) (.node (7,0) (.node (6,0) .leaf .leaf) .leaf)) (.node (7,0) (.node (1,0) (.node (11,0) .leaf .leaf) .leaf) (.node (1,0) .leaf .leaf)))))

private def witTree_s23 : BinTree (ℕ × ℕ) :=
  (.node (11,0) (.node (5,0) (.node (7,0) (.node (1,0) (.node (17,0) (.node (5,0) .leaf .leaf) .leaf) (.node (5,0) (.node (17,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (7,0) (.node (11,0) .leaf .leaf) .leaf) (.node (7,0) (.node (6,0) .leaf .leaf) .leaf))) (.node (1,0) (.node (11,0) (.node (5,0) (.node (11,0) .leaf .leaf) .leaf) (.node (1,0) (.node (5,0) .leaf .leaf) .leaf)) (.node (6,0) (.node (7,0) (.node (6,0) .leaf .leaf) .leaf) (.node (1,0) .leaf .leaf)))) (.node (1,0) (.node (1,0) (.node (5,0) (.node (5,0) (.node (24,90) .leaf .leaf) .leaf) (.node (11,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (12,0) (.node (5,0) (.node (17,0) .leaf .leaf) .leaf) (.node (13,0) (.node (1,0) .leaf .leaf) .leaf))) (.node (36,3) (.node (5,0) (.node (7,0) (.node (6,0) .leaf .leaf) .leaf) (.node (1,0) (.node (7,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (1,0) (.node (24,109) .leaf .leaf) .leaf) (.node (13,0) .leaf .leaf)))))

private def witTree_s24 : BinTree (ℕ × ℕ) :=
  (.node (1,0) (.node (7,0) (.node (1,0) (.node (7,0) (.node (1,0) (.node (11,0) .leaf .leaf) .leaf) (.node (1,0) (.node (6,0) .leaf .leaf) .leaf)) (.node (6,0) (.node (12,0) (.node (1,0) .leaf .leaf) .leaf) (.node (6,0) (.node (11,0) .leaf .leaf) .leaf))) (.node (5,0) (.node (1,0) (.node (6,0) (.node (11,0) .leaf .leaf) .leaf) (.node (7,0) (.node (6,0) .leaf .leaf) .leaf)) (.node (11,0) (.node (6,0) (.node (12,0) .leaf .leaf) .leaf) (.node (5,0) (.node (5,0) .leaf .leaf) .leaf)))) (.node (1,0) (.node (7,0) (.node (13,0) (.node (7,0) (.node (6,0) .leaf .leaf) .leaf) (.node (1,0) (.node (11,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (7,0) (.node (5,0) .leaf .leaf) .leaf) (.node (13,0) (.node (1,0) .leaf .leaf) .leaf))) (.node (5,0) (.node (7,0) (.node (1,0) (.node (7,0) .leaf .leaf) .leaf) (.node (5,0) (.node (24,115) .leaf .leaf) .leaf)) (.node (1,0) (.node (11,0) (.node (1,0) .leaf .leaf) .leaf) (.node (5,0) .leaf .leaf)))))

private def witTree_s25 : BinTree (ℕ × ℕ) :=
  (.node (1,0) (.node (1,0) (.node (6,0) (.node (5,0) (.node (1,0) (.node (1,0) .leaf .leaf) .leaf) (.node (7,0) (.node (7,0) .leaf .leaf) .leaf)) (.node (7,0) (.node (1,0) (.node (11,0) .leaf .leaf) .leaf) (.node (1,0) (.node (5,0) .leaf .leaf) .leaf))) (.node (12,0) (.node (6,0) (.node (7,0) (.node (5,0) .leaf .leaf) .leaf) (.node (5,0) (.node (7,0) .leaf .leaf) .leaf)) (.node (5,0) (.node (1,0) (.node (5,0) .leaf .leaf) .leaf) (.node (12,0) (.node (13,0) .leaf .leaf) .leaf)))) (.node (11,0) (.node (1,0) (.node (13,0) (.node (19,0) (.node (11,0) .leaf .leaf) .leaf) (.node (12,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (5,0) (.node (11,0) (.node (18,0) .leaf .leaf) .leaf) (.node (5,0) (.node (12,0) .leaf .leaf) .leaf))) (.node (1,0) (.node (1,0) (.node (7,0) (.node (11,0) .leaf .leaf) .leaf) (.node (7,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (7,0) (.node (1,0) (.node (7,0) .leaf .leaf) .leaf) (.node (5,0) .leaf .leaf)))))

private def witTree_s26 : BinTree (ℕ × ℕ) :=
  (.node (7,0) (.node (1,0) (.node (11,0) (.node (5,0) (.node (7,0) (.node (6,0) .leaf .leaf) .leaf) (.node (1,0) (.node (31,112) .leaf .leaf) .leaf)) (.node (5,0) (.node (1,0) (.node (5,0) .leaf .leaf) .leaf) (.node (11,0) (.node (6,0) .leaf .leaf) .leaf))) (.node (6,0) (.node (13,0) (.node (5,0) (.node (7,0) .leaf .leaf) .leaf) (.node (5,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (7,0) (.node (6,0) .leaf .leaf) .leaf) (.node (5,0) (.node (17,0) .leaf .leaf) .leaf)))) (.node (6,0) (.node (5,0) (.node (1,0) (.node (5,0) (.node (5,0) .leaf .leaf) .leaf) (.node (11,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (7,0) (.node (1,0) (.node (11,0) .leaf .leaf) .leaf) (.node (1,0) (.node (1,0) .leaf .leaf) .leaf))) (.node (11,0) (.node (1,0) (.node (11,0) (.node (5,0) .leaf .leaf) .leaf) (.node (30,47) (.node (7,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (13,0) (.node (6,0) .leaf .leaf) .leaf) (.node (7,0) .leaf .leaf)))))

private def witTree_s27 : BinTree (ℕ × ℕ) :=
  (.node (6,0) (.node (13,0) (.node (1,0) (.node (12,0) (.node (6,0) (.node (17,0) .leaf .leaf) .leaf) (.node (5,0) (.node (5,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (11,0) (.node (6,0) .leaf .leaf) .leaf) (.node (1,0) (.node (12,0) .leaf .leaf) .leaf))) (.node (1,0) (.node (5,0) (.node (5,0) (.node (5,0) .leaf .leaf) .leaf) (.node (7,0) (.node (5,0) .leaf .leaf) .leaf)) (.node (13,0) (.node (23,0) (.node (12,0) .leaf .leaf) .leaf) (.node (6,0) (.node (1,0) .leaf .leaf) .leaf)))) (.node (7,0) (.node (7,0) (.node (1,0) (.node (12,0) (.node (6,0) .leaf .leaf) .leaf) (.node (6,0) (.node (13,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (1,0) (.node (1,0) .leaf .leaf) .leaf) (.node (7,0) (.node (7,0) .leaf .leaf) .leaf))) (.node (1,0) (.node (11,0) (.node (5,0) (.node (13,0) .leaf .leaf) .leaf) (.node (1,0) (.node (6,0) .leaf .leaf) .leaf)) (.node (5,0) (.node (7,0) (.node (1,0) .leaf .leaf) .leaf) (.node (1,0) .leaf .leaf)))))

private def witTree_s28 : BinTree (ℕ × ℕ) :=
  (.node (1,0) (.node (5,0) (.node (1,0) (.node (18,0) (.node (1,0) (.node (1,0) .leaf .leaf) .leaf) (.node (12,0) (.node (13,0) .leaf .leaf) .leaf)) (.node (11,0) (.node (5,0) (.node (7,0) .leaf .leaf) .leaf) (.node (29,53) (.node (5,0) .leaf .leaf) .leaf))) (.node (7,0) (.node (5,0) (.node (17,0) (.node (6,0) .leaf .leaf) .leaf) (.node (11,0) (.node (17,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (1,0) (.node (1,0) .leaf .leaf) .leaf) (.node (36,74) (.node (6,0) .leaf .leaf) .leaf)))) (.node (7,0) (.node (6,0) (.node (7,0) (.node (1,0) (.node (12,0) .leaf .leaf) .leaf) (.node (5,0) (.node (19,0) .leaf .leaf) .leaf)) (.node (5,0) (.node (7,0) (.node (1,0) .leaf .leaf) .leaf) (.node (1,0) (.node (7,0) .leaf .leaf) .leaf))) (.node (1,0) (.node (1,0) (.node (1,0) (.node (6,0) .leaf .leaf) .leaf) (.node (11,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (7,0) (.node (1,0) (.node (11,0) .leaf .leaf) .leaf) (.node (1,0) .leaf .leaf)))))

private def witTree_s29 : BinTree (ℕ × ℕ) :=
  (.node (12,0) (.node (5,0) (.node (11,0) (.node (6,0) (.node (7,0) (.node (25,85) .leaf .leaf) .leaf) (.node (1,0) (.node (12,0) .leaf .leaf) .leaf)) (.node (5,0) (.node (1,0) (.node (1,0) .leaf .leaf) .leaf) (.node (7,0) (.node (13,0) .leaf .leaf) .leaf))) (.node (1,0) (.node (7,0) (.node (18,0) (.node (11,0) .leaf .leaf) .leaf) (.node (6,0) (.node (5,0) .leaf .leaf) .leaf)) (.node (13,0) (.node (17,0) (.node (12,0) .leaf .leaf) .leaf) (.node (5,0) (.node (12,0) .leaf .leaf) .leaf)))) (.node (1,0) (.node (1,0) (.node (11,0) (.node (29,25) (.node (11,0) .leaf .leaf) .leaf) (.node (7,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (24,11) (.node (11,0) (.node (7,0) .leaf .leaf) .leaf) (.node (12,0) (.node (1,0) .leaf .leaf) .leaf))) (.node (11,0) (.node (1,0) (.node (11,0) (.node (1,0) .leaf .leaf) .leaf) (.node (6,0) (.node (12,0) .leaf .leaf) .leaf)) (.node (5,0) (.node (6,0) (.node (1,0) .leaf .leaf) .leaf) (.node (7,0) .leaf .leaf)))))

private def witTree_s30 : BinTree (ℕ × ℕ) :=
  (.node (5,0) (.node (7,0) (.node (5,0) (.node (12,0) (.node (5,0) (.node (11,0) .leaf .leaf) .leaf) (.node (1,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (6,0) (.node (11,0) (.node (5,0) .leaf .leaf) .leaf) (.node (1,0) (.node (36,129) .leaf .leaf) .leaf))) (.node (5,0) (.node (5,0) (.node (12,0) (.node (1,0) .leaf .leaf) .leaf) (.node (13,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (12,0) (.node (1,0) (.node (13,0) .leaf .leaf) .leaf) (.node (1,0) (.node (11,0) .leaf .leaf) .leaf)))) (.node (1,0) (.node (7,0) (.node (1,0) (.node (11,0) (.node (1,0) .leaf .leaf) .leaf) (.node (5,0) (.node (7,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (5,0) (.node (1,0) .leaf .leaf) .leaf) (.node (17,0) (.node (5,0) .leaf .leaf) .leaf))) (.node (1,0) (.node (7,0) (.node (6,0) (.node (7,0) .leaf .leaf) .leaf) (.node (1,0) (.node (5,0) .leaf .leaf) .leaf)) (.node (1,0) (.node (13,0) (.node (6,0) .leaf .leaf) .leaf) (.node (6,0) .leaf .leaf)))))

private def witTree_s31 : BinTree (ℕ × ℕ) :=
  (.node (1,0) (.node (1,0) (.node (6,0) (.node (6,0) (.node (1,0) (.node (1,0) .leaf .leaf) .leaf) (.node (7,0) (.node (19,0) .leaf .leaf) .leaf)) (.node (7,0) (.node (11,0) (.node (7,0) .leaf .leaf) .leaf) (.node (5,0) (.node (1,0) .leaf .leaf) .leaf))) (.node (12,0) (.node (5,0) (.node (7,0) (.node (1,0) .leaf .leaf) .leaf) (.node (5,0) (.node (11,0) .leaf .leaf) .leaf)) (.node (6,0) (.node (1,0) (.node (11,0) .leaf .leaf) .leaf) (.node (12,0) .leaf .leaf)))) (.node (7,0) (.node (1,0) (.node (7,0) (.node (1,0) (.node (13,0) .leaf .leaf) .leaf) (.node (1,0) (.node (1,0) .leaf .leaf) .leaf)) (.node (6,0) (.node (7,0) (.node (5,0) .leaf .leaf) .leaf) (.node (6,0) (.node (12,0) .leaf .leaf) .leaf))) (.node (6,0) (.node (5,0) (.node (1,0) (.node (5,0) .leaf .leaf) .leaf) (.node (11,0) (.node (7,0) .leaf .leaf) .leaf)) (.node (13,0) (.node (11,0) (.node (13,0) .leaf .leaf) .leaf) (.node (5,0) .leaf .leaf)))))

private def witTree_s32 : BinTree (ℕ × ℕ) :=
  (.node (2,0) (.node (2,0) (.node (14,0) (.node (28,4) (.node (9,0) (.node (4,0) .leaf .leaf) .leaf) (.node (15,0) (.node (14,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf) (.node (9,0) (.node (2,0) .leaf .leaf) .leaf))) (.node (4,0) (.node (2,0) (.node (8,0) (.node (2,0) .leaf .leaf) .leaf) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (8,0) (.node (10,0) (.node (4,0) .leaf .leaf) .leaf) (.node (15,0) (.node (40,135) .leaf .leaf) .leaf)))) (.node (4,0) (.node (9,0) (.node (8,0) (.node (2,0) (.node (8,0) .leaf .leaf) .leaf) (.node (9,0) (.node (9,0) .leaf .leaf) .leaf)) (.node (10,0) (.node (10,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (15,0) .leaf .leaf) .leaf))) (.node (10,0) (.node (4,0) (.node (21,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (14,0) .leaf .leaf) .leaf)) (.node (15,0) (.node (27,39) (.node (15,0) .leaf .leaf) .leaf) (.node (2,0) .leaf .leaf)))))

private def witTree_s33 : BinTree (ℕ × ℕ) :=
  (.node (4,0) (.node (2,0) (.node (4,0) (.node (2,0) (.node (4,0) (.node (2,0) .leaf .leaf) .leaf) (.node (2,0) (.node (8,0) .leaf .leaf) .leaf)) (.node (32,9) (.node (9,0) (.node (2,0) .leaf .leaf) .leaf) (.node (370,68) (.node (2,0) .leaf .leaf) .leaf))) (.node (2,0) (.node (4,0) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf) (.node (2,0) (.node (9,0) .leaf .leaf) .leaf)) (.node (9,0) (.node (8,0) (.node (2,0) .leaf .leaf) .leaf) (.node (8,0) (.node (15,0) .leaf .leaf) .leaf)))) (.node (2,0) (.node (9,0) (.node (4,0) (.node (2,0) (.node (9,0) .leaf .leaf) .leaf) (.node (4,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (20,0) (.node (4,0) (.node (8,0) .leaf .leaf) .leaf) (.node (10,0) (.node (4,0) .leaf .leaf) .leaf))) (.node (8,0) (.node (2,0) (.node (8,0) (.node (9,0) .leaf .leaf) .leaf) (.node (8,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (10,0) (.node (2,0) .leaf .leaf) .leaf) (.node (10,0) .leaf .leaf)))))

private def witTree_s34 : BinTree (ℕ × ℕ) :=
  (.node (2,0) (.node (4,0) (.node (4,0) (.node (8,0) (.node (9,0) (.node (4,0) .leaf .leaf) .leaf) (.node (9,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (4,0) (.node (9,0) .leaf .leaf) .leaf) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf))) (.node (14,0) (.node (2,0) (.node (2,0) (.node (14,0) .leaf .leaf) .leaf) (.node (8,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (8,0) (.node (2,0) (.node (34,102) .leaf .leaf) .leaf) (.node (14,0) (.node (2,0) .leaf .leaf) .leaf)))) (.node (2,0) (.node (21,0) (.node (9,0) (.node (4,0) (.node (2,0) .leaf .leaf) .leaf) (.node (2,0) (.node (20,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (9,0) (.node (4,0) .leaf .leaf) .leaf) (.node (4,0) (.node (10,0) .leaf .leaf) .leaf))) (.node (2,0) (.node (8,0) (.node (4,0) (.node (8,0) .leaf .leaf) .leaf) (.node (2,0) (.node (9,0) .leaf .leaf) .leaf)) (.node (10,0) (.node (4,0) (.node (14,0) .leaf .leaf) .leaf) (.node (2,0) .leaf .leaf)))))

private def witTree_s35 : BinTree (ℕ × ℕ) :=
  (.node (9,0) (.node (2,0) (.node (2,0) (.node (2,0) (.node (10,0) (.node (2,0) .leaf .leaf) .leaf) (.node (10,0) (.node (9,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (27,32) (.node (4,0) .leaf .leaf) .leaf) (.node (14,0) (.node (26,130) .leaf .leaf) .leaf))) (.node (10,0) (.node (2,0) (.node (15,0) (.node (9,0) .leaf .leaf) .leaf) (.node (8,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (2,0) (.node (8,0) .leaf .leaf) .leaf) (.node (4,0) (.node (9,0) .leaf .leaf) .leaf)))) (.node (8,0) (.node (4,0) (.node (10,0) (.node (16,0) (.node (15,0) .leaf .leaf) .leaf) (.node (15,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (8,0) (.node (10,0) .leaf .leaf) .leaf) (.node (2,0) (.node (8,0) .leaf .leaf) .leaf))) (.node (2,0) (.node (4,0) (.node (16,0) (.node (4,0) .leaf .leaf) .leaf) (.node (44,50) (.node (2,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf) (.node (21,0) .leaf .leaf)))))

private def witTree_s36 : BinTree (ℕ × ℕ) :=
  (.node (8,0) (.node (2,0) (.node (4,0) (.node (2,0) (.node (15,0) (.node (14,0) .leaf .leaf) .leaf) (.node (4,0) (.node (8,0) .leaf .leaf) .leaf)) (.node (14,0) (.node (2,0) (.node (9,0) .leaf .leaf) .leaf) (.node (32,52) (.node (10,0) .leaf .leaf) .leaf))) (.node (4,0) (.node (4,0) (.node (2,0) (.node (20,0) .leaf .leaf) .leaf) (.node (9,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (10,0) (.node (14,0) .leaf .leaf) .leaf) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf)))) (.node (8,0) (.node (2,0) (.node (2,0) (.node (15,0) (.node (8,0) .leaf .leaf) .leaf) (.node (4,0) (.node (14,0) .leaf .leaf) .leaf)) (.node (8,0) (.node (26,35) (.node (4,0) .leaf .leaf) .leaf) (.node (2,0) (.node (9,0) .leaf .leaf) .leaf))) (.node (4,0) (.node (10,0) (.node (4,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (8,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (2,0) (.node (32,105) .leaf .leaf) .leaf) (.node (4,0) .leaf .leaf)))))

private def witTree_s37 : BinTree (ℕ × ℕ) :=
  (.node (2,0) (.node (4,0) (.node (8,0) (.node (4,0) (.node (4,0) (.node (8,0) .leaf .leaf) .leaf) (.node (2,0) (.node (16,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (8,0) (.node (2,0) .leaf .leaf) .leaf) (.node (8,0) (.node (4,0) .leaf .leaf) .leaf))) (.node (16,0) (.node (2,0) (.node (10,0) (.node (4,0) .leaf .leaf) .leaf) (.node (4,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf) (.node (9,0) (.node (26,143) .leaf .leaf) .leaf)))) (.node (10,0) (.node (8,0) (.node (2,0) (.node (28,24) (.node (9,0) .leaf .leaf) .leaf) (.node (9,0) (.node (39,113) .leaf .leaf) .leaf)) (.node (4,0) (.node (9,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (15,0) .leaf .leaf) .leaf))) (.node (2,0) (.node (10,0) (.node (2,0) (.node (15,0) .leaf .leaf) .leaf) (.node (15,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (9,0) (.node (8,0) (.node (2,0) .leaf .leaf) .leaf) (.node (2,0) .leaf .leaf)))))

private def witTree_s38 : BinTree (ℕ × ℕ) :=
  (.node (9,0) (.node (4,0) (.node (2,0) (.node (4,0) (.node (2,0) (.node (8,0) .leaf .leaf) .leaf) (.node (8,0) (.node (10,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf) (.node (10,0) (.node (2,0) .leaf .leaf) .leaf))) (.node (8,0) (.node (9,0) (.node (4,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (8,0) .leaf .leaf) .leaf)) (.node (38,13) (.node (21,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (2,0) .leaf .leaf) .leaf)))) (.node (8,0) (.node (2,0) (.node (8,0) (.node (4,0) (.node (4,0) .leaf .leaf) .leaf) (.node (2,0) (.node (8,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (4,0) (.node (21,0) .leaf .leaf) .leaf) (.node (9,0) (.node (4,0) .leaf .leaf) .leaf))) (.node (9,0) (.node (4,0) (.node (15,0) (.node (2,0) .leaf .leaf) .leaf) (.node (10,0) (.node (14,0) .leaf .leaf) .leaf)) (.node (44,16) (.node (2,0) (.node (92,108) .leaf .leaf) .leaf) (.node (2,0) .leaf .leaf)))))

private def witTree_s39 : BinTree (ℕ × ℕ) :=
  (.node (15,0) (.node (16,0) (.node (4,0) (.node (2,0) (.node (20,0) (.node (16,0) .leaf .leaf) .leaf) (.node (4,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (10,0) (.node (14,0) .leaf .leaf) .leaf) (.node (8,0) (.node (20,0) .leaf .leaf) .leaf))) (.node (2,0) (.node (4,0) (.node (4,0) (.node (4,0) .leaf .leaf) .leaf) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (9,0) (.node (10,0) (.node (9,0) .leaf .leaf) .leaf) (.node (2,0) .leaf .leaf)))) (.node (2,0) (.node (2,0) (.node (8,0) (.node (9,0) (.node (9,0) .leaf .leaf) .leaf) (.node (8,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (8,0) (.node (16,0) (.node (10,0) .leaf .leaf) .leaf) (.node (10,0) (.node (2,0) .leaf .leaf) .leaf))) (.node (4,0) (.node (9,0) (.node (4,0) (.node (10,0) .leaf .leaf) .leaf) (.node (2,0) (.node (15,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf) (.node (8,0) .leaf .leaf)))))

private def witTree_s40 : BinTree (ℕ × ℕ) :=
  (.node (2,0) (.node (4,0) (.node (2,0) (.node (4,0) (.node (2,0) (.node (106,83) .leaf .leaf) .leaf) (.node (2,0) (.node (9,0) .leaf .leaf) .leaf)) (.node (10,0) (.node (4,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (8,0) .leaf .leaf) .leaf))) (.node (9,0) (.node (2,0) (.node (14,0) (.node (8,0) .leaf .leaf) .leaf) (.node (8,0) (.node (40,114) .leaf .leaf) .leaf)) (.node (8,0) (.node (8,0) (.node (4,0) .leaf .leaf) .leaf) (.node (9,0) (.node (4,0) .leaf .leaf) .leaf)))) (.node (2,0) (.node (10,0) (.node (15,0) (.node (4,0) (.node (15,0) .leaf .leaf) .leaf) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (14,0) (.node (4,0) .leaf .leaf) .leaf) (.node (8,0) (.node (2,0) .leaf .leaf) .leaf))) (.node (4,0) (.node (10,0) (.node (2,0) (.node (21,0) .leaf .leaf) .leaf) (.node (9,0) (.node (8,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (4,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) .leaf .leaf)))))

private def witTree_s41 : BinTree (ℕ × ℕ) :=
  (.node (2,0) (.node (2,0) (.node (14,0) (.node (9,0) (.node (2,0) (.node (2,0) .leaf .leaf) .leaf) (.node (8,0) (.node (10,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (2,0) (.node (8,0) .leaf .leaf) .leaf) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf))) (.node (8,0) (.node (15,0) (.node (4,0) (.node (9,0) .leaf .leaf) .leaf) (.node (8,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf) (.node (8,0) (.node (9,0) .leaf .leaf) .leaf)))) (.node (4,0) (.node (2,0) (.node (4,0) (.node (4,0) (.node (4,0) .leaf .leaf) .leaf) (.node (14,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (9,0) (.node (15,0) (.node (9,0) .leaf .leaf) .leaf) (.node (8,0) (.node (8,0) .leaf .leaf) .leaf))) (.node (2,0) (.node (2,0) (.node (9,0) (.node (4,0) .leaf .leaf) .leaf) (.node (10,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (15,0) (.node (2,0) (.node (10,0) .leaf .leaf) .leaf) (.node (9,0) .leaf .leaf)))))

private def witTree_s42 : BinTree (ℕ × ℕ) :=
  (.node (4,0) (.node (2,0) (.node (4,0) (.node (9,0) (.node (4,0) (.node (9,0) .leaf .leaf) .leaf) (.node (2,0) (.node (8,0) .leaf .leaf) .leaf)) (.node (8,0) (.node (2,0) (.node (9,0) .leaf .leaf) .leaf) (.node (15,0) (.node (51,125) .leaf .leaf) .leaf))) (.node (4,0) (.node (8,0) (.node (8,0) (.node (8,0) .leaf .leaf) .leaf) (.node (9,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (4,0) (.node (9,0) .leaf .leaf) .leaf) (.node (16,0) (.node (4,0) .leaf .leaf) .leaf)))) (.node (9,0) (.node (9,0) (.node (2,0) (.node (10,0) (.node (4,0) .leaf .leaf) .leaf) (.node (15,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf) (.node (2,0) (.node (2,0) .leaf .leaf) .leaf))) (.node (8,0) (.node (2,0) (.node (8,0) (.node (21,0) .leaf .leaf) .leaf) (.node (4,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (10,0) (.node (4,0) .leaf .leaf) .leaf) (.node (100,78) .leaf .leaf)))))

private def witTree_s43 : BinTree (ℕ × ℕ) :=
  (.node (8,0) (.node (15,0) (.node (2,0) (.node (4,0) (.node (8,0) (.node (8,0) .leaf .leaf) .leaf) (.node (9,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (8,0) (.node (14,0) .leaf .leaf) .leaf) (.node (2,0) (.node (8,0) .leaf .leaf) .leaf))) (.node (2,0) (.node (8,0) (.node (10,0) (.node (8,0) .leaf .leaf) .leaf) (.node (4,0) (.node (14,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (26,38) (.node (45,104) .leaf .leaf) .leaf) (.node (10,0) (.node (2,0) .leaf .leaf) .leaf)))) (.node (9,0) (.node (10,0) (.node (2,0) (.node (8,0) (.node (16,0) .leaf .leaf) .leaf) (.node (4,0) (.node (10,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (2,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (9,0) .leaf .leaf) .leaf))) (.node (2,0) (.node (4,0) (.node (14,0) (.node (4,0) .leaf .leaf) .leaf) (.node (2,0) (.node (26,120) .leaf .leaf) .leaf)) (.node (21,0) (.node (20,0) (.node (2,0) .leaf .leaf) .leaf) (.node (2,0) .leaf .leaf)))))

private def witTree_s44 : BinTree (ℕ × ℕ) :=
  (.node (2,0) (.node (8,0) (.node (2,0) (.node (9,0) (.node (2,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (10,0) .leaf .leaf) .leaf)) (.node (8,0) (.node (4,0) (.node (8,0) .leaf .leaf) .leaf) (.node (9,0) (.node (4,0) .leaf .leaf) .leaf))) (.node (4,0) (.node (14,0) (.node (10,0) (.node (14,0) .leaf .leaf) .leaf) (.node (33,45) (.node (8,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (2,0) (.node (2,0) .leaf .leaf) .leaf) (.node (8,0) (.node (39,136) .leaf .leaf) .leaf)))) (.node (20,0) (.node (4,0) (.node (4,0) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf) (.node (15,0) (.node (8,0) .leaf .leaf) .leaf)) (.node (16,0) (.node (4,0) (.node (2,0) .leaf .leaf) .leaf) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf))) (.node (2,0) (.node (2,0) (.node (2,0) (.node (8,0) .leaf .leaf) .leaf) (.node (34,46) (.node (2,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (2,0) (.node (8,0) .leaf .leaf) .leaf) (.node (2,0) .leaf .leaf)))))

private def witTree_s45 : BinTree (ℕ × ℕ) :=
  (.node (4,0) (.node (9,0) (.node (22,0) (.node (15,0) (.node (8,0) (.node (9,0) .leaf .leaf) .leaf) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (8,0) (.node (2,0) (.node (2,0) .leaf .leaf) .leaf) (.node (8,0) (.node (14,0) .leaf .leaf) .leaf))) (.node (2,0) (.node (56,8) (.node (4,0) (.node (15,0) .leaf .leaf) .leaf) (.node (9,0) (.node (9,0) .leaf .leaf) .leaf)) (.node (9,0) (.node (8,0) (.node (10,0) .leaf .leaf) .leaf) (.node (16,0) (.node (15,0) .leaf .leaf) .leaf)))) (.node (2,0) (.node (2,0) (.node (8,0) (.node (9,0) (.node (4,0) .leaf .leaf) .leaf) (.node (10,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (8,0) (.node (4,0) .leaf .leaf) .leaf) (.node (14,0) (.node (2,0) .leaf .leaf) .leaf))) (.node (10,0) (.node (2,0) (.node (8,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (14,0) (.node (2,0) .leaf .leaf) .leaf) (.node (8,0) .leaf .leaf)))))

private def witTree_s46 : BinTree (ℕ × ℕ) :=
  (.node (4,0) (.node (8,0) (.node (9,0) (.node (20,0) (.node (8,0) (.node (4,0) .leaf .leaf) .leaf) (.node (2,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (10,0) (.node (10,0) (.node (10,0) .leaf .leaf) .leaf) (.node (2,0) (.node (45,128) .leaf .leaf) .leaf))) (.node (34,2) (.node (4,0) (.node (9,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (2,0) (.node (20,0) .leaf .leaf) .leaf) (.node (2,0) (.node (9,0) .leaf .leaf) .leaf)))) (.node (2,0) (.node (4,0) (.node (2,0) (.node (10,0) (.node (2,0) .leaf .leaf) .leaf) (.node (8,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (10,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (10,0) .leaf .leaf) .leaf))) (.node (2,0) (.node (8,0) (.node (4,0) (.node (4,0) .leaf .leaf) .leaf) (.node (2,0) (.node (16,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (15,0) (.node (9,0) .leaf .leaf) .leaf) (.node (4,0) .leaf .leaf)))))

private def witTree_s47 : BinTree (ℕ × ℕ) :=
  (.node (2,0) (.node (2,0) (.node (10,0) (.node (4,0) (.node (2,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (9,0) .leaf .leaf) .leaf)) (.node (15,0) (.node (8,0) (.node (21,0) .leaf .leaf) .leaf) (.node (14,0) (.node (2,0) .leaf .leaf) .leaf))) (.node (4,0) (.node (9,0) (.node (4,0) (.node (2,0) .leaf .leaf) .leaf) (.node (16,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (8,0) (.node (2,0) (.node (14,0) .leaf .leaf) .leaf) (.node (15,0) .leaf .leaf)))) (.node (4,0) (.node (2,0) (.node (4,0) (.node (2,0) (.node (8,0) .leaf .leaf) .leaf) (.node (2,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (14,0) (.node (4,0) (.node (10,0) .leaf .leaf) .leaf) (.node (32,73) (.node (20,0) .leaf .leaf) .leaf))) (.node (9,0) (.node (4,0) (.node (2,0) (.node (8,0) .leaf .leaf) .leaf) (.node (28,51) (.node (10,0) .leaf .leaf) .leaf)) (.node (8,0) (.node (9,0) (.node (10,0) .leaf .leaf) .leaf) (.node (9,0) .leaf .leaf)))))

private def witTree_s48 : BinTree (ℕ × ℕ) :=
  (.node (4,0) (.node (9,0) (.node (4,0) (.node (16,0) (.node (4,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (10,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (14,0) (.node (2,0) .leaf .leaf) .leaf) (.node (20,0) (.node (9,0) .leaf .leaf) .leaf))) (.node (2,0) (.node (4,0) (.node (9,0) (.node (10,0) .leaf .leaf) .leaf) (.node (2,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (9,0) (.node (8,0) (.node (2,0) .leaf .leaf) .leaf) (.node (14,0) (.node (10,0) .leaf .leaf) .leaf)))) (.node (2,0) (.node (14,0) (.node (8,0) (.node (2,0) (.node (38,86) .leaf .leaf) .leaf) (.node (4,0) (.node (10,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (16,0) (.node (8,0) .leaf .leaf) .leaf) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf))) (.node (8,0) (.node (2,0) (.node (4,0) (.node (9,0) .leaf .leaf) .leaf) (.node (2,0) (.node (20,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (9,0) (.node (4,0) .leaf .leaf) .leaf) (.node (8,0) .leaf .leaf)))))

private def witTree_s49 : BinTree (ℕ × ℕ) :=
  (.node (2,0) (.node (4,0) (.node (2,0) (.node (8,0) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf) (.node (26,42) (.node (9,0) .leaf .leaf) .leaf)) (.node (15,0) (.node (4,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (15,0) .leaf .leaf) .leaf))) (.node (2,0) (.node (2,0) (.node (10,0) (.node (2,0) .leaf .leaf) .leaf) (.node (15,0) (.node (9,0) .leaf .leaf) .leaf)) (.node (8,0) (.node (4,0) (.node (32,103) .leaf .leaf) .leaf) (.node (10,0) (.node (8,0) .leaf .leaf) .leaf)))) (.node (2,0) (.node (4,0) (.node (2,0) (.node (8,0) (.node (16,0) .leaf .leaf) .leaf) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (8,0) (.node (2,0) (.node (26,101) .leaf .leaf) .leaf) (.node (8,0) (.node (2,0) .leaf .leaf) .leaf))) (.node (4,0) (.node (4,0) (.node (8,0) (.node (10,0) .leaf .leaf) .leaf) (.node (9,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (4,0) (.node (14,0) .leaf .leaf) .leaf) (.node (9,0) .leaf .leaf)))))

private def witTree_s50 : BinTree (ℕ × ℕ) :=
  (.node (9,0) (.node (2,0) (.node (2,0) (.node (8,0) (.node (14,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (9,0) .leaf .leaf) .leaf)) (.node (8,0) (.node (2,0) (.node (10,0) .leaf .leaf) .leaf) (.node (9,0) (.node (2,0) .leaf .leaf) .leaf))) (.node (8,0) (.node (2,0) (.node (15,0) (.node (10,0) .leaf .leaf) .leaf) (.node (8,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (2,0) (.node (16,0) .leaf .leaf) .leaf) (.node (8,0) (.node (14,0) .leaf .leaf) .leaf)))) (.node (8,0) (.node (8,0) (.node (4,0) (.node (2,0) (.node (20,0) .leaf .leaf) .leaf) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (4,0) (.node (2,0) .leaf .leaf) .leaf) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf))) (.node (14,0) (.node (4,0) (.node (2,0) (.node (14,0) .leaf .leaf) .leaf) (.node (8,0) (.node (46,117) .leaf .leaf) .leaf)) (.node (4,0) (.node (2,0) (.node (20,0) .leaf .leaf) .leaf) (.node (14,0) .leaf .leaf)))))

private def witTree_s51 : BinTree (ℕ × ℕ) :=
  (.node (10,0) (.node (2,0) (.node (4,0) (.node (9,0) (.node (20,0) (.node (10,0) .leaf .leaf) .leaf) (.node (8,0) (.node (21,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (9,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (14,0) .leaf .leaf) .leaf))) (.node (4,0) (.node (21,0) (.node (26,30) (.node (8,0) .leaf .leaf) .leaf) (.node (9,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (10,0) (.node (8,0) (.node (9,0) .leaf .leaf) .leaf) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf)))) (.node (8,0) (.node (2,0) (.node (4,0) (.node (16,0) (.node (8,0) .leaf .leaf) .leaf) (.node (15,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (4,0) (.node (4,0) .leaf .leaf) .leaf) (.node (15,0) (.node (8,0) .leaf .leaf) .leaf))) (.node (4,0) (.node (2,0) (.node (8,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (8,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (10,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) .leaf .leaf)))))

private def witTree_s52 : BinTree (ℕ × ℕ) :=
  (.node (4,0) (.node (8,0) (.node (2,0) (.node (8,0) (.node (4,0) (.node (4,0) .leaf .leaf) .leaf) (.node (2,0) (.node (28,111) .leaf .leaf) .leaf)) (.node (14,0) (.node (21,0) (.node (9,0) .leaf .leaf) .leaf) (.node (9,0) (.node (15,0) .leaf .leaf) .leaf))) (.node (2,0) (.node (2,0) (.node (9,0) (.node (28,92) .leaf .leaf) .leaf) (.node (10,0) (.node (9,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (4,0) (.node (4,0) .leaf .leaf) .leaf) (.node (2,0) (.node (2,0) .leaf .leaf) .leaf)))) (.node (9,0) (.node (20,0) (.node (10,0) (.node (4,0) (.node (10,0) .leaf .leaf) .leaf) (.node (2,0) (.node (10,0) .leaf .leaf) .leaf)) (.node (8,0) (.node (9,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (15,0) .leaf .leaf) .leaf))) (.node (2,0) (.node (4,0) (.node (2,0) (.node (20,0) .leaf .leaf) .leaf) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (9,0) (.node (4,0) (.node (10,0) .leaf .leaf) .leaf) (.node (2,0) .leaf .leaf)))))

private def witTree_s53 : BinTree (ℕ × ℕ) :=
  (.node (2,0) (.node (2,0) (.node (9,0) (.node (2,0) (.node (2,0) (.node (8,0) .leaf .leaf) .leaf) (.node (4,0) (.node (9,0) .leaf .leaf) .leaf)) (.node (15,0) (.node (4,0) (.node (4,0) .leaf .leaf) .leaf) (.node (10,0) (.node (2,0) .leaf .leaf) .leaf))) (.node (4,0) (.node (9,0) (.node (45,28) (.node (2,0) .leaf .leaf) .leaf) (.node (2,0) (.node (20,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (2,0) (.node (2,0) .leaf .leaf) .leaf) (.node (8,0) (.node (15,0) .leaf .leaf) .leaf)))) (.node (4,0) (.node (4,0) (.node (8,0) (.node (8,0) (.node (10,0) .leaf .leaf) .leaf) (.node (14,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (8,0) (.node (15,0) .leaf .leaf) .leaf) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf))) (.node (14,0) (.node (4,0) (.node (9,0) (.node (4,0) .leaf .leaf) .leaf) (.node (8,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (10,0) (.node (9,0) (.node (4,0) .leaf .leaf) .leaf) (.node (2,0) .leaf .leaf)))))

private def witTree_s54 : BinTree (ℕ × ℕ) :=
  (.node (8,0) (.node (2,0) (.node (10,0) (.node (2,0) (.node (8,0) (.node (9,0) .leaf .leaf) .leaf) (.node (4,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (14,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (10,0) .leaf .leaf) .leaf))) (.node (9,0) (.node (15,0) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (9,0) (.node (4,0) (.node (16,0) .leaf .leaf) .leaf) (.node (2,0) (.node (8,0) .leaf .leaf) .leaf)))) (.node (4,0) (.node (2,0) (.node (4,0) (.node (2,0) (.node (2,0) .leaf .leaf) .leaf) (.node (8,0) (.node (9,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf) (.node (9,0) (.node (2,0) .leaf .leaf) .leaf))) (.node (4,0) (.node (2,0) (.node (8,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (8,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (9,0) (.node (9,0) .leaf .leaf) .leaf) (.node (15,0) .leaf .leaf)))))

private def witTree_s55 : BinTree (ℕ × ℕ) :=
  (.node (4,0) (.node (4,0) (.node (2,0) (.node (20,0) (.node (4,0) (.node (4,0) .leaf .leaf) .leaf) (.node (2,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (10,0) (.node (10,0) .leaf .leaf) .leaf) (.node (26,70) (.node (4,0) .leaf .leaf) .leaf))) (.node (10,0) (.node (2,0) (.node (2,0) (.node (2,0) .leaf .leaf) .leaf) (.node (20,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (10,0) (.node (4,0) (.node (8,0) .leaf .leaf) .leaf) (.node (15,0) .leaf .leaf)))) (.node (15,0) (.node (4,0) (.node (26,6) (.node (4,0) (.node (9,0) .leaf .leaf) .leaf) (.node (4,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (14,0) (.node (9,0) (.node (8,0) .leaf .leaf) .leaf) (.node (10,0) (.node (14,0) .leaf .leaf) .leaf))) (.node (2,0) (.node (10,0) (.node (2,0) (.node (8,0) .leaf .leaf) .leaf) (.node (2,0) (.node (8,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (8,0) (.node (2,0) .leaf .leaf) .leaf) (.node (8,0) .leaf .leaf)))))

private def witTree_s56 : BinTree (ℕ × ℕ) :=
  (.node (2,0) (.node (2,0) (.node (9,0) (.node (2,0) (.node (2,0) (.node (26,84) .leaf .leaf) .leaf) (.node (8,0) (.node (15,0) .leaf .leaf) .leaf)) (.node (22,0) (.node (2,0) (.node (8,0) .leaf .leaf) .leaf) (.node (2,0) (.node (32,123) .leaf .leaf) .leaf))) (.node (8,0) (.node (10,0) (.node (4,0) (.node (9,0) .leaf .leaf) .leaf) (.node (16,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (9,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (2,0) .leaf .leaf) .leaf)))) (.node (8,0) (.node (4,0) (.node (4,0) (.node (2,0) (.node (15,0) .leaf .leaf) .leaf) (.node (2,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (9,0) (.node (22,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (8,0) .leaf .leaf) .leaf))) (.node (2,0) (.node (8,0) (.node (9,0) (.node (4,0) .leaf .leaf) .leaf) (.node (20,0) (.node (16,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (2,0) (.node (8,0) .leaf .leaf) .leaf) (.node (2,0) .leaf .leaf)))))

private def witTree_s57 : BinTree (ℕ × ℕ) :=
  (.node (4,0) (.node (10,0) (.node (10,0) (.node (9,0) (.node (8,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (10,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf) (.node (8,0) (.node (2,0) .leaf .leaf) .leaf))) (.node (8,0) (.node (4,0) (.node (2,0) (.node (32,94) .leaf .leaf) .leaf) (.node (20,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (4,0) (.node (2,0) .leaf .leaf) .leaf) (.node (8,0) (.node (8,0) .leaf .leaf) .leaf)))) (.node (2,0) (.node (15,0) (.node (2,0) (.node (2,0) (.node (2,0) .leaf .leaf) .leaf) (.node (10,0) (.node (9,0) .leaf .leaf) .leaf)) (.node (8,0) (.node (8,0) (.node (4,0) .leaf .leaf) .leaf) (.node (26,71) (.node (27,134) .leaf .leaf) .leaf))) (.node (4,0) (.node (9,0) (.node (4,0) (.node (2,0) .leaf .leaf) .leaf) (.node (32,48) (.node (22,0) .leaf .leaf) .leaf)) (.node (8,0) (.node (9,0) (.node (4,0) .leaf .leaf) .leaf) (.node (4,0) .leaf .leaf)))))

private def witTree_s58 : BinTree (ℕ × ℕ) :=
  (.node (2,0) (.node (8,0) (.node (2,0) (.node (20,0) (.node (2,0) (.node (8,0) .leaf .leaf) .leaf) (.node (9,0) (.node (14,0) .leaf .leaf) .leaf)) (.node (9,0) (.node (4,0) (.node (10,0) .leaf .leaf) .leaf) (.node (16,0) (.node (4,0) .leaf .leaf) .leaf))) (.node (2,0) (.node (14,0) (.node (10,0) (.node (4,0) .leaf .leaf) .leaf) (.node (10,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (10,0) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf) (.node (9,0) (.node (2,0) .leaf .leaf) .leaf)))) (.node (9,0) (.node (4,0) (.node (2,0) (.node (8,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (8,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (10,0) (.node (2,0) .leaf .leaf) .leaf) (.node (10,0) (.node (9,0) .leaf .leaf) .leaf))) (.node (14,0) (.node (21,0) (.node (8,0) (.node (4,0) .leaf .leaf) .leaf) (.node (2,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (9,0) (.node (4,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) .leaf .leaf)))))

private def witTree_s59 : BinTree (ℕ × ℕ) :=
  (.node (10,0) (.node (8,0) (.node (2,0) (.node (2,0) (.node (10,0) (.node (8,0) .leaf .leaf) .leaf) (.node (20,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (16,0) (.node (8,0) .leaf .leaf) .leaf) (.node (14,0) (.node (9,0) .leaf .leaf) .leaf))) (.node (4,0) (.node (10,0) (.node (10,0) (.node (14,0) .leaf .leaf) .leaf) (.node (2,0) (.node (10,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (9,0) (.node (16,0) .leaf .leaf) .leaf) (.node (4,0) (.node (2,0) .leaf .leaf) .leaf)))) (.node (4,0) (.node (4,0) (.node (20,0) (.node (14,0) (.node (8,0) .leaf .leaf) .leaf) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (15,0) (.node (8,0) (.node (14,0) .leaf .leaf) .leaf) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf))) (.node (9,0) (.node (2,0) (.node (15,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (14,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (4,0) (.node (8,0) .leaf .leaf) .leaf) (.node (10,0) .leaf .leaf)))))

private def witTree_s60 : BinTree (ℕ × ℕ) :=
  (.node (4,0) (.node (9,0) (.node (8,0) (.node (10,0) (.node (10,0) (.node (9,0) .leaf .leaf) .leaf) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (2,0) (.node (28,98) .leaf .leaf) .leaf) (.node (4,0) (.node (2,0) .leaf .leaf) .leaf))) (.node (2,0) (.node (4,0) (.node (4,0) (.node (15,0) .leaf .leaf) .leaf) (.node (9,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (14,0) (.node (4,0) (.node (15,0) .leaf .leaf) .leaf) (.node (9,0) (.node (4,0) .leaf .leaf) .leaf)))) (.node (4,0) (.node (2,0) (.node (2,0) (.node (9,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (9,0) .leaf .leaf) .leaf)) (.node (8,0) (.node (2,0) (.node (8,0) .leaf .leaf) .leaf) (.node (2,0) (.node (2,0) .leaf .leaf) .leaf))) (.node (4,0) (.node (9,0) (.node (20,0) (.node (16,0) .leaf .leaf) .leaf) (.node (4,0) (.node (22,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (2,0) (.node (8,0) .leaf .leaf) .leaf) (.node (4,0) .leaf .leaf)))))

private def witTree_s61 : BinTree (ℕ × ℕ) :=
  (.node (2,0) (.node (4,0) (.node (4,0) (.node (4,0) (.node (14,0) (.node (4,0) .leaf .leaf) .leaf) (.node (10,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (9,0) (.node (8,0) (.node (14,0) .leaf .leaf) .leaf) (.node (8,0) (.node (8,0) .leaf .leaf) .leaf))) (.node (2,0) (.node (4,0) (.node (2,0) (.node (26,95) .leaf .leaf) .leaf) (.node (15,0) (.node (9,0) .leaf .leaf) .leaf)) (.node (4,0) (.node (4,0) (.node (10,0) .leaf .leaf) .leaf) (.node (10,0) (.node (14,0) .leaf .leaf) .leaf)))) (.node (2,0) (.node (28,1) (.node (9,0) (.node (10,0) (.node (2,0) .leaf .leaf) .leaf) (.node (14,0) (.node (8,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (9,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (10,0) .leaf .leaf) .leaf))) (.node (4,0) (.node (20,0) (.node (8,0) (.node (15,0) .leaf .leaf) .leaf) (.node (2,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (4,0) (.node (10,0) .leaf .leaf) .leaf) (.node (9,0) .leaf .leaf)))))

private def witTree_s62 : BinTree (ℕ × ℕ) :=
  (.node (2,0) (.node (4,0) (.node (10,0) (.node (4,0) (.node (9,0) (.node (2,0) .leaf .leaf) .leaf) (.node (4,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (8,0) (.node (14,0) (.node (4,0) .leaf .leaf) .leaf) (.node (20,0) (.node (4,0) .leaf .leaf) .leaf))) (.node (4,0) (.node (2,0) (.node (4,0) (.node (14,0) .leaf .leaf) .leaf) (.node (2,0) (.node (10,0) .leaf .leaf) .leaf)) (.node (2,0) (.node (10,0) (.node (4,0) .leaf .leaf) .leaf) (.node (15,0) (.node (10,0) .leaf .leaf) .leaf)))) (.node (4,0) (.node (2,0) (.node (8,0) (.node (4,0) (.node (34,89) .leaf .leaf) .leaf) (.node (9,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (10,0) (.node (10,0) (.node (9,0) .leaf .leaf) .leaf) (.node (2,0) (.node (15,0) .leaf .leaf) .leaf))) (.node (9,0) (.node (4,0) (.node (2,0) (.node (2,0) .leaf .leaf) .leaf) (.node (10,0) (.node (9,0) .leaf .leaf) .leaf)) (.node (8,0) (.node (8,0) (.node (4,0) .leaf .leaf) .leaf) (.node (2,0) .leaf .leaf)))))

private def witTree_s63 : BinTree (ℕ × ℕ) :=
  (.node (4,0) (.node (2,0) (.node (8,0) (.node (2,0) (.node (4,0) (.node (2,0) .leaf .leaf) .leaf) (.node (2,0) (.node (8,0) .leaf .leaf) .leaf)) (.node (16,0) (.node (15,0) (.node (4,0) .leaf .leaf) .leaf) (.node (20,0) (.node (14,0) .leaf .leaf) .leaf))) (.node (2,0) (.node (8,0) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf) (.node (14,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (14,0) (.node (8,0) (.node (10,0) .leaf .leaf) .leaf) (.node (4,0) .leaf .leaf)))) (.node (2,0) (.node (14,0) (.node (2,0) (.node (2,0) (.node (4,0) .leaf .leaf) .leaf) (.node (4,0) (.node (2,0) .leaf .leaf) .leaf)) (.node (10,0) (.node (2,0) (.node (20,0) .leaf .leaf) .leaf) (.node (9,0) (.node (9,0) .leaf .leaf) .leaf))) (.node (15,0) (.node (2,0) (.node (4,0) (.node (9,0) .leaf .leaf) .leaf) (.node (8,0) (.node (4,0) .leaf .leaf) .leaf)) (.node (8,0) (.node (16,0) (.node (14,0) .leaf .leaf) .leaf) (.node (8,0) .leaf .leaf)))))

private def witTree : BinTree (ℕ × ℕ) :=
(.node (1,0)
  (.node (1,0)
    (.node (1,0)
      (.node (7,0)
        (.node (1,0)
          (.node (13,0)
            witTree_s0
            witTree_s1)
          (.node (6,0)
            witTree_s2
            witTree_s3))
        (.node (5,0)
          (.node (1,0)
            witTree_s4
            witTree_s5)
          (.node (7,0)
            witTree_s6
            witTree_s7)))
      (.node (1,0)
        (.node (7,0)
          (.node (1,0)
            witTree_s8
            witTree_s9)
          (.node (1,0)
            witTree_s10
            witTree_s11))
        (.node (1,0)
          (.node (7,0)
            witTree_s12
            witTree_s13)
          (.node (1,0)
            witTree_s14
            witTree_s15))))
    (.node (1,0)
      (.node (1,0)
        (.node (1,0)
          (.node (5,0)
            witTree_s16
            witTree_s17)
          (.node (7,0)
            witTree_s18
            witTree_s19))
        (.node (12,0)
          (.node (1,0)
            witTree_s20
            witTree_s21)
          (.node (1,0)
            witTree_s22
            witTree_s23)))
      (.node (7,0)
        (.node (1,0)
          (.node (7,0)
            witTree_s24
            witTree_s25)
          (.node (5,0)
            witTree_s26
            witTree_s27))
        (.node (1,0)
          (.node (1,0)
            witTree_s28
            witTree_s29)
          (.node (11,0)
            witTree_s30
            witTree_s31)))))
  (.node (2,0)
    (.node (2,0)
      (.node (2,0)
        (.node (2,0)
          (.node (4,0)
            witTree_s32
            witTree_s33)
          (.node (4,0)
            witTree_s34
            witTree_s35))
        (.node (4,0)
          (.node (2,0)
            witTree_s36
            witTree_s37)
          (.node (2,0)
            witTree_s38
            witTree_s39)))
      (.node (4,0)
        (.node (2,0)
          (.node (4,0)
            witTree_s40
            witTree_s41)
          (.node (10,0)
            witTree_s42
            witTree_s43))
        (.node (2,0)
          (.node (2,0)
            witTree_s44
            witTree_s45)
          (.node (8,0)
            witTree_s46
            witTree_s47))))
    (.node (4,0)
      (.node (2,0)
        (.node (4,0)
          (.node (2,0)
            witTree_s48
            witTree_s49)
          (.node (2,0)
            witTree_s50
            witTree_s51))
        (.node (2,0)
          (.node (4,0)
            witTree_s52
            witTree_s53)
          (.node (2,0)
            witTree_s54
            witTree_s55)))
      (.node (2,0)
        (.node (10,0)
          (.node (2,0)
            witTree_s56
            witTree_s57)
          (.node (4,0)
            witTree_s58
            witTree_s59))
        (.node (8,0)
          (.node (14,0)
            witTree_s60
            witTree_s61)
          (.node (4,0)
            witTree_s62
            witTree_s63))))))

private def certTree_s0 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (104987,2,[(2,1,0),(7,1,0),(7499,1,0)]) (.node (12352979,2,[(2,1,0),(11,1,0),(23,1,0),(24413,1,0)]) (.node (211476953,3,[(2,3,0),(2383,1,0),(11093,1,0)]) .leaf .leaf) .leaf) (.node (273641,3,[(2,3,0),(5,1,0),(6841,1,0)]) .leaf .leaf))

private def certTree_s1 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1862219,2,[(2,1,0),(23,1,0),(40483,1,0)]) (.node (96932503,5,[(2,1,0),(3,2,0),(199,1,0),(27061,1,0)]) (.node (274403,2,[(2,1,0),(137201,1,142)]) .leaf .leaf) .leaf) (.node (713191,3,[(2,1,0),(3,1,0),(5,1,0),(23773,1,0)]) .leaf .leaf))

private def certTree_s2 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (440651,6,[(2,1,0),(5,2,0),(7,1,0),(1259,1,0)]) (.node (273313,7,[(2,5,0),(3,2,0),(13,1,0),(73,1,0)]) (.node (228829033,7,[(2,3,0),(3,2,0),(977,1,0),(3253,1,0)]) .leaf .leaf) .leaf) (.node (4873283,2,[(2,1,0),(59,1,0),(41299,1,0)]) .leaf .leaf))

private def certTree_s3 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (14132571923,2,[(2,1,0),(7,1,0),(2689,1,0),(375407,1,54)]) (.node (5564563,5,[(2,1,0),(3,1,0),(31,1,0),(29917,1,0)]) .leaf .leaf) (.node (54021271,3,[(2,1,0),(3,1,0),(5,1,0),(1800709,1,118)]) .leaf .leaf))

private def certTree_s4 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (272771,2,[(2,1,0),(5,1,0),(27277,1,0)]) (.node (718296273585620791300146377,3,[(2,3,0),(7,3,0),(24705959,1,64),(10595410564856281,1,66)]) (.node (5159023,6,[(2,1,0),(3,1,0),(11,1,0),(78167,1,0)]) .leaf .leaf) .leaf) (.node (125527,5,[(2,1,0),(3,1,0),(20921,1,0)]) .leaf .leaf))

private def certTree_s5 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (712409,3,[(2,3,0),(89051,1,0)]) (.node (14213134522220588581591,3,[(2,1,0),(3,4,0),(5,1,0),(23,1,0),(31,1,0),(24610209897703303,1,82)]) .leaf .leaf) (.node (106417,7,[(2,4,0),(3,2,0),(739,1,0)]) .leaf .leaf))

private def certTree_s6 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (105269,2,[(2,2,0),(26317,1,0)]) (.node (3312761,6,[(2,3,0),(5,1,0),(11,1,0),(7529,1,0)]) (.node (580696784543859649,11,[(2,6,0),(3,1,0),(7,1,0),(479,1,0),(902016826573,1,138)]) .leaf .leaf) .leaf) (.node (148789288586761,29,[(2,3,0),(3,1,0),(5,1,0),(1801,1,0),(9059,1,0),(75997,1,0)]) .leaf .leaf))

private def certTree_s7 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (532669,13,[(2,2,0),(3,1,0),(44389,1,0)]) (.node (118801,17,[(2,4,0),(3,3,0),(5,2,0),(11,1,0)]) .leaf .leaf) (.node (4873639,3,[(2,1,0),(3,1,0),(7,2,0),(11,2,0),(137,1,0)]) .leaf .leaf))

private def certTree_s8 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (169067,2,[(2,1,0),(84533,1,0)]) (.node (88295088040469,2,[(2,2,0),(29,1,0),(43,1,0),(1249,1,0),(2287,1,0),(6197,1,0)]) (.node (33388093,5,[(2,2,0),(3,3,0),(19,1,0),(53,1,0),(307,1,0)]) .leaf .leaf) .leaf) (.node (3012619,7,[(2,1,0),(3,1,0),(7,2,0),(10247,1,0)]) .leaf .leaf))

private def certTree_s9 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (26139989,2,[(2,2,0),(7,1,0),(479,1,0),(1949,1,0)]) (.node (135062124193,5,[(2,5,0),(3,4,0),(277,1,0),(313,1,0),(601,1,0)]) .leaf .leaf) (.node (141424951,3,[(2,1,0),(3,1,0),(5,2,0),(569,1,0),(1657,1,0)]) .leaf .leaf))

private def certTree_s10 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (3011857,10,[(2,4,0),(3,1,0),(17,1,0),(3691,1,0)]) (.node (4872733,2,[(2,2,0),(3,1,0),(239,1,0),(1699,1,0)]) (.node (4462867,2,[(2,1,0),(3,2,0),(37,1,0),(6701,1,0)]) .leaf .leaf) .leaf) (.node (4873321,7,[(2,3,0),(3,2,0),(5,1,0),(13537,1,0)]) .leaf .leaf))

private def certTree_s11 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (11105377,5,[(2,5,0),(3,1,0),(29,1,0),(3989,1,0)]) (.node (12754153,7,[(2,3,0),(3,3,0),(137,1,0),(431,1,0)]) .leaf .leaf) (.node (2607403,3,[(2,1,0),(3,1,0),(7,1,0),(62081,1,0)]) .leaf .leaf))

private def certTree_s12 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (599075921,6,[(2,4,0),(5,1,0),(17,1,0),(440497,1,36)]) (.node (1151659,2,[(2,1,0),(3,4,0),(7109,1,0)]) (.node (54021397,2,[(2,2,0),(3,1,0),(11,1,0),(13,1,0),(31481,1,0)]) .leaf .leaf) .leaf) (.node (273821,2,[(2,2,0),(5,1,0),(13691,1,0)]) .leaf .leaf))

private def certTree_s13 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1151629,2,[(2,2,0),(3,1,0),(19,1,0),(5051,1,0)]) (.node (169831,7,[(2,1,0),(3,3,0),(5,1,0),(17,1,0),(37,1,0)]) .leaf .leaf) (.node (4106120969,3,[(2,3,0),(97,1,0),(5291393,1,116)]) .leaf .leaf))

private def certTree_s14 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (7882841,3,[(2,3,0),(5,1,0),(7,1,0),(47,1,0),(599,1,0)]) (.node (32417566058323,2,[(2,1,0),(3,2,0),(1800975892129,1,76)]) (.node (33388231,3,[(2,1,0),(3,1,0),(5,1,0),(1112941,1,140)]) .leaf .leaf) .leaf) (.node (106213,2,[(2,2,0),(3,1,0),(53,1,0),(167,1,0)]) .leaf .leaf))

private def certTree_s15 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (16580777964738331,7,[(2,1,0),(3,1,0),(5,1,0),(7,2,0),(1907,1,0),(5914756577,1,60)]) (.node (487303,3,[(2,1,0),(3,1,0),(241,1,0),(337,1,0)]) .leaf .leaf) (.node (45537551911,3,[(2,1,0),(3,2,0),(5,1,0),(239,1,0),(2117041,1,124)]) .leaf .leaf))

private def certTree_s16 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (440507,2,[(2,1,0),(11,1,0),(20023,1,0)]) (.node (24705959,11,[(2,1,0),(12352979,1,63)]) (.node (2537723437,6,[(2,2,0),(3,1,0),(211476953,1,127)]) .leaf .leaf) .leaf) (.node (54020761,13,[(2,3,0),(3,1,0),(5,1,0),(67,1,0),(6719,1,0)]) .leaf .leaf))

private def certTree_s17 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (4872583,3,[(2,1,0),(3,3,0),(11,1,0),(13,1,0),(631,1,0)]) (.node (969325031,11,[(2,1,0),(5,1,0),(96932503,1,79)]) .leaf .leaf) (.node (3012901,2,[(2,2,0),(3,1,0),(5,2,0),(11,2,0),(83,1,0)]) .leaf .leaf))

private def certTree_s18 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (105173,2,[(2,2,0),(26293,1,0)]) (.node (105563,2,[(2,1,0),(47,1,0),(1123,1,0)]) (.node (141425243,5,[(2,1,0),(7,1,0),(59,1,0),(131,1,0),(1307,1,0)]) .leaf .leaf) .leaf) (.node (2537723077,2,[(2,2,0),(3,1,0),(7,1,0),(17,1,0),(47,1,0),(37811,1,0)]) .leaf .leaf))

private def certTree_s19 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (28265143847,5,[(2,1,0),(14132571923,1,55)]) (.node (33387379,2,[(2,1,0),(3,1,0),(5564563,1,87)]) .leaf .leaf) (.node (274223,5,[(2,1,0),(13,1,0),(53,1,0),(199,1,0)]) .leaf .leaf))

private def certTree_s20 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (440497,20,[(2,4,0),(3,2,0),(7,1,0),(19,1,0),(23,1,0)]) (.node (211556752854385743383003075047566523005919716545143554721844130148679940547579,2,[(2,1,0),(3,1,0),(331,1,0),(2371,1,0),(28265143847,1,56),(36359004299,1,58),(60862431605602331545123,1,62),(718296273585620791300146377,1,67)]) (.node (20636093,2,[(2,2,0),(5159023,1,131)]) .leaf .leaf) .leaf) (.node (3012649,7,[(2,3,0),(3,1,0),(125527,1,99)]) .leaf .leaf))

private def certTree_s21 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (4872617,3,[(2,3,0),(7,1,0),(87011,1,0)]) (.node (273473,3,[(2,6,0),(4273,1,0)]) .leaf .leaf) (.node (5291393,3,[(2,7,0),(67,1,0),(617,1,0)]) .leaf .leaf))

private def certTree_s22 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (105323,2,[(2,1,0),(7,1,0),(7523,1,0)]) (.node (1800975892129,26,[(2,5,0),(3,1,0),(7,1,0),(809,1,0),(3312761,1,75)]) (.node (1112941,2,[(2,2,0),(3,5,0),(5,1,0),(229,1,0)]) .leaf .leaf) .leaf) (.node (16860207025497409477,5,[(2,2,0),(3,1,0),(7,1,0),(19,1,0),(71,1,0),(148789288586761,1,107)]) .leaf .leaf))

private def certTree_s23 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (5914756577,3,[(2,5,0),(347,1,0),(532669,1,59)]) (.node (712807,3,[(2,1,0),(3,1,0),(118801,1,91)]) .leaf .leaf) (.node (2117041,7,[(2,4,0),(3,1,0),(5,1,0),(8821,1,0)]) .leaf .leaf))

private def certTree_s24 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (104999,11,[(2,1,0),(47,1,0),(1117,1,0)]) (.node (10595410564856281,7,[(2,3,0),(3,1,0),(5,1,0),(88295088040469,1,65)]) (.node (274283,2,[(2,1,0),(29,1,0),(4729,1,0)]) .leaf .leaf) .leaf) (.node (712939,2,[(2,1,0),(3,1,0),(31,1,0),(3833,1,0)]) .leaf .leaf))

private def certTree_s25 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (1568399341,10,[(2,2,0),(3,1,0),(5,1,0),(26139989,1,49)]) (.node (24610209897703303,3,[(2,1,0),(3,2,0),(53,1,0),(191,1,0),(135062124193,1,81)]) .leaf .leaf) (.node (228828781,2,[(2,2,0),(3,3,0),(5,1,0),(19,1,0),(22303,1,0)]) .leaf .leaf))

private def certTree_s26 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (272989,7,[(2,2,0),(3,2,0),(7583,1,0)]) (.node (33387181,2,[(2,2,0),(3,1,0),(5,1,0),(19,1,0),(29287,1,0)]) (.node (902016826573,2,[(2,2,0),(3,1,0),(16843,1,0),(4462867,1,137)]) .leaf .leaf) .leaf) (.node (170243,2,[(2,1,0),(85121,1,0)]) .leaf .leaf))

private def certTree_s27 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (36359004299,2,[(2,1,0),(1637,1,0),(11105377,1,57)]) (.node (105829,2,[(2,2,0),(3,1,0),(8819,1,0)]) .leaf .leaf) (.node (370251227,2,[(2,1,0),(71,1,0),(2607403,1,121)]) .leaf .leaf))

private def certTree_s28 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (272879,17,[(2,1,0),(19,1,0),(43,1,0),(167,1,0)]) (.node (273269,2,[(2,2,0),(53,1,0),(1289,1,0)]) (.node (442097,3,[(2,4,0),(27631,1,0)]) .leaf .leaf) .leaf) (.node (12754459,2,[(2,1,0),(3,2,0),(167,1,0),(4243,1,0)]) .leaf .leaf))

private def certTree_s29 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (375407,5,[(2,1,0),(23,1,0),(8161,1,0)]) (.node (87405881,3,[(2,3,0),(5,1,0),(241,1,0),(9067,1,0)]) .leaf .leaf) (.node (1800709,10,[(2,2,0),(3,1,0),(7,1,0),(13,1,0),(17,1,0),(97,1,0)]) .leaf .leaf))

private def certTree_s30 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (12753751,3,[(2,1,0),(3,1,0),(5,4,0),(19,1,0),(179,1,0)]) (.node (792070839848372255033,3,[(2,3,0),(229,1,0),(13337,1,0),(32417566058323,1,77)]) (.node (137201,3,[(2,4,0),(5,2,0),(7,3,0)]) .leaf .leaf) .leaf) (.node (170299,2,[(2,1,0),(3,2,0),(9461,1,0)]) .leaf .leaf))

private def certTree_s31 : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
  (.node (60862431605602331545123,2,[(2,1,0),(3,1,0),(23,1,0),(67,1,0),(397,1,0),(16580777964738331,1,61)]) (.node (4873031,11,[(2,1,0),(5,1,0),(487303,1,93)]) .leaf .leaf) (.node (3013159,13,[(2,1,0),(3,1,0),(29,1,0),(17317,1,0)]) .leaf .leaf))

private def certTree : BinTree (ℕ × ℕ × List (ℕ × ℕ × ℕ)) :=
(.node (103997,2,[(2,2,0),(25999,1,0)])
  (.node (710987,2,[(2,1,0),(433,1,0),(821,1,0)])
    (.node (33385753,5,[(2,3,0),(3,2,0),(101,1,0),(4591,1,0)])
      (.node (1528823,5,[(2,1,0),(29,1,0),(43,1,0),(613,1,0)])
        (.node (20634161,3,[(2,4,0),(5,1,0),(37,1,0),(6971,1,0)])
          certTree_s0
          certTree_s1)
        (.node (104779,3,[(2,1,0),(3,2,0),(5821,1,0)])
          certTree_s2
          certTree_s3))
      (.node (104537,3,[(2,3,0),(73,1,0),(179,1,0)])
        (.node (104711,43,[(2,1,0),(5,1,0),(37,1,0),(283,1,0)])
          certTree_s4
          certTree_s5)
        (.node (422953631,7,[(2,1,0),(5,1,0),(11,1,0),(3845033,1,26)])
          certTree_s6
          certTree_s7)))
    (.node (168269,2,[(2,2,0),(23,1,0),(31,1,0),(59,1,0)])
      (.node (4871617,5,[(2,6,0),(3,1,0),(25373,1,0)])
        (.node (78259273,5,[(2,3,0),(3,1,0),(7,2,0),(13,1,0),(5119,1,0)])
          certTree_s8
          certTree_s9)
        (.node (1150957,2,[(2,2,0),(3,3,0),(10657,1,0)])
          certTree_s10
          certTree_s11))
      (.node (87404687,5,[(2,1,0),(31,1,0),(1409753,1,12)])
        (.node (5564387,2,[(2,1,0),(2782193,1,20)])
          certTree_s12
          certTree_s13)
        (.node (20634407,5,[(2,1,0),(13,1,0),(31,1,0),(25601,1,0)])
          certTree_s14
          certTree_s15))))
  (.node (12752423,5,[(2,1,0),(757,1,0),(8423,1,0)])
    (.node (711133,2,[(2,2,0),(3,1,0),(19,1,0),(3119,1,0)])
      (.node (505019159237,2,[(2,2,0),(269,1,0),(307,1,0),(1528823,1,7)])
        (.node (1568398549,2,[(2,2,0),(3,1,0),(19,1,0),(131,1,0),(52511,1,0)])
          certTree_s16
          certTree_s17)
        (.node (711749,2,[(2,2,0),(61,1,0),(2917,1,0)])
          certTree_s18
          certTree_s19))
      (.node (1409753,3,[(2,3,0),(313,1,0),(563,1,0)])
        (.node (2782193,3,[(2,4,0),(7,1,0),(24841,1,0)])
          certTree_s20
          certTree_s21)
        (.node (2537721787,2,[(2,1,0),(3,1,0),(422953631,1,27)])
          certTree_s22
          certTree_s23)))
    (.node (272053,5,[(2,2,0),(3,3,0),(11,1,0),(229,1,0)])
      (.node (3011167,3,[(2,1,0),(3,2,0),(131,1,0),(1277,1,0)])
        (.node (2139295486729,19,[(2,3,0),(3,1,0),(17,1,0),(67,1,0),(78259273,1,17)])
          certTree_s24
          certTree_s25)
        (.node (3845033,3,[(2,3,0),(239,1,0),(2011,1,0)])
          certTree_s26
          certTree_s27))
      (.node (3011251,3,[(2,1,0),(3,1,0),(5,4,0),(11,1,0),(73,1,0)])
        (.node (33386323,2,[(2,1,0),(3,1,0),(5564387,1,21)])
          certTree_s28
          certTree_s29)
        (.node (272621,2,[(2,2,0),(5,1,0),(43,1,0),(317,1,0)])
          certTree_s30
          certTree_s31)))))

private def checkPrattAt (idx : ℕ) : Bool :=
  match certTree.get? idx with
  | none => false
  | some (p, a, facs) =>
    if 1 < p then
      (powMod a (p - 1) p == 1) &&
      (prodFacs facs == p - 1) &&
      facs.all (fun (q, _e, qIdx) =>
        (if q ≤ 100000 then isPrimeSmall q
         else if qIdx < idx then
           match certTree.get? qIdx with
           | some (qp, _, _) => qp == q
           | none => false
         else false) &&
        (powMod a ((p - 1) / q) p != 1))
    else false

private def checkPrattRange : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, len + 1 => checkPrattAt lo && checkPrattRange (lo + 1) len

private lemma checkPrattRange_mem (lo len idx : ℕ) (hlo : lo ≤ idx) (hhi : idx < lo + len)
    (hchk : checkPrattRange lo len = true) : checkPrattAt idx = true := by
  induction len generalizing lo with
  | zero => omega
  | succ len ih =>
    simp only [checkPrattRange, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact hchk.1
    · exact ih (lo + 1) hlt (by omega) hchk.2

private lemma pratt_blk_0 : checkPrattRange 0 40 = true := by decide +kernel
private lemma pratt_blk_1 : checkPrattRange 40 40 = true := by decide +kernel
private lemma pratt_blk_2 : checkPrattRange 80 40 = true := by decide +kernel
private lemma pratt_blk_3 : checkPrattRange 120 24 = true := by decide +kernel

private lemma certTree_prime : ∀ idx : ℕ, idx < 144 →
    ∃ node, certTree.get? idx = some node ∧ node.1.Prime := by
  have hall : ∀ idx : ℕ, idx < 144 → checkPrattAt idx = true := by
    intro idx hidx
    by_cases hcb0 : idx < 40
    · exact checkPrattRange_mem 0 40 idx (by omega) hcb0 pratt_blk_0
    by_cases hcb1 : idx < 80
    · exact checkPrattRange_mem 40 40 idx (by omega) hcb1 pratt_blk_1
    by_cases hcb2 : idx < 120
    · exact checkPrattRange_mem 80 40 idx (by omega) hcb2 pratt_blk_2
    exact checkPrattRange_mem 120 24 idx (by omega) hidx pratt_blk_3
  intro idx
  induction idx using Nat.strong_induction_on with
  | h idx ih =>
    intro hidx
    have hchk := hall idx hidx
    unfold checkPrattAt at hchk
    cases hget : certTree.get? idx with
    | none => simp [hget] at hchk
    | some node =>
      rcases node with ⟨p, a, facs⟩
      simp only [hget] at hchk
      by_cases hp1 : 1 < p
      · simp only [hp1, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hchk
        rcases hchk with ⟨⟨hpow1, hprod⟩, hfacs⟩
        have hfac_prime : ∀ x ∈ facs, x.1.Prime := by
          intro x hx
          rcases x with ⟨q, e, qIdx⟩
          have hxchk := hfacs (q, e, qIdx) hx
          have hqchk := hxchk.1
          dsimp only at hqchk
          by_cases hsmall : q ≤ 100000
          · simp only [hsmall, ↓reduceIte] at hqchk
            exact (isPrimeSmall_iff q).mp hqchk
          · simp only [hsmall, ↓reduceIte] at hqchk
            by_cases hlt_idx : qIdx < idx
            · simp only [hlt_idx, ↓reduceIte] at hqchk
              cases hqg : certTree.get? qIdx with
              | none => simp [hqg] at hqchk
              | some qnode =>
                rcases qnode with ⟨qp, qa, qfacs⟩
                simp only [hqg] at hqchk
                have hqp_eq : qp = q := beq_iff_eq.mp hqchk
                obtain ⟨qnode', hqg', hqp'⟩ := ih qIdx hlt_idx (by omega)
                rw [hqg] at hqg'
                injection hqg' with heq
                subst heq
                exact hqp_eq ▸ hqp'
            · simp only [hlt_idx, ↓reduceIte] at hqchk
              simp at hqchk
        refine ⟨(p, a, facs), rfl, prime_of_pratt (a := a) hp1 ?_ ?_⟩
        · rwa [← powMod_eq a (p - 1) p hp1]
        · intro q hq hqdvd
          rw [← hprod] at hqdvd
          obtain ⟨⟨q', e', qIdx'⟩, hxmem, hqeq⟩ := mem_prodFacs_of_dvd hq facs hfac_prime hqdvd
          dsimp only at hqeq
          subst hqeq
          have hxchk := hfacs (q', e', qIdx') hxmem
          have hne1 : powMod a ((p - 1) / q') p ≠ 1 := by
            simpa [bne_iff_ne] using hxchk.2
          rwa [← powMod_eq a ((p - 1) / q') p hp1]
      · simp only [hp1, ↓reduceIte] at hchk
        simp at hchk

private lemma cert_ok_prime (idx q : ℕ)
    (hok : (if q ≤ 100000 then isPrimeSmall q else if idx < 144 then
      match certTree.get? idx with | some (p1, _, _) => p1 == q | none => false else false) = true) :
    q.Prime := by
  by_cases hsmall : q ≤ 100000
  · simp only [hsmall, ↓reduceIte] at hok
    exact (isPrimeSmall_iff q).mp hok
  · simp only [hsmall, ↓reduceIte] at hok
    by_cases hlt : idx < 144
    · simp only [hlt, ↓reduceIte] at hok
      cases hget : certTree.get? idx with
      | none => simp [hget] at hok
      | some nd =>
        rcases nd with ⟨p1, a1, facs1⟩
        simp only [hget] at hok
        have hp1_eq : p1 = q := beq_iff_eq.mp hok
        obtain ⟨nd', hget', hp'⟩ := certTree_prime idx hlt
        rw [hget] at hget'
        injection hget' with heq
        subst heq
        exact hp1_eq ▸ hp'
    · simp only [hlt, ↓reduceIte] at hok
      simp at hok

private def checkWitAt (idx : ℕ) : Bool :=
  let n := idx + 2
  match witTree.get? idx with
  | none => false
  | some (k, cIdx) =>
    if 0 < k && k < n then
      let p := lucasFast k 2 1 + (n - k)
      if p ≤ 100000 then isPrimeSmall p
      else if cIdx < 144 then
        match certTree.get? cIdx with
        | some (p1, _, _) => p1 == p
        | none => false
      else false
    else false

private def checkWitRange : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, len + 1 => checkWitAt lo && checkWitRange (lo + 1) len

private lemma checkWitRange_mem (lo len idx : ℕ) (hlo : lo ≤ idx) (hhi : idx < lo + len)
    (hchk : checkWitRange lo len = true) : checkWitAt idx = true := by
  induction len generalizing lo with
  | zero => omega
  | succ len ih =>
    simp only [checkWitRange, Bool.and_eq_true] at hchk
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact hchk.1
    · exact ih (lo + 1) hlt (by omega) hchk.2

private lemma wit_blk_0 : checkWitRange 0 100 = true := by decide +kernel
private lemma wit_blk_1 : checkWitRange 100 100 = true := by decide +kernel
private lemma wit_blk_2 : checkWitRange 200 100 = true := by decide +kernel
private lemma wit_blk_3 : checkWitRange 300 100 = true := by decide +kernel
private lemma wit_blk_4 : checkWitRange 400 100 = true := by decide +kernel
private lemma wit_blk_5 : checkWitRange 500 100 = true := by decide +kernel
private lemma wit_blk_6 : checkWitRange 600 100 = true := by decide +kernel
private lemma wit_blk_7 : checkWitRange 700 100 = true := by decide +kernel
private lemma wit_blk_8 : checkWitRange 800 100 = true := by decide +kernel
private lemma wit_blk_9 : checkWitRange 900 100 = true := by decide +kernel
private lemma wit_blk_10 : checkWitRange 1000 100 = true := by decide +kernel
private lemma wit_blk_11 : checkWitRange 1100 100 = true := by decide +kernel
private lemma wit_blk_12 : checkWitRange 1200 100 = true := by decide +kernel
private lemma wit_blk_13 : checkWitRange 1300 100 = true := by decide +kernel
private lemma wit_blk_14 : checkWitRange 1400 100 = true := by decide +kernel
private lemma wit_blk_15 : checkWitRange 1500 100 = true := by decide +kernel
private lemma wit_blk_16 : checkWitRange 1600 100 = true := by decide +kernel
private lemma wit_blk_17 : checkWitRange 1700 100 = true := by decide +kernel
private lemma wit_blk_18 : checkWitRange 1800 100 = true := by decide +kernel
private lemma wit_blk_19 : checkWitRange 1900 100 = true := by decide +kernel
private lemma wit_blk_20 : checkWitRange 2000 100 = true := by decide +kernel
private lemma wit_blk_21 : checkWitRange 2100 100 = true := by decide +kernel
private lemma wit_blk_22 : checkWitRange 2200 100 = true := by decide +kernel
private lemma wit_blk_23 : checkWitRange 2300 100 = true := by decide +kernel
private lemma wit_blk_24 : checkWitRange 2400 100 = true := by decide +kernel
private lemma wit_blk_25 : checkWitRange 2500 100 = true := by decide +kernel
private lemma wit_blk_26 : checkWitRange 2600 100 = true := by decide +kernel
private lemma wit_blk_27 : checkWitRange 2700 100 = true := by decide +kernel
private lemma wit_blk_28 : checkWitRange 2800 100 = true := by decide +kernel
private lemma wit_blk_29 : checkWitRange 2900 99 = true := by decide +kernel

end OMA.P_oeis_a241844_R1

open OMA.S_oeis_a241844 OMA.P_oeis_a241844_R1

theorem OMA.solution : OMA.R_oeis_a241844_R1.H1 := by
  intro n hn1 hn3000
  let idx := n - 2
  have hidx : idx < 2999 := by omega
  have hidx_n : idx + 2 = n := by omega
  have hchk : checkWitAt idx = true := by
    by_cases hwb0 : idx < 100
    · exact checkWitRange_mem 0 100 idx (by omega) hwb0 wit_blk_0
    by_cases hwb1 : idx < 200
    · exact checkWitRange_mem 100 100 idx (by omega) hwb1 wit_blk_1
    by_cases hwb2 : idx < 300
    · exact checkWitRange_mem 200 100 idx (by omega) hwb2 wit_blk_2
    by_cases hwb3 : idx < 400
    · exact checkWitRange_mem 300 100 idx (by omega) hwb3 wit_blk_3
    by_cases hwb4 : idx < 500
    · exact checkWitRange_mem 400 100 idx (by omega) hwb4 wit_blk_4
    by_cases hwb5 : idx < 600
    · exact checkWitRange_mem 500 100 idx (by omega) hwb5 wit_blk_5
    by_cases hwb6 : idx < 700
    · exact checkWitRange_mem 600 100 idx (by omega) hwb6 wit_blk_6
    by_cases hwb7 : idx < 800
    · exact checkWitRange_mem 700 100 idx (by omega) hwb7 wit_blk_7
    by_cases hwb8 : idx < 900
    · exact checkWitRange_mem 800 100 idx (by omega) hwb8 wit_blk_8
    by_cases hwb9 : idx < 1000
    · exact checkWitRange_mem 900 100 idx (by omega) hwb9 wit_blk_9
    by_cases hwb10 : idx < 1100
    · exact checkWitRange_mem 1000 100 idx (by omega) hwb10 wit_blk_10
    by_cases hwb11 : idx < 1200
    · exact checkWitRange_mem 1100 100 idx (by omega) hwb11 wit_blk_11
    by_cases hwb12 : idx < 1300
    · exact checkWitRange_mem 1200 100 idx (by omega) hwb12 wit_blk_12
    by_cases hwb13 : idx < 1400
    · exact checkWitRange_mem 1300 100 idx (by omega) hwb13 wit_blk_13
    by_cases hwb14 : idx < 1500
    · exact checkWitRange_mem 1400 100 idx (by omega) hwb14 wit_blk_14
    by_cases hwb15 : idx < 1600
    · exact checkWitRange_mem 1500 100 idx (by omega) hwb15 wit_blk_15
    by_cases hwb16 : idx < 1700
    · exact checkWitRange_mem 1600 100 idx (by omega) hwb16 wit_blk_16
    by_cases hwb17 : idx < 1800
    · exact checkWitRange_mem 1700 100 idx (by omega) hwb17 wit_blk_17
    by_cases hwb18 : idx < 1900
    · exact checkWitRange_mem 1800 100 idx (by omega) hwb18 wit_blk_18
    by_cases hwb19 : idx < 2000
    · exact checkWitRange_mem 1900 100 idx (by omega) hwb19 wit_blk_19
    by_cases hwb20 : idx < 2100
    · exact checkWitRange_mem 2000 100 idx (by omega) hwb20 wit_blk_20
    by_cases hwb21 : idx < 2200
    · exact checkWitRange_mem 2100 100 idx (by omega) hwb21 wit_blk_21
    by_cases hwb22 : idx < 2300
    · exact checkWitRange_mem 2200 100 idx (by omega) hwb22 wit_blk_22
    by_cases hwb23 : idx < 2400
    · exact checkWitRange_mem 2300 100 idx (by omega) hwb23 wit_blk_23
    by_cases hwb24 : idx < 2500
    · exact checkWitRange_mem 2400 100 idx (by omega) hwb24 wit_blk_24
    by_cases hwb25 : idx < 2600
    · exact checkWitRange_mem 2500 100 idx (by omega) hwb25 wit_blk_25
    by_cases hwb26 : idx < 2700
    · exact checkWitRange_mem 2600 100 idx (by omega) hwb26 wit_blk_26
    by_cases hwb27 : idx < 2800
    · exact checkWitRange_mem 2700 100 idx (by omega) hwb27 wit_blk_27
    by_cases hwb28 : idx < 2900
    · exact checkWitRange_mem 2800 100 idx (by omega) hwb28 wit_blk_28
    exact checkWitRange_mem 2900 99 idx (by omega) hidx wit_blk_29
  unfold checkWitAt at hchk
  dsimp only at hchk
  cases hwg : witTree.get? idx with
  | none => simp [hwg] at hchk
  | some w =>
    rcases w with ⟨k, cIdx⟩
    simp only [hwg] at hchk
    by_cases hkb : (decide (0 < k) && decide (k < idx + 2)) = true
    · simp only [hkb, ↓reduceIte] at hchk
      have hk_and := (Bool.and_eq_true _ _).mp hkb
      have hk1 : 0 < k := of_decide_eq_true hk_and.1
      have hk2 : k < idx + 2 := of_decide_eq_true hk_and.2
      have hp : (L k + (n - k)).Prime := by
        have hpeq : lucasFast k 2 1 + (idx + 2 - k) = L k + (n - k) := by
          rw [lucasFast_zero, hidx_n]
        rw [← hpeq]
        exact cert_ok_prime cIdx _ hchk
      have hfin : ({k : ℕ | 0 < k ∧ k < n ∧ (L k + (n - k)).Prime} : Set ℕ).Finite := by
        refine (Set.finite_lt_nat n).subset fun m hm => hm.2.1
      exact (Set.ncard_pos hfin).mpr ⟨k, hk1, by omega, hp⟩
    · simp only [hkb, Bool.false_eq_true, ↓reduceIte] at hchk
