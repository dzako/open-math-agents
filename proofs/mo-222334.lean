import OMAStatements.S_mo_222334

namespace MO222334

open OMA.S_mo_222334

private lemma conj_pow_eq {Q : Type*} [Group Q] {x y : Q}
    (h : y * x * y⁻¹ = x ^ (2 : ℕ)) :
    ∀ n : ℕ, y ^ n * x * (y ^ n)⁻¹ = x ^ (2 ^ n)
  | 0 => by simp
  | n + 1 => by
    have ih := conj_pow_eq h n
    calc
      y ^ (n + 1) * x * (y ^ (n + 1))⁻¹
          = y * (y ^ n * x * (y ^ n)⁻¹) * y⁻¹ := by
              rw [pow_succ', mul_inv_rev]; group
      _ = y * x ^ (2 ^ n) * y⁻¹ := by rw [ih]
      _ = (y * x * y⁻¹) ^ (2 ^ n) := by rw [← conj_pow]
      _ = (x ^ (2 : ℕ)) ^ (2 ^ n) := by rw [h]
      _ = x ^ (2 ^ (n + 1)) := by rw [← pow_mul, pow_succ']

private lemma conj_pow_zpow_eq {Q : Type*} [Group Q] {x y : Q}
    (h : y * x * y⁻¹ = x ^ (2 : ℕ)) (n : ℕ) (z : ℤ) :
    y ^ n * x ^ z * (y ^ n)⁻¹ = x ^ ((2 ^ n : ℤ) * z) := by
  have h1 : y ^ n * x * (y ^ n)⁻¹ = x ^ ((2 ^ n : ℕ) : ℤ) := by
    rw [zpow_natCast]
    exact conj_pow_eq h n
  calc
    y ^ n * x ^ z * (y ^ n)⁻¹
        = (y ^ n * x * (y ^ n)⁻¹) ^ z := by rw [← conj_zpow]
    _ = (x ^ ((2 ^ n : ℕ) : ℤ)) ^ z := by rw [h1]
    _ = x ^ ((2 ^ n : ℤ) * z) := by rw [← zpow_mul]; norm_cast

private lemma pow_mul_zpow {Q : Type*} [Group Q] {x y : Q}
    (h : y * x * y⁻¹ = x ^ (2 : ℕ)) (n : ℕ) (z : ℤ) :
    y ^ n * x ^ z = x ^ ((2 ^ n : ℤ) * z) * y ^ n := by
  have hc := conj_pow_zpow_eq h n z
  calc
    y ^ n * x ^ z = (y ^ n * x ^ z * (y ^ n)⁻¹) * y ^ n := by group
    _ = x ^ ((2 ^ n : ℤ) * z) * y ^ n := by rw [hc]

private lemma zpow_conj_pow {Q : Type*} [Group Q] {x y : Q}
    (h : y * x * y⁻¹ = x ^ (2 : ℕ)) (n : ℕ) (z : ℤ) :
    x ^ z * y ^ n * x ^ (-z) = x ^ (z * (1 - (2 ^ n : ℤ))) * y ^ n := by
  calc
    x ^ z * y ^ n * x ^ (-z)
        = x ^ z * (y ^ n * x ^ (-z)) := by group
    _ = x ^ z * (x ^ ((2 ^ n : ℤ) * (-z)) * y ^ n) := by rw [pow_mul_zpow h n (-z)]
    _ = x ^ (z + (2 ^ n : ℤ) * (-z)) * y ^ n := by rw [← mul_assoc, ← zpow_add]
    _ = x ^ (z * (1 - (2 ^ n : ℤ))) * y ^ n := by congr 2; ring

private lemma zpow_mul_pow_pow {Q : Type*} [Group Q] {x y : Q}
    (h : y * x * y⁻¹ = x ^ (2 : ℕ)) (z : ℤ) (n : ℕ) :
    ∀ k : ℕ, ∃ S : ℤ, (x ^ z * y ^ n) ^ k = x ^ S * y ^ (n * k)
  | 0 => ⟨0, by simp⟩
  | k + 1 => by
    obtain ⟨S, hS⟩ := zpow_mul_pow_pow h z n k
    refine ⟨z + (2 ^ n : ℤ) * S, ?_⟩
    calc
      (x ^ z * y ^ n) ^ (k + 1)
          = (x ^ z * y ^ n) * (x ^ z * y ^ n) ^ k := by rw [pow_succ']
      _ = x ^ z * (y ^ n * x ^ S) * y ^ (n * k) := by rw [hS]; group
      _ = x ^ z * (x ^ ((2 ^ n : ℤ) * S) * y ^ n) * y ^ (n * k) := by rw [pow_mul_zpow h n S]
      _ = (x ^ z * x ^ ((2 ^ n : ℤ) * S)) * (y ^ n * y ^ (n * k)) := by group
      _ = x ^ (z + (2 ^ n : ℤ) * S) * y ^ (n * (k + 1)) := by
            rw [← zpow_add, ← pow_add, mul_add, mul_one, add_comm n]

private lemma bs12_normal_form {Q : Type*} [Group Q] {x y : Q}
    (h : y * x * y⁻¹ = x ^ (2 : ℕ)) {u : Q} (hu : u ∈ Subgroup.closure ({x, y} : Set Q)) :
    ∃ (r : ℕ) (p s : ℤ), u = y ^ (-(r : ℤ)) * x ^ p * y ^ s := by
  refine Subgroup.closure_induction (p := fun u _ =>
    ∃ (r : ℕ) (p s : ℤ), u = y ^ (-(r : ℤ)) * x ^ p * y ^ s) ?_ ?_ ?_ ?_ hu
  · intro g hg
    rcases hg with rfl | rfl
    · exact ⟨0, 1, 0, by simp⟩
    · exact ⟨0, 0, 1, by simp⟩
  · exact ⟨0, 0, 0, by simp⟩
  · rintro u v _ _ ⟨r1, p1, s1, rfl⟩ ⟨r2, p2, s2, rfl⟩
    by_cases hd : 0 ≤ s1 - (r2 : ℤ)
    · lift (s1 - (r2 : ℤ)) to ℕ using hd with n hn
      have hys : y ^ s1 * y ^ (-(r2 : ℤ)) = y ^ n := by
        rw [← zpow_add, ← zpow_natCast]; congr 1; omega
      refine ⟨r1, p1 + (2 ^ n : ℤ) * p2, (n : ℤ) + s2, ?_⟩
      calc
        y ^ (-(r1 : ℤ)) * x ^ p1 * y ^ s1 * (y ^ (-(r2 : ℤ)) * x ^ p2 * y ^ s2)
            = y ^ (-(r1 : ℤ)) * x ^ p1 * ((y ^ s1 * y ^ (-(r2 : ℤ))) * x ^ p2) * y ^ s2 := by group
        _ = y ^ (-(r1 : ℤ)) * x ^ p1 * (y ^ n * x ^ p2) * y ^ s2 := by rw [hys]
        _ = y ^ (-(r1 : ℤ)) * x ^ p1 * (x ^ ((2 ^ n : ℤ) * p2) * y ^ n) * y ^ s2 := by
              rw [pow_mul_zpow h n p2]
        _ = y ^ (-(r1 : ℤ)) * (x ^ p1 * x ^ ((2 ^ n : ℤ) * p2)) * (y ^ (n : ℤ) * y ^ s2) := by
              rw [zpow_natCast]; group
        _ = y ^ (-(r1 : ℤ)) * x ^ (p1 + (2 ^ n : ℤ) * p2) * y ^ ((n : ℤ) + s2) := by
              rw [← zpow_add, ← zpow_add]
    · have hd' : 0 ≤ (r2 : ℤ) - s1 := by omega
      lift ((r2 : ℤ) - s1) to ℕ using hd' with n hn
      have hys : y ^ s1 * y ^ (-(r2 : ℤ)) = (y ^ n)⁻¹ := by
        rw [← zpow_add, ← zpow_natCast, ← zpow_neg]
        congr 1; omega
      have hcomm : x ^ p1 * (y ^ n)⁻¹ = (y ^ n)⁻¹ * x ^ ((2 ^ n : ℤ) * p1) := by
        have hm := pow_mul_zpow h n p1
        calc
          x ^ p1 * (y ^ n)⁻¹ = (y ^ n)⁻¹ * (y ^ n * x ^ p1) * (y ^ n)⁻¹ := by group
          _ = (y ^ n)⁻¹ * (x ^ ((2 ^ n : ℤ) * p1) * y ^ n) * (y ^ n)⁻¹ := by rw [hm]
          _ = (y ^ n)⁻¹ * x ^ ((2 ^ n : ℤ) * p1) := by group
      refine ⟨r1 + n, (2 ^ n : ℤ) * p1 + p2, s2, ?_⟩
      calc
        y ^ (-(r1 : ℤ)) * x ^ p1 * y ^ s1 * (y ^ (-(r2 : ℤ)) * x ^ p2 * y ^ s2)
            = y ^ (-(r1 : ℤ)) * (x ^ p1 * (y ^ s1 * y ^ (-(r2 : ℤ)))) * x ^ p2 * y ^ s2 := by group
        _ = y ^ (-(r1 : ℤ)) * (x ^ p1 * (y ^ n)⁻¹) * x ^ p2 * y ^ s2 := by rw [hys]
        _ = y ^ (-(r1 : ℤ)) * ((y ^ n)⁻¹ * x ^ ((2 ^ n : ℤ) * p1)) * x ^ p2 * y ^ s2 := by rw [hcomm]
        _ = (y ^ (-(r1 : ℤ)) * y ^ (-(n : ℤ))) * (x ^ ((2 ^ n : ℤ) * p1) * x ^ p2) * y ^ s2 := by
              rw [zpow_neg, zpow_natCast]; group
        _ = y ^ (-((r1 + n : ℕ) : ℤ)) * x ^ ((2 ^ n : ℤ) * p1 + p2) * y ^ s2 := by
              rw [← zpow_add, ← zpow_add]
              congr 2; push_cast; ring
  · rintro u _ ⟨r, p, s, rfl⟩
    by_cases hs : 0 ≤ s
    · lift s to ℕ using hs with n
      refine ⟨n, -p, (r : ℤ), ?_⟩
      simp only [mul_inv_rev, zpow_neg, inv_inv]
      group
    · have hs' : 0 ≤ -s := by omega
      lift (-s) to ℕ using hs' with n hn
      have hys : (y ^ s)⁻¹ = y ^ n := by
        rw [← zpow_neg, ← zpow_natCast, hn]
      refine ⟨0, (2 ^ n : ℤ) * (-p), (n : ℤ) + (r : ℤ), ?_⟩
      calc
        (y ^ (-(r : ℤ)) * x ^ p * y ^ s)⁻¹
            = (y ^ s)⁻¹ * x ^ (-p) * y ^ (r : ℤ) := by
                simp only [mul_inv_rev, zpow_neg, inv_inv]; group
        _ = (y ^ n * x ^ (-p)) * y ^ (r : ℤ) := by rw [hys]
        _ = (x ^ ((2 ^ n : ℤ) * (-p)) * y ^ n) * y ^ (r : ℤ) := by rw [pow_mul_zpow h n (-p)]
        _ = y ^ (-(0 : ℕ) : ℤ) * x ^ ((2 ^ n : ℤ) * (-p)) * y ^ ((n : ℤ) + (r : ℤ)) := by
              rw [zpow_add, zpow_natCast]; simp [mul_assoc]

private lemma fin_order_of_mem_bs12 {Q : Type*} [Group Q] {b0 b1 b2 : Q}
    (h01 : b1 * b0 * b1⁻¹ = b0 ^ (2 : ℕ))
    (h12 : b2 * b1 * b2⁻¹ = b1 ^ (2 : ℕ))
    {K : ℕ}
    (hmem : b2 ^ K ∈ Subgroup.closure ({b0, b1} : Set Q)) :
    b1 ^ (2 ^ K - 1) = 1 := by
  obtain ⟨r, p, s, hu⟩ := bs12_normal_form h01 hmem
  have hL : b2 ^ K * b1 * (b2 ^ K)⁻¹ = b1 ^ (2 ^ K) := conj_pow_eq h12 K
  have hR : b2 ^ K * b1 * (b2 ^ K)⁻¹ = b1 ^ (-(r : ℤ)) * b0 ^ (-p) * b1 ^ ((r : ℤ) + 1) := by
    rw [hu]
    have hstep : b0 ^ p * b1 * b0 ^ (-p) = b0 ^ (-p) * b1 := by
      have hm := zpow_conj_pow h01 1 p
      simpa using hm
    calc
      b1 ^ (-(r : ℤ)) * b0 ^ p * b1 ^ s * b1 * (b1 ^ (-(r : ℤ)) * b0 ^ p * b1 ^ s)⁻¹
          = b1 ^ (-(r : ℤ)) * (b0 ^ p * b1 * b0 ^ (-p)) * b1 ^ (r : ℤ) := by
              simp only [mul_inv_rev, zpow_neg, inv_inv]; group
      _ = b1 ^ (-(r : ℤ)) * (b0 ^ (-p) * b1) * b1 ^ (r : ℤ) := by rw [hstep]
      _ = b1 ^ (-(r : ℤ)) * b0 ^ (-p) * (b1 ^ (1 : ℤ) * b1 ^ (r : ℤ)) := by
            simp only [zpow_one]; group
      _ = b1 ^ (-(r : ℤ)) * b0 ^ (-p) * b1 ^ ((r : ℤ) + 1) := by
            rw [← zpow_add, add_comm]
  have heq : b1 ^ (2 ^ K - 1) = b0 ^ (-p) := by
    have hpow : b1 ^ (2 ^ K) = b1 ^ (-(r : ℤ)) * b0 ^ (-p) * b1 ^ ((r : ℤ) + 1) :=
      hL.symm.trans hR
    have h1 : b1 ^ (r : ℤ) * b1 ^ (2 ^ K) * b1 ^ (-(r : ℤ) - 1) = b0 ^ (-p) := by
      rw [hpow]
      calc
        b1 ^ (r : ℤ) * (b1 ^ (-(r : ℤ)) * b0 ^ (-p) * b1 ^ ((r : ℤ) + 1)) * b1 ^ (-(r : ℤ) - 1)
            = (b1 ^ (r : ℤ) * b1 ^ (-(r : ℤ))) * b0 ^ (-p) *
                (b1 ^ ((r : ℤ) + 1) * b1 ^ (-(r : ℤ) - 1)) := by group
        _ = b0 ^ (-p) := by
              rw [← zpow_add, ← zpow_add]
              have ha : (r : ℤ) + -(r : ℤ) = 0 := by ring
              have hb : ((r : ℤ) + 1) + (-(r : ℤ) - 1) = 0 := by ring
              rw [ha, hb, zpow_zero, one_mul, mul_one]
    have h2 : b1 ^ (r : ℤ) * b1 ^ (2 ^ K) * b1 ^ (-(r : ℤ) - 1) = b1 ^ (2 ^ K - 1) := by
      have hpos : 1 ≤ 2 ^ K := Nat.one_le_two_pow
      rw [← zpow_natCast b1 (2 ^ K), ← zpow_add, ← zpow_add, ← zpow_natCast b1 (2 ^ K - 1)]
      congr 1
      omega
    exact h2.symm.trans h1
  have hsq : b1 ^ (2 ^ K - 1) = (b1 ^ (2 ^ K - 1)) ^ (2 : ℕ) := by
    have hconj : b1 * b0 ^ (-p) * b1⁻¹ = (b0 ^ (-p)) ^ (2 : ℕ) := by
      have hc := conj_pow_zpow_eq h01 1 (-p)
      simp only [pow_one] at hc
      rw [hc, ← zpow_natCast, ← zpow_mul, mul_comm]
      norm_cast
    calc
      b1 ^ (2 ^ K - 1) = b1 * b1 ^ (2 ^ K - 1) * b1⁻¹ := by group
      _ = b1 * b0 ^ (-p) * b1⁻¹ := by rw [heq]
      _ = (b0 ^ (-p)) ^ (2 : ℕ) := hconj
      _ = (b1 ^ (2 ^ K - 1)) ^ (2 : ℕ) := by rw [← heq]
  have hmul : b1 ^ (2 ^ K - 1) * 1 = b1 ^ (2 ^ K - 1) * b1 ^ (2 ^ K - 1) := by
    simpa [pow_two] using hsq
  exact (mul_left_cancel hmul).symm

private lemma zpow_neg_conj_pow {Q : Type*} [Group Q] (g x : Q) (z : ℤ) (n : ℕ) :
    g ^ (-z) * x ^ n * g ^ z = (g ^ (-z) * x * g ^ z) ^ n := by
  have h : (MulAut.conj (g ^ (-z))) (x ^ n) = ((MulAut.conj (g ^ (-z))) x) ^ n :=
    map_pow (MulAut.conj (g ^ (-z))) x n
  simp only [MulAut.conj_apply, zpow_neg, inv_inv] at h
  simpa [zpow_neg] using h

private lemma mem_bs12_of_pos_c3 {Q : Type*} [Group Q] {b0 b1 b2 b3 : Q}
    (h01 : b1 * b0 * b1⁻¹ = b0 ^ (2 : ℕ))
    (h12 : b2 * b1 * b2⁻¹ = b1 ^ (2 : ℕ))
    (h23 : b3 * b2 * b3⁻¹ = b2 ^ (2 : ℕ))
    (c0 c1 c2 : ℤ) {m : ℕ}
    (hw : b0 ^ c0 * b1 ^ c1 * b2 ^ c2 * b3 ^ (m : ℤ) = 1) :
    b2 ^ (2 ^ m * 2 ^ m - 2 ^ m) ∈ Subgroup.closure ({b0, b1} : Set Q) := by
  set M : ℕ := 2 ^ m
  set H : Subgroup Q := Subgroup.closure ({b0, b1} : Set Q)
  have hb0 : b0 ∈ H := Subgroup.subset_closure (by simp)
  have hb1 : b1 ∈ H := Subgroup.subset_closure (by simp)
  have hb3m : b3 ^ m = b2 ^ (-c2) * b1 ^ (-c1) * b0 ^ (-c0) := by
    have h1 : (b0 ^ c0 * b1 ^ c1 * b2 ^ c2) * b3 ^ m = 1 := by
      simpa [zpow_natCast] using hw
    have h2 := congrArg (fun g => b2 ^ (-c2) * b1 ^ (-c1) * b0 ^ (-c0) * g) h1
    simpa [mul_assoc, zpow_neg] using h2
  have hstar : b0 ^ (-c0) * b2 * b0 ^ c0 = b1 ^ (c1 * (1 - (2 ^ M : ℤ))) * b2 ^ M := by
    have hconj : b3 ^ m * b2 * (b3 ^ m)⁻¹ = b2 ^ M := conj_pow_eq h23 m
    rw [hb3m] at hconj
    have hcancel : b1 ^ (-c1) * b0 ^ (-c0) * b2 * b0 ^ c0 * b1 ^ c1 = b2 ^ M := by
      have h2 := congrArg (fun g => b2 ^ c2 * g * b2 ^ (-c2)) hconj
      have hcomm : b2 ^ c2 * b2 ^ M * b2 ^ (-c2) = b2 ^ M := by
        rw [← zpow_natCast, ← zpow_add, ← zpow_add]
        congr 1; ring
      rw [hcomm] at h2
      simpa [mul_assoc, mul_inv_rev, zpow_neg] using h2
    have h3 : b0 ^ (-c0) * b2 * b0 ^ c0 = b1 ^ c1 * b2 ^ M * b1 ^ (-c1) := by
      have h4 := congrArg (fun g => b1 ^ c1 * g * b1 ^ (-c1)) hcancel
      simpa [mul_assoc, zpow_neg] using h4
    exact h3.trans (zpow_conj_pow h12 M c1)
  set N : ℤ := c1 * (1 - (2 ^ M : ℤ))
  have hway1 : ∃ u1 ∈ H, b0 ^ (-(2 * c0)) * b2 * b0 ^ (2 * c0) = u1 * b2 ^ M := by
    have hc := congrArg (fun g => b1 * g * b1⁻¹) hstar
    have hb1b0 : b1 * b0 ^ (-c0) * b1⁻¹ = b0 ^ (-(2 * c0)) := by
      have h := conj_pow_zpow_eq h01 1 (-c0)
      simpa [mul_neg] using h
    have hb1b0p : b1 * b0 ^ c0 * b1⁻¹ = b0 ^ (2 * c0) := by
      have h := conj_pow_zpow_eq h01 1 c0
      simpa using h
    have hb1b2 : b1 * b2 * b1⁻¹ = b1⁻¹ * b2 := by
      have h := zpow_conj_pow h12 1 1
      simpa using h
    have hLHS : b1 * (b0 ^ (-c0) * b2 * b0 ^ c0) * b1⁻¹ =
        (b0 ^ (-(2 * c0)) * b1⁻¹ * b0 ^ (2 * c0)) * (b0 ^ (-(2 * c0)) * b2 * b0 ^ (2 * c0)) := by
      calc
        b1 * (b0 ^ (-c0) * b2 * b0 ^ c0) * b1⁻¹
            = (b1 * b0 ^ (-c0) * b1⁻¹) * (b1 * b2 * b1⁻¹) * (b1 * b0 ^ c0 * b1⁻¹) := by group
        _ = b0 ^ (-(2 * c0)) * (b1⁻¹ * b2) * b0 ^ (2 * c0) := by rw [hb1b0, hb1b2, hb1b0p]
        _ = (b0 ^ (-(2 * c0)) * b1⁻¹ * b0 ^ (2 * c0)) * (b0 ^ (-(2 * c0)) * b2 * b0 ^ (2 * c0)) := by
              rw [zpow_neg]; group
    have hRHS : b1 * (b1 ^ N * b2 ^ M) * b1⁻¹ = b1 ^ (N + (1 - (2 ^ M : ℤ))) * b2 ^ M := by
      have h := zpow_conj_pow h12 M 1
      simp only [zpow_one, one_mul, zpow_neg] at h
      calc
        b1 * (b1 ^ N * b2 ^ M) * b1⁻¹
            = b1 ^ N * (b1 * b2 ^ M * b1⁻¹) := by group
        _ = b1 ^ N * (b1 ^ (1 - (2 ^ M : ℤ)) * b2 ^ M) := by rw [h]
        _ = b1 ^ (N + (1 - (2 ^ M : ℤ))) * b2 ^ M := by rw [← mul_assoc, ← zpow_add]
    rw [hLHS, hRHS] at hc
    set v : Q := b0 ^ (-(2 * c0)) * b1⁻¹ * b0 ^ (2 * c0)
    have hv : v ∈ H := H.mul_mem (H.mul_mem (H.zpow_mem hb0 _) (H.inv_mem hb1)) (H.zpow_mem hb0 _)
    refine ⟨v⁻¹ * b1 ^ (N + (1 - (2 ^ M : ℤ))), H.mul_mem (H.inv_mem hv) (H.zpow_mem hb1 _), ?_⟩
    have h5 := congrArg (fun g => v⁻¹ * g) hc
    simpa [mul_assoc] using h5
  have hway2 : ∃ u2 ∈ H, b0 ^ (-(2 * c0)) * b2 * b0 ^ (2 * c0) = u2 * b2 ^ (M * M) := by
    obtain ⟨S, hS⟩ := zpow_mul_pow_pow h12 N M M
    have hcalc : b0 ^ (-(2 * c0)) * b2 * b0 ^ (2 * c0) =
        (b0 ^ (-c0) * b1 ^ N * b0 ^ c0 * b1 ^ S) * b2 ^ (M * M) := by
      have h1 : b0 ^ (-(2 * c0)) * b2 * b0 ^ (2 * c0) =
          b0 ^ (-c0) * (b0 ^ (-c0) * b2 * b0 ^ c0) * b0 ^ c0 := by
        have ha : -(2 * c0) = -c0 + -c0 := by ring
        have hb : 2 * c0 = c0 + c0 := by ring
        rw [ha, hb, zpow_add, zpow_add]; group
      rw [h1, hstar]
      calc
        b0 ^ (-c0) * (b1 ^ N * b2 ^ M) * b0 ^ c0
            = (b0 ^ (-c0) * b1 ^ N * b0 ^ c0) * (b0 ^ (-c0) * b2 ^ M * b0 ^ c0) := by
                rw [zpow_neg]; group
        _ = (b0 ^ (-c0) * b1 ^ N * b0 ^ c0) * (b0 ^ (-c0) * b2 * b0 ^ c0) ^ M := by
              rw [zpow_neg_conj_pow]
        _ = (b0 ^ (-c0) * b1 ^ N * b0 ^ c0) * (b1 ^ N * b2 ^ M) ^ M := by rw [hstar]
        _ = (b0 ^ (-c0) * b1 ^ N * b0 ^ c0) * (b1 ^ S * b2 ^ (M * M)) := by rw [hS]
        _ = (b0 ^ (-c0) * b1 ^ N * b0 ^ c0 * b1 ^ S) * b2 ^ (M * M) := by group
    refine ⟨b0 ^ (-c0) * b1 ^ N * b0 ^ c0 * b1 ^ S, ?_, hcalc⟩
    exact H.mul_mem (H.mul_mem (H.mul_mem (H.zpow_mem hb0 _) (H.zpow_mem hb1 _))
      (H.zpow_mem hb0 _)) (H.zpow_mem hb1 _)
  obtain ⟨u1, hu1, h1⟩ := hway1
  obtain ⟨u2, hu2, h2⟩ := hway2
  have heq : u2 * b2 ^ (M * M) = u1 * b2 ^ M := h2.symm.trans h1
  have hle : M ≤ M * M := Nat.le_mul_self M
  have hsplit : b2 ^ (M * M) = b2 ^ (M * M - M) * b2 ^ M := by
    rw [← pow_add b2, Nat.sub_add_cancel hle]
  rw [hsplit, ← mul_assoc] at heq
  have hcancel : u2 * b2 ^ (M * M - M) = u1 := mul_right_cancel heq
  have hres : b2 ^ (M * M - M) = u2⁻¹ * u1 := by
    have h3 := congrArg (fun g => u2⁻¹ * g) hcancel
    simpa [mul_assoc] using h3
  rw [hres]
  exact H.mul_mem (H.inv_mem hu2) hu1

private lemma mem_bs12_of_neg_c3 {Q : Type*} [Group Q] {b0 b1 b2 b3 : Q}
    (h01 : b1 * b0 * b1⁻¹ = b0 ^ (2 : ℕ))
    (h12 : b2 * b1 * b2⁻¹ = b1 ^ (2 : ℕ))
    (h23 : b3 * b2 * b3⁻¹ = b2 ^ (2 : ℕ))
    (c0 c1 c2 : ℤ) {m : ℕ}
    (hw : b0 ^ c0 * b1 ^ c1 * b2 ^ c2 * b3 ^ (-(m : ℤ)) = 1) :
    b2 ^ (2 ^ m * 2 ^ m - 2 ^ m) ∈ Subgroup.closure ({b0, b1} : Set Q) := by
  set M : ℕ := 2 ^ m
  set H : Subgroup Q := Subgroup.closure ({b0, b1} : Set Q)
  have hb0 : b0 ∈ H := Subgroup.subset_closure (by simp)
  have hb1 : b1 ∈ H := Subgroup.subset_closure (by simp)
  have hb3m : b3 ^ m = b0 ^ c0 * b1 ^ c1 * b2 ^ c2 := by
    have h1 : (b0 ^ c0 * b1 ^ c1 * b2 ^ c2) * (b3 ^ m)⁻¹ = 1 := by
      simpa [zpow_neg, zpow_natCast] using hw
    have h2 := congrArg (fun g => g * b3 ^ m) h1
    simpa [mul_assoc] using h2.symm
  have hstar : b0 ^ (-c0) * b2 ^ M * b0 ^ c0 = b1 ^ (-c1) * b2 := by
    have hconj : b3 ^ m * b2 * (b3 ^ m)⁻¹ = b2 ^ M := conj_pow_eq h23 m
    rw [hb3m] at hconj
    have hmid : b2 ^ c2 * b2 * (b2 ^ c2)⁻¹ = b2 := by
      calc
        b2 ^ c2 * b2 * (b2 ^ c2)⁻¹ = b2 ^ c2 * b2 ^ (1 : ℤ) * b2 ^ (-c2) := by
          rw [zpow_one, zpow_neg]
        _ = b2 ^ (c2 + 1 + -c2) := by rw [← zpow_add, ← zpow_add]
        _ = b2 := by simp
    have h1 : b0 ^ c0 * (b1 ^ c1 * b2 * b1 ^ (-c1)) * b0 ^ (-c0) = b2 ^ M := by
      calc
        b0 ^ c0 * (b1 ^ c1 * b2 * b1 ^ (-c1)) * b0 ^ (-c0)
            = b0 ^ c0 * b1 ^ c1 * (b2 ^ c2 * b2 * (b2 ^ c2)⁻¹) * (b1 ^ c1)⁻¹ * (b0 ^ c0)⁻¹ := by
                rw [hmid, zpow_neg, zpow_neg]; group
        _ = b0 ^ c0 * b1 ^ c1 * b2 ^ c2 * b2 * (b0 ^ c0 * b1 ^ c1 * b2 ^ c2)⁻¹ := by
              simp only [mul_inv_rev]; group
        _ = b2 ^ M := hconj
    have h2 : b1 ^ c1 * b2 * b1 ^ (-c1) = b1 ^ (-c1) * b2 := by
      have hz := zpow_conj_pow h12 1 c1
      simpa [pow_one, mul_neg] using hz
    rw [h2] at h1
    have h3 := congrArg (fun g => b0 ^ (-c0) * g * b0 ^ c0) h1
    simpa [mul_assoc, zpow_neg] using h3.symm
  have hway1 : ∃ w1 ∈ H, b0 ^ (-(2 * c0)) * b2 ^ M * b0 ^ (2 * c0) = w1 * b2 := by
    have hc := congrArg (fun g => b1 * g * b1⁻¹) hstar
    have hb1b0 : b1 * b0 ^ (-c0) * b1⁻¹ = b0 ^ (-(2 * c0)) := by
      have h := conj_pow_zpow_eq h01 1 (-c0)
      simpa [mul_neg] using h
    have hb1b0p : b1 * b0 ^ c0 * b1⁻¹ = b0 ^ (2 * c0) := by
      have h := conj_pow_zpow_eq h01 1 c0
      simpa using h
    have hb1b2M : b1 * b2 ^ M * b1⁻¹ = b1 ^ (1 - (2 ^ M : ℤ)) * b2 ^ M := by
      have h := zpow_conj_pow h12 M 1
      simpa using h
    have hLHS : b1 * (b0 ^ (-c0) * b2 ^ M * b0 ^ c0) * b1⁻¹ =
        (b0 ^ (-(2 * c0)) * b1 ^ (1 - (2 ^ M : ℤ)) * b0 ^ (2 * c0)) *
        (b0 ^ (-(2 * c0)) * b2 ^ M * b0 ^ (2 * c0)) := by
      calc
        b1 * (b0 ^ (-c0) * b2 ^ M * b0 ^ c0) * b1⁻¹
            = (b1 * b0 ^ (-c0) * b1⁻¹) * (b1 * b2 ^ M * b1⁻¹) * (b1 * b0 ^ c0 * b1⁻¹) := by group
        _ = b0 ^ (-(2 * c0)) * (b1 ^ (1 - (2 ^ M : ℤ)) * b2 ^ M) * b0 ^ (2 * c0) := by
              rw [hb1b0, hb1b2M, hb1b0p]
        _ = (b0 ^ (-(2 * c0)) * b1 ^ (1 - (2 ^ M : ℤ)) * b0 ^ (2 * c0)) *
            (b0 ^ (-(2 * c0)) * b2 ^ M * b0 ^ (2 * c0)) := by rw [zpow_neg]; group
    have hRHS : b1 * (b1 ^ (-c1) * b2) * b1⁻¹ = b1 ^ (-c1 - 1) * b2 := by
      have h : b1 * b2 * b1⁻¹ = b1⁻¹ * b2 := by
        simpa using zpow_conj_pow h12 1 1
      calc
        b1 * (b1 ^ (-c1) * b2) * b1⁻¹
            = b1 ^ (-c1) * (b1 * b2 * b1⁻¹) := by group
        _ = b1 ^ (-c1) * (b1 ^ (-(1 : ℤ)) * b2) := by rw [h, zpow_neg_one]
        _ = b1 ^ (-c1 - 1) * b2 := by rw [← mul_assoc, ← zpow_add, sub_eq_add_neg]
    rw [hLHS, hRHS] at hc
    set v : Q := b0 ^ (-(2 * c0)) * b1 ^ (1 - (2 ^ M : ℤ)) * b0 ^ (2 * c0)
    have hv : v ∈ H := H.mul_mem (H.mul_mem (H.zpow_mem hb0 _) (H.zpow_mem hb1 _)) (H.zpow_mem hb0 _)
    refine ⟨v⁻¹ * b1 ^ (-c1 - 1), H.mul_mem (H.inv_mem hv) (H.zpow_mem hb1 _), ?_⟩
    have h5 := congrArg (fun g => v⁻¹ * g) hc
    simpa [mul_assoc] using h5
  have hway2 : ∃ w2 ∈ H, b0 ^ (-(2 * c0)) * b2 ^ (M * M) * b0 ^ (2 * c0) = w2 * b2 := by
    obtain ⟨S, hS⟩ := zpow_mul_pow_pow h12 (-c1) 1 M
    simp only [pow_one, one_mul] at hS
    have hpowM : b0 ^ (-c0) * b2 ^ (M * M) * b0 ^ c0 = b1 ^ S * b2 ^ M := by
      calc
        b0 ^ (-c0) * b2 ^ (M * M) * b0 ^ c0
            = b0 ^ (-c0) * (b2 ^ M) ^ M * b0 ^ c0 := by rw [pow_mul]
        _ = (b0 ^ (-c0) * b2 ^ M * b0 ^ c0) ^ M := by rw [zpow_neg_conj_pow]
        _ = (b1 ^ (-c1) * b2) ^ M := by rw [hstar]
        _ = b1 ^ S * b2 ^ M := hS
    have hcalc : b0 ^ (-(2 * c0)) * b2 ^ (M * M) * b0 ^ (2 * c0) =
        (b0 ^ (-c0) * b1 ^ S * b0 ^ c0 * b1 ^ (-c1)) * b2 := by
      have h1 : b0 ^ (-(2 * c0)) * b2 ^ (M * M) * b0 ^ (2 * c0) =
          b0 ^ (-c0) * (b0 ^ (-c0) * b2 ^ (M * M) * b0 ^ c0) * b0 ^ c0 := by
        have ha : -(2 * c0) = -c0 + -c0 := by ring
        have hb : 2 * c0 = c0 + c0 := by ring
        rw [ha, hb, zpow_add, zpow_add]; group
      rw [h1, hpowM]
      calc
        b0 ^ (-c0) * (b1 ^ S * b2 ^ M) * b0 ^ c0
            = (b0 ^ (-c0) * b1 ^ S * b0 ^ c0) * (b0 ^ (-c0) * b2 ^ M * b0 ^ c0) := by
                rw [zpow_neg]; group
        _ = (b0 ^ (-c0) * b1 ^ S * b0 ^ c0) * (b1 ^ (-c1) * b2) := by rw [hstar]
        _ = (b0 ^ (-c0) * b1 ^ S * b0 ^ c0 * b1 ^ (-c1)) * b2 := by group
    refine ⟨b0 ^ (-c0) * b1 ^ S * b0 ^ c0 * b1 ^ (-c1), ?_, hcalc⟩
    exact H.mul_mem (H.mul_mem (H.mul_mem (H.zpow_mem hb0 _) (H.zpow_mem hb1 _))
      (H.zpow_mem hb0 _)) (H.zpow_mem hb1 _)
  obtain ⟨w1, hw1, h1⟩ := hway1
  obtain ⟨w2, hw2, h2⟩ := hway2
  have hle : M ≤ M * M := Nat.le_mul_self M
  have hdiv : b0 ^ (-(2 * c0)) * b2 ^ (M * M - M) * b0 ^ (2 * c0) = w2 * w1⁻¹ := by
    have hsplit : b2 ^ (M * M) = b2 ^ (M * M - M) * b2 ^ M := by
      rw [← pow_add b2, Nat.sub_add_cancel hle]
    calc
      b0 ^ (-(2 * c0)) * b2 ^ (M * M - M) * b0 ^ (2 * c0)
          = (b0 ^ (-(2 * c0)) * (b2 ^ (M * M - M) * b2 ^ M) * b0 ^ (2 * c0)) *
            (b0 ^ (-(2 * c0)) * b2 ^ M * b0 ^ (2 * c0))⁻¹ := by
              rw [zpow_neg]; group
      _ = (b0 ^ (-(2 * c0)) * b2 ^ (M * M) * b0 ^ (2 * c0)) *
          (b0 ^ (-(2 * c0)) * b2 ^ M * b0 ^ (2 * c0))⁻¹ := by rw [hsplit]
      _ = (w2 * b2) * (w1 * b2)⁻¹ := by rw [h2, h1]
      _ = w2 * w1⁻¹ := by group
  have hres : b2 ^ (M * M - M) = b0 ^ (2 * c0) * (w2 * w1⁻¹) * b0 ^ (-(2 * c0)) := by
    have h3 := congrArg (fun g => b0 ^ (2 * c0) * g * b0 ^ (-(2 * c0))) hdiv
    simpa [mul_assoc, zpow_neg] using h3
  rw [hres]
  exact H.mul_mem (H.mul_mem (H.zpow_mem hb0 _) (H.mul_mem hw2 (H.inv_mem hw1))) (H.zpow_mem hb0 _)

private lemma higman_eq_one_of_fin_order {Q : Type*} [Group Q] {a t : Q}
    (hrel : (t * a * t⁻¹) * a * (t * a * t⁻¹)⁻¹ = a ^ (2 : ℕ))
    {D : ℕ} (hD : 0 < D) (hpow : a ^ D = 1) :
    a = 1 := by
  set d : ℕ := orderOf a
  have hd_pos : 0 < d := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨D, hD, hpow⟩)
  have hord_eq : orderOf (t * a * t⁻¹) = d := by
    change orderOf ((MulAut.conj t) a) = d
    exact MulEquiv.orderOf_eq (MulAut.conj t) a
  have hd_eq_one : d = 1 := by
    by_contra hd1
    have hp : d.minFac.Prime := Nat.minFac_prime hd1
    set p : ℕ := d.minFac
    have hpd : p ∣ d := Nat.minFac_dvd d
    have hord2 : orderOf (a ^ (2 : ℕ)) = d := by
      rw [← hrel]
      change orderOf ((MulAut.conj (t * a * t⁻¹)) a) = d
      exact MulEquiv.orderOf_eq (MulAut.conj (t * a * t⁻¹)) a
    have hodd : ¬ (2 ∣ d) := by
      rintro ⟨k, hk⟩
      have hk_pos : 0 < k := by omega
      have hpowk : (a ^ (2 : ℕ)) ^ k = 1 := by
        rw [← pow_mul, ← hk]
        exact pow_orderOf_eq_one a
      have hle : orderOf (a ^ (2 : ℕ)) ≤ k := orderOf_le_of_pow_eq_one hk_pos hpowk
      omega
    have hp_ne_two : p ≠ 2 := by
      intro hp2
      exact hodd (hp2 ▸ hpd)
    have hp_gt_two : 2 < p := by
      have := hp.two_le
      omega
    have hpow_2d : a ^ (2 ^ d - 1) = 1 := by
      have hconj : (t * a * t⁻¹) ^ d * a * ((t * a * t⁻¹) ^ d)⁻¹ = a ^ (2 ^ d) :=
        conj_pow_eq hrel d
      have htd : (t * a * t⁻¹) ^ d = 1 := by
        rw [← hord_eq]; exact pow_orderOf_eq_one _
      rw [htd, one_mul, inv_one, mul_one] at hconj
      have h1le : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have hmul : a * 1 = a * a ^ (2 ^ d - 1) := by
        rw [mul_one, ← pow_succ', Nat.sub_add_cancel h1le]
        exact hconj
      exact (mul_left_cancel hmul).symm
    have hd_dvd : d ∣ 2 ^ d - 1 := orderOf_dvd_of_pow_eq_one hpow_2d
    have hp_dvd : p ∣ 2 ^ d - 1 := dvd_trans hpd hd_dvd
    have : Fact p.Prime := ⟨hp⟩
    have h2d_mod : (2 : ZMod p) ^ d = 1 := by
      have h1le : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have hz : ((2 ^ d - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd
      rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hz
      exact hz
    have h2_ne_zero : (2 : ZMod p) ≠ 0 := by
      intro h0
      have h2p : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have := Nat.le_of_dvd (by norm_num) h2p
      omega
    have h2_ne_one : (2 : ZMod p) ≠ 1 := by
      intro h1
      have h1p : ((2 - 1 : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_sub (by norm_num), Nat.cast_ofNat, Nat.cast_one, sub_eq_zero]
        exact h1
      simp at h1p
    set e : ℕ := orderOf (2 : ZMod p)
    have he_dvd_d : e ∣ d := orderOf_dvd_of_pow_eq_one h2d_mod
    have he_dvd_pm1 : e ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2_ne_zero)
    have he_ne_one : e ≠ 1 := by
      intro he1
      exact h2_ne_one (orderOf_eq_one_iff.mp he1)
    set q : ℕ := e.minFac
    have hq_prime : q.Prime := Nat.minFac_prime he_ne_one
    have hq_dvd_e : q ∣ e := Nat.minFac_dvd e
    have hq_dvd_d : q ∣ d := dvd_trans hq_dvd_e he_dvd_d
    have hq_dvd_pm1 : q ∣ p - 1 := dvd_trans hq_dvd_e he_dvd_pm1
    have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd_d
    have hq_le_pm1 : q ≤ p - 1 := Nat.le_of_dvd (by omega) hq_dvd_pm1
    omega
  exact orderOf_eq_one_iff.mp hd_eq_one

private lemma eq_one_of_word_eq_one {Q : Type*} [Group Q] {a t : Q}
    (ht4 : t ^ (4 : ℕ) = 1)
    (hrel : (t * a * t⁻¹) * a * (t * a * t⁻¹)⁻¹ = a ^ (2 : ℕ))
    {k : Fin 4 → ℤ} (hk : k ≠ 0)
    (hw : a ^ k 0 * t * a ^ k 1 * t * a ^ k 2 * t * a ^ k 3 * t = 1) :
    a = 1 := by
  let b : ℕ → Q := fun i => t ^ i * a * (t ^ i)⁻¹
  have hb_step : ∀ i : ℕ, t * b i * t⁻¹ = b (i + 1) := by
    intro i
    simp only [b, pow_succ', mul_inv_rev]
    group
  have hb_hig : ∀ i : ℕ, b (i + 1) * b i * (b (i + 1))⁻¹ = b i ^ (2 : ℕ) := by
    intro i
    induction i with
    | zero => simpa [b] using hrel
    | succ i ih =>
      have h1 := congrArg (fun g => t * g * t⁻¹) ih
      have hL : t * (b (i + 1) * b i * (b (i + 1))⁻¹) * t⁻¹ =
          b (i + 2) * b (i + 1) * (b (i + 2))⁻¹ := by
        rw [← hb_step (i + 1), ← hb_step i]
        group
      have hR : t * (b i ^ (2 : ℕ)) * t⁻¹ = b (i + 1) ^ (2 : ℕ) := by
        rw [← hb_step i, ← conj_pow]
      exact hL.symm.trans (h1.trans hR)
  have hb_word0 : b 0 ^ k 0 * b 1 ^ k 1 * b 2 ^ k 2 * b 3 ^ k 3 = 1 := by
    have ht3 : (t ^ (3 : ℕ))⁻¹ = t := by
      have h : t ^ (3 : ℕ) * t = 1 := by simpa [pow_succ] using ht4
      exact inv_eq_of_mul_eq_one_right h
    have hcz : ∀ (i : ℕ) (z : ℤ), (b i) ^ z = t ^ i * a ^ z * (t ^ i)⁻¹ := by
      intro i z
      exact (map_zpow (MulAut.conj (t ^ i)) a z).symm
    have heq : b 0 ^ k 0 * b 1 ^ k 1 * b 2 ^ k 2 * b 3 ^ k 3 =
        a ^ k 0 * t * a ^ k 1 * t * a ^ k 2 * t * a ^ k 3 * t := by
      rw [hcz 0, hcz 1, hcz 2, hcz 3]
      have h2 : t ^ (2 : ℕ) = t * t := pow_two t
      have h3 : t ^ (3 : ℕ) = t * t * t := by rw [pow_succ, pow_two]
      calc
        t ^ (0 : ℕ) * a ^ k 0 * (t ^ (0 : ℕ))⁻¹ *
            (t ^ (1 : ℕ) * a ^ k 1 * (t ^ (1 : ℕ))⁻¹) *
            (t ^ (2 : ℕ) * a ^ k 2 * (t ^ (2 : ℕ))⁻¹) *
            (t ^ (3 : ℕ) * a ^ k 3 * (t ^ (3 : ℕ))⁻¹)
            = a ^ k 0 * (t * a ^ k 1 * t⁻¹) * ((t * t) * a ^ k 2 * (t * t)⁻¹) *
              ((t * t * t) * a ^ k 3 * t) := by rw [pow_zero, pow_one, h2, ht3, h3]; simp
        _ = a ^ k 0 * t * a ^ k 1 * t * a ^ k 2 * t * a ^ k 3 * t := by group
    exact heq.trans hw
  have hb_word : ∀ r : ℕ, b r ^ k 0 * b (r + 1) ^ k 1 * b (r + 2) ^ k 2 * b (r + 3) ^ k 3 = 1 := by
    intro r
    induction r with
    | zero => simpa using hb_word0
    | succ r ih =>
      have h1 := congrArg (fun g => t * g * t⁻¹) ih
      simp only [mul_one, mul_inv_cancel] at h1
      have hstep_z : ∀ (i : ℕ) (z : ℤ), t * b i ^ z * t⁻¹ = b (i + 1) ^ z := by
        intro i z
        calc
          t * b i ^ z * t⁻¹ = (MulAut.conj t) (b i ^ z) := rfl
          _ = ((MulAut.conj t) (b i)) ^ z := map_zpow (MulAut.conj t) (b i) z
          _ = b (i + 1) ^ z := by rw [MulAut.conj_apply, hb_step i]
      have hL : t * (b r ^ k 0 * b (r + 1) ^ k 1 * b (r + 2) ^ k 2 * b (r + 3) ^ k 3) * t⁻¹ =
          b (r + 1) ^ k 0 * b (r + 2) ^ k 1 * b (r + 3) ^ k 2 * b (r + 4) ^ k 3 := by
        calc
          t * (b r ^ k 0 * b (r + 1) ^ k 1 * b (r + 2) ^ k 2 * b (r + 3) ^ k 3) * t⁻¹
              = (t * b r ^ k 0 * t⁻¹) * (t * b (r + 1) ^ k 1 * t⁻¹) *
                (t * b (r + 2) ^ k 2 * t⁻¹) * (t * b (r + 3) ^ k 3 * t⁻¹) := by group
          _ = b (r + 1) ^ k 0 * b (r + 2) ^ k 1 * b (r + 3) ^ k 2 * b (r + 4) ^ k 3 := by
                rw [hstep_z, hstep_z, hstep_z, hstep_z]
      exact hL.symm.trans h1
  have hb_per : ∀ i : ℕ, b (i + 4) = b i := by
    intro i
    simp only [b, pow_add, ht4, mul_one]
  have hex : ∃ i : Fin 4, k i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hk (funext hall)
  obtain ⟨idx, hidx⟩ := hex
  have hshift : ∃ (r : ℕ) (c0 c1 c2 c3 : ℤ), c3 ≠ 0 ∧
      b r ^ c0 * b (r + 1) ^ c1 * b (r + 2) ^ c2 * b (r + 3) ^ c3 = 1 := by
    fin_cases idx
    · refine ⟨2, k 1, k 2, k 3, k 0, hidx, ?_⟩
      have hw1 := hb_word 1
      rw [show 1 + 3 = 0 + 4 by rfl, hb_per 0] at hw1
      have hconj := congrArg (fun g => b 1 ^ (-k 0) * g * b 1 ^ k 0) hw1
      have hsim : b 2 ^ k 1 * b 3 ^ k 2 * b 0 ^ k 3 * b 1 ^ k 0 = 1 := by
        simpa [mul_assoc, zpow_neg] using hconj
      simpa [show 2 + 1 = 3 by rfl, show 2 + 2 = 0 + 4 by rfl, show 2 + 3 = 1 + 4 by rfl,
        hb_per 0, hb_per 1] using hsim
    · refine ⟨2, k 2, k 3, k 0, k 1, hidx, ?_⟩
      have hw0 := hb_word 0
      have hconj := congrArg (fun g => (b 0 ^ k 0 * b 1 ^ k 1)⁻¹ * g * (b 0 ^ k 0 * b 1 ^ k 1)) hw0
      have hsim : b 2 ^ k 2 * b 3 ^ k 3 * b 0 ^ k 0 * b 1 ^ k 1 = 1 := by
        simpa [mul_assoc, mul_inv_rev] using hconj
      simpa [show 2 + 1 = 3 by rfl, show 2 + 2 = 0 + 4 by rfl, show 2 + 3 = 1 + 4 by rfl,
        hb_per 0, hb_per 1] using hsim
    · refine ⟨3, k 3, k 0, k 1, k 2, hidx, ?_⟩
      have hw0 := hb_word 0
      have hconj := congrArg (fun g => b 3 ^ k 3 * g * b 3 ^ (-k 3)) hw0
      have hsim : b 3 ^ k 3 * b 0 ^ k 0 * b 1 ^ k 1 * b 2 ^ k 2 = 1 := by
        simpa [mul_assoc, zpow_neg] using hconj
      simpa [show 3 + 1 = 0 + 4 by rfl, show 3 + 2 = 1 + 4 by rfl, show 3 + 3 = 2 + 4 by rfl,
        hb_per 0, hb_per 1, hb_per 2] using hsim
    · exact ⟨0, k 0, k 1, k 2, k 3, hidx, hb_word 0⟩
  obtain ⟨r, c0, c1, c2, c3, hc3, hwr⟩ := hshift
  have hfin : ∃ D : ℕ, 0 < D ∧ b (r + 1) ^ D = 1 := by
    by_cases hpos : 0 < c3
    · lift c3 to ℕ using (le_of_lt hpos) with m
      have hm : 1 ≤ m := by omega
      have hmem := mem_bs12_of_pos_c3 (hb_hig r) (hb_hig (r + 1)) (hb_hig (r + 2)) c0 c1 c2 hwr
      have h2m : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      have hK0 : 2 ^ m + 2 ≤ 2 ^ m * 2 ^ m := by nlinarith
      have hK : 2 ≤ 2 ^ m * 2 ^ m - 2 ^ m := by omega
      have hD : 0 < 2 ^ (2 ^ m * 2 ^ m - 2 ^ m) - 1 := by
        have h4 : 4 ≤ 2 ^ (2 ^ m * 2 ^ m - 2 ^ m) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (2 ^ m * 2 ^ m - 2 ^ m) := Nat.pow_le_pow_right (by norm_num) hK
        omega
      exact ⟨2 ^ (2 ^ m * 2 ^ m - 2 ^ m) - 1, hD,
        fin_order_of_mem_bs12 (hb_hig r) (hb_hig (r + 1)) hmem⟩
    · have hneg : 0 < -c3 := by omega
      lift (-c3) to ℕ using (le_of_lt hneg) with m hm_eq
      have hm : 1 ≤ m := by omega
      have hc3_eq : c3 = -(m : ℤ) := by omega
      rw [hc3_eq] at hwr
      have hmem := mem_bs12_of_neg_c3 (hb_hig r) (hb_hig (r + 1)) (hb_hig (r + 2)) c0 c1 c2 hwr
      have h2m : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      have hK0 : 2 ^ m + 2 ≤ 2 ^ m * 2 ^ m := by nlinarith
      have hK : 2 ≤ 2 ^ m * 2 ^ m - 2 ^ m := by omega
      have hD : 0 < 2 ^ (2 ^ m * 2 ^ m - 2 ^ m) - 1 := by
        have h4 : 4 ≤ 2 ^ (2 ^ m * 2 ^ m - 2 ^ m) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ (2 ^ m * 2 ^ m - 2 ^ m) := Nat.pow_le_pow_right (by norm_num) hK
        omega
      exact ⟨2 ^ (2 ^ m * 2 ^ m - 2 ^ m) - 1, hD,
        fin_order_of_mem_bs12 (hb_hig r) (hb_hig (r + 1)) hmem⟩
  obtain ⟨D, hD, hbr1⟩ := hfin
  have haD : a ^ D = 1 := by
    have hconj : t ^ (r + 1) * a ^ D * (t ^ (r + 1))⁻¹ = 1 := by
      simpa [b, conj_pow] using hbr1
    have h2 := congrArg (fun g => (t ^ (r + 1))⁻¹ * g * t ^ (r + 1)) hconj
    simpa [mul_assoc] using h2
  exact higman_eq_one_of_fin_order hrel hD haD

end MO222334

theorem OMA.solution : type_of% @OMA.S_mo_222334.main := by
  intro k hk
  let N : Subgroup OMA.S_mo_222334.G := Subgroup.normalClosure ({OMA.S_mo_222334.word k} : Set _)
  let q : OMA.S_mo_222334.G →* OMA.S_mo_222334.G ⧸ N := QuotientGroup.mk' N
  have ha_eq_one : q OMA.S_mo_222334.a = 1 := by
    have ht4G : OMA.S_mo_222334.t ^ (4 : ℕ) = 1 := by
      have hmem : OMA.S_mo_222334.ft ^ (4 : ℕ) ∈ OMA.S_mo_222334.rels := by
        simp [OMA.S_mo_222334.rels]
      have hmk : PresentedGroup.mk (rels := OMA.S_mo_222334.rels) (OMA.S_mo_222334.ft ^ (4 : ℕ)) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
      simpa [OMA.S_mo_222334.t, OMA.S_mo_222334.ft, PresentedGroup.of] using hmk
    have hrelG : (OMA.S_mo_222334.t * OMA.S_mo_222334.a * OMA.S_mo_222334.t⁻¹) *
        OMA.S_mo_222334.a * (OMA.S_mo_222334.t * OMA.S_mo_222334.a * OMA.S_mo_222334.t⁻¹)⁻¹ =
        OMA.S_mo_222334.a ^ (2 : ℕ) := by
      have hmem : OMA.S_mo_222334.ft * OMA.S_mo_222334.fa * OMA.S_mo_222334.ft⁻¹ *
          OMA.S_mo_222334.fa * OMA.S_mo_222334.ft * OMA.S_mo_222334.fa⁻¹ *
          OMA.S_mo_222334.ft⁻¹ * OMA.S_mo_222334.fa⁻¹ * OMA.S_mo_222334.fa⁻¹ ∈
          OMA.S_mo_222334.rels := by
        simp [OMA.S_mo_222334.rels]
      have hmk : PresentedGroup.mk (rels := OMA.S_mo_222334.rels)
          (OMA.S_mo_222334.ft * OMA.S_mo_222334.fa * OMA.S_mo_222334.ft⁻¹ *
          OMA.S_mo_222334.fa * OMA.S_mo_222334.ft * OMA.S_mo_222334.fa⁻¹ *
          OMA.S_mo_222334.ft⁻¹ * OMA.S_mo_222334.fa⁻¹ * OMA.S_mo_222334.fa⁻¹) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
      have h1 : OMA.S_mo_222334.t * OMA.S_mo_222334.a * OMA.S_mo_222334.t⁻¹ *
          OMA.S_mo_222334.a * OMA.S_mo_222334.t * OMA.S_mo_222334.a⁻¹ *
          OMA.S_mo_222334.t⁻¹ * OMA.S_mo_222334.a⁻¹ * OMA.S_mo_222334.a⁻¹ = 1 := by
        simpa [OMA.S_mo_222334.a, OMA.S_mo_222334.t, OMA.S_mo_222334.fa, OMA.S_mo_222334.ft,
          PresentedGroup.of] using hmk
      have h2 := congrArg (fun g => g * OMA.S_mo_222334.a * OMA.S_mo_222334.a) h1
      simpa [pow_two, mul_assoc, mul_inv_rev] using h2
    have hwQ : q OMA.S_mo_222334.a ^ k 0 * q OMA.S_mo_222334.t *
        q OMA.S_mo_222334.a ^ k 1 * q OMA.S_mo_222334.t *
        q OMA.S_mo_222334.a ^ k 2 * q OMA.S_mo_222334.t *
        q OMA.S_mo_222334.a ^ k 3 * q OMA.S_mo_222334.t = 1 := by
      have hmem : OMA.S_mo_222334.word k ∈ N := Subgroup.subset_normalClosure (by simp)
      have hq : q (OMA.S_mo_222334.word k) = 1 := (QuotientGroup.eq_one_iff _).mpr hmem
      simpa [OMA.S_mo_222334.word, map_mul, map_zpow] using hq
    have ht4Q : q OMA.S_mo_222334.t ^ (4 : ℕ) = 1 := by
      rw [← map_pow, ht4G, map_one]
    have hrelQ : (q OMA.S_mo_222334.t * q OMA.S_mo_222334.a * (q OMA.S_mo_222334.t)⁻¹) *
        q OMA.S_mo_222334.a *
        (q OMA.S_mo_222334.t * q OMA.S_mo_222334.a * (q OMA.S_mo_222334.t)⁻¹)⁻¹ =
        q OMA.S_mo_222334.a ^ (2 : ℕ) := by
      calc
        (q OMA.S_mo_222334.t * q OMA.S_mo_222334.a * (q OMA.S_mo_222334.t)⁻¹) *
            q OMA.S_mo_222334.a *
            (q OMA.S_mo_222334.t * q OMA.S_mo_222334.a * (q OMA.S_mo_222334.t)⁻¹)⁻¹
            = q ((OMA.S_mo_222334.t * OMA.S_mo_222334.a * OMA.S_mo_222334.t⁻¹) *
                OMA.S_mo_222334.a *
                (OMA.S_mo_222334.t * OMA.S_mo_222334.a * OMA.S_mo_222334.t⁻¹)⁻¹) := by
                  simp only [map_mul, map_inv]
        _ = q (OMA.S_mo_222334.a ^ (2 : ℕ)) := congrArg q hrelG
        _ = q OMA.S_mo_222334.a ^ (2 : ℕ) := map_pow q OMA.S_mo_222334.a 2
    exact MO222334.eq_one_of_word_eq_one ht4Q hrelQ hk hwQ
  exact (QuotientGroup.eq_one_iff _).mp ha_eq_one
