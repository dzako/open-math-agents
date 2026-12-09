import OMAStatements.S_mo_428267

-- Problem: Is Baumslag's one-relator group <a, b : a = [a, a^b]> countably dominated?
-- Disproof: Construct 2^{aleph_0} distinct maximal subgroups of G as point stabilizers of
-- primitive permutation actions of G on X = Z[1/2] \ 3 Z[1/2].

namespace OMA.P_mo_428267

open OMA.S_mo_428267

/-! ### Section 1: Baumslag's finite-quotient lemma -/

lemma inv_conj_pow {H : Type*} [Group H] (γ α : H) :
    ∀ m : ℕ, γ⁻¹ * α ^ m * γ = (γ⁻¹ * α * γ) ^ m
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, pow_succ, ← inv_conj_pow γ α m]
    group

lemma conj_pow_two_pow {H : Type*} [Group H] (α γ : H) (h : γ⁻¹ * α * γ = α ^ 2) :
    ∀ k : ℕ, (γ ^ k)⁻¹ * α * γ ^ k = α ^ (2 ^ k)
  | 0 => by simp
  | k + 1 => by
    have ih := conj_pow_two_pow α γ h k
    calc (γ ^ (k + 1))⁻¹ * α * γ ^ (k + 1)
        = (γ ^ k * γ)⁻¹ * α * (γ ^ k * γ) := by rw [pow_succ]
      _ = γ⁻¹ * ((γ ^ k)⁻¹ * α * γ ^ k) * γ := by rw [mul_inv_rev]; group
      _ = γ⁻¹ * α ^ (2 ^ k) * γ := by rw [ih]
      _ = (γ⁻¹ * α * γ) ^ (2 ^ k) := inv_conj_pow γ α (2 ^ k)
      _ = (α ^ 2) ^ (2 ^ k) := by rw [h]
      _ = α ^ (2 * 2 ^ k) := by rw [← pow_mul]
      _ = α ^ (2 ^ (k + 1)) := by rw [pow_succ']

lemma baumslag_finite {Q : Type*} [Finite Q] (α β : Equiv.Perm Q)
    (hrel : (β⁻¹ * α * β)⁻¹ * α * (β⁻¹ * α * β) = α * α) : α = 1 := by
  have : Fintype Q := Fintype.ofFinite Q
  set γ := β⁻¹ * α * β
  have hsq : γ⁻¹ * α * γ = α ^ 2 := by simpa [sq] using hrel
  set n := orderOf α
  have hfin_α : IsOfFinOrder α := isOfFinOrder_of_finite α
  have hn_pos : 0 < n := hfin_α.orderOf_pos
  have hord_γ : orderOf γ = n := by
    have h1 : γ = (MulAut.conj β⁻¹) α := by simp [γ]
    rw [h1, MulEquiv.orderOf_eq]
  have hpow : α ^ (2 ^ n) = α := by
    have h1 := conj_pow_two_pow α γ hsq n
    have hγn : γ ^ n = 1 := by rw [← hord_γ]; exact pow_orderOf_eq_one γ
    rw [hγn] at h1
    simpa using h1.symm
  have hpow_sub : α ^ (2 ^ n - 1) = 1 := by
    have hle : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h1 : α ^ (2 ^ n - 1) * α = 1 * α := by
      rw [← pow_succ, Nat.sub_add_cancel hle, hpow, one_mul]
    exact mul_right_cancel h1
  have hdvd : n ∣ 2 ^ n - 1 := orderOf_dvd_of_pow_eq_one hpow_sub
  by_contra hα
  have hn1 : n ≠ 1 := by
    intro h
    exact hα (orderOf_eq_one_iff.mp h)
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn1
  have : Fact p.Prime := ⟨hp⟩
  have hpn : p ∣ n := Nat.minFac_dvd n
  have hpdvd : p ∣ 2 ^ n - 1 := dvd_trans hpn hdvd
  have hp2 : p ≠ 2 := by
    intro hp2
    rw [hp2] at hpdvd
    have h2pow : 2 ∣ 2 ^ n := dvd_pow_self 2 (Nat.ne_of_gt hn_pos)
    have hle : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h21 : 2 ∣ 1 := (Nat.dvd_sub_iff_right hle h2pow).mp hpdvd
    omega
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2p : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) h2p
    have hge := hp.two_le
    omega
  have h2n_eq : (2 : ZMod p) ^ n = 1 := by
    have hle : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h0 : ((2 ^ n - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hpdvd
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h0
    exact sub_eq_zero.mp h0
  set u : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) h2ne0
  have hun : u ^ n = 1 := by
    ext
    simpa [u] using h2n_eq
  have hup : u ^ (p - 1) = 1 := by
    ext
    simpa [u] using ZMod.pow_card_sub_one_eq_one h2ne0
  have hd_n : orderOf u ∣ n := orderOf_dvd_of_pow_eq_one hun
  have hd_p : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hup
  have hgcd : Nat.gcd n (p - 1) = 1 := by
    by_contra hg1
    set g := Nat.gcd n (p - 1)
    set q := g.minFac
    have hq : q.Prime := Nat.minFac_prime hg1
    have hqg : q ∣ g := Nat.minFac_dvd g
    have hqn : q ∣ n := dvd_trans hqg (Nat.gcd_dvd_left n (p - 1))
    have hqp : q ∣ p - 1 := dvd_trans hqg (Nat.gcd_dvd_right n (p - 1))
    have hpq : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqn
    have hqp_le : q ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hqp
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hcontra : p ≤ p - 1 := le_trans hpq hqp_le
    omega
  have hd1 : orderOf u = 1 := Nat.eq_one_of_dvd_one (hgcd ▸ Nat.dvd_gcd hd_n hd_p)
  have hu1 : u = 1 := orderOf_eq_one_iff.mp hd1
  have h21 : (2 : ZMod p) = 1 := by simpa [u] using congrArg Units.val hu1
  have h10 : (1 : ZMod p) = 0 := by linear_combination h21
  exact one_ne_zero h10

/-! ### Section 2: Dyadic rationals D and the state space X = D \ 3D -/

def D : Set ℚ := {q | ∃ (k : ℕ) (m : ℤ), q = (m : ℚ) / (2 : ℚ) ^ k}

lemma zero_mem_D : (0 : ℚ) ∈ D := ⟨0, 0, by norm_num⟩

lemma one_mem_D : (1 : ℚ) ∈ D := ⟨0, 1, by norm_num⟩

lemma int_mem_D (m : ℤ) : (m : ℚ) ∈ D := ⟨0, m, by simp⟩

lemma nat_mem_D (n : ℕ) : (n : ℚ) ∈ D := ⟨0, n, by simp⟩

lemma add_mem_D {x y : ℚ} (hx : x ∈ D) (hy : y ∈ D) : x + y ∈ D := by
  rcases hx with ⟨k1, m1, rfl⟩
  rcases hy with ⟨k2, m2, rfl⟩
  refine ⟨k1 + k2, m1 * (2 : ℤ) ^ k2 + m2 * (2 : ℤ) ^ k1, ?_⟩
  push_cast
  have h1 : (2 : ℚ) ^ k1 ≠ 0 := by positivity
  have h2 : (2 : ℚ) ^ k2 ≠ 0 := by positivity
  rw [pow_add]
  field_simp

lemma neg_mem_D {x : ℚ} (hx : x ∈ D) : -x ∈ D := by
  rcases hx with ⟨k, m, rfl⟩
  refine ⟨k, -m, ?_⟩
  push_cast
  ring

lemma sub_mem_D {x y : ℚ} (hx : x ∈ D) (hy : y ∈ D) : x - y ∈ D := by
  rw [sub_eq_add_neg]
  exact add_mem_D hx (neg_mem_D hy)

lemma mul_mem_D {x y : ℚ} (hx : x ∈ D) (hy : y ∈ D) : x * y ∈ D := by
  rcases hx with ⟨k1, m1, rfl⟩
  rcases hy with ⟨k2, m2, rfl⟩
  refine ⟨k1 + k2, m1 * m2, ?_⟩
  push_cast
  rw [pow_add]
  ring

lemma div_two_mem_D {x : ℚ} (hx : x ∈ D) : x / 2 ∈ D := by
  rcases hx with ⟨k, m, rfl⟩
  refine ⟨k + 1, m, ?_⟩
  rw [pow_succ]
  ring

lemma two_mul_mem_D {x : ℚ} (hx : x ∈ D) : 2 * x ∈ D := by
  rcases hx with ⟨k, m, rfl⟩
  refine ⟨k, 2 * m, ?_⟩
  push_cast
  ring

lemma zpow_two_mem_D (k : ℤ) : (2 : ℚ) ^ k ∈ D := by
  cases k with
  | ofNat n =>
    refine ⟨0, (2 : ℤ) ^ n, ?_⟩
    simp
  | negSucc n =>
    refine ⟨n + 1, 1, ?_⟩
    rw [zpow_negSucc]
    simp

lemma three_dvd_two_pow_false (k : ℕ) : ¬ ((3 : ℤ) ∣ (2 : ℤ) ^ k) := by
  intro h
  have hnat : 3 ∣ 2 ^ k := by exact_mod_cast h
  have hp : Nat.Prime 3 := by decide
  have h32 : 3 ∣ 2 := hp.dvd_of_dvd_pow hnat
  omega

lemma neg_one_div_three_not_mem_D : (-1 : ℚ) / 3 ∉ D := by
  rintro ⟨k, m, h⟩
  have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
  have hq : -(2 : ℚ) ^ k = 3 * (m : ℚ) := by
    have h1 := congrArg (fun z => z * (3 * (2 : ℚ) ^ k)) h
    field_simp at h1
    linarith
  have hz : -(2 : ℤ) ^ k = 3 * m := by exact_mod_cast hq
  have hdvd : (3 : ℤ) ∣ (2 : ℤ) ^ k := ⟨-m, by linarith⟩
  exact three_dvd_two_pow_false k hdvd

lemma one_div_three_not_mem_D : (1 : ℚ) / 3 ∉ D := by
  intro h
  apply neg_one_div_three_not_mem_D
  have hEq : (-1 : ℚ) / 3 = -((1 : ℚ) / 3) := by ring
  rw [hEq]
  exact neg_mem_D h

lemma not_three_dvd_of_mem_X_rep {m : ℤ} {k : ℕ}
    (h : ((m : ℚ) / (2 : ℚ) ^ k) / 3 ∉ D) : ¬ ((3 : ℤ) ∣ m) := by
  rintro ⟨t, rfl⟩
  apply h
  refine ⟨k, t, ?_⟩
  push_cast
  ring

lemma four_pow_sub_one_div_three_mem_D (r : ℕ) :
    ((4 : ℚ) ^ r - 1) / 3 ∈ D := by
  induction r with
  | zero =>
    simpa using zero_mem_D
  | succ r ih =>
    have hEq : ((4 : ℚ) ^ (r + 1) - 1) / 3 = 4 * (((4 : ℚ) ^ r - 1) / 3) + 1 := by
      rw [pow_succ]; ring
    rw [hEq]
    exact add_mem_D (mul_mem_D (nat_mem_D 4) ih) one_mem_D

lemma one_sub_four_zpow_div_three_mem_D (r : ℤ) :
    (1 - (4 : ℚ) ^ r) / 3 ∈ D := by
  cases r with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast]
    have hEq : (1 - (4 : ℚ) ^ n) / 3 = -(((4 : ℚ) ^ n - 1) / 3) := by ring
    rw [hEq]
    exact neg_mem_D (four_pow_sub_one_div_three_mem_D n)
  | negSucc n =>
    have h4 : (4 : ℚ) ^ (n + 1) ≠ 0 := by positivity
    have hEq : (1 - (4 : ℚ) ^ (Int.negSucc n)) / 3 =
        (((4 : ℚ) ^ (n + 1) - 1) / 3) * ((2 : ℚ) ^ (-(2 * (n + 1) : ℤ))) := by
      rw [zpow_negSucc, zpow_neg]
      have h24 : (2 : ℚ) ^ (2 * (n + 1)) = (4 : ℚ) ^ (n + 1) := by
        rw [pow_mul]; norm_num
      have hcast : ((2 * (n + 1) : ℕ) : ℤ) = (2 * (n + 1) : ℤ) := by push_cast; ring
      rw [← hcast, zpow_natCast, h24]
      field_simp
    rw [hEq]
    exact mul_mem_D (four_pow_sub_one_div_three_mem_D (n + 1)) (zpow_two_mem_D _)

abbrev X : Type := {q : ℚ // q ∈ D ∧ q / 3 ∉ D}

lemma X_add_mem {x : X} {u : ℚ} (hu : u / 3 ∈ D) :
    x.1 + u ∈ D ∧ (x.1 + u) / 3 ∉ D := by
  have huD : u ∈ D := by
    have hEq : u = 3 * (u / 3) := by ring
    rw [hEq]
    exact mul_mem_D (nat_mem_D 3) hu
  refine ⟨add_mem_D x.2.1 huD, ?_⟩
  intro h3
  apply x.2.2
  have hEq : x.1 / 3 = (x.1 + u) / 3 - u / 3 := by ring
  rw [hEq]
  exact sub_mem_D h3 hu

def addX (x : X) (u : ℚ) (hu : u / 3 ∈ D) : X :=
  ⟨x.1 + u, X_add_mem hu⟩

lemma addX_val (x : X) (u : ℚ) (hu : u / 3 ∈ D) : (addX x u hu).1 = x.1 + u := rfl

def oneX : X := ⟨1, one_mem_D, one_div_three_not_mem_D⟩

def A : Equiv.Perm X where
  toFun x := addX x 3 (by simpa using one_mem_D)
  invFun x := addX x (-3) (by simpa using neg_mem_D one_mem_D)
  left_inv x := Subtype.ext (by simp [addX])
  right_inv x := Subtype.ext (by simp [addX])

def C : Equiv.Perm X where
  toFun x := ⟨x.1 / 2, div_two_mem_D x.2.1, fun h => by
    apply x.2.2
    have hEq : x.1 / 3 = 2 * ((x.1 / 2) / 3) := by ring
    rw [hEq]
    exact two_mul_mem_D h⟩
  invFun x := ⟨2 * x.1, two_mul_mem_D x.2.1, fun h => by
    apply x.2.2
    have hEq : x.1 / 3 = ((2 * x.1) / 3) / 2 := by ring
    rw [hEq]
    exact div_two_mem_D h⟩
  left_inv x := Subtype.ext (by dsimp; ring)
  right_inv x := Subtype.ext (by dsimp; ring)

lemma A_apply (x : X) : (A x).1 = x.1 + 3 := rfl
lemma A_symm_apply (x : X) : (A⁻¹ x).1 = x.1 - 3 := by
  change x.1 + (-3) = x.1 - 3; ring
lemma C_apply (x : X) : (C x).1 = x.1 / 2 := rfl
lemma C_symm_apply (x : X) : (C⁻¹ x).1 = 2 * x.1 := rfl

lemma C_inv_A_C : C⁻¹ * A * C = A * A := by
  ext x
  change (C⁻¹ (A (C x))).1 = (A (A x)).1
  simp only [A_apply, C_apply, C_symm_apply]
  ring

lemma A_pow_nat (n : ℕ) (x : X) : ((A ^ n) x).1 = x.1 + 3 * (n : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change (A ((A ^ n) x)).1 = _
    rw [A_apply, ih]
    push_cast
    ring

lemma A_zpow (n : ℤ) (x : X) : ((A ^ n) x).1 = x.1 + 3 * (n : ℚ) := by
  cases n with
  | ofNat n =>
    simpa [Int.ofNat_eq_natCast] using A_pow_nat n x
  | negSucc n =>
    rw [zpow_negSucc]
    have h1 := A_pow_nat (n + 1) ((A ^ (n + 1))⁻¹ x)
    have h2 : ((A ^ (n + 1)) ((A ^ (n + 1))⁻¹ x)).1 = x.1 := by simp
    rw [h2] at h1
    push_cast at h1 ⊢
    linarith

lemma C_pow_nat (k : ℕ) (x : X) : ((C ^ k) x).1 = x.1 / (2 : ℚ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change (C ((C ^ k) x)).1 = _
    rw [C_apply, ih, pow_succ]
    ring

lemma C_inv_pow_nat (k : ℕ) (x : X) : ((C⁻¹ ^ k) x).1 = (2 : ℚ) ^ k * x.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change (C⁻¹ ((C⁻¹ ^ k) x)).1 = _
    rw [C_symm_apply, ih, pow_succ]
    ring

lemma C_zpow (k : ℤ) (x : X) : ((C ^ k) x).1 = x.1 * (2 : ℚ) ^ (-k) := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, zpow_natCast, zpow_neg, C_pow_nat, div_eq_mul_inv]
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, C_inv_pow_nat (n + 1) x]
    have hneg : -(Int.negSucc n) = ((n + 1 : ℕ) : ℤ) := rfl
    rw [hneg, zpow_natCast]
    ring

/-! ### Section 3: Orbit coordinates eC, eA, the uncountable family B_s, and phi_s -/

abbrev IC : Type := {m : ℤ // ¬ ((2 : ℤ) ∣ m) ∧ ¬ ((3 : ℤ) ∣ m)}

abbrev IA : Type := {r : X // (0 : ℚ) ≤ r.1 ∧ r.1 < 3}

lemma int_factor_two_pow : ∀ n : ℤ, n ≠ 0 → ∃ (m : ℤ) (v : ℕ), ¬ ((2 : ℤ) ∣ m) ∧ n = m * (2 : ℤ) ^ v := by
  intro n
  induction hn : n.natAbs using Nat.strong_induction_on generalizing n with
  | h k ih =>
    intro hne
    by_cases h2 : (2 : ℤ) ∣ n
    · rcases h2 with ⟨q, rfl⟩
      have hqne : q ≠ 0 := by
        intro hq0; subst hq0; exact hne (by simp)
      have hlt : q.natAbs < k := by
        have hpos : 0 < q.natAbs := Int.natAbs_pos.mpr hqne
        have hmul : (2 * q).natAbs = 2 * q.natAbs := by
          rw [Int.natAbs_mul]; rfl
        omega
      rcases ih q.natAbs hlt q rfl hqne with ⟨m, v, hodd, hqeq⟩
      refine ⟨m, v + 1, hodd, ?_⟩
      rw [hqeq, pow_succ]
      ring
    · exact ⟨n, 0, h2, by simp⟩

lemma mem_X_of_IC_zpow (m : IC) (k : ℤ) :
    (m.1 : ℚ) * (2 : ℚ) ^ k ∈ D ∧ ((m.1 : ℚ) * (2 : ℚ) ^ k) / 3 ∉ D := by
  refine ⟨mul_mem_D (int_mem_D m.1) (zpow_two_mem_D k), ?_⟩
  rintro ⟨r, n, h⟩
  have h1 : (m.1 : ℚ) * (2 : ℚ) ^ (k + r) = 3 * (n : ℚ) := by
    have h2r : (2 : ℚ) ^ r ≠ 0 := by positivity
    rw [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast]
    have h' := congrArg (fun z => z * (3 * (2 : ℚ) ^ r)) h
    field_simp at h'
    linarith
  cases hk : k + (r : ℤ) with
  | ofNat a =>
    rw [hk] at h1
    simp only [Int.ofNat_eq_natCast, zpow_natCast] at h1
    have hz : m.1 * (2 : ℤ) ^ a = 3 * n := by exact_mod_cast h1
    have hdvd : (3 : ℤ) ∣ m.1 * (2 : ℤ) ^ a := ⟨n, hz⟩
    have hp : Prime (3 : ℤ) := Int.prime_iff_natAbs_prime.mpr (by decide)
    rcases hp.dvd_or_dvd hdvd with h3m | h3pow
    · exact m.2.2 h3m
    · exact three_dvd_two_pow_false a h3pow
  | negSucc a =>
    rw [hk, zpow_negSucc] at h1
    have h2a : (2 : ℚ) ^ (a + 1) ≠ 0 := by positivity
    have h2 : (m.1 : ℚ) = 3 * (n : ℚ) * (2 : ℚ) ^ (a + 1) := by
      have h' := congrArg (fun z => z * (2 : ℚ) ^ (a + 1)) h1
      field_simp at h'
      linarith
    have hz : m.1 = 3 * n * (2 : ℤ) ^ (a + 1) := by exact_mod_cast h2
    exact m.2.2 ⟨n * (2 : ℤ) ^ (a + 1), by linarith⟩

def eCFun (p : IC × ℤ) : X :=
  ⟨(p.1.1 : ℚ) * (2 : ℚ) ^ p.2, mem_X_of_IC_zpow p.1 p.2⟩

lemma eCFun_bijective : Function.Bijective eCFun := by
  constructor
  · rintro ⟨m1, k1⟩ ⟨m2, k2⟩ h
    have hq : (m1.1 : ℚ) * (2 : ℚ) ^ k1 = (m2.1 : ℚ) * (2 : ℚ) ^ k2 :=
      congrArg Subtype.val h
    have hkeq : k1 = k2 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · set d : ℕ := (k2 - k1).toNat
        have hd_pos : 0 < d := by omega
        have hd_eq : (d : ℤ) = k2 - k1 := Int.toNat_of_nonneg (by omega)
        have h2 : (m1.1 : ℚ) = (m2.1 : ℚ) * (2 : ℚ) ^ d := by
          have hk2 : k2 = k1 + (d : ℤ) := by omega
          rw [hk2, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast] at hq
          have h2k1 : (2 : ℚ) ^ k1 ≠ 0 := by positivity
          have h3 : (m1.1 : ℚ) * (2 : ℚ) ^ k1 = ((m2.1 : ℚ) * (2 : ℚ) ^ d) * (2 : ℚ) ^ k1 := by
            linarith
          exact mul_right_cancel₀ h2k1 h3
        have hz : m1.1 = m2.1 * (2 : ℤ) ^ d := by exact_mod_cast h2
        have h2d : (2 : ℤ) ∣ (2 : ℤ) ^ d := dvd_pow_self 2 (Nat.ne_of_gt hd_pos)
        exact m1.2.1 (hz ▸ dvd_mul_of_dvd_right h2d m2.1)
      · set d : ℕ := (k1 - k2).toNat
        have hd_pos : 0 < d := by omega
        have hd_eq : (d : ℤ) = k1 - k2 := Int.toNat_of_nonneg (by omega)
        have h2 : (m2.1 : ℚ) = (m1.1 : ℚ) * (2 : ℚ) ^ d := by
          have hk1 : k1 = k2 + (d : ℤ) := by omega
          rw [hk1, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast] at hq
          have h2k2 : (2 : ℚ) ^ k2 ≠ 0 := by positivity
          have h3 : ((m1.1 : ℚ) * (2 : ℚ) ^ d) * (2 : ℚ) ^ k2 = (m2.1 : ℚ) * (2 : ℚ) ^ k2 := by
            linarith
          exact (mul_right_cancel₀ h2k2 h3).symm
        have hz : m2.1 = m1.1 * (2 : ℤ) ^ d := by exact_mod_cast h2
        have h2d : (2 : ℤ) ∣ (2 : ℤ) ^ d := dvd_pow_self 2 (Nat.ne_of_gt hd_pos)
        exact m2.2.1 (hz ▸ dvd_mul_of_dvd_right h2d m1.1)
    subst hkeq
    have h2k : (2 : ℚ) ^ k1 ≠ 0 := by positivity
    have hm : (m1.1 : ℚ) = (m2.1 : ℚ) := mul_right_cancel₀ h2k hq
    have hm' : m1 = m2 := Subtype.ext (by exact_mod_cast hm)
    simp [hm']
  · intro x
    rcases x.2.1 with ⟨r, n, hq⟩
    have hnne : n ≠ 0 := by
      intro hn0
      apply x.2.2
      rw [hq, hn0]
      simpa using zero_mem_D
    rcases int_factor_two_pow n hnne with ⟨m, v, hodd, rfl⟩
    have h3m : ¬ ((3 : ℤ) ∣ m) := by
      rintro ⟨t, rfl⟩
      apply x.2.2
      rw [hq]
      refine ⟨r, t * (2 : ℤ) ^ v, ?_⟩
      push_cast
      ring
    refine ⟨(⟨m, hodd, h3m⟩, (v : ℤ) - (r : ℤ)), ?_⟩
    apply Subtype.ext
    change (m : ℚ) * (2 : ℚ) ^ ((v : ℤ) - (r : ℤ)) = x.1
    rw [hq, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, zpow_natCast]
    push_cast
    ring

noncomputable def eC : IC × ℤ ≃ X := Equiv.ofBijective eCFun eCFun_bijective

lemma eC_apply (m : IC) (k : ℤ) : (eC (m, k)).1 = (m.1 : ℚ) * (2 : ℚ) ^ k := rfl

lemma C_eC (m : IC) (k : ℤ) : C (eC (m, k)) = eC (m, k - 1) := by
  apply Subtype.ext
  rw [C_apply, eC_apply, eC_apply, zpow_sub_one₀ (by norm_num : (2 : ℚ) ≠ 0)]
  ring

def eAFun (p : IA × ℤ) : X :=
  addX p.1.1 (3 * (p.2 : ℚ)) (by
    have hEq : (3 * (p.2 : ℚ)) / 3 = (p.2 : ℚ) := by ring
    rw [hEq]
    exact int_mem_D p.2)

lemma eAFun_bijective : Function.Bijective eAFun := by
  constructor
  · rintro ⟨r1, n1⟩ ⟨r2, n2⟩ h
    have hq : r1.1.1 + 3 * (n1 : ℚ) = r2.1.1 + 3 * (n2 : ℚ) := congrArg Subtype.val h
    have hneq : n1 = n2 := by
      have h1 : (3 : ℚ) * ((n1 : ℚ) - (n2 : ℚ)) = r2.1.1 - r1.1.1 := by linarith
      have hr1 := r1.2
      have hr2 := r2.2
      have hlt1 : (n1 : ℚ) - (n2 : ℚ) < 1 := by linarith
      have hlt2 : -(1 : ℚ) < (n1 : ℚ) - (n2 : ℚ) := by linarith
      have h1' : n1 - n2 < 1 := by exact_mod_cast hlt1
      have h2' : -1 < n1 - n2 := by exact_mod_cast hlt2
      omega
    subst hneq
    have hr : r1 = r2 := Subtype.ext (Subtype.ext (by linarith))
    simp [hr]
  · intro x
    set n : ℤ := ⌊x.1 / 3⌋
    have hle : (n : ℚ) ≤ x.1 / 3 := Int.floor_le (x.1 / 3)
    have hlt : x.1 / 3 < (n : ℚ) + 1 := Int.lt_floor_add_one (x.1 / 3)
    let rX : X := addX x (-3 * (n : ℚ)) (by
      have hEq : (-3 * (n : ℚ)) / 3 = -(n : ℚ) := by ring
      rw [hEq]
      exact neg_mem_D (int_mem_D n))
    let r : IA := ⟨rX, by change (0 : ℚ) ≤ x.1 + (-3 * (n : ℚ)); linarith,
      by change x.1 + (-3 * (n : ℚ)) < 3; linarith⟩
    refine ⟨(r, n), ?_⟩
    apply Subtype.ext
    change (x.1 + (-3 * (n : ℚ))) + 3 * (n : ℚ) = x.1
    ring

noncomputable def eA : IA × ℤ ≃ X := Equiv.ofBijective eAFun eAFun_bijective

lemma eA_apply (r : IA) (n : ℤ) : (eA (r, n)).1 = r.1.1 + 3 * (n : ℚ) := rfl

lemma A_eA (r : IA) (n : ℤ) : A (eA (r, n)) = eA (r, n + 1) := by
  apply Subtype.ext
  rw [A_apply, eA_apply, eA_apply]
  push_cast
  ring

def icSeq (n : ℕ) : IC :=
  ⟨6 * (n : ℤ) + 1, by omega, by omega⟩

lemma icSeq_injective : Function.Injective icSeq := by
  intro n1 n2 h
  have h1 : 6 * (n1 : ℤ) + 1 = 6 * (n2 : ℤ) + 1 := congrArg Subtype.val h
  omega

instance : Infinite IC := Infinite.of_injective icSeq icSeq_injective

lemma one_div_two_pow_mem_X (n : ℕ) :
    (1 : ℚ) / (2 : ℚ) ^ n ∈ D ∧ ((1 : ℚ) / (2 : ℚ) ^ n) / 3 ∉ D := by
  refine ⟨⟨n, 1, by simp⟩, ?_⟩
  rintro ⟨k, m, h⟩
  have h2n : (2 : ℚ) ^ n ≠ 0 := by positivity
  have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
  have hq : (2 : ℚ) ^ k = 3 * (m : ℚ) * (2 : ℚ) ^ n := by
    have h1 := congrArg (fun z => z * (3 * (2 : ℚ) ^ n * (2 : ℚ) ^ k)) h
    field_simp at h1
    linarith
  have hz : (2 : ℤ) ^ k = 3 * m * (2 : ℤ) ^ n := by exact_mod_cast hq
  exact three_dvd_two_pow_false k ⟨m * (2 : ℤ) ^ n, by linarith⟩

def iaSeq (n : ℕ) : IA :=
  ⟨⟨(1 : ℚ) / (2 : ℚ) ^ n, one_div_two_pow_mem_X n⟩,
   by positivity,
   by
     have hge : (1 : ℚ) ≤ (2 : ℚ) ^ n := by
       exact_mod_cast (Nat.one_le_two_pow (n := n))
     have hle : (1 : ℚ) / (2 : ℚ) ^ n ≤ 1 := div_le_one_of_le₀ hge (by positivity)
     linarith⟩

lemma iaSeq_injective : Function.Injective iaSeq := by
  intro n1 n2 h
  have hq : (1 : ℚ) / (2 : ℚ) ^ n1 = (1 : ℚ) / (2 : ℚ) ^ n2 :=
    congrArg (fun r => r.1.1) h
  have h2n1 : (2 : ℚ) ^ n1 ≠ 0 := by positivity
  have h2n2 : (2 : ℚ) ^ n2 ≠ 0 := by positivity
  have heq : (2 : ℚ) ^ n1 = (2 : ℚ) ^ n2 := by
    field_simp at hq
    exact hq.symm
  have heqN : (2 : ℕ) ^ n1 = 2 ^ n2 := by exact_mod_cast heq
  exact Nat.pow_right_injective (by decide : 1 < 2) heqN

instance : Infinite IA := Infinite.of_injective iaSeq iaSeq_injective

lemma IC_equiv_IA : Nonempty (IC ≃ IA) := by
  have h1 : Cardinal.mk IC = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 IC
  have h2 : Cardinal.mk IA = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 IA
  exact Cardinal.eq.mp (h1.trans h2.symm)

noncomputable def piEquiv : IC ≃ IA := Classical.choice IC_equiv_IA

def sigmaShift (s : ℕ → Bool) (m : IC) : ℤ :=
  if 1 ≤ m.1 ∧ (m.1 - 1) % 6 = 0 then
    if s ((m.1 - 1) / 6).toNat then 1 else 0
  else 0

lemma sigmaShift_icSeq (s : ℕ → Bool) (n : ℕ) :
    sigmaShift s (icSeq n) = if s n then 1 else 0 := by
  have hge : (1 : ℤ) ≤ 6 * (n : ℤ) + 1 := by omega
  have hmod : (6 * (n : ℤ) + 1 - 1) % 6 = 0 := by omega
  have hdiv : ((6 * (n : ℤ) + 1 - 1) / 6).toNat = n := by omega
  dsimp only [sigmaShift, icSeq]
  rw [if_pos ⟨hge, hmod⟩, hdiv]

noncomputable def shiftEquiv (s : ℕ → Bool) : IC × ℤ ≃ IA × ℤ where
  toFun p := (piEquiv p.1, sigmaShift s p.1 - p.2)
  invFun q := (piEquiv.symm q.1, sigmaShift s (piEquiv.symm q.1) - q.2)
  left_inv p := by simp
  right_inv q := by simp

noncomputable def B (s : ℕ → Bool) : Equiv.Perm X :=
  (eC.symm.trans (shiftEquiv s)).trans eA

lemma B_eC (s : ℕ → Bool) (m : IC) (k : ℤ) :
    B s (eC (m, k)) = eA (piEquiv m, sigmaShift s m - k) := by
  simp [B, shiftEquiv]

lemma B_inv_A_B (s : ℕ → Bool) : (B s)⁻¹ * A * B s = C := by
  have hAB : A * B s = B s * C := by
    ext x
    rcases eC.surjective x with ⟨⟨m, k⟩, rfl⟩
    change (A (B s (eC (m, k)))).1 = (B s (C (eC (m, k)))).1
    rw [B_eC, A_eA, C_eC, B_eC]
    have hsub : sigmaShift s m - (k - 1) = sigmaShift s m - k + 1 := by ring
    rw [hsub]
  calc (B s)⁻¹ * A * B s
      = (B s)⁻¹ * (A * B s) := by group
    _ = (B s)⁻¹ * (B s * C) := by rw [hAB]
    _ = C := by group

def genA : G := PresentedGroup.of (0 : Fin 2)
def genB : G := PresentedGroup.of (1 : Fin 2)
def genC : G := genB⁻¹ * genA * genB

noncomputable def phi (s : ℕ → Bool) : G →* Equiv.Perm X :=
  PresentedGroup.toGroup (f := fun i : Fin 2 => if i = 0 then A else B s) (by
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst hr
    have hmap : FreeGroup.lift (fun i : Fin 2 => if i = 0 then A else B s) rel =
        A⁻¹ * (A⁻¹ * ((B s)⁻¹ * A * B s)⁻¹ * A * ((B s)⁻¹ * A * B s)) := by
      simp [rel]
    rw [hmap, B_inv_A_B s]
    have hassoc : A⁻¹ * (A⁻¹ * C⁻¹ * A * C) = A⁻¹ * (A⁻¹ * (C⁻¹ * A * C)) := by group
    rw [hassoc, C_inv_A_C]
    group)

lemma phi_genA (s : ℕ → Bool) : phi s genA = A := by
  simp [phi, genA]

lemma phi_genB (s : ℕ → Bool) : phi s genB = B s := by
  simp [phi, genB]

lemma phi_genC (s : ℕ → Bool) : phi s genC = C := by
  simp [genC, map_mul, map_inv, phi_genA, phi_genB, B_inv_A_B]

/-! ### Section 4: Transitivity of K = <a, c>, congruence finiteness, and maximality -/

def K : Subgroup G := Subgroup.closure ({genA, genC} : Set G)

lemma genA_mem_K : genA ∈ K := Subgroup.subset_closure (by simp)
lemma genC_mem_K : genC ∈ K := Subgroup.subset_closure (by simp)

lemma phi_eq_on_K {s t : ℕ → Bool} {w : G} (hw : w ∈ K) : phi s w = phi t w := by
  refine Subgroup.closure_induction (p := fun w _ => phi s w = phi t w) ?_ ?_ ?_ ?_ hw
  · intro x hx
    rcases hx with rfl | rfl
    · rw [phi_genA, phi_genA]
    · rw [phi_genC, phi_genC]
  · simp
  · intro x y _ _ hx hy
    simp [map_mul, hx, hy]
  · intro x _ hx
    simp [map_inv, hx]

lemma K_transitive (s : ℕ → Bool) (x : X) : ∃ w ∈ K, phi s w x = oneX := by
  rcases x.2.1 with ⟨k, m, hq⟩
  have h3m : ¬ ((3 : ℤ) ∣ m) := not_three_dvd_of_mem_X_rep (hq ▸ x.2.2)
  have hmod : m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hmod with h1 | h2
  · set q : ℤ := m / 3
    have hm : m = 3 * q + 1 := by omega
    refine ⟨genA ^ (-q) * genC⁻¹ ^ k,
      Subgroup.mul_mem K (Subgroup.zpow_mem K genA_mem_K (-q))
        (Subgroup.pow_mem K (Subgroup.inv_mem K genC_mem_K) k), ?_⟩
    apply Subtype.ext
    rw [map_mul, map_zpow, map_pow, map_inv, phi_genA, phi_genC]
    change ((A ^ (-q)) ((C⁻¹ ^ k) x)).1 = (1 : ℚ)
    rw [A_zpow, C_inv_pow_nat, hq]
    have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
    rw [hm]
    push_cast
    field_simp
    ring
  · set q : ℤ := m / 3
    have hm : m = 3 * q + 2 := by omega
    refine ⟨genC * genA ^ (-q) * genC⁻¹ ^ k,
      Subgroup.mul_mem K
        (Subgroup.mul_mem K genC_mem_K (Subgroup.zpow_mem K genA_mem_K (-q)))
        (Subgroup.pow_mem K (Subgroup.inv_mem K genC_mem_K) k), ?_⟩
    apply Subtype.ext
    rw [map_mul, map_mul, map_zpow, map_pow, map_inv, phi_genA, phi_genC]
    change (C ((A ^ (-q)) ((C⁻¹ ^ k) x))).1 = (1 : ℚ)
    rw [C_apply, A_zpow, C_inv_pow_nat, hq]
    have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
    rw [hm]
    push_cast
    field_simp
    ring

lemma K_translation (s : ℕ → Bool) {u : ℚ} (hu : u / 3 ∈ D) :
    ∃ w ∈ K, ∀ x : X, (phi s w x).1 = x.1 + u := by
  rcases hu with ⟨k, m, hm⟩
  refine ⟨genC ^ k * genA ^ m * genC⁻¹ ^ k,
    Subgroup.mul_mem K
      (Subgroup.mul_mem K (Subgroup.pow_mem K genC_mem_K k)
        (Subgroup.zpow_mem K genA_mem_K m))
      (Subgroup.pow_mem K (Subgroup.inv_mem K genC_mem_K) k), ?_⟩
  intro x
  rw [map_mul, map_mul, map_pow, map_zpow, map_pow, map_inv, phi_genA, phi_genC]
  change ((C ^ k) ((A ^ m) ((C⁻¹ ^ k) x))).1 = x.1 + u
  rw [C_pow_nat, A_zpow, C_inv_pow_nat]
  have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
  have huEq : u = 3 * ((m : ℚ) / (2 : ℚ) ^ k) := by
    rw [← hm]; ring
  rw [huEq]
  field_simp

lemma X_mod_three_dichotomy (y : X) : (y.1 - 1) / 3 ∈ D ∨ (y.1 - 2) / 3 ∈ D := by
  rcases y.2.1 with ⟨k, n, hq⟩
  have h3n : ¬ ((3 : ℤ) ∣ n) := not_three_dvd_of_mem_X_rep (hq ▸ y.2.2)
  set b : ℤ := (2 : ℤ) ^ k
  have h3b : ¬ ((3 : ℤ) ∣ b) := three_dvd_two_pow_false k
  have hn_mod : n % 3 = 1 ∨ n % 3 = 2 := by omega
  have hb_mod : b % 3 = 1 ∨ b % 3 = 2 := by omega
  have hdich : (3 : ℤ) ∣ (n - b) ∨ (3 : ℤ) ∣ (n - 2 * b) := by
    rcases hn_mod with hn1 | hn2 <;> rcases hb_mod with hb1 | hb2
    · left; omega
    · right; omega
    · right; omega
    · left; omega
  rcases hdich with ⟨t, ht⟩ | ⟨t, ht⟩
  · left
    refine ⟨k, t, ?_⟩
    rw [hq]
    have htq : (n : ℚ) - (2 : ℚ) ^ k = 3 * (t : ℚ) := by
      have : n - (2 : ℤ) ^ k = 3 * t := ht
      exact_mod_cast this
    have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
    field_simp
    linarith
  · right
    refine ⟨k, t, ?_⟩
    rw [hq]
    have htq : (n : ℚ) - 2 * (2 : ℚ) ^ k = 3 * (t : ℚ) := by
      have : n - 2 * (2 : ℤ) ^ k = 3 * t := ht
      exact_mod_cast this
    have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
    field_simp
    linarith

lemma quotient_finite_of_nontrivial_congr (s : ℕ → Bool) (r : Setoid X)
    (hinv : ∀ g x y, r.r x y → r.r (phi s g x) (phi s g y))
    (hnt : ∃ y : X, y ≠ oneX ∧ r.r oneX y) : Finite (Quotient r) := by
  classical
  have htrans_rel : ∀ {x y : X} {u : ℚ} (hu : u / 3 ∈ D), r.r x y →
      r.r (addX x u hu) (addX y u hu) := by
    intro x y u hu hxy
    rcases K_translation s hu with ⟨w, _, hw⟩
    have h1 := hinv w x y hxy
    have hx : phi s w x = addX x u hu := Subtype.ext (hw x)
    have hy : phi s w y = addX y u hu := Subtype.ext (hw y)
    rwa [hx, hy] at h1
  -- Step 1: Produce u ≠ 0 with u/3 ∈ D and r.r oneX (addX oneX u hu)
  have hex_u : ∃ (u : ℚ) (hu : u / 3 ∈ D), u ≠ 0 ∧ r.r oneX (addX oneX u hu) := by
    rcases hnt with ⟨y, hne, hry⟩
    rcases X_mod_three_dichotomy y with h1 | h2
    · refine ⟨y.1 - 1, h1, ?_, ?_⟩
      · intro h0
        apply hne
        apply Subtype.ext
        change y.1 = 1
        linarith
      · have hEq : addX oneX (y.1 - 1) h1 = y := Subtype.ext (by change 1 + (y.1 - 1) = y.1; ring)
        rw [hEq]
        exact hry
    · set u : ℚ := y.1 - 2
      have hu3 : u / 3 ∈ D := h2
      have hC := hinv genC oneX y hry
      rw [phi_genC] at hC
      set v : ℚ := 3 / 2 + u
      have hv3 : v / 3 ∈ D := by
        have hEq : v / 3 = (1 : ℚ) / 2 + u / 3 := by dsimp [v]; ring
        rw [hEq]
        exact add_mem_D (div_two_mem_D one_mem_D) hu3
      have hshift := htrans_rel hv3 hC
      have hleft : addX (C oneX) v hv3 = y := by
        apply Subtype.ext
        change (1 : ℚ) / 2 + (3 / 2 + (y.1 - 2)) = y.1
        ring
      set w : ℚ := 3 / 2 + 3 * u / 2
      have hw3 : w / 3 ∈ D := by
        have hEq : w / 3 = (1 + u) / 2 := by dsimp [w]; ring
        rw [hEq]
        have huD : u ∈ D := by
          have h3 : u = 3 * (u / 3) := by ring
          rw [h3]
          exact mul_mem_D (nat_mem_D 3) hu3
        exact div_two_mem_D (add_mem_D one_mem_D huD)
      have hright : addX (C y) v hv3 = addX oneX w hw3 := by
        apply Subtype.ext
        change y.1 / 2 + (3 / 2 + (y.1 - 2)) = 1 + (3 / 2 + 3 * (y.1 - 2) / 2)
        ring
      rw [hleft, hright] at hshift
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hu_eq : u = -1 := by dsimp [w] at hw0; linarith
        rw [hu_eq] at hu3
        exact neg_one_div_three_not_mem_D hu3
      exact ⟨w, hw3, hw_ne, r.iseqv.trans hry hshift⟩
  -- Step 2: Extract an odd multiple Q = 3 * d of 3 such that x ~ x + Q * t / 2^k
  rcases hex_u with ⟨u, hu3, hune, hru⟩
  have hu3_mem : u / 3 ∈ D := hu3
  rcases hu3 with ⟨k0, m0, hm0⟩
  have hm0_ne : m0 ≠ 0 := by
    intro h0
    apply hune
    have : u / 3 = 0 := by rw [hm0, h0]; simp
    linarith
  rcases int_factor_two_pow m0 hm0_ne with ⟨m1, v1, hodd1, hm0_eq⟩
  set d : ℕ := m1.natAbs
  have hd_odd : ¬ (2 ∣ d) := by
    intro h2d
    have h2dZ : (2 : ℤ) ∣ (m1.natAbs : ℤ) := Int.ofNat_dvd.mpr h2d
    exact hodd1 (Int.dvd_natAbs.mp h2dZ)
  have hd_pos : 0 < d := Int.natAbs_pos.mpr (by
    intro h0; subst h0; simp at hm0_eq; exact hm0_ne hm0_eq)
  set Q : ℕ := 3 * d
  have hQ_odd : ¬ (2 ∣ Q) := by omega
  have hQ_pos : 0 < Q := by omega
  set e0 : ℤ := (k0 : ℤ) - (v1 : ℤ)
  have hu_abs : u = (Q : ℚ) * (2 : ℚ) ^ (-e0) ∨ u = -((Q : ℚ) * (2 : ℚ) ^ (-e0)) := by
    have h2 : u = 3 * (m1 : ℚ) * (2 : ℚ) ^ (-e0) := by
      have hu3' : u = 3 * ((m0 : ℚ) / (2 : ℚ) ^ k0) := by rw [← hm0]; ring
      rw [hu3', hm0_eq]
      push_cast
      have hneg : -e0 = (v1 : ℤ) - (k0 : ℤ) := by dsimp [e0]; ring
      rw [hneg, zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_natCast, zpow_natCast]
      ring
    rcases Int.natAbs_eq m1 with hm1 | hm1
    · left
      have hm1q : (m1 : ℚ) = (d : ℚ) := by
        have : m1 = (d : ℤ) := hm1
        exact_mod_cast this
      rw [h2, hm1q]
      dsimp only [Q]
      push_cast
      ring
    · right
      have hm1q : (m1 : ℚ) = -(d : ℚ) := by
        have : m1 = -(d : ℤ) := by dsimp only [d]; omega
        exact_mod_cast this
      rw [h2, hm1q]
      dsimp only [Q]
      push_cast
      ring
  have hQ_zpow_div3 : ∀ j : ℤ, ((Q : ℚ) * (2 : ℚ) ^ j) / 3 ∈ D := by
    intro j
    have hEq : ((Q : ℚ) * (2 : ℚ) ^ j) / 3 = (d : ℚ) * (2 : ℚ) ^ j := by
      push_cast [Q]; ring
    rw [hEq]
    exact mul_mem_D (nat_mem_D d) (zpow_two_mem_D j)
  have hQ_step_base : r.r oneX (addX oneX ((Q : ℚ) * (2 : ℚ) ^ (-e0)) (hQ_zpow_div3 (-e0))) := by
    rcases hu_abs with hpos | hneg
    · have hEq : addX oneX ((Q : ℚ) * (2 : ℚ) ^ (-e0)) (hQ_zpow_div3 (-e0)) = addX oneX u hu3_mem := by
        apply Subtype.ext; change 1 + (Q : ℚ) * (2 : ℚ) ^ (-e0) = 1 + u; linarith
      rw [hEq]
      exact hru
    · have hnegu : (-u) / 3 ∈ D := by
        have hEq : (-u) / 3 = -(u / 3) := by ring
        rw [hEq]
        exact neg_mem_D hu3_mem
      have hsh := htrans_rel hnegu hru
      have h1 : addX (addX oneX u hu3_mem) (-u) hnegu = oneX := by
        apply Subtype.ext; change (1 + u) + (-u) = 1; ring
      have h2 : addX oneX (-u) hnegu =
          addX oneX ((Q : ℚ) * (2 : ℚ) ^ (-e0)) (hQ_zpow_div3 (-e0)) := by
        apply Subtype.ext; change 1 + (-u) = 1 + (Q : ℚ) * (2 : ℚ) ^ (-e0); linarith
      rw [h1, h2] at hsh
      exact r.iseqv.symm hsh
  have h1_even : ∀ t : ℤ,
      r.r oneX (addX oneX ((Q : ℚ) * (2 : ℚ) ^ (-e0 - 2 * t)) (hQ_zpow_div3 _)) := by
    intro t
    have hC2t := hinv (genC ^ (2 * t)) oneX _ hQ_step_base
    rw [map_zpow, phi_genC] at hC2t
    have h4 : (1 - (4 : ℚ) ^ (-t)) / 3 ∈ D := one_sub_four_zpow_div_three_mem_D (-t)
    have hsh := htrans_rel h4 hC2t
    have hpow4 : (2 : ℚ) ^ (-(2 * t)) = (4 : ℚ) ^ (-t) := by
      have h1 : -(2 * t) = (2 : ℤ) * (-t) := by ring
      rw [h1, zpow_mul]
      norm_num
    have hL : addX ((C ^ (2 * t)) oneX) (1 - (4 : ℚ) ^ (-t)) h4 = oneX := by
      apply Subtype.ext
      rw [addX_val, C_zpow]
      change 1 * (2 : ℚ) ^ (-(2 * t)) + (1 - (4 : ℚ) ^ (-t)) = 1
      rw [hpow4]
      ring
    have hR : addX ((C ^ (2 * t)) (addX oneX ((Q : ℚ) * (2 : ℚ) ^ (-e0)) (hQ_zpow_div3 (-e0))))
        (1 - (4 : ℚ) ^ (-t)) h4 =
        addX oneX ((Q : ℚ) * (2 : ℚ) ^ (-e0 - 2 * t)) (hQ_zpow_div3 _) := by
      apply Subtype.ext
      rw [addX_val, C_zpow, addX_val, addX_val]
      change (1 + (Q : ℚ) * (2 : ℚ) ^ (-e0)) * (2 : ℚ) ^ (-(2 * t)) + (1 - (4 : ℚ) ^ (-t)) =
          1 + (Q : ℚ) * (2 : ℚ) ^ (-e0 - 2 * t)
      rw [add_mul, one_mul, hpow4, mul_assoc, ← hpow4,
        ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
      have hexp : -e0 + -(2 * t) = -e0 - 2 * t := by ring
      rw [hexp]
      ring
    rw [hL, hR] at hsh
    exact hsh
  have h1_all : ∀ j : ℤ, r.r oneX (addX oneX ((Q : ℚ) * (2 : ℚ) ^ j) (hQ_zpow_div3 j)) := by
    intro j
    by_cases hpar : (j + e0) % 2 = 0
    · set t : ℤ := -((j + e0) / 2)
      have hj : -e0 - 2 * t = j := by dsimp [t]; omega
      simpa [hj] using h1_even t
    · have hpar' : ((j - 1) + e0) % 2 = 0 := by omega
      set t : ℤ := -(((j - 1) + e0) / 2)
      have hj1 : -e0 - 2 * t = j - 1 := by dsimp [t]; omega
      have hstep : r.r oneX (addX oneX ((Q : ℚ) * (2 : ℚ) ^ (j - 1)) (hQ_zpow_div3 (j - 1))) := by
        simpa [hj1] using h1_even t
      have hstep2 := htrans_rel (hQ_zpow_div3 (j - 1)) hstep
      have hcomb : addX (addX oneX ((Q : ℚ) * (2 : ℚ) ^ (j - 1)) (hQ_zpow_div3 (j - 1)))
          ((Q : ℚ) * (2 : ℚ) ^ (j - 1)) (hQ_zpow_div3 (j - 1)) =
          addX oneX ((Q : ℚ) * (2 : ℚ) ^ j) (hQ_zpow_div3 j) := by
        apply Subtype.ext
        rw [addX_val, addX_val, addX_val]
        change (1 + (Q : ℚ) * (2 : ℚ) ^ (j - 1)) + (Q : ℚ) * (2 : ℚ) ^ (j - 1) =
            1 + (Q : ℚ) * (2 : ℚ) ^ j
        rw [zpow_sub_one₀ (by norm_num : (2 : ℚ) ≠ 0)]
        ring
      rw [hcomb] at hstep2
      exact r.iseqv.trans hstep hstep2
  have hX_step : ∀ (x : X) (j : ℤ),
      r.r x (addX x ((Q : ℚ) * (2 : ℚ) ^ j) (hQ_zpow_div3 j)) := by
    intro x j
    rcases X_mod_three_dichotomy x with h1 | h2
    · have hsh := htrans_rel h1 (h1_all j)
      have hL : addX oneX (x.1 - 1) h1 = x := by
        apply Subtype.ext; change 1 + (x.1 - 1) = x.1; ring
      have hR : addX (addX oneX ((Q : ℚ) * (2 : ℚ) ^ j) (hQ_zpow_div3 j)) (x.1 - 1) h1 =
          addX x ((Q : ℚ) * (2 : ℚ) ^ j) (hQ_zpow_div3 j) := by
        apply Subtype.ext
        change (1 + (Q : ℚ) * (2 : ℚ) ^ j) + (x.1 - 1) = x.1 + (Q : ℚ) * (2 : ℚ) ^ j
        ring
      rw [hL, hR] at hsh
      exact hsh
    · have hCinv := hinv genC⁻¹ oneX _ (h1_all (j - 1))
      rw [map_inv, phi_genC] at hCinv
      have hsh := htrans_rel h2 hCinv
      have hL : addX (C⁻¹ oneX) (x.1 - 2) h2 = x := by
        apply Subtype.ext; change 2 * (1 : ℚ) + (x.1 - 2) = x.1; ring
      have hR : addX (C⁻¹ (addX oneX ((Q : ℚ) * (2 : ℚ) ^ (j - 1)) (hQ_zpow_div3 (j - 1))))
          (x.1 - 2) h2 =
          addX x ((Q : ℚ) * (2 : ℚ) ^ j) (hQ_zpow_div3 j) := by
        apply Subtype.ext
        change 2 * (1 + (Q : ℚ) * (2 : ℚ) ^ (j - 1)) + (x.1 - 2) = x.1 + (Q : ℚ) * (2 : ℚ) ^ j
        rw [zpow_sub_one₀ (by norm_num : (2 : ℚ) ≠ 0)]
        ring
      rw [hL, hR] at hsh
      exact hsh
  have hQ_mul_div3 : ∀ (t : ℤ) (k : ℕ), ((Q : ℚ) * (t : ℚ) / (2 : ℚ) ^ k) / 3 ∈ D := by
    intro t k
    refine ⟨k, (d : ℤ) * t, ?_⟩
    push_cast [Q]
    ring
  have hX_nat_mul : ∀ (n : ℕ) (x : X) (k : ℕ),
      r.r x (addX x ((Q : ℚ) * ((n : ℤ) : ℚ) / (2 : ℚ) ^ k) (hQ_mul_div3 n k)) := by
    intro n
    induction n with
    | zero =>
      intro x k
      have hEq : addX x ((Q : ℚ) * (((0 : ℕ) : ℤ) : ℚ) / (2 : ℚ) ^ k) (hQ_mul_div3 0 k) = x := by
        apply Subtype.ext; simp [addX]
      rw [hEq]
    | succ n ih =>
      intro x k
      have h1 := ih x k
      have h2 := hX_step (addX x ((Q : ℚ) * ((n : ℤ) : ℚ) / (2 : ℚ) ^ k) (hQ_mul_div3 n k)) (-(k : ℤ))
      have hR : addX (addX x ((Q : ℚ) * ((n : ℤ) : ℚ) / (2 : ℚ) ^ k) (hQ_mul_div3 n k))
          ((Q : ℚ) * (2 : ℚ) ^ (-(k : ℤ))) (hQ_zpow_div3 (-(k : ℤ))) =
          addX x ((Q : ℚ) * (((n + 1 : ℕ) : ℤ) : ℚ) / (2 : ℚ) ^ k)
            (hQ_mul_div3 ((n + 1 : ℕ) : ℤ) k) := by
        apply Subtype.ext
        rw [addX_val, addX_val, addX_val, zpow_neg, zpow_natCast, ← div_eq_mul_inv]
        push_cast
        ring
      rw [hR] at h2
      exact r.iseqv.trans h1 h2
  have hX_int_mul : ∀ (t : ℤ) (x : X) (k : ℕ),
      r.r x (addX x ((Q : ℚ) * (t : ℚ) / (2 : ℚ) ^ k) (hQ_mul_div3 t k)) := by
    intro t x k
    cases t with
    | ofNat n =>
      simpa [Int.ofNat_eq_natCast] using hX_nat_mul n x k
    | negSucc n =>
      set y : X := addX x ((Q : ℚ) * (Int.negSucc n : ℚ) / (2 : ℚ) ^ k)
        (hQ_mul_div3 (Int.negSucc n) k)
      have h1 := hX_nat_mul (n + 1) y k
      have hL : addX y ((Q : ℚ) * (((n + 1 : ℕ) : ℤ) : ℚ) / (2 : ℚ) ^ k)
          (hQ_mul_div3 ((n + 1 : ℕ) : ℤ) k) = x := by
        apply Subtype.ext
        rw [addX_val]
        change (x.1 + (Q : ℚ) * (Int.negSucc n : ℚ) / (2 : ℚ) ^ k) +
            (Q : ℚ) * (((n + 1 : ℕ) : ℤ) : ℚ) / (2 : ℚ) ^ k = x.1
        rw [Int.cast_negSucc]
        push_cast
        ring
      rw [hL] at h1
      exact r.iseqv.symm h1
  -- Step 3: Every x ∈ X is equivalent to an integer residue in Fin Q
  let repMap : Fin Q → Quotient r := fun i =>
    if h : ((i.1 : ℚ) ∈ D ∧ (i.1 : ℚ) / 3 ∉ D) then ⟦⟨(i.1 : ℚ), h⟩⟧ else ⟦oneX⟧
  refine Finite.of_surjective repMap ?_
  intro q
  induction q using Quotient.ind with
  | _ x =>
    rcases x.2.1 with ⟨k, n, hq⟩
    have hcop : Nat.Coprime (2 ^ k) Q := by
      have h2Q : Nat.Coprime 2 Q := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hQ_odd
      exact h2Q.pow_left k
    have hbez : ((2 : ℤ) ^ k) * Nat.gcdA (2 ^ k) Q + (Q : ℤ) * Nat.gcdB (2 ^ k) Q = 1 := by
      have h1 := Nat.gcd_eq_gcd_ab (2 ^ k) Q
      rw [hcop.gcd_eq_one] at h1
      push_cast at h1 ⊢
      linarith
    set c : ℤ := Nat.gcdA (2 ^ k) Q
    set rem : ℤ := (n * c) % (Q : ℤ)
    have hrem_nn : 0 ≤ rem := Int.emod_nonneg _ (by omega)
    have hrem_lt : rem < (Q : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hdvdQ : (Q : ℤ) ∣ (n - rem * (2 : ℤ) ^ k) := by
      have hrem_eq : n * c = (Q : ℤ) * ((n * c) / (Q : ℤ)) + rem :=
        (Int.mul_ediv_add_emod (n * c) (Q : ℤ)).symm
      refine ⟨n * Nat.gcdB (2 ^ k) Q + ((n * c) / (Q : ℤ)) * (2 : ℤ) ^ k, ?_⟩
      have h1 : n * ((2 : ℤ) ^ k * c + (Q : ℤ) * Nat.gcdB (2 ^ k) Q) = n := by rw [hbez, mul_one]
      have h2 : (n * c) * (2 : ℤ) ^ k = ((Q : ℤ) * ((n * c) / (Q : ℤ)) + rem) * (2 : ℤ) ^ k :=
        congrArg (fun z => z * (2 : ℤ) ^ k) hrem_eq
      linarith
    rcases hdvdQ with ⟨t, ht⟩
    have hx_eq : x.1 = (rem : ℚ) + (Q : ℚ) * (t : ℚ) / (2 : ℚ) ^ k := by
      rw [hq]
      have htq : (n : ℚ) - (rem : ℚ) * (2 : ℚ) ^ k = (Q : ℚ) * (t : ℚ) := by exact_mod_cast ht
      have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
      field_simp
      linarith
    have hremX : (rem : ℚ) ∈ D ∧ (rem : ℚ) / 3 ∉ D := by
      have h1 : (rem : ℚ) = x.1 + (Q : ℚ) * (-t : ℚ) / (2 : ℚ) ^ k := by
        rw [hx_eq]; ring
      rw [h1]
      exact X_add_mem (hQ_mul_div3 (-t) k)
    let i : Fin Q := ⟨rem.toNat, by omega⟩
    have hi_val : (i.1 : ℚ) = (rem : ℚ) := by
      have : (rem.toNat : ℤ) = rem := Int.toNat_of_nonneg hrem_nn
      exact_mod_cast this
    have hiX : (i.1 : ℚ) ∈ D ∧ (i.1 : ℚ) / 3 ∉ D := hi_val ▸ hremX
    refine ⟨i, ?_⟩
    simp only [repMap, hiX]
    apply Quotient.sound
    have hstep := hX_int_mul t ⟨(i.1 : ℚ), hiX⟩ k
    have hEqX : addX ⟨(i.1 : ℚ), hiX⟩ ((Q : ℚ) * (t : ℚ) / (2 : ℚ) ^ k) (hQ_mul_div3 t k) = x := by
      apply Subtype.ext
      change (i.1 : ℚ) + (Q : ℚ) * (t : ℚ) / (2 : ℚ) ^ k = x.1
      rw [hi_val, hx_eq]
    rw [hEqX] at hstep
    exact hstep

noncomputable def M (s : ℕ → Bool) : Subgroup G where
  carrier := {g : G | phi s g oneX = oneX}
  mul_mem' {g1 g2} h1 h2 := by
    change phi s (g1 * g2) oneX = oneX
    rw [map_mul]
    change phi s g1 (phi s g2 oneX) = oneX
    rw [h2, h1]
  one_mem' := by
    change phi s 1 oneX = oneX
    simp
  inv_mem' {g} hg := by
    change phi s g⁻¹ oneX = oneX
    rw [map_inv]
    exact (Equiv.symm_apply_eq (phi s g)).mpr hg.symm

lemma mem_M_iff (s : ℕ → Bool) (g : G) : g ∈ M s ↔ phi s g oneX = oneX := Iff.rfl

lemma M_ne_top (s : ℕ → Bool) : M s ≠ ⊤ := by
  intro htop
  have hmem : genA ∈ M s := htop ▸ Subgroup.mem_top genA
  rw [mem_M_iff, phi_genA] at hmem
  have hval : (A oneX).1 = oneX.1 := congrArg Subtype.val hmem
  change (1 : ℚ) + 3 = 1 at hval
  norm_num at hval

lemma M_maximal (s : ℕ → Bool) (H : Subgroup G) (hle : M s ≤ H) (hne : M s ≠ H) : H = ⊤ := by
  let relH : X → X → Prop := fun x y =>
    ∃ (g : G) (h1 h2 : G), h1 ∈ H ∧ h2 ∈ H ∧
      x = phi s (g * h1) oneX ∧ y = phi s (g * h2) oneX
  have h_equiv : Equivalence relH := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      rcases K_transitive s x with ⟨w, _, hw⟩
      refine ⟨w⁻¹, 1, 1, H.one_mem, H.one_mem, ?_, ?_⟩ <;>
      · rw [mul_one, map_inv]
        exact ((Equiv.symm_apply_eq (phi s w)).mpr hw.symm).symm
    · rintro x y ⟨g, h1, h2, hh1, hh2, hx, hy⟩
      exact ⟨g, h2, h1, hh2, hh1, hy, hx⟩
    · rintro x y z ⟨g1, h1, h2, hh1, hh2, hx, hy1⟩ ⟨g2, h3, h4, hh3, hh4, hy2, hz⟩
      have hstab : (g1 * h2)⁻¹ * (g2 * h3) ∈ M s := by
        rw [mem_M_iff, map_mul, map_inv]
        change (phi s (g1 * h2))⁻¹ (phi s (g2 * h3) oneX) = oneX
        rw [← hy2, hy1]
        simp
      have hstabH : (g1 * h2)⁻¹ * (g2 * h3) ∈ H := hle hstab
      have hprodH : h2 * ((g1 * h2)⁻¹ * (g2 * h3)) * h3⁻¹ * h4 ∈ H :=
        H.mul_mem (H.mul_mem (H.mul_mem hh2 hstabH) (H.inv_mem hh3)) hh4
      refine ⟨g1, h1, h2 * ((g1 * h2)⁻¹ * (g2 * h3)) * h3⁻¹ * h4, hh1, hprodH, hx, ?_⟩
      rw [hz]
      congr 1
      group
  let r : Setoid X := ⟨relH, h_equiv⟩
  have hinv : ∀ g x y, r.r x y → r.r (phi s g x) (phi s g y) := by
    rintro g x y ⟨g0, h1, h2, hh1, hh2, rfl, rfl⟩
    refine ⟨g * g0, h1, h2, hh1, hh2, ?_, ?_⟩
    · simp only [mul_assoc, map_mul, Equiv.Perm.coe_mul, Function.comp_apply]
    · simp only [mul_assoc, map_mul, Equiv.Perm.coe_mul, Function.comp_apply]
  have hnt : ∃ y : X, y ≠ oneX ∧ r.r oneX y := by
    have hex : ∃ h ∈ H, h ∉ M s := by
      by_contra hall
      apply hne
      apply le_antisymm hle
      intro h hh
      by_contra hnm
      exact hall ⟨h, hh, hnm⟩
    rcases hex with ⟨h, hhH, hhM⟩
    refine ⟨phi s h oneX, hhM, 1, 1, h, H.one_mem, hhH, by simp, by simp⟩
  have : Finite (Quotient r) := quotient_finite_of_nontrivial_congr s r hinv hnt
  let qAction : G → Equiv.Perm (Quotient r) := fun g =>
    { toFun := Quotient.map (phi s g) (fun x y h => hinv g x y h)
      invFun := Quotient.map (phi s g⁻¹) (fun x y h => hinv g⁻¹ x y h)
      left_inv := fun q => Quotient.inductionOn q (fun x => by
        change ⟦phi s g⁻¹ (phi s g x)⟧ = ⟦x⟧
        rw [map_inv]; simp)
      right_inv := fun q => Quotient.inductionOn q (fun x => by
        change ⟦phi s g (phi s g⁻¹ x)⟧ = ⟦x⟧
        rw [map_inv]; simp) }
  let ψ : G →* Equiv.Perm (Quotient r) :=
    { toFun := qAction
      map_one' := by
        ext q
        induction q using Quotient.ind with
        | _ x => change ⟦phi s 1 x⟧ = ⟦x⟧; simp
      map_mul' := fun g1 g2 => by
        ext q
        induction q using Quotient.ind with
        | _ x => change ⟦phi s (g1 * g2) x⟧ = ⟦phi s g1 (phi s g2 x)⟧; rw [map_mul]; rfl }
  have hrel_G : (genB⁻¹ * genA * genB)⁻¹ * genA * (genB⁻¹ * genA * genB) = genA * genA := by
    let qm : FreeGroup (Fin 2) →* G :=
      QuotientGroup.mk' (Subgroup.normalClosure ({rel} : Set (FreeGroup (Fin 2))))
    have h1 : qm rel = 1 :=
      (QuotientGroup.eq_one_iff rel).mpr (Subgroup.subset_normalClosure (Set.mem_singleton rel))
    have hqA : qm (FreeGroup.of 0) = genA := rfl
    have hqB : qm (FreeGroup.of 1) = genB := rfl
    have h2 : genA⁻¹ * (genA⁻¹ * genC⁻¹ * genA * genC) = (1 : G) := by
      simpa only [rel, genC, map_mul, map_inv, hqA, hqB] using h1
    have h3 : genA⁻¹ * genC⁻¹ * genA * genC = genA := by
      calc genA⁻¹ * genC⁻¹ * genA * genC
          = genA * (genA⁻¹ * (genA⁻¹ * genC⁻¹ * genA * genC)) := by group
        _ = genA * 1 := by rw [h2]
        _ = genA := mul_one _
    calc genC⁻¹ * genA * genC
        = genA * (genA⁻¹ * genC⁻¹ * genA * genC) := by group
      _ = genA * genA := by rw [h3]
  have hrel_ψ : ((ψ genB)⁻¹ * ψ genA * ψ genB)⁻¹ * ψ genA * ((ψ genB)⁻¹ * ψ genA * ψ genB) =
      ψ genA * ψ genA := by
    have h1 := congrArg ψ hrel_G
    simpa [map_mul, map_inv] using h1
  have hψA : ψ genA = 1 := baumslag_finite (ψ genA) (ψ genB) hrel_ψ
  have hψC : ψ genC = 1 := by
    simp [genC, map_mul, map_inv, hψA]
  have hψK : ∀ w ∈ K, ψ w = 1 := by
    intro w hw
    refine Subgroup.closure_induction (p := fun w _ => ψ w = 1) ?_ ?_ ?_ ?_ hw
    · intro x hx
      rcases hx with rfl | rfl
      · exact hψA
      · exact hψC
    · exact map_one ψ
    · intro x y _ _ hx hy; rw [map_mul, hx, hy, mul_one]
    · intro x _ hx; rw [map_inv, hx, inv_one]
  rw [eq_top_iff]
  intro g _
  rcases K_transitive s (phi s g oneX) with ⟨w, hwK, hwx⟩
  have hqeq : (⟦phi s g oneX⟧ : Quotient r) = ⟦oneX⟧ := by
    have h1 : ψ w ⟦phi s g oneX⟧ = ⟦oneX⟧ := by
      change ⟦phi s w (phi s g oneX)⟧ = ⟦oneX⟧
      rw [hwx]
    rw [hψK w hwK] at h1
    simpa using h1
  have hrel_gx : r.r (phi s g oneX) oneX := Quotient.exact hqeq
  rcases hrel_gx with ⟨g0, h1, h2, hh1, hh2, hgx, h1x⟩
  have hg0h2 : g0 * h2 ∈ M s := by
    rw [mem_M_iff]
    exact h1x.symm
  have hg0H : g0 ∈ H := by
    have hmem : g0 * h2 ∈ H := hle hg0h2
    have : g0 = (g0 * h2) * h2⁻¹ := by group
    rw [this]
    exact H.mul_mem hmem (H.inv_mem hh2)
  have hdiffM : (g0 * h1)⁻¹ * g ∈ M s := by
    rw [mem_M_iff, map_mul, map_inv]
    change (phi s (g0 * h1))⁻¹ (phi s g oneX) = oneX
    rw [hgx]
    simp
  have hEq : g = (g0 * h1) * ((g0 * h1)⁻¹ * g) := by group
  rw [hEq]
  exact H.mul_mem (H.mul_mem hg0H hh1) (hle hdiffM)

/-! ### Section 5: Pairwise distinctness of M_s and Cantor contradiction -/

lemma M_injective : Function.Injective M := by
  intro s t hst
  funext n
  by_contra hne
  have hsig_ne : sigmaShift s (icSeq n) ≠ sigmaShift t (icSeq n) := by
    rw [sigmaShift_icSeq, sigmaShift_icSeq]
    cases hs : s n <;> cases ht : t n <;> simp_all
  let targetS : X := eA (piEquiv (icSeq n), sigmaShift s (icSeq n))
  let targetT : X := eA (piEquiv (icSeq n), sigmaShift t (icSeq n))
  have htarget_ne : targetT ≠ targetS := by
    intro heq
    have hpair := eA.injective heq
    exact hsig_ne (congrArg Prod.snd hpair).symm
  rcases K_transitive s targetS with ⟨u, huK, hu_eq⟩
  let w : G := u * genB * genA ^ (2 * n)
  have ha2n : phi s (genA ^ (2 * n)) oneX = eC (icSeq n, 0) := by
    apply Subtype.ext
    rw [map_pow, phi_genA, A_pow_nat, eC_apply]
    change (1 : ℚ) + 3 * ((2 * n : ℕ) : ℚ) = ((6 * (n : ℤ) + 1 : ℤ) : ℚ) * (2 : ℚ) ^ (0 : ℤ)
    push_cast
    ring
  have ha2n_t : phi t (genA ^ (2 * n)) oneX = eC (icSeq n, 0) := by
    apply Subtype.ext
    rw [map_pow, phi_genA, A_pow_nat, eC_apply]
    change (1 : ℚ) + 3 * ((2 * n : ℕ) : ℚ) = ((6 * (n : ℤ) + 1 : ℤ) : ℚ) * (2 : ℚ) ^ (0 : ℤ)
    push_cast
    ring
  have hw_in_Ms : w ∈ M s := by
    rw [mem_M_iff]
    dsimp only [w]
    rw [map_mul, map_mul]
    change phi s u (phi s genB (phi s (genA ^ (2 * n)) oneX)) = oneX
    rw [ha2n, phi_genB, B_eC, sub_zero]
    exact hu_eq
  have hw_not_Mt : w ∉ M t := by
    rw [mem_M_iff]
    dsimp only [w]
    rw [map_mul, map_mul]
    change phi t u (phi t genB (phi t (genA ^ (2 * n)) oneX)) ≠ oneX
    rw [ha2n_t, phi_genB, B_eC, sub_zero, phi_eq_on_K (t := s) huK, ← hu_eq]
    intro heq
    exact htarget_ne ((phi s u).injective heq)
  rw [hst] at hw_in_Ms
  exact hw_not_Mt hw_in_Ms

lemma not_injective_bool_seq_nat (f : (ℕ → Bool) → ℕ) (hf : Function.Injective f) : False := by
  classical
  let diag : ℕ → Bool := fun n =>
    if h : ∃ s : ℕ → Bool, f s = n then !(Classical.choose h n) else false
  let n0 : ℕ := f diag
  have hex : ∃ s : ℕ → Bool, f s = n0 := ⟨diag, rfl⟩
  have hch : Classical.choose hex = diag := hf (Classical.choose_spec hex)
  have hval : diag n0 = !(diag n0) := by
    change (if h : ∃ s : ℕ → Bool, f s = n0 then !(Classical.choose h n0) else false) = !(diag n0)
    rw [dif_pos hex, hch]
  cases hd : diag n0 <;> simp [hd] at hval

end OMA.P_mo_428267

open OMA.P_mo_428267 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_428267.main) := by
  rintro ⟨Xseq, hproper, hdom⟩
  have hex : ∀ s : ℕ → Bool, ∃ i : ℕ, M s ≤ Xseq i := fun s => hdom (M s) (M_ne_top s)
  let f : (ℕ → Bool) → ℕ := fun s => Classical.choose (hex s)
  have hf_eq : ∀ s : ℕ → Bool, M s = Xseq (f s) := by
    intro s
    have hle : M s ≤ Xseq (f s) := Classical.choose_spec (hex s)
    by_contra hne
    exact hproper (f s) (M_maximal s (Xseq (f s)) hle hne)
  have hf_inj : Function.Injective f := by
    intro s t hst
    apply M_injective
    rw [hf_eq s, hf_eq t, hst]
  exact not_injective_bool_seq_nat f hf_inj
