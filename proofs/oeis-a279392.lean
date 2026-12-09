import OMAStatements.S_oeis_a279392
import Mathlib

/-!
Proof of A279392:

For a prime `p ≡ 1 (mod 4)` written as `p = A^2 + B^2` with `A` odd, `B` even, and
`A + B ≡ 1 (mod 4)`, we prove that the `p`-defect `d(p) = p - N(p)` of
`y^2 ≡ x^3 + 4x (mod p)` equals `2 * A > 0`, using the quartic-quadratic Jacobi sum
`J = ∑ t : ZMod p, χ(t) * χ₂(1 - t)` in `GaussianInt`.
-/

namespace A279392Proof

/-- The quadratic character on `ZMod p` taking values in `{-1, 0, 1}`. -/
def chi2 (p : ℕ) [Fact p.Prime] (a : ZMod p) : ℤ :=
  legendreSym p (a.val : ℤ)

/-- Fix `ip : ZMod p` with `ip^2 = -1`. Then `chi4 p ip` is a quartic character on `ZMod p`
taking values in `{0, 1, i, -1, -i} ⊂ GaussianInt`. -/
def chi4 (p : ℕ) (ip : ZMod p) (a : ZMod p) : GaussianInt :=
  if a = 0 then 0
  else if a ^ ((p - 1) / 4) = 1 then 1
  else if a ^ ((p - 1) / 4) = ip then ⟨0, 1⟩
  else if a ^ ((p - 1) / 4) = -1 then -1
  else ⟨0, -1⟩

/-- Ring-compatible projection `ℤ[i] → ZMod p` sending `i ↦ ip`. -/
def phi (p : ℕ) (ip : ZMod p) (z : GaussianInt) : ZMod p :=
  (z.re : ZMod p) + (z.im : ZMod p) * ip

lemma phi_zero (p : ℕ) (ip : ZMod p) : phi p ip 0 = 0 := by
  simp [phi]

lemma phi_one (p : ℕ) (ip : ZMod p) : phi p ip 1 = 1 := by
  simp [phi]

lemma phi_neg_one (p : ℕ) (ip : ZMod p) : phi p ip (-1) = -1 := by
  simp [phi]

lemma phi_i (p : ℕ) (ip : ZMod p) : phi p ip ⟨0, 1⟩ = ip := by
  simp [phi]

lemma phi_neg_i (p : ℕ) (ip : ZMod p) : phi p ip ⟨0, -1⟩ = -ip := by
  simp [phi]

lemma phi_mul (p : ℕ) (ip : ZMod p) (hip : ip ^ 2 = -1) (z w : GaussianInt) :
    phi p ip (z * w) = phi p ip z * phi p ip w := by
  simp only [phi, Zsqrtd.re_mul, Zsqrtd.im_mul]
  push_cast
  linear_combination -(z.im * w.im : ZMod p) * hip

lemma gi_re_add (z w : GaussianInt) : (z + w).re = z.re + w.re := rfl
lemma gi_im_add (z w : GaussianInt) : (z + w).im = z.im + w.im := rfl
lemma gi_re_star (z : GaussianInt) : (star z).re = z.re := rfl
lemma gi_im_star (z : GaussianInt) : (star z).im = -z.im := rfl
lemma gi_re_one : (1 : GaussianInt).re = 1 := rfl
lemma gi_im_one : (1 : GaussianInt).im = 0 := rfl
lemma gi_re_intCast (m : ℤ) : (m : GaussianInt).re = m := by simp
lemma gi_im_intCast (m : ℤ) : (m : GaussianInt).im = 0 := by simp

lemma gi_re_sum {α : Type*} (s : Finset α) (f : α → GaussianInt) :
    (∑ a ∈ s, f a).re = ∑ a ∈ s, (f a).re := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

lemma gi_im_sum {α : Type*} (s : Finset α) (f : α → GaussianInt) :
    (∑ a ∈ s, f a).im = ∑ a ∈ s, (f a).im := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, ih]

lemma gi_add_star (z : GaussianInt) : z + star z = ((2 * z.re : ℤ) : GaussianInt) := by
  apply Zsqrtd.ext
  · rw [gi_re_add, gi_re_star, gi_re_intCast]; ring
  · rw [gi_im_add, gi_im_star, gi_im_intCast]; ring

lemma gi_mul_star (z : GaussianInt) :
    z * star z = ((z.re ^ 2 + z.im ^ 2 : ℤ) : GaussianInt) := by
  apply Zsqrtd.ext
  · rw [Zsqrtd.re_mul, gi_re_star, gi_im_star, gi_re_intCast]; ring
  · rw [Zsqrtd.im_mul, gi_re_star, gi_im_star, gi_im_intCast]; ring

/-- The four fourth roots of unity in `GaussianInt`. -/
def U4 : Finset GaussianInt :=
  {1, ⟨0, 1⟩, -1, ⟨0, -1⟩}

lemma U4_mul_closed {z w : GaussianInt} (hz : z ∈ U4) (hw : w ∈ U4) : z * w ∈ U4 := by
  have h1 : ∀ a b : GaussianInt,
      a * b = ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩ :=
    fun a b => Zsqrtd.ext (by simp [Zsqrtd.re_mul]; ring) (by simp [Zsqrtd.im_mul])
  have hgi_one : ({ re := 1, im := 0 } : GaussianInt) = 1 := Zsqrtd.ext rfl rfl
  have hgi_neg : ({ re := -1, im := 0 } : GaussianInt) = -1 := Zsqrtd.ext rfl (by simp)
  simp only [U4, Finset.mem_insert, Finset.mem_singleton] at hz hw ⊢
  rcases hz with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
    rw [h1] <;> simp [hgi_one, hgi_neg]

lemma U4_neg_mem {z : GaussianInt} (hz : z ∈ U4) : -z ∈ U4 := by
  simp only [U4, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  rcases hz with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Zsqrtd.ext (by simp) (by simp))))
  · exact Or.inl (by simp)
  · exact Or.inr (Or.inl (Zsqrtd.ext (by simp) (by simp)))

lemma U4_star_mul {z : GaussianInt} (hz : z ∈ U4) : z * star z = 1 := by
  simp only [U4, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    apply Zsqrtd.ext <;> simp [Zsqrtd.re_mul, Zsqrtd.im_mul]

lemma U4_star_eq_cube {z : GaussianInt} (hz : z ∈ U4) : star z = z ^ 3 := by
  simp only [U4, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;>
    apply Zsqrtd.ext <;> simp [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]

lemma U4_re_add_im_odd {z : GaussianInt} (hz : z ∈ U4) : (z.re + z.im) % 2 = 1 := by
  simp only [U4, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl <;> decide

lemma U4_ne_zero {z : GaussianInt} (hz : z ∈ U4) : z ≠ 0 := by
  simp only [U4, Finset.mem_insert, Finset.mem_singleton] at hz
  intro h
  rcases hz with rfl | rfl | rfl | rfl <;>
    have hre := congrArg Zsqrtd.re h <;> have him := congrArg Zsqrtd.im h <;>
    simp_all

lemma ip_distinct (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (ip : ZMod p) (hip : ip ^ 2 = -1) :
    (1 : ZMod p) ≠ -1 ∧ ip ≠ 1 ∧ ip ≠ -1 ∧ ip ≠ -ip := by
  have hp5 : 5 ≤ p := by
    have := Fact.out (p := p.Prime).two_le
    omega
  have two_ne_zero : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  have one_ne_neg_one : (1 : ZMod p) ≠ -1 := by
    intro h
    apply two_ne_zero
    linear_combination h
  have ip_ne_one : ip ≠ 1 := by
    intro h
    apply one_ne_neg_one
    linear_combination hip - (ip + 1) * h
  have ip_ne_neg_one : ip ≠ -1 := by
    intro h
    apply one_ne_neg_one
    linear_combination hip - (ip - 1) * h
  have ip_ne_neg_ip : ip ≠ -ip := by
    intro h
    have h2 : (2 : ZMod p) * ip = 0 := by linear_combination h
    have h4 : ((4 : ℕ) : ZMod p) = 0 := by
      calc ((4 : ℕ) : ZMod p) = 4 := by push_cast; rfl
        _ = -(2 * ip) ^ 2 + 4 * (ip ^ 2 + 1) := by ring
        _ = -(0 : ZMod p) ^ 2 + 4 * (-1 + 1) := by rw [h2, hip]
        _ = 0 := by ring
    have hd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp h4
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  exact ⟨one_ne_neg_one, ip_ne_one, ip_ne_neg_one, ip_ne_neg_ip⟩

lemma phi_injOn_U4 (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (ip : ZMod p) (hip : ip ^ 2 = -1) :
    Set.InjOn (phi p ip) (U4 : Set GaussianInt) := by
  rcases ip_distinct p hp4 ip hip with ⟨h1, h2, h3, h4⟩
  intro z hz w hw hzw
  simp only [Finset.mem_coe, U4, Finset.mem_insert, Finset.mem_singleton] at hz hw
  rcases hz with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
    simp only [phi_one, phi_neg_one, phi_i, phi_neg_i] at hzw
  all_goals first
    | rfl
    | exact absurd hzw h1
    | exact absurd hzw.symm h1
    | exact absurd hzw h2.symm
    | exact absurd hzw h2
    | exact absurd hzw h3.symm
    | exact absurd hzw h3
    | exact absurd hzw h4
    | exact absurd hzw.symm h4
    | exact absurd (by linear_combination -hzw : ip = -1) h3
    | exact absurd (by linear_combination hzw : ip = -1) h3
    | exact absurd (by linear_combination hzw : ip = 1) h2
    | exact absurd (by linear_combination -hzw : ip = 1) h2

lemma pow_q_cases (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (ip : ZMod p) (hip : ip ^ 2 = -1)
    {a : ZMod p} (ha : a ≠ 0) :
    a ^ ((p - 1) / 4) = 1 ∨ a ^ ((p - 1) / 4) = ip ∨
    a ^ ((p - 1) / 4) = -1 ∨ a ^ ((p - 1) / 4) = -ip := by
  set z := a ^ ((p - 1) / 4)
  have h4q : 4 * ((p - 1) / 4) = p - 1 := by omega
  have hz4 : z ^ 4 = 1 := by
    rw [← pow_mul, mul_comm, h4q]
    exact ZMod.pow_card_sub_one_eq_one ha
  have hfac : (z ^ 2 - 1) * (z ^ 2 + 1) = 0 := by linear_combination hz4
  rcases mul_eq_zero.mp hfac with h1 | h2
  · have h1' : (z - 1) * (z + 1) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp h1' with h | h
    · left; linear_combination h
    · right; right; left; linear_combination h
  · have h2' : (z - ip) * (z + ip) = 0 := by linear_combination h2 - hip
    rcases mul_eq_zero.mp h2' with h | h
    · right; left; linear_combination h
    · right; right; right; linear_combination h

lemma chi4_zero (p : ℕ) (ip : ZMod p) : chi4 p ip 0 = 0 := by
  simp [chi4]

lemma chi4_one (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (ip : ZMod p) : chi4 p ip 1 = 1 := by
  have hp5 : 5 ≤ p := by
    have := Fact.out (p := p.Prime).two_le
    omega
  have h1 : (1 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp (by push_cast; exact h)
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  simp [chi4, h1]

lemma chi4_mem_U4 (p : ℕ) (ip : ZMod p) {a : ZMod p} (ha : a ≠ 0) :
    chi4 p ip a ∈ U4 := by
  unfold chi4
  rw [if_neg ha]
  split_ifs <;> simp [U4]

lemma phi_chi4 (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (ip : ZMod p) (hip : ip ^ 2 = -1)
    {a : ZMod p} (ha : a ≠ 0) : phi p ip (chi4 p ip a) = a ^ ((p - 1) / 4) := by
  rcases ip_distinct p hp4 ip hip with ⟨h1, h2, h3, h4⟩
  rcases pow_q_cases p hp4 ip hip ha with h | h | h | h
  · simp [chi4, ha, h, phi_one]
  · simp [chi4, ha, h, h2, phi_i]
  · simp [chi4, ha, h, h1.symm, h3.symm, phi_neg_one]
  · have hn1 : -ip ≠ (1 : ZMod p) := fun e => h3 (by linear_combination -e)
    have hn2 : -ip ≠ ip := fun e => h4 e.symm
    have hn3 : -ip ≠ (-1 : ZMod p) := fun e => h2 (by linear_combination -e)
    simp [chi4, ha, h, hn1, hn2, hn3, phi_neg_i]

lemma chi4_mul (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (ip : ZMod p) (hip : ip ^ 2 = -1)
    (a b : ZMod p) : chi4 p ip (a * b) = chi4 p ip a * chi4 p ip b := by
  by_cases ha : a = 0
  · subst ha; simp [chi4_zero]
  by_cases hb : b = 0
  · subst hb; simp [chi4_zero]
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  apply phi_injOn_U4 p hp4 ip hip
  · exact chi4_mem_U4 p ip hab
  · exact U4_mul_closed (chi4_mem_U4 p ip ha) (chi4_mem_U4 p ip hb)
  · rw [phi_chi4 p hp4 ip hip hab, phi_mul p ip hip,
      phi_chi4 p hp4 ip hip ha, phi_chi4 p hp4 ip hip hb, mul_pow]

lemma chi4_inv (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (ip : ZMod p) (hip : ip ^ 2 = -1)
    (a : ZMod p) : chi4 p ip a⁻¹ = star (chi4 p ip a) := by
  by_cases ha : a = 0
  · subst ha; simp [chi4_zero]
  have hmul : chi4 p ip a⁻¹ * chi4 p ip a = 1 := by
    rw [← chi4_mul p hp4 ip hip, inv_mul_cancel₀ ha, chi4_one p hp4 ip]
  have hstar : star (chi4 p ip a) * chi4 p ip a = 1 := by
    rw [mul_comm]
    exact U4_star_mul (chi4_mem_U4 p ip ha)
  have hne : chi4 p ip a ≠ 0 := U4_ne_zero (chi4_mem_U4 p ip ha)
  exact mul_right_cancel₀ hne (hmul.trans hstar.symm)

lemma legendreSym_eq_of_cast_eq (p : ℕ) [Fact p.Prime] {a b : ℤ}
    (hab : (a : ZMod p) = (b : ZMod p)) : legendreSym p a = legendreSym p b := by
  by_cases ha : (a : ZMod p) = 0
  · have hb : (b : ZMod p) = 0 := hab.symm.trans ha
    rw [(legendreSym.eq_zero_iff p a).mpr ha, (legendreSym.eq_zero_iff p b).mpr hb]
  · have hb : (b : ZMod p) ≠ 0 := fun h => ha (hab.trans h)
    by_cases hsq : IsSquare (a : ZMod p)
    · have hsqb : IsSquare (b : ZMod p) := hab ▸ hsq
      rw [(legendreSym.eq_one_iff p ha).mpr hsq, (legendreSym.eq_one_iff p hb).mpr hsqb]
    · have hnsqb : ¬IsSquare (b : ZMod p) := hab ▸ hsq
      rw [(legendreSym.eq_neg_one_iff p).mpr hsq, (legendreSym.eq_neg_one_iff p).mpr hnsqb]

lemma chi2_intCast (p : ℕ) [Fact p.Prime] (a : ℤ) :
    chi2 p (a : ZMod p) = legendreSym p a := by
  apply legendreSym_eq_of_cast_eq p
  push_cast
  simp

lemma chi2_zero (p : ℕ) [Fact p.Prime] : chi2 p 0 = 0 := by
  unfold chi2
  simp [legendreSym.at_zero]

lemma chi2_one (p : ℕ) [Fact p.Prime] : chi2 p 1 = 1 := by
  rw [← Int.cast_one, chi2_intCast]
  have h1 : ((1 : ℤ) : ZMod p) ≠ 0 := by
    simp
  exact (legendreSym.eq_one_iff p h1).mpr ⟨1, by simp⟩

lemma chi2_mul (p : ℕ) [Fact p.Prime] (a b : ZMod p) :
    chi2 p (a * b) = chi2 p a * chi2 p b := by
  have hcast : (((a.val : ℤ) * (b.val : ℤ) : ℤ) : ZMod p) = a * b := by
    push_cast
    simp
  rw [← hcast, chi2_intCast, legendreSym.mul]
  rfl

lemma chi2_mem (p : ℕ) [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    chi2 p a = 1 ∨ chi2 p a = -1 := by
  have ha' : ((a.val : ℤ) : ZMod p) ≠ 0 := by simpa using ha
  by_cases hsq : IsSquare a
  · left
    exact (legendreSym.eq_one_iff p ha').mpr (by simpa using hsq)
  · right
    exact (legendreSym.eq_neg_one_iff p).mpr (by simpa using hsq)

lemma chi2_sq_eq_one (p : ℕ) [Fact p.Prime] {a : ZMod p} (ha : a ≠ 0) :
    chi2 p a ^ 2 = 1 := by
  rcases chi2_mem p ha with h | h <;> rw [h] <;> norm_num

lemma chi2_inv (p : ℕ) [Fact p.Prime] (a : ZMod p) : chi2 p a⁻¹ = chi2 p a := by
  by_cases ha : a = 0
  · subst ha; simp
  have hm : chi2 p a⁻¹ * chi2 p a = 1 := by
    rw [← chi2_mul, inv_mul_cancel₀ ha, chi2_one]
  rcases chi2_mem p ha with h | h <;> rw [h] at hm ⊢ <;> omega

lemma chi2_neg_one (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) : chi2 p (-1) = 1 := by
  have hp5 : 5 ≤ p := by
    have := Fact.out (p := p.Prime).two_le
    omega
  have hn1_cast : ((-1 : ℤ) : ZMod p) = -1 := by push_cast; rfl
  rw [← hn1_cast, chi2_intCast]
  have hn1 : ((-1 : ℤ) : ZMod p) ≠ 0 := by
    rw [hn1_cast]
    exact neg_ne_zero.mpr one_ne_zero
  apply (legendreSym.eq_one_iff p hn1).mpr
  have hsq : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  simpa using hsq

lemma chi4_sq_eq_chi2 (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (ip : ZMod p) (hip : ip ^ 2 = -1)
    (a : ZMod p) : (chi4 p ip a) ^ 2 = (chi2 p a : GaussianInt) := by
  by_cases ha : a = 0
  · subst ha; simp [chi4_zero, chi2_zero]
  have hU1 : (chi4 p ip a) ^ 2 ∈ U4 :=
    pow_two (chi4 p ip a) ▸ U4_mul_closed (chi4_mem_U4 p ip ha) (chi4_mem_U4 p ip ha)
  have hU2 : (chi2 p a : GaussianInt) ∈ U4 := by
    rcases chi2_mem p ha with h | h <;> rw [h] <;> simp [U4]
  apply phi_injOn_U4 p hp4 ip hip hU1 hU2
  rw [pow_two, phi_mul p ip hip, phi_chi4 p hp4 ip hip ha, ← pow_two]
  have hpow : phi p ip (chi2 p a : GaussianInt) = (chi2 p a : ZMod p) := by
    simp [phi]
  rw [hpow]
  have h2q : p / 2 = 2 * ((p - 1) / 4) := by omega
  have heq : (chi2 p a : ZMod p) = ((a.val : ℤ) : ZMod p) ^ (p / 2) :=
    legendreSym.eq_pow p (a.val : ℤ)
  rw [heq]
  simp only [ZMod.natCast_zmod_val, Int.cast_natCast, h2q, mul_comm 2 _, pow_mul]

lemma chi2_two (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    chi2 p 2 = if (p - 1) / 4 % 2 = 0 then 1 else -1 := by
  have hp2 : p ≠ 2 := by omega
  have h2 : ((2 : ℤ) : ZMod p) = 2 := by push_cast; rfl
  rw [← h2, chi2_intCast, legendreSym.at_two hp2]
  have h8z : (8 : ZMod 8) = 0 := by decide
  have h8 : p % 8 = 1 ∨ p % 8 = 5 := by omega
  rcases h8 with h1 | h5
  · have hq : (p - 1) / 4 % 2 = 0 := by omega
    have hZ : (p : ZMod 8) = 1 := by
      rw [show p = 8 * (p / 8) + 1 by omega]
      push_cast; simp [h8z]
    rw [if_pos hq, hZ]
    decide
  · have hq : (p - 1) / 4 % 2 = 1 := by omega
    have hZ : (p : ZMod 8) = 5 := by
      rw [show p = 8 * (p / 8) + 5 by omega]
      push_cast; simp [h8z]
    rw [if_neg (by omega), hZ]
    decide

lemma chi4_neg_one_eq_chi2_two (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (ip : ZMod p)
    (hip : ip ^ 2 = -1) : chi4 p ip (-1) = (chi2 p 2 : GaussianInt) := by
  rcases ip_distinct p hp4 ip hip with ⟨h1, _, h3, _⟩
  have hn1 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  rw [chi2_two p hp4]
  by_cases hq : (p - 1) / 4 % 2 = 0
  · have hpow : (-1 : ZMod p) ^ ((p - 1) / 4) = 1 := by
      rw [show (p - 1) / 4 = 2 * ((p - 1) / 8) by omega, pow_mul]
      simp
    simp [chi4, hn1, hpow, hq]
  · have hpow : (-1 : ZMod p) ^ ((p - 1) / 4) = -1 := by
      rw [show (p - 1) / 4 = 2 * ((p - 1) / 8) + 1 by omega, pow_succ, pow_mul]
      simp
    have hne1 : (-1 : ZMod p) ≠ 1 := h1.symm
    have hneip : (-1 : ZMod p) ≠ ip := h3.symm
    simp [chi4, hn1, hpow, hne1, hneip, hq]

lemma card_sq_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (c : ZMod p) :
    ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = c)).card : ℤ) = 1 + chi2 p c := by
  by_cases hc : c = 0
  · subst hc
    have hf : Finset.univ.filter (fun y : ZMod p => y ^ 2 = 0) = {0} := by
      ext y
      simp
    rw [hf, Finset.card_singleton, chi2_zero]
    norm_num
  · by_cases hsq : IsSquare c
    · rcases hsq with ⟨r, rfl⟩
      have hr : r ≠ 0 := by
        intro h
        subst h
        exact hc (by simp)
      have h2ne : (2 : ZMod p) ≠ 0 := by
        intro h
        have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
        have hle := Nat.le_of_dvd (by omega) hd
        have hp2' := Fact.out (p := p.Prime).two_le
        omega
      have hrneg : r ≠ -r := by
        intro h
        apply h2ne
        have : 2 * r = 0 := by linear_combination h
        exact (mul_eq_zero.mp this).resolve_right hr
      have hf : Finset.univ.filter (fun y : ZMod p => y ^ 2 = r * r) = {r, -r} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, ← pow_two, sq_eq_sq_iff_eq_or_eq_neg]
      rw [hf, Finset.card_pair hrneg]
      have hc1 : chi2 p (r * r) = 1 := by
        unfold chi2
        apply (legendreSym.eq_one_iff p (by simpa using hc)).mpr
        exact ⟨r, by simp⟩
      rw [hc1]
      norm_num
    · have hf : Finset.univ.filter (fun y : ZMod p => y ^ 2 = c) = ∅ := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        intro hy
        exact hsq ⟨y, by linear_combination -hy⟩
      rw [hf, Finset.card_empty]
      have hcn1 : chi2 p c = -1 := by
        unfold chi2
        apply (legendreSym.eq_neg_one_iff p).mpr
        simpa using hsq
      rw [hcn1]
      norm_num

lemma numSol_formula (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (p : ℤ) - (OMA.S_oeis_a279392.numSol p : ℤ) =
      - ∑ x : ZMod p, chi2 p (x * (x ^ 2 + 4)) := by
  have hp0 : 0 < p := Fact.out (p := p.Prime).pos
  unfold OMA.S_oeis_a279392.numSol
  have hprod :
      ((Finset.range p ×ˢ Finset.range p).filter
        (fun xy : ℕ × ℕ => xy.2 ^ 2 % p = (xy.1 ^ 3 + 4 * xy.1) % p)).card =
      ∑ x ∈ Finset.range p,
        (Finset.filter (fun y : ℕ => y ^ 2 % p = (x ^ 3 + 4 * x) % p) (Finset.range p)).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_filter]
  have hcast_sum :
      (∑ x ∈ Finset.range p,
        (Finset.filter (fun y : ℕ => y ^ 2 % p = (x ^ 3 + 4 * x) % p) (Finset.range p)).card) =
      ∑ x : ZMod p, (Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + 4 * x)).card := by
    refine Finset.sum_bij (fun x _ => (x : ZMod p)) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro x1 hx1 x2 hx2 h
      rw [Finset.mem_range] at hx1 hx2
      have hmod := (ZMod.natCast_eq_natCast_iff' x1 x2 p).mp h
      rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hx2] at hmod
      exact hmod
    · intro x _
      refine ⟨x.val, Finset.mem_range.mpr (ZMod.val_lt x), ?_⟩
      simp
    · intro x _
      refine Finset.card_bij (fun y _ => (y : ZMod p)) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        have hmod := (ZMod.natCast_eq_natCast_iff' (y ^ 2) (x ^ 3 + 4 * x) p).mpr hy.2
        push_cast at hmod
        exact hmod
      · intro y1 hy1 y2 hy2 h
        rw [Finset.mem_filter, Finset.mem_range] at hy1 hy2
        have hmod := (ZMod.natCast_eq_natCast_iff' y1 y2 p).mp h
        rw [Nat.mod_eq_of_lt hy1.1, Nat.mod_eq_of_lt hy2.1] at hmod
        exact hmod
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨y.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt y), ?_⟩, ?_⟩
        · apply (ZMod.natCast_eq_natCast_iff' (y.val ^ 2) (x ^ 3 + 4 * x) p).mp
          push_cast
          simp [hy]
        · simp
  rw [hprod, hcast_sum]
  push_cast
  have hsum :
      (∑ x : ZMod p, ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + 4 * x)).card : ℤ)) =
      (p : ℤ) + ∑ x : ZMod p, chi2 p (x * (x ^ 2 + 4)) := by
    have h1 : ∀ x : ZMod p,
        ((Finset.univ.filter (fun y : ZMod p => y ^ 2 = x ^ 3 + 4 * x)).card : ℤ) =
        1 + chi2 p (x * (x ^ 2 + 4)) := by
      intro x
      rw [card_sq_eq p hp2, show x ^ 3 + 4 * x = x * (x ^ 2 + 4) by ring]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  linarith

lemma sum_chi2_change_var (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (ip : ZMod p)
    (hip : ip ^ 2 = -1) :
    ∑ x : ZMod p, chi2 p (x * (x ^ 2 + 4)) =
      ∑ u : ZMod p, chi2 p u * chi2 p (1 - u ^ 2) := by
  have hp5 : 5 ≤ p := by
    have := Fact.out (p := p.Prime).two_le
    omega
  rcases ip_distinct p hp4 ip hip with ⟨_, _, h3, _⟩
  have two_ne_zero : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact absurd (Nat.le_of_dvd (by omega) hd) (by omega)
  have ip_ne_zero : ip ≠ 0 := by
    intro h
    have h01 : (0 : ZMod p) = -1 := by linear_combination hip - ip * h
    exact one_ne_zero (by linear_combination h01 : (1 : ZMod p) = 0)
  have h2ip_ne : 2 * ip ≠ 0 := mul_ne_zero two_ne_zero ip_ne_zero
  have hc_ne : 2 * (1 + ip) ≠ 0 := by
    apply mul_ne_zero two_ne_zero
    intro h
    apply h3
    linear_combination h
  have hc_sq : (2 * (1 + ip)) ^ 2 = 8 * ip := by
    linear_combination 4 * hip
  have hbij :
      (∑ x : ZMod p, chi2 p (x * (x ^ 2 + 4))) =
      ∑ u : ZMod p, chi2 p ((2 * ip * u) * ((2 * ip * u) ^ 2 + 4)) :=
    (Equiv.sum_comp (Equiv.mulLeft₀ (2 * ip) h2ip_ne)
      (fun x : ZMod p => chi2 p (x * (x ^ 2 + 4)))).symm
  rw [hbij]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hid : (2 * ip * u) * ((2 * ip * u) ^ 2 + 4) = (2 * (1 + ip)) ^ 2 * (u * (1 - u ^ 2)) := by
    rw [hc_sq]
    linear_combination (8 * ip * u ^ 3) * hip
  rw [hid, chi2_mul, pow_two, chi2_mul, ← pow_two, chi2_sq_eq_one p hc_ne, one_mul, chi2_mul]

lemma exists_non_square (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    ∃ r : ZMod p, r ≠ 0 ∧ chi2 p r = -1 := by
  have hp5 : 5 ≤ p := by
    have := Fact.out (p := p.Prime).two_le
    omega
  set m := (p - 1) / 2
  have hm : 0 < m ∧ m < p - 1 := by omega
  set poly : Polynomial (ZMod p) := Polynomial.X ^ m - 1
  have hpoly_ne : poly ≠ 0 := by
    intro h
    have hc : poly.coeff m = 0 := by simp [h]
    have hcoeff : poly.coeff m = 1 := by
      simp [poly, Polynomial.coeff_X_pow, Polynomial.coeff_one, hm.1.ne']
    rw [hc] at hcoeff
    exact one_ne_zero hcoeff.symm
  have hdeg : poly.natDegree ≤ m := by
    have hX : (Polynomial.X ^ m : Polynomial (ZMod p)).natDegree ≤ m :=
      Polynomial.natDegree_X_pow_le m
    have h1 : (1 : Polynomial (ZMod p)).natDegree ≤ 0 := by simp
    calc poly.natDegree
        ≤ max (Polynomial.X ^ m : Polynomial (ZMod p)).natDegree
            (1 : Polynomial (ZMod p)).natDegree := Polynomial.natDegree_sub_le _ _
      _ ≤ max m 0 := max_le_max hX h1
      _ = m := Nat.max_zero m
  let S : Finset (ZMod p) := Finset.univ.erase 0
  have hcardS : S.card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  by_contra hall
  push Not at hall
  have hroots : S.val ⊆ poly.roots := by
    intro x hx
    have hxS : x ∈ S := hx
    have hx0 : x ≠ 0 := (Finset.mem_erase.mp hxS).1
    have hnot : chi2 p x ≠ -1 := hall x hx0
    have hchi1 : chi2 p x = 1 := (chi2_mem p hx0).resolve_right hnot
    have heval : poly.eval x = 0 := by
      simp only [poly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, sub_eq_zero]
      have heq := legendreSym.eq_pow p (x.val : ℤ)
      rw [show legendreSym p (x.val : ℤ) = chi2 p x from rfl, hchi1,
        show p / 2 = m by omega] at heq
      simpa using heq.symm
    exact (Polynomial.mem_roots hpoly_ne).mpr heval
  have hle := Polynomial.card_le_degree_of_subset_roots hroots
  change S.card ≤ poly.natDegree at hle
  omega

lemma sum_chi2_eq_zero (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    ∑ u : ZMod p, chi2 p u = 0 := by
  rcases exists_non_square p hp4 with ⟨r, hr0, hr⟩
  have hbij : ∑ u : ZMod p, chi2 p u = ∑ u : ZMod p, chi2 p (r * u) :=
    (Equiv.sum_comp (Equiv.mulLeft₀ r hr0) (chi2 p)).symm
  have hmul : ∑ u : ZMod p, chi2 p (r * u) = chi2 p r * ∑ u : ZMod p, chi2 p u := by
    simp_rw [chi2_mul, ← Finset.mul_sum]
  rw [← hbij, hr] at hmul
  linarith

lemma sum_chi4_eq_zero (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (ip : ZMod p) (hip : ip ^ 2 = -1) :
    (∑ u : ZMod p, chi4 p ip u = 0) ∧ (∑ u : ZMod p, (chi4 p ip u) ^ 3 = 0) := by
  rcases exists_non_square p hp4 with ⟨r, hr0, hr⟩
  have hsq : (chi4 p ip r) ^ 2 = -1 := by
    rw [chi4_sq_eq_chi2 p hp4 ip hip, hr]
    simp
  have hne1 : chi4 p ip r ≠ 1 := by
    intro h
    rw [h, one_pow] at hsq
    have hre := congrArg Zsqrtd.re hsq
    simp at hre
  have h3ne1 : (chi4 p ip r) ^ 3 ≠ 1 := by
    have hcube : (chi4 p ip r) ^ 3 = - chi4 p ip r := by
      calc (chi4 p ip r) ^ 3 = (chi4 p ip r) ^ 2 * chi4 p ip r := by ring
        _ = -1 * chi4 p ip r := by rw [hsq]
        _ = - chi4 p ip r := by ring
    rw [hcube]
    intro h
    have hneg1 : chi4 p ip r = -1 := by linear_combination -h
    rw [hneg1] at hsq
    have hre := congrArg Zsqrtd.re hsq
    simp at hre
  have hbij1 : ∑ u : ZMod p, chi4 p ip u = ∑ u : ZMod p, chi4 p ip (r * u) :=
    (Equiv.sum_comp (Equiv.mulLeft₀ r hr0) (chi4 p ip)).symm
  have hmul1 : ∑ u : ZMod p, chi4 p ip (r * u) = chi4 p ip r * ∑ u : ZMod p, chi4 p ip u := by
    simp_rw [chi4_mul p hp4 ip hip, ← Finset.mul_sum]
  have hS1 : (chi4 p ip r - 1) * ∑ u : ZMod p, chi4 p ip u = 0 := by
    have : chi4 p ip r * ∑ u : ZMod p, chi4 p ip u = ∑ u : ZMod p, chi4 p ip u := by
      rw [← hmul1, ← hbij1]
    linear_combination this
  have h1 : ∑ u : ZMod p, chi4 p ip u = 0 :=
    (mul_eq_zero.mp hS1).resolve_left (sub_ne_zero.mpr hne1)
  have hbij3 : ∑ u : ZMod p, (chi4 p ip u) ^ 3 = ∑ u : ZMod p, (chi4 p ip (r * u)) ^ 3 :=
    (Equiv.sum_comp (Equiv.mulLeft₀ r hr0) (fun u => (chi4 p ip u) ^ 3)).symm
  have hmul3 : ∑ u : ZMod p, (chi4 p ip (r * u)) ^ 3 =
      (chi4 p ip r) ^ 3 * ∑ u : ZMod p, (chi4 p ip u) ^ 3 := by
    simp_rw [chi4_mul p hp4 ip hip, mul_pow, ← Finset.mul_sum]
  have hS3 : ((chi4 p ip r) ^ 3 - 1) * ∑ u : ZMod p, (chi4 p ip u) ^ 3 = 0 := by
    have : (chi4 p ip r) ^ 3 * ∑ u : ZMod p, (chi4 p ip u) ^ 3 = ∑ u : ZMod p, (chi4 p ip u) ^ 3 := by
      rw [← hmul3, ← hbij3]
    linear_combination this
  have h3 : ∑ u : ZMod p, (chi4 p ip u) ^ 3 = 0 :=
    (mul_eq_zero.mp hS3).resolve_left (sub_ne_zero.mpr h3ne1)
  exact ⟨h1, h3⟩

lemma sum_fibers_sq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (F : ZMod p → GaussianInt) :
    ∑ u : ZMod p, F (u ^ 2) =
      ∑ t : ZMod p, ((1 + chi2 p t : ℤ) : GaussianInt) * F t := by
  have hgrp :
      ∑ u : ZMod p, F (u ^ 2) =
      ∑ t : ZMod p, ∑ _u ∈ Finset.univ.filter (fun u : ZMod p => u ^ 2 = t), F t := by
    rw [← Finset.sum_fiberwise' Finset.univ (fun u : ZMod p => u ^ 2) F]
  rw [hgrp]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hc := card_sq_eq p hp2 t
  have hcast : (((Finset.univ.filter (fun u : ZMod p => u ^ 2 = t)).card : ℕ) : GaussianInt) =
      ((1 + chi2 p t : ℤ) : GaussianInt) := by
    exact_mod_cast hc
  rw [hcast]

/-- The Jacobi sum `J = ∑ t : ZMod p, χ(t) * χ₂(1 - t)` in `GaussianInt`. -/
def Jsum (p : ℕ) [Fact p.Prime] (ip : ZMod p) : GaussianInt :=
  ∑ t : ZMod p, chi4 p ip t * (chi2 p (1 - t) : GaussianInt)

lemma defect_eq_neg_two_Jre (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (ip : ZMod p)
    (hip : ip ^ 2 = -1) :
    (p : ℤ) - (OMA.S_oeis_a279392.numSol p : ℤ) = -2 * (Jsum p ip).re := by
  have hp2 : p ≠ 2 := by omega
  rw [numSol_formula p hp2, sum_chi2_change_var p hp4 ip hip]
  have hcast :
      (((∑ u : ZMod p, chi2 p u * chi2 p (1 - u ^ 2) : ℤ) : GaussianInt)) =
      Jsum p ip + star (Jsum p ip) := by
    push_cast
    have hsum1 :
        ∑ u : ZMod p, ((chi2 p u : GaussianInt) * (chi2 p (1 - u ^ 2) : GaussianInt)) =
        ∑ u : ZMod p, chi4 p ip (u ^ 2) * (chi2 p (1 - u ^ 2) : GaussianInt) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← chi4_sq_eq_chi2 p hp4 ip hip u, pow_two, ← chi4_mul p hp4 ip hip u u, ← pow_two]
    rw [hsum1, sum_fibers_sq p hp2 (fun t => chi4 p ip t * (chi2 p (1 - t) : GaussianInt))]
    have hsplit :
        ∑ t : ZMod p, ((1 + chi2 p t : ℤ) : GaussianInt) *
          (chi4 p ip t * (chi2 p (1 - t) : GaussianInt)) =
        ∑ t : ZMod p, chi4 p ip t * (chi2 p (1 - t) : GaussianInt) +
        ∑ t : ZMod p, ((chi2 p t : GaussianInt) * chi4 p ip t) * (chi2 p (1 - t) : GaussianInt) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      push_cast; ring
    rw [hsplit]
    congr 1
    unfold Jsum
    rw [star_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [star_mul, star_intCast, mul_comm (chi2 p (1 - t) : GaussianInt) _]
    congr 1
    by_cases ht : t = 0
    · subst ht; simp [chi4_zero, chi2_zero]
    · have hU := chi4_mem_U4 p ip ht
      rw [U4_star_eq_cube hU, pow_succ', chi4_sq_eq_chi2 p hp4 ip hip, mul_comm]
  have hre := congrArg Zsqrtd.re hcast
  rw [gi_re_intCast, gi_add_star, gi_re_intCast] at hre
  linarith

lemma Jsum_norm_sq (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (ip : ZMod p) (hip : ip ^ 2 = -1) :
    (Jsum p ip).re ^ 2 + (Jsum p ip).im ^ 2 = p := by
  have hp5 : 5 ≤ p := by
    have := Fact.out (p := p.Prime).two_le
    omega
  have hnorm : Jsum p ip * star (Jsum p ip) = (p : GaussianInt) := by
    unfold Jsum
    rw [star_sum, Finset.sum_mul_sum]
    have hstep1 :
        ∑ t : ZMod p, ∑ s : ZMod p,
          (chi4 p ip t * (chi2 p (1 - t) : GaussianInt)) *
            star (chi4 p ip s * (chi2 p (1 - s) : GaussianInt)) =
        ∑ s ∈ Finset.univ.erase (0 : ZMod p), ∑ t : ZMod p,
          (chi4 p ip t * star (chi4 p ip s)) *
            ((chi2 p (1 - t) * chi2 p (1 - s) : ℤ) : GaussianInt) := by
      rw [Finset.sum_comm]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
      have hz :
          ∑ t : ZMod p, (chi4 p ip t * (chi2 p (1 - t) : GaussianInt)) *
            star (chi4 p ip 0 * (chi2 p (1 - 0) : GaussianInt)) = 0 := by
        simp [chi4_zero]
      rw [hz, zero_add]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
      rw [star_mul, star_intCast]
      push_cast; ring
    have hstep2 :
        ∑ s ∈ Finset.univ.erase (0 : ZMod p), ∑ t : ZMod p,
          (chi4 p ip t * star (chi4 p ip s)) *
            ((chi2 p (1 - t) * chi2 p (1 - s) : ℤ) : GaussianInt) =
        ∑ u : ZMod p, chi4 p ip u *
          ((∑ s ∈ Finset.univ.erase (0 : ZMod p), chi2 p ((1 - u * s) * (1 - s)) : ℤ) :
            GaussianInt) := by
      have hreidx :
          ∑ s ∈ Finset.univ.erase (0 : ZMod p), ∑ t : ZMod p,
            (chi4 p ip t * star (chi4 p ip s)) *
              ((chi2 p (1 - t) * chi2 p (1 - s) : ℤ) : GaussianInt) =
          ∑ s ∈ Finset.univ.erase (0 : ZMod p), ∑ u : ZMod p,
            chi4 p ip u * ((chi2 p ((1 - u * s) * (1 - s)) : ℤ) : GaussianInt) := by
        refine Finset.sum_congr rfl fun s hs => ?_
        have hs0 : s ≠ 0 := (Finset.mem_erase.mp hs).1
        rw [← Equiv.sum_comp (Equiv.mulRight₀ s hs0)]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [Equiv.mulRight₀_apply]
        rw [chi4_mul p hp4 ip hip]
        calc (chi4 p ip u * chi4 p ip s * star (chi4 p ip s)) *
              ↑(chi2 p (1 - u * s) * chi2 p (1 - s))
            = (chi4 p ip u * (chi4 p ip s * star (chi4 p ip s))) *
                ↑(chi2 p (1 - u * s) * chi2 p (1 - s)) := by ring
          _ = (chi4 p ip u * 1) * ↑(chi2 p (1 - u * s) * chi2 p (1 - s)) := by
                rw [U4_star_mul (chi4_mem_U4 p ip hs0)]
          _ = chi4 p ip u * ↑(chi2 p ((1 - u * s) * (1 - s))) := by
                rw [mul_one, ← chi2_mul]
      rw [hreidx, Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      push_cast
      rfl
    have hT : ∀ u : ZMod p,
        ∑ s ∈ Finset.univ.erase (0 : ZMod p), chi2 p ((1 - u * s) * (1 - s)) =
        if u = 1 then (p : ℤ) - 2 else -chi2 p u - 1 := by
      intro u
      have h0 :
          ∑ s : ZMod p, chi2 p ((1 - u * s) * (1 - s)) =
          1 + ∑ s ∈ Finset.univ.erase (0 : ZMod p), chi2 p ((1 - u * s) * (1 - s)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
        simp [chi2_one]
      by_cases hu : u = 1
      · subst hu
        rw [if_pos rfl]
        have h1 :
            ∑ s : ZMod p, chi2 p ((1 - 1 * s) * (1 - s)) =
            ∑ s ∈ Finset.univ.erase (1 : ZMod p), (1 : ℤ) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : ZMod p))]
          have hz1 : chi2 p ((1 - 1 * (1 : ZMod p)) * (1 - 1)) = 0 := by
            simp [chi2_zero]
          rw [hz1, zero_add]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hs1 : 1 - s ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hs).1.symm
          rw [one_mul, chi2_mul, ← pow_two, chi2_sq_eq_one p hs1]
        rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at h0
        omega
      · rw [if_neg hu]
        have hdrop1 :
            ∑ s : ZMod p, chi2 p ((1 - u * s) * (1 - s)) =
            ∑ s ∈ Finset.univ.erase (1 : ZMod p), chi2 p ((1 - u * s) / (1 - s)) := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : ZMod p))]
          have hz1 : chi2 p ((1 - u * 1) * (1 - 1)) = 0 := by simp [chi2_zero]
          rw [hz1, zero_add]
          refine Finset.sum_congr rfl fun s hs => ?_
          have hs1 : 1 - s ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hs).1.symm
          have hid : (1 - u * s) * (1 - s) = (1 - s) ^ 2 * ((1 - u * s) / (1 - s)) := by
            field_simp
          rw [hid, chi2_mul, pow_two, chi2_mul, ← pow_two, chi2_sq_eq_one p hs1, one_mul]
        have hbij_u :
            ∑ s ∈ Finset.univ.erase (1 : ZMod p), chi2 p ((1 - u * s) / (1 - s)) =
            ∑ v ∈ Finset.univ.erase u, chi2 p v := by
          refine Finset.sum_bij (fun s _ => (1 - u * s) / (1 - s)) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro s hs
            have hs1 : 1 - s ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hs).1.symm
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            intro heq
            have hcross : 1 - u * s = u * (1 - s) := (div_eq_iff hs1).mp heq
            apply hu
            linear_combination -hcross
          · intro s1 hs1 s2 hs2 heq
            have h1 : 1 - s1 ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hs1).1.symm
            have h2 : 1 - s2 ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hs2).1.symm
            have hcross : (1 - u * s1) * (1 - s2) = (1 - s1) * (1 - u * s2) := by
              have hdiv := heq
              field_simp at hdiv
              exact hdiv
            have hfac : (1 - u) * (s1 - s2) = 0 := by linear_combination hcross
            have hu1 : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
            exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hu1)
          · intro v hv
            have hvu : v - u ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hv).1
            have hu1 : 1 - u ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
            have hs1 : (v - 1) / (v - u) ≠ 1 := by
              intro heq
              have hcross : v - 1 = 1 * (v - u) := (div_eq_iff hvu).mp heq
              apply hu
              linear_combination hcross
            refine ⟨(v - 1) / (v - u), Finset.mem_erase.mpr ⟨hs1, Finset.mem_univ _⟩, ?_⟩
            have h1s : 1 - (v - 1) / (v - u) ≠ 0 := sub_ne_zero.mpr hs1.symm
            have hkey : (1 - u) * (1 - u)⁻¹ = 1 := mul_inv_cancel₀ hu1
            field_simp
            linear_combination v * hkey
        have hsum0 := sum_chi2_eq_zero p hp4
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u)] at hsum0
        rw [hdrop1, hbij_u] at h0
        linarith
    rw [hstep1, hstep2]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p))]
    rw [chi4_zero, zero_mul, zero_add]
    have h1mem : (1 : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
      Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ h1mem]
    rw [hT 1, if_pos rfl, chi4_one p hp4 ip, one_mul]
    have hrest :
        ∑ u ∈ (Finset.univ.erase (0 : ZMod p)).erase 1,
          chi4 p ip u * ((∑ s ∈ Finset.univ.erase (0 : ZMod p), chi2 p ((1 - u * s) * (1 - s)) : ℤ) :
            GaussianInt) =
        ∑ u ∈ (Finset.univ.erase (0 : ZMod p)).erase 1,
          (-(chi4 p ip u) ^ 3 - chi4 p ip u) := by
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu1 : u ≠ 1 := (Finset.mem_erase.mp hu).1
      rw [hT u, if_neg hu1]
      push_cast
      have hcube : chi4 p ip u * (chi2 p u : GaussianInt) = (chi4 p ip u) ^ 3 := by
        rw [← chi4_sq_eq_chi2 p hp4 ip hip]
        ring
      linear_combination -hcube
    rw [hrest, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    rcases sum_chi4_eq_zero p hp4 ip hip with ⟨hs1, hs3⟩
    have hs1_tail : ∑ u ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, chi4 p ip u = -1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), chi4_zero, zero_add,
        ← Finset.add_sum_erase _ _ h1mem, chi4_one p hp4 ip] at hs1
      linear_combination hs1
    have hs3_tail : ∑ u ∈ (Finset.univ.erase (0 : ZMod p)).erase 1, (chi4 p ip u) ^ 3 = -1 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : ZMod p)), chi4_zero,
        zero_pow (by norm_num), zero_add,
        ← Finset.add_sum_erase _ _ h1mem, chi4_one p hp4 ip, one_pow] at hs3
      linear_combination hs3
    rw [hs1_tail, hs3_tail]
    push_cast
    ring
  have hre := congrArg Zsqrtd.re hnorm
  rw [gi_mul_star, gi_re_intCast] at hre
  simpa using hre

lemma sum_odd_mod_two {α : Type*} (s : Finset α) (f : α → ℤ) (hf : ∀ x ∈ s, f x % 2 = 1) :
    (∑ x ∈ s, f x) % 2 = (s.card : ℤ) % 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha1 : f a % 2 = 1 := hf a (Finset.mem_cons_self a s)
    have hs1 : (∑ x ∈ s, f x) % 2 = (s.card : ℤ) % 2 :=
      ih fun x hx => hf x (Finset.mem_cons_of_mem hx)
    simp only [Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one]
    omega

lemma Jsum_parity_and_mod4 (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (ip : ZMod p)
    (hip : ip ^ 2 = -1) :
    (Jsum p ip).re % 2 = 1 ∧ (Jsum p ip).im % 2 = 0 ∧
      ((Jsum p ip).re + (Jsum p ip).im) % 4 = 3 := by
  have hp5 : 5 ≤ p := by
    have := Fact.out (p := p.Prime).two_le
    omega
  rcases ip_distinct p hp4 ip hip with ⟨h1ne, _, _, _⟩
  let f : ZMod p → GaussianInt := fun t => chi4 p ip t * (chi2 p (1 - t) : GaussianInt)
  have hf0 : f 0 = 0 := by simp [f, chi4_zero]
  have hf1 : f 1 = 0 := by simp [f, chi2_zero]
  have hfneg1 : f (-1) = 1 := by
    simp only [f]
    rw [chi4_neg_one_eq_chi2_two p hp4 ip hip]
    rw [show (1 : ZMod p) - (-1) = 2 by ring]
    have hsq := chi2_sq_eq_one p (show (2 : ZMod p) ≠ 0 by
      intro h
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
      exact absurd (Nat.le_of_dvd (by omega) hd) (by omega))
    rw [pow_two] at hsq
    exact_mod_cast hsq
  have hf_inv : ∀ t : ZMod p, t ≠ 0 → t ≠ 1 → f t⁻¹ = f t := by
    intro t ht0 _
    simp only [f]
    have hid : 1 - t⁻¹ = (-1) * t⁻¹ * (1 - t) := by
      field_simp
      ring
    rw [hid, chi2_mul, chi2_mul, chi2_neg_one p hp4, one_mul, chi2_inv, chi4_inv p hp4 ip hip]
    push_cast
    rw [← chi4_sq_eq_chi2 p hp4 ip hip]
    have hU := chi4_mem_U4 p ip ht0
    have hcube : star (chi4 p ip t) * (chi4 p ip t) ^ 2 = chi4 p ip t := by
      calc star (chi4 p ip t) * (chi4 p ip t) ^ 2
          = (chi4 p ip t * star (chi4 p ip t)) * chi4 p ip t := by ring
        _ = 1 * chi4 p ip t := by rw [U4_star_mul hU]
        _ = chi4 p ip t := by ring
    calc star (chi4 p ip t) * ((chi4 p ip t) ^ 2 * ↑(chi2 p (1 - t)))
        = (star (chi4 p ip t) * (chi4 p ip t) ^ 2) * ↑(chi2 p (1 - t)) := by ring
      _ = chi4 p ip t * ↑(chi2 p (1 - t)) := by rw [hcube]
  let S : Finset (ZMod p) := (((Finset.univ : Finset (ZMod p)).erase 0).erase 1).erase (-1)
  have hS_split :
      Jsum p ip = 1 + ∑ t ∈ S, f t := by
    unfold Jsum
    change ∑ t : ZMod p, f t = 1 + ∑ t ∈ S, f t
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ (0 : ZMod p)), hf0, zero_add]
    have h1m : (1 : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
      Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ f h1m, hf1, zero_add]
    have hn1m : (-1 : ZMod p) ∈ (Finset.univ.erase (0 : ZMod p)).erase 1 :=
      Finset.mem_erase.mpr ⟨h1ne.symm, Finset.mem_erase.mpr ⟨neg_ne_zero.mpr one_ne_zero, Finset.mem_univ _⟩⟩
    rw [← Finset.add_sum_erase _ f hn1m, hfneg1]
  have hS_card : S.card = p - 3 := by
    have h1m : (1 : ZMod p) ∈ Finset.univ.erase (0 : ZMod p) :=
      Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩
    have hn1m : (-1 : ZMod p) ∈ (Finset.univ.erase (0 : ZMod p)).erase 1 :=
      Finset.mem_erase.mpr ⟨h1ne.symm, Finset.mem_erase.mpr ⟨neg_ne_zero.mpr one_ne_zero, Finset.mem_univ _⟩⟩
    simp only [S]
    rw [Finset.card_erase_of_mem hn1m, Finset.card_erase_of_mem h1m,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
    omega
  have ht_ne_inv : ∀ t ∈ S, t ≠ t⁻¹ := by
    intro t ht heq
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).2).1
    have ht1 : t ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    have htn1 : t ≠ -1 := (Finset.mem_erase.mp ht).1
    have hsq : t ^ 2 = 1 := by
      calc t ^ 2 = t * t := by ring
        _ = t * t⁻¹ := by rw [← heq]
        _ = 1 := mul_inv_cancel₀ ht0
    have hfac : (t - 1) * (t + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h | h
    · exact ht1 (sub_eq_zero.mp h)
    · exact htn1 (by linear_combination h)
  let S' := S.filter (fun t : ZMod p => t.val < t⁻¹.val)
  let S'' := S.filter (fun t : ZMod p => t⁻¹.val < t.val)
  have hdisj : Disjoint S' S'' := by
    rw [Finset.disjoint_filter]
    intro t _ h1 h2
    omega
  have hunion : S' ∪ S'' = S := by
    ext t
    simp only [S', S'', Finset.mem_union, Finset.mem_filter]
    constructor
    · intro h
      rcases h with ⟨ht, _⟩ | ⟨ht, _⟩
      · exact ht
      · exact ht
    · intro ht
      have hne : t.val ≠ t⁻¹.val := fun h => ht_ne_inv t ht ((ZMod.val_injective p) h)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; exact ⟨ht, hlt⟩
      · right; exact ⟨ht, hgt⟩
  have hbij_card : S'.card = S''.card := by
    refine Finset.card_bij (fun t _ => t⁻¹) ?_ ?_ ?_
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htS, hlt⟩
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp htS).2).2).1
      have ht1 : t ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp htS).2).1
      have htn1 : t ≠ -1 := (Finset.mem_erase.mp htS).1
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · refine Finset.mem_erase.mpr ⟨fun h => htn1 (by rw [← inv_inv t, h]; simp), ?_⟩
        refine Finset.mem_erase.mpr ⟨fun h => ht1 (by rw [← inv_inv t, h]; simp), ?_⟩
        exact Finset.mem_erase.mpr ⟨inv_ne_zero ht0, Finset.mem_univ _⟩
      · simpa using hlt
    · intro t1 _ t2 _ h
      exact inv_injective h
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huS, hlt⟩
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp huS).2).2).1
      have hu1 : u ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp huS).2).1
      have hun1 : u ≠ -1 := (Finset.mem_erase.mp huS).1
      refine ⟨u⁻¹, Finset.mem_filter.mpr ⟨?_, ?_⟩, inv_inv u⟩
      · refine Finset.mem_erase.mpr ⟨fun h => hun1 (by rw [← inv_inv u, h]; simp), ?_⟩
        refine Finset.mem_erase.mpr ⟨fun h => hu1 (by rw [← inv_inv u, h]; simp), ?_⟩
        exact Finset.mem_erase.mpr ⟨inv_ne_zero hu0, Finset.mem_univ _⟩
      · simpa using hlt
  have hbij_sum : ∑ t ∈ S'', f t = ∑ t ∈ S', f t := by
    refine (Finset.sum_bij (fun t _ => t⁻¹) ?_ ?_ ?_ ?_).symm
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htS, hlt⟩
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp htS).2).2).1
      have ht1 : t ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp htS).2).1
      have htn1 : t ≠ -1 := (Finset.mem_erase.mp htS).1
      refine Finset.mem_filter.mpr ⟨?_, ?_⟩
      · refine Finset.mem_erase.mpr ⟨fun h => htn1 (by rw [← inv_inv t, h]; simp), ?_⟩
        refine Finset.mem_erase.mpr ⟨fun h => ht1 (by rw [← inv_inv t, h]; simp), ?_⟩
        exact Finset.mem_erase.mpr ⟨inv_ne_zero ht0, Finset.mem_univ _⟩
      · simpa using hlt
    · intro t1 _ t2 _ h; exact inv_injective h
    · intro u hu
      rcases Finset.mem_filter.mp hu with ⟨huS, hlt⟩
      have hu0 : u ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp huS).2).2).1
      have hu1 : u ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp huS).2).1
      have hun1 : u ≠ -1 := (Finset.mem_erase.mp huS).1
      refine ⟨u⁻¹, Finset.mem_filter.mpr ⟨?_, ?_⟩, inv_inv u⟩
      · refine Finset.mem_erase.mpr ⟨fun h => hun1 (by rw [← inv_inv u, h]; simp), ?_⟩
        refine Finset.mem_erase.mpr ⟨fun h => hu1 (by rw [← inv_inv u, h]; simp), ?_⟩
        exact Finset.mem_erase.mpr ⟨inv_ne_zero hu0, Finset.mem_univ _⟩
      · simpa using hlt
    · intro t ht
      have htS := (Finset.mem_filter.mp ht).1
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp htS).2).2).1
      have ht1 : t ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp htS).2).1
      exact (hf_inv t ht0 ht1).symm
  have hS'_card_odd : (S'.card : ℤ) % 2 = 1 := by
    have hsum_card : S'.card + S''.card = S.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    omega
  have hJ_pair : Jsum p ip = 1 + 2 * ∑ t ∈ S', f t := by
    rw [hS_split, ← hunion, Finset.sum_union hdisj, hbij_sum, two_mul]
  have hre : (Jsum p ip).re = 1 + 2 * ∑ t ∈ S', (f t).re := by
    rw [hJ_pair, gi_re_add, gi_re_one, two_mul, gi_re_add, gi_re_sum]
    ring
  have him : (Jsum p ip).im = 2 * ∑ t ∈ S', (f t).im := by
    rw [hJ_pair, gi_im_add, gi_im_one, zero_add, two_mul, gi_im_add, gi_im_sum]
    ring
  have hf_mem_U4 : ∀ t ∈ S', f t ∈ U4 := by
    intro t ht
    have htS := (Finset.mem_filter.mp ht).1
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp htS).2).2).1
    have ht1 : t ≠ 1 := (Finset.mem_erase.mp (Finset.mem_erase.mp htS).2).1
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
    have hc4 := chi4_mem_U4 p ip ht0
    rcases chi2_mem p h1t with hc2 | hc2
    · simpa [f, hc2] using hc4
    · simpa [f, hc2] using U4_neg_mem hc4
  have hodd_sum : (∑ t ∈ S', ((f t).re + (f t).im)) % 2 = 1 := by
    rw [sum_odd_mod_two S' (fun t => (f t).re + (f t).im)
      fun t ht => U4_re_add_im_odd (hf_mem_U4 t ht)]
    exact hS'_card_odd
  have hsum_comb : (Jsum p ip).re + (Jsum p ip).im =
      1 + 2 * ∑ t ∈ S', ((f t).re + (f t).im) := by
    rw [hre, him, Finset.sum_add_distrib]
    ring
  refine ⟨by omega, by omega, by omega⟩

lemma sq_eq_sq_of_sum_sq_prime (p : ℕ) [Fact p.Prime] {x0 y0 A B : ℤ}
    (hp0 : x0 ^ 2 + y0 ^ 2 = (p : ℤ)) (hp1 : A ^ 2 + B ^ 2 = (p : ℤ))
    (hx0 : x0 % 2 = 1) (hB : B % 2 = 0) :
    x0 ^ 2 = A ^ 2 ∧ y0 ^ 2 = B ^ 2 := by
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast Fact.out (p := p.Prime).pos
  have hprod : (x0 * B - y0 * A) * (x0 * B + y0 * A) = (p : ℤ) * (x0 ^ 2 - A ^ 2) := by
    calc (x0 * B - y0 * A) * (x0 * B + y0 * A)
        = x0 ^ 2 * B ^ 2 - y0 ^ 2 * A ^ 2 := by ring
      _ = x0 ^ 2 * ((p : ℤ) - A ^ 2) - ((p : ℤ) - x0 ^ 2) * A ^ 2 := by
          rw [show B ^ 2 = (p : ℤ) - A ^ 2 by linarith, show y0 ^ 2 = (p : ℤ) - x0 ^ 2 by linarith]
      _ = (p : ℤ) * (x0 ^ 2 - A ^ 2) := by ring
  have hdvd_prod : (p : ℤ) ∣ (x0 * B - y0 * A) * (x0 * B + y0 * A) := ⟨x0 ^ 2 - A ^ 2, hprod⟩
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp (Fact.out (p := p.Prime))
  rcases hp_int.dvd_or_dvd hdvd_prod with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hid : (x0 * A + y0 * B) ^ 2 + (x0 * B - y0 * A) ^ 2 = (p : ℤ) ^ 2 := by
      calc (x0 * A + y0 * B) ^ 2 + (x0 * B - y0 * A) ^ 2
          = (x0 ^ 2 + y0 ^ 2) * (A ^ 2 + B ^ 2) := by ring
        _ = (p : ℤ) ^ 2 := by rw [hp0, hp1]; ring
    rw [hk] at hid
    have hk_le : k ^ 2 ≤ 1 := by nlinarith
    have hk_bound : -1 ≤ k ∧ k ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hk_cases : k = 0 ∨ k = 1 ∨ k = -1 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · have h0 : x0 * B = y0 * A := by linarith
      have hxA : (x0 ^ 2 - A ^ 2) * (p : ℤ) = 0 := by
        calc (x0 ^ 2 - A ^ 2) * (p : ℤ)
            = x0 ^ 2 * (A ^ 2 + B ^ 2) - A ^ 2 * (x0 ^ 2 + y0 ^ 2) := by rw [hp0, hp1]; ring
          _ = (x0 * B) ^ 2 - (y0 * A) ^ 2 := by ring
          _ = 0 := by rw [h0, sub_self]
      have hsq : x0 ^ 2 = A ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp hxA).resolve_right hp_pos.ne')
      exact ⟨hsq, by linarith⟩
    · have h0 : x0 * A + y0 * B = 0 := by nlinarith
      have hxB : (x0 ^ 2 - B ^ 2) * (p : ℤ) = 0 := by
        calc (x0 ^ 2 - B ^ 2) * (p : ℤ)
            = x0 ^ 2 * (A ^ 2 + B ^ 2) - B ^ 2 * (x0 ^ 2 + y0 ^ 2) := by rw [hp0, hp1]; ring
          _ = (x0 * A + y0 * B) * (x0 * A - y0 * B) := by ring
          _ = 0 := by rw [h0, zero_mul]
      have hsq : x0 ^ 2 = B ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp hxB).resolve_right hp_pos.ne')
      have hx_mod : x0 ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, hx0]; decide
      have hB_mod : B ^ 2 % 2 = 0 := by rw [pow_two, Int.mul_emod, hB]; decide
      omega
    · have h0 : x0 * A + y0 * B = 0 := by nlinarith
      have hxB : (x0 ^ 2 - B ^ 2) * (p : ℤ) = 0 := by
        calc (x0 ^ 2 - B ^ 2) * (p : ℤ)
            = x0 ^ 2 * (A ^ 2 + B ^ 2) - B ^ 2 * (x0 ^ 2 + y0 ^ 2) := by rw [hp0, hp1]; ring
          _ = (x0 * A + y0 * B) * (x0 * A - y0 * B) := by ring
          _ = 0 := by rw [h0, zero_mul]
      have hsq : x0 ^ 2 = B ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp hxB).resolve_right hp_pos.ne')
      have hx_mod : x0 ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, hx0]; decide
      have hB_mod : B ^ 2 % 2 = 0 := by rw [pow_two, Int.mul_emod, hB]; decide
      omega
  · have hid : (x0 * A - y0 * B) ^ 2 + (x0 * B + y0 * A) ^ 2 = (p : ℤ) ^ 2 := by
      calc (x0 * A - y0 * B) ^ 2 + (x0 * B + y0 * A) ^ 2
          = (x0 ^ 2 + y0 ^ 2) * (A ^ 2 + B ^ 2) := by ring
        _ = (p : ℤ) ^ 2 := by rw [hp0, hp1]; ring
    rw [hk] at hid
    have hk_le : k ^ 2 ≤ 1 := by nlinarith
    have hk_bound : -1 ≤ k ∧ k ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have hk_cases : k = 0 ∨ k = 1 ∨ k = -1 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · have h0 : x0 * B = -(y0 * A) := by linarith
      have hxA : (x0 ^ 2 - A ^ 2) * (p : ℤ) = 0 := by
        calc (x0 ^ 2 - A ^ 2) * (p : ℤ)
            = x0 ^ 2 * (A ^ 2 + B ^ 2) - A ^ 2 * (x0 ^ 2 + y0 ^ 2) := by rw [hp0, hp1]; ring
          _ = (x0 * B) ^ 2 - (y0 * A) ^ 2 := by ring
          _ = 0 := by rw [h0]; ring
      have hsq : x0 ^ 2 = A ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp hxA).resolve_right hp_pos.ne')
      exact ⟨hsq, by linarith⟩
    · have h0 : x0 * A - y0 * B = 0 := by nlinarith
      have hxB : (x0 ^ 2 - B ^ 2) * (p : ℤ) = 0 := by
        calc (x0 ^ 2 - B ^ 2) * (p : ℤ)
            = x0 ^ 2 * (A ^ 2 + B ^ 2) - B ^ 2 * (x0 ^ 2 + y0 ^ 2) := by rw [hp0, hp1]; ring
          _ = (x0 * A + y0 * B) * (x0 * A - y0 * B) := by ring
          _ = 0 := by rw [h0, mul_zero]
      have hsq : x0 ^ 2 = B ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp hxB).resolve_right hp_pos.ne')
      have hx_mod : x0 ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, hx0]; decide
      have hB_mod : B ^ 2 % 2 = 0 := by rw [pow_two, Int.mul_emod, hB]; decide
      omega
    · have h0 : x0 * A - y0 * B = 0 := by nlinarith
      have hxB : (x0 ^ 2 - B ^ 2) * (p : ℤ) = 0 := by
        calc (x0 ^ 2 - B ^ 2) * (p : ℤ)
            = x0 ^ 2 * (A ^ 2 + B ^ 2) - B ^ 2 * (x0 ^ 2 + y0 ^ 2) := by rw [hp0, hp1]; ring
          _ = (x0 * A + y0 * B) * (x0 * A - y0 * B) := by ring
          _ = 0 := by rw [h0, mul_zero]
      have hsq : x0 ^ 2 = B ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp hxB).resolve_right hp_pos.ne')
      have hx_mod : x0 ^ 2 % 2 = 1 := by rw [pow_two, Int.mul_emod, hx0]; decide
      have hB_mod : B ^ 2 % 2 = 0 := by rw [pow_two, Int.mul_emod, hB]; decide
      omega

end A279392Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a279392.main := by
  intro p hp hp4 A B hpAB hAodd hBeven hABmod4 _hnonzero
  have hfact : Fact p.Prime := ⟨hp⟩
  have hneg1_sq : IsSquare (-1 : ZMod p) :=
    ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  rcases hneg1_sq with ⟨ip, hip'⟩
  have hip : ip ^ 2 = -1 := by
    rw [pow_two]
    exact hip'.symm
  have hdef := A279392Proof.defect_eq_neg_two_Jre p hp4 ip hip
  have hnorm := A279392Proof.Jsum_norm_sq p hp4 ip hip
  rcases A279392Proof.Jsum_parity_and_mod4 p hp4 ip hip with ⟨hx0_odd, _, hmod4⟩
  have hp_int : (A : ℤ) ^ 2 + (B : ℤ) ^ 2 = (p : ℤ) := by exact_mod_cast hpAB.symm
  have hAB_even : (B : ℤ) % 2 = 0 := by exact_mod_cast hBeven
  have hsq := A279392Proof.sq_eq_sq_of_sum_sq_prime p hnorm hp_int hx0_odd hAB_even
  have hx_cases : (A279392Proof.Jsum p ip).re = (A : ℤ) ∨
      (A279392Proof.Jsum p ip).re = -(A : ℤ) := sq_eq_sq_iff_eq_or_eq_neg.mp hsq.1
  have hy_cases : (A279392Proof.Jsum p ip).im = (B : ℤ) ∨
      (A279392Proof.Jsum p ip).im = -(B : ℤ) := sq_eq_sq_iff_eq_or_eq_neg.mp hsq.2
  have hy_mod4 : (A279392Proof.Jsum p ip).im % 4 = (B : ℤ) % 4 := by
    rcases hy_cases with hy | hy
    · rw [hy]
    · rw [hy]; omega
  have hAB_mod4_int : ((A : ℤ) + (B : ℤ)) % 4 = 1 := by exact_mod_cast hABmod4
  have hx_neg : (A279392Proof.Jsum p ip).re = -(A : ℤ) := by
    rcases hx_cases with hx | hx
    · exfalso
      rw [hx] at hmod4
      omega
    · exact hx
  rw [hdef, hx_neg]
  have hA_pos : (0 : ℤ) < A := by omega
  linarith
