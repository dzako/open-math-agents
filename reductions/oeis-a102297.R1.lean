import OMAStatements.S_oeis_a102297

/-!
Prime extraction for consecutive perfect powers. The square cases are
separated, then the Cassels divisibilities and both Hyyro bounds are
imposed before the final odd-prime case. Signed bases allow the exponents
to be ordered. The interfaces are chosen to use Yao Xu, catalan-lean4,
commit 4bf1f742eb341decbdfc59ec56e1616f4d13e33b.
-/

namespace OMA.R_oeis_a102297_R1

private theorem factor (x m : ℕ) (hx : 2 ≤ x) (hm : 2 ≤ m) :
    ∃ (y : ℤ) (p : ℕ), 1 < y ∧ p.Prime ∧ (x:ℤ)^m = y^p := by
  obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  have kp : k ≠ 0 := by intro h; rw [h,mul_zero] at hk; omega
  refine ⟨(x:ℤ)^k,p,one_lt_pow₀ (by omega) kp,hp,?_⟩
  rw [hk,mul_comm,pow_mul]

/-- Ko Chao and Euler, square on the larger side. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → ∀ x y : ℤ, x ≠ 0 → y ≠ 0 →
    x^2 = y^q + 1 → (x = 3 ∨ x = -3) ∧ y = 2 ∧ q = 3

/-- Lebesgue, square on the smaller side. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ x y : ℤ, x ≠ 0 → y ≠ 0 →
    x^p ≠ y^2 + 1

/-- Cassels and Hyyro, including exclusion of coincident exponents. -/
def H3 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ 2 → q ≠ 2 →
    ∀ x y : ℤ, x ≠ 0 → y ≠ 0 → x^p = y^q + 1 →
      p ≠ q ∧ (q:ℤ) ∣ x ∧ (p:ℤ) ∣ y ∧
      (p:ℤ)^(q-1) * ((q:ℤ)-1)^q + 1 ≤ |x| ∧
      (q:ℤ)^(p-1) * ((p:ℤ)-1)^p + 1 ≤ |y|

/-- Remaining ordered odd prime case of the theorem of Mihailescu. -/
def H4 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → 2 < q → q < p →
    ∀ x y : ℤ, x ≠ 0 → y ≠ 0 →
    ((q:ℤ) ∣ x ∧ (p:ℤ) ∣ y ∧
      (p:ℤ)^(q-1) * ((q:ℤ)-1)^q + 1 ≤ |x| ∧
      (q:ℤ)^(p-1) * ((p:ℤ)-1)^p + 1 ≤ |y|) → x^p ≠ y^q + 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a102297.main := by
  intro ko leb bounds deep
  have odd_case (bounds : H3) (deep : H4) (p q : ℕ)
      (hp : p.Prime) (hq : q.Prime) (p2 : p ≠ 2) (q2 : q ≠ 2)
      (x y : ℤ) (hx : x ≠ 0) (hy : y ≠ 0) (eq : x^p = y^q + 1) : False := by
    have exclude (r s : ℕ) (hr : r.Prime) (hs : s.Prime) (s2 : s ≠ 2)
        (lt : s < r) (u v : ℤ) (hu : u ≠ 0) (hv : v ≠ 0) (e : u^r = v^s+1) : False := by
      have := hs.two_le
      exact deep r s hr hs (by omega) lt u v hu hv
        (bounds r s hr hs (by omega) s2 u v hu hv e).2 e
    have ne := (bounds p q hp hq p2 q2 x y hx hy eq).1
    rcases ne.lt_or_gt with l|l
    · apply exclude q p hq hp p2 l (-y) (-x) (neg_ne_zero.mpr hy) (neg_ne_zero.mpr hx)
      rw [(hq.odd_of_ne_two q2).neg_pow,(hp.odd_of_ne_two p2).neg_pow]
      omega
    · exact exclude p q hp hq q2 l x y hx hy eq
  intro x m y n hx hm hy hn h
  obtain ⟨u,p,hu,hp,up⟩ := factor y n hy hn
  obtain ⟨v,q,hv,hq,vq⟩ := factor x m hx hm
  have eq : u^p = v^q + 1 := by rw [← up,← vq]; exact_mod_cast h.symm
  have pu : u ≠ 0 := by omega
  have pv : v ≠ 0 := by omega
  by_cases p2 : p = 2
  · subst p
    by_cases q2 : q = 2
    · subst q
      rcases le_or_gt u v with l|l <;> nlinarith
    · obtain ⟨_,rfl,rfl⟩ := ko q hq q2 u v pu pv eq
      have low : (x:ℤ)^m = 8 := by rw [vq]; norm_num
      have ex : x^m = 8 := by exact_mod_cast low
      exact ⟨ex,by omega⟩
  · by_cases q2 : q = 2
    · subst q
      exact (leb p hp p2 u v pu pv eq).elim
    · exact (odd_case bounds deep p q hp hq p2 q2 u v pu pv eq).elim

end OMA.R_oeis_a102297_R1
