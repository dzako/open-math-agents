import OMAReductions.R_oeis_a309580_R1

namespace Dec02A309580
open QuadraticAlgebra
abbrev Q (p : ℕ) := QuadraticAlgebra (ZMod p) 2 0
private def u (p : ℕ) : Q p := ⟨1, 1⟩

private theorem norm_u (p : ℕ) : (u p).norm = (-1 : ZMod p) := by
  simp [norm_def, u] <;> ring

private theorem order_pos (p : ℕ) [Fact p.Prime] : 0 < orderOf (u p) := by
  letI : Finite (Q p) := Finite.of_injective (fun z : Q p => (z.re,z.im))
    (fun _ _ h => QuadraticAlgebra.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  apply IsOfFinOrder.orderOf_pos
  apply IsUnit.isOfFinOrder
  apply isUnit_iff_norm_isUnit.mpr
  rw [norm_u]
  exact isUnit_one.neg

private theorem neg_ne_one {p : ℕ} [Fact p.Prime] (hp : 2 < p) : (-1 : ZMod p) ≠ 1 := by
  letI : Fact (2 < p) := ⟨hp⟩
  exact CharP.neg_one_ne_one _ p

private theorem four_dvd_square_neg {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    {a : ZMod p} {j : ℕ} (hj : (a ^ j) ^ 2 = -1) : 4 ∣ orderOf a := by
  refine dvd_trans ?_ (orderOf_pow_dvd (x := a) j)
  have he : orderOf (a ^ j) = 4 := by
    have h : (a ^ j) ^ 4 = 1 := by rw [show 4=2*2 by decide, pow_mul, hj]; norm_num
    have hd := orderOf_dvd_of_pow_eq_one h
    have hp' : 0 < orderOf (a ^ j) := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by decide, h⟩)
    have hb := Nat.le_of_dvd (by decide : 0 < 4) hd
    interval_cases v : orderOf (a ^ j)
    · have h2 : orderOf (a ^ j) ∣ 2 := v.symm ▸ (by decide : 1 ∣ 2)
      exact (neg_ne_one hp (hj.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h2))).elim
    · have h2 : orderOf (a ^ j) ∣ 2 := by rw [v]
      exact (neg_ne_one hp (hj.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h2))).elim
    · omega
    · rfl
  rw [he]

private def ev {p : ℕ} (r : ZMod p) (hr : r ^ 2 = 2) : Q p →ₐ[ZMod p] ZMod p :=
  QuadraticAlgebra.lift ⟨r, by simpa [pow_two, smul_eq_mul] using hr⟩

private theorem ev_apply {p : ℕ} (r : ZMod p) (hr : r ^ 2 = 2) (z : Q p) :
    ev r hr z = z.re + z.im * r := by
  simp [ev, QuadraticAlgebra.lift, smul_eq_mul]

private theorem ev_u {p : ℕ} (r : ZMod p) (hr : r ^ 2 = 2) : ev r hr (u p) = 1 + r := by
  simp [ev_apply, u]

private theorem split_scalar {p : ℕ} [Fact p.Prime] (hp : 2 < p) (r : ZMod p)
    (hr : r ^ 2 = 2) :
    (∀ n, n < orderOf (u p) → (u p ^ n).im = 0 → n = 0) ↔ ¬ 4 ∣ orderOf (1+r) := by
  have hn1 := neg_ne_one hp
  constructor
  · intro h d
    let a : ZMod p := 1+r
    let D := orderOf a
    let n := D/2
    have ha : a ≠ 0 := by
      intro hz
      have hh : r = -1 := by dsimp [a] at hz; linear_combination hz
      rw [hh] at hr
      have hn : (0 : ZMod p) = (1 : ZMod p) := by linear_combination hr
      exact zero_ne_one hn
    have hD : 0 < D := by
      exact orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
        ⟨p-1, by omega, ZMod.pow_card_sub_one_eq_one ha⟩)
    have he : 2*n=D := by dsimp [n]; change 4 ∣ D at d; omega
    have hne : a ^ n ≠ 1 := fun hh => by
      have hd := orderOf_dvd_of_pow_eq_one hh
      change D ∣ n at hd
      have hn : 0 < n := by omega
      have := Nat.le_of_dvd hn hd
      omega
    have hs : (a ^ n)^2=1 := by rw [← pow_mul, mul_comm, he]; exact pow_orderOf_eq_one a
    have hneg : a ^ n = -1 := by
      rcases (sq_eq_sq_iff_eq_or_eq_neg (b := (1 : ZMod p))).mp (by simpa using hs) with h1|h1
      · exact (hne h1).elim
      · exact h1
    have hneven : Even n := by change 4 ∣ D at d; exact even_iff_two_dvd.mpr (by omega)
    have hr' : (-r)^2=2 := by simpa using hr
    have hprod : (1+r)*(1+(-r)) = (-1 : ZMod p) := by linear_combination -hr
    have ht : a ^ n * (1+(-r))^n = 1 := by
      rw [← mul_pow, show a*(1+(-r)) = -1 from hprod, hneven.neg_one_pow]
    have hneg' : (1+(-r))^n = (-1 : ZMod p) := by rw [hneg, neg_one_mul] at ht; linear_combination -ht
    have ee : ev r hr (u p ^ n) = -1 := by rw [map_pow, ev_u]; exact hneg
    have ee' : ev (-r) hr' (u p ^ n) = -1 := by rw [map_pow, ev_u]; exact hneg' 
    rw [ev_apply] at ee ee'
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro hz
      have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hz
      exact (not_le_of_gt hp) (Nat.le_of_dvd (by decide) hd)
    have hr0 : r ≠ 0 := by intro hz; rw [hz, zero_pow (by decide : (2:ℕ) ≠ 0)] at hr; exact h2 hr.symm
    have hzero : (u p ^ n).im = 0 := by
      have hz : (u p ^ n).im * (2*r) = 0 := by linear_combination ee - ee'
      exact (mul_eq_zero.mp hz).resolve_right (mul_ne_zero h2 hr0)
    have hd : D ∣ orderOf (u p) := by
      have ht := orderOf_map_dvd (ev r hr).toMonoidHom (u p)
      change orderOf (ev r hr (u p)) ∣ orderOf (u p) at ht
      simpa only [D,a,ev_u] using ht
    have hle := Nat.le_of_dvd (order_pos p) hd
    have hz := h n (by omega) hzero
    omega
  · intro hd n hn hi
    let t := (u p ^ n).re
    have ht : (1+r)^n = t := by
      rw [← ev_u r hr, ← map_pow, ev_apply, hi, zero_mul, add_zero]
    have hn' := map_pow (QuadraticAlgebra.norm (R := ZMod p) (a := 2) (b := 0)) (u p) n
    rw [norm_u, norm_def, hi] at hn'
    have hts : t^2=(-1 : ZMod p)^n := by simpa [t, pow_two] using hn'
    have h1 : t = 1 := by
      rcases Nat.even_or_odd n with he | ho
      · rw [he.neg_one_pow] at hts
        rcases (sq_eq_sq_iff_eq_or_eq_neg (b := (1 : ZMod p))).mp (by simpa using hts) with eq|eq
        · exact eq
        · obtain ⟨j,hj⟩ := he
          have hj' : ((1+r)^j)^2 = -1 := by rw [← pow_mul, mul_two, ← hj, ht, eq]
          exact (hd (four_dvd_square_neg hp hj')).elim
      · rw [ho.neg_one_pow] at hts
        exact (hd (four_dvd_square_neg hp (by rw [ht]; exact hts))).elim
    exact pow_injOn_Iio_orderOf hn (order_pos p) (by simpa using QuadraticAlgebra.ext h1 hi)
private def mat (p : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod p) := !![0, 1; 1, 2]

private theorem matrix_power (p n : ℕ) :
    mat p ^ n = !![(u p ^ n).re - (u p ^ n).im, (u p ^ n).im;
                    (u p ^ n).im, (u p ^ n).re + (u p ^ n).im] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ (mat p), ih, pow_succ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [mat, u, Matrix.mul_apply, Fin.sum_univ_two, QuadraticAlgebra.re_mul,
        QuadraticAlgebra.im_mul] <;> ring

private theorem matrix_scalar (p n : ℕ) :
    (∃ t : ZMod p, mat p ^ n = t • 1) ↔ (u p ^ n).im = 0 := by
  rw [matrix_power]
  constructor
  · rintro ⟨t, h⟩
    simpa [Matrix.smul_apply, Matrix.one_apply] using congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) => M 0 1) h
  · intro hi
    refine ⟨(u p ^ n).re, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hi, Matrix.smul_apply, Matrix.one_apply]

private theorem matrix_one (p n : ℕ) : mat p ^ n = 1 ↔ u p ^ n = 1 := by
  rw [matrix_power]
  constructor
  · intro h
    have hi : (u p ^ n).im = 0 := by
      simpa [Matrix.one_apply] using congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) => M 0 1) h
    have hr : (u p ^ n).re = 1 := by
      simpa [Matrix.one_apply, hi] using congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod p) => M 0 0) h
    exact QuadraticAlgebra.ext hr hi
  · intro h
    rw [h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

private theorem matrix_order (p : ℕ) : orderOf (mat p) = orderOf (u p) := by
  exact Nat.dvd_antisymm
    (orderOf_dvd_of_pow_eq_one ((matrix_one p _).mpr (pow_orderOf_eq_one (u p))))
    (orderOf_dvd_of_pow_eq_one ((matrix_one p _).mp (pow_orderOf_eq_one (mat p))))

private theorem no_scalar_two : ∀ n, n < orderOf (u 2) → (u 2 ^ n).im = 0 → n = 0 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have he : orderOf (u 2) = 2 := by
    apply (orderOf_eq_iff (by decide : 0 < 2)).mpr
    constructor
    · ext <;> decide
    · intro m hm hm0
      have hm1 : m = 1 := by omega
      subst m
      intro h
      have hc : (1 : ZMod 2) = 0 := by simpa [u] using congrArg QuadraticAlgebra.im h
      exact one_ne_zero hc
  intro n hn hi
  rw [he] at hn
  interval_cases n
  · rfl
  · simp [u] at hi
private theorem frobenius_norm {p : ℕ} [Fact p.Prime] (hout : p % 8 = 3 ∨ p % 8 = 5) :
    u p ^ (p + 1) = -1 := by
  have hp2 : 2 < p := by omega
  have hns : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff (by omega : p ≠ 2)]
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact (not_le_of_gt hp2) (Nat.le_of_dvd (by decide) hd)
  have he : (2 : ZMod p) ^ (p / 2) = -1 := by
    rcases ZMod.pow_div_two_eq_neg_one_or_one p h2 with h | h
    · exact (hns ((ZMod.euler_criterion p h2).mpr h)).elim
    · exact h
  letI : CharP (Q p) p := charP_of_injective_ringHom
    (f := algebraMap (ZMod p) (Q p)) (fun _ _ h => congrArg QuadraticAlgebra.re h) p
  let w : Q p := omega
  have hw : w ^ 2 = algebraMap (ZMod p) (Q p) 2 := by
    ext <;> simp [w, pow_two, QuadraticAlgebra.omega_mul_omega_eq_mk]
  have hwp : w ^ p = -w := by
    calc
      w ^ p = w ^ (2 * (p / 2) + 1) := congrArg (w ^ ·) (by omega)
      _ = -w := by rw [pow_succ, pow_mul, hw, ← map_pow, he, map_neg, map_one, neg_one_mul]
  have hU : u p = 1 + w := by ext <;> simp [u, w]
  rw [pow_succ, hU, add_pow_char, one_pow, hwp]
  ext <;> simp [w, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring


open QuadraticAlgebra

private theorem scalar_nonsplit {p : ℕ} [Fact p.Prime] (h8 : p % 8 = 3 ∨ p % 8 = 5) :
    ¬ (∀ n, n < orderOf (u p) → (u p ^ n).im = 0 → n = 0) := by
  have hn1 : (-1 : Q p) ≠ 1 := by
    letI : Fact (2 < p) := ⟨by omega⟩
    exact fun h => (CharP.neg_one_ne_one (ZMod p) p) (congrArg QuadraticAlgebra.re h)
  let j := (p+1) % orderOf (u p)
  have hj : u p ^ j = -1 := (pow_mod_orderOf _ _).trans (frobenius_norm h8)
  intro h
  have h0 := h j (Nat.mod_lt _ (order_pos p)) (by simp [hj])
  exact (hn1 (by simpa [h0] using hj.symm))
private theorem root_nonzero {p : ℕ} [Fact p.Prime] {r : ZMod p} (hr : r^2=2) : 1+r ≠ 0 := by
  intro h
  have he : r = -1 := by linear_combination h
  rw [he] at hr
  have hh : (1 : ZMod p) = 2 := by simpa using hr
  have hn : (0 : ZMod p) = (1 : ZMod p) := by linear_combination hh
  exact zero_ne_one hn

private theorem classify_scalar (p : ℕ) (hp : p.Prime) :
    (∀ n, n < orderOf (u p) → (u p ^ n).im = 0 → n = 0) ↔
    p = 2 ∨ p % 8 = 7 ∨ (p % 8 = 1 ∧ ∃ r : ZMod p, r ^ 2 = 2 ∧ ¬ 4 ∣ orderOf (1 + r)) := by
  subst_vars
  by_cases h2 : p = 2
  · subst p
    exact ⟨fun _ => Or.inl rfl, fun _ => no_scalar_two⟩
  letI : Fact p.Prime := ⟨hp⟩
  have hp2 := hp.two_le
  have hodd : p % 2 = 1 := by obtain ⟨k,hk⟩ := hp.odd_of_ne_two h2; omega
  by_cases h7 : p % 8 = 7
  · obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_two_iff h2).mpr (.inr h7)
    have hr' : r ^ 2 = 2 := by simpa [pow_two] using hr.symm
    have hd : ¬ 4 ∣ orderOf (1+r) := by
      intro hd
      have hd' := dvd_trans hd (ZMod.orderOf_dvd_card_sub_one (root_nonzero hr'))
      omega
    simp only [h7, true_or, or_true, iff_true]
    exact (split_scalar (by omega) r hr').mpr hd
  by_cases h1 : p % 8 = 1
  · constructor
    · intro h
      obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_two_iff h2).mpr (.inl h1)
      have hr' : r ^ 2 = 2 := by simpa [pow_two] using hr.symm
      exact Or.inr (Or.inr ⟨h1,r,hr',(split_scalar (by omega) r hr').mp h⟩)
    · rintro (he | he | ⟨_,r,hr,hd⟩)
      · exact (h2 he).elim
      · exact (h7 he).elim
      · exact (split_scalar (by omega) r hr).mpr hd
  · simp only [h2,h7,h1,false_or,false_and,iff_false]
    exact scalar_nonsplit (by omega)

private theorem lifted : OMA.R_oeis_a309580_R1.H1 := by
  intro p hp
  change ((∀ n : ℕ, n < orderOf (mat p) → (∃ t : ZMod p, mat p ^ n = t • 1) → n = 0) ↔ _)
  simp_rw [matrix_order, matrix_scalar]
  exact classify_scalar p hp

end Dec02A309580

theorem OMA.solution : OMA.R_oeis_a309580_R1.H1 := Dec02A309580.lifted
