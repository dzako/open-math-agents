import OMAReductions.R_oeis_a267824_R1
import Mathlib

/-!
# Proof of `oeis-a267824.R1.H1` (Kazandzidis congruence modulo `p^6`)

For every prime `p ≥ 5`,
`(2 * p ^ 2 - 1).choose (p ^ 2 - 1) ≡ (2 * p - 1).choose (p - 1) [MOD p ^ 6]`.

By `choose_mul_step_identity` with `a = p`, it suffices to show
`∏_{j ∈ S} (p ^ 2 + j) ≡ ∏_{j ∈ S} j [MOD p ^ 6]`
where `S = {j ∈ [1, p^2) | ¬ p ∣ j}`.
Pairing `j` with `p^2 - j` gives `(p^2 + j)(p^2 + (p^2 - j)) = j(p^2 - j) + 2 p^4`.
Since `(2 p^4)^2 = 4 p^8 ≡ 0 (mod p^6)`, expanding the product modulo `p^6` leaves only
the linear term `2 p^4 ∑_{j ∈ S_half} ∏_{y ≠ j} y(p^2 - y)`. Modulo `p^2`, this sum is
`-P_half * ∑_{j ∈ S_half} j^{-2}`, and `2 ∑_{j ∈ S_half} j^{-2} = ∑_{u ∈ (ZMod p^2)ˣ} u^{-2}
= ∑_{u ∈ (ZMod p^2)ˣ} u^2 = ∑_{j ∈ S} j^2 ≡ 0 (mod p^2)` for `p ≥ 5`.
-/

namespace OMA.E_oeis_a267824_R1_H1

open OMA.R_oeis_a267824_R1

private lemma prod_add_sq_zero {α R : Type*} [DecidableEq α] [CommRing R]
    {c : R} (hc : c ^ 2 = 0) (T : Finset α) (a : α → R) :
    ∏ x ∈ T, (a x + c) = (∏ x ∈ T, a x) + c * ∑ x ∈ T, ∏ y ∈ T.erase x, a y := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert t s ht ih =>
    rw [Finset.prod_insert ht, ih, Finset.prod_insert ht, Finset.sum_insert ht,
      Finset.erase_insert ht]
    have hterm : ∑ x ∈ s, ∏ y ∈ (insert t s).erase x, a y =
        a t * ∑ x ∈ s, ∏ y ∈ s.erase x, a y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxt : x ≠ t := fun h => ht (h ▸ hx)
      have her : (insert t s).erase x = insert t (s.erase x) := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hyx, rfl | hys⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, hys⟩
        · rintro (rfl | ⟨hyx, hys⟩)
          · exact ⟨hxt.symm, Or.inl rfl⟩
          · exact ⟨hyx, Or.inr hys⟩
      rw [her, Finset.prod_insert (fun h => ht (Finset.mem_of_mem_erase h))]
    rw [hterm]
    have hc2 : c * c = 0 := by simpa [sq] using hc
    linear_combination (∑ x ∈ s, ∏ y ∈ s.erase x, a y) * hc2

private lemma six_mul_sum_range_sq (m : ℕ) :
    6 * ∑ j ∈ Finset.range m, j ^ 2 = m * (m - 1) * (2 * m - 1) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases k with
    | zero => simp
    | succ r =>
      simp only [Nat.add_sub_cancel]
      have h1 : 2 * (r + 1 + 1) - 1 = 2 * r + 3 := by omega
      have h2 : 2 * (r + 1) - 1 = 2 * r + 1 := by omega
      rw [h1, h2]
      ring

private lemma sq_dvd_sum_coprime_sq (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    p ^ 2 ∣ ∑ j ∈ (Finset.Ico 1 (p ^ 2)).filter (fun j => ¬ p ∣ j), j ^ 2 := by
  have hp2_pos : 1 ≤ p ^ 2 := by nlinarith
  have hrange : Finset.range (p ^ 2) = insert 0 (Finset.Ico 1 (p ^ 2)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hsum_eq : ∑ j ∈ Finset.range (p ^ 2), j ^ 2 = ∑ j ∈ Finset.Ico 1 (p ^ 2), j ^ 2 := by
    rw [hrange, Finset.sum_insert (by simp)]
    simp
  have htot6 : p ^ 2 ∣ 6 * ∑ j ∈ Finset.range (p ^ 2), j ^ 2 := by
    rw [six_mul_sum_range_sq]
    exact dvd_mul_of_dvd_left (dvd_mul_right (p ^ 2) _) _
  have hcop6 : Nat.Coprime (p ^ 2) 6 := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left 2
    intro hd
    have hp_le : p ≤ 6 := Nat.le_of_dvd (by norm_num) hd
    have hp_eq : p = 5 ∨ p = 6 := by omega
    rcases hp_eq with rfl | rfl
    · exact absurd hd (by decide)
    · exact absurd hp (by decide)
  have htot : p ^ 2 ∣ ∑ j ∈ Finset.Ico 1 (p ^ 2), j ^ 2 := by
    rw [← hsum_eq]
    exact hcop6.dvd_of_dvd_mul_left htot6
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (p ^ 2))
    (fun j => p ∣ j) (fun j => j ^ 2)
  have hmult : p ^ 2 ∣ ∑ j ∈ (Finset.Ico 1 (p ^ 2)).filter (fun j => p ∣ j), j ^ 2 := by
    refine Finset.dvd_sum fun j hj => ?_
    exact pow_dvd_pow_of_dvd (Finset.mem_filter.mp hj).2 2
  rw [← hsplit] at htot
  exact (Nat.dvd_add_right hmult).mp htot

private lemma sum_units_sq_eq_zero (p : ℕ) [NeZero (p ^ 2)] (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    ∑ u : (ZMod (p ^ 2))ˣ, ((u : ZMod (p ^ 2)) ^ 2) = 0 := by
  set S := (Finset.Ico 1 (p ^ 2)).filter (fun j => ¬ p ∣ j)
  have hbij : ∑ u : (ZMod (p ^ 2))ˣ, ((u : ZMod (p ^ 2)) ^ 2) =
      ∑ j ∈ S, (j : ZMod (p ^ 2)) ^ 2 := by
    refine Finset.sum_bij (fun u _ => (u : ZMod (p ^ 2)).val) ?_ ?_ ?_ ?_
    · intro u _
      have hcop : Nat.Coprime (u : ZMod (p ^ 2)).val (p ^ 2) := ZMod.val_coe_unit_coprime u
      have hnd : ¬ p ∣ (u : ZMod (p ^ 2)).val := by
        intro hd
        have hd1 : p ∣ Nat.gcd (u : ZMod (p ^ 2)).val (p ^ 2) :=
          Nat.dvd_gcd hd (dvd_pow_self p (by decide))
        rw [hcop.gcd_eq_one] at hd1
        exact hp.not_dvd_one hd1
      have hpos : 0 < (u : ZMod (p ^ 2)).val := by
        by_contra h0
        have : (u : ZMod (p ^ 2)).val = 0 := by omega
        exact hnd (this ▸ dvd_zero p)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpos, ZMod.val_lt _⟩, hnd⟩
    · intro u₁ _ u₂ _ h
      exact Units.ext (ZMod.val_injective (p ^ 2) h)
    · intro j hj
      have hj' := Finset.mem_filter.mp hj
      have hlt : j < p ^ 2 := (Finset.mem_Ico.mp hj'.1).2
      have hcop : Nat.Coprime j (p ^ 2) := ((hp.coprime_iff_not_dvd.mpr hj'.2).symm).pow_right 2
      refine ⟨ZMod.unitOfCoprime j hcop, Finset.mem_univ _, ?_⟩
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hlt]
    · intro u _
      rw [ZMod.natCast_zmod_val]
  rw [hbij]
  have hcast : ∑ j ∈ S, (j : ZMod (p ^ 2)) ^ 2 = ((∑ j ∈ S, j ^ 2 : ℕ) : ZMod (p ^ 2)) := by
    push_cast; rfl
  rw [hcast, ZMod.natCast_eq_zero_iff]
  exact sq_dvd_sum_coprime_sq p hp hp5

private lemma prod_Ico_add_modEq_six (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p) :
    (∏ j ∈ (Finset.Ico 1 (p ^ 2)).filter (fun j => ¬ p ∣ j), (p ^ 2 + j)) ≡
      (∏ j ∈ (Finset.Ico 1 (p ^ 2)).filter (fun j => ¬ p ∣ j), j) [MOD p ^ 6] := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  set N := p ^ 2 with hN_def
  set S := (Finset.Ico 1 N).filter (fun j => ¬ p ∣ j) with hS_def
  set Sh := S.filter (fun j => 2 * j < N) with hSh_def
  have hp_dvd_N : p ∣ N := dvd_pow_self p (by decide)
  have hN_odd : Odd N := (hp.odd_of_ne_two (by omega)).pow
  have hno_mid : ∀ j ∈ S, 2 * j ≠ N := by
    intro j _ h2j
    obtain ⟨m, hm⟩ := hN_odd
    omega
  have hsub_mem : ∀ j ∈ S, N - j ∈ S := by
    intro j hj
    simp only [hS_def, Finset.mem_filter, Finset.mem_Ico] at hj ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    intro hdvd
    have h1 : p ∣ N - (N - j) := Nat.dvd_sub hp_dvd_N hdvd
    rw [Nat.sub_sub_self (by omega)] at h1
    exact hj.2 h1
  have hpair_prod : ∀ f : ℕ → ℕ,
      ∏ j ∈ S, f j = ∏ j ∈ Sh, (f j * f (N - j)) := by
    intro f
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun j => 2 * j < N) f]
    rw [Finset.prod_mul_distrib]
    congr 1
    symm
    refine Finset.prod_bij (fun j _ => N - j) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := Finset.mem_filter.mp hj
      have hjS := Finset.mem_filter.mp hj'.1
      have hjI := Finset.mem_Ico.mp hjS.1
      exact Finset.mem_filter.mpr ⟨hsub_mem j hj'.1, by omega⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj₁).1).1
      have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj₂).1).1
      omega
    · intro j hj
      have hj' := Finset.mem_filter.mp hj
      have hjI := Finset.mem_Ico.mp (Finset.mem_filter.mp hj'.1).1
      have hne := hno_mid j hj'.1
      refine ⟨N - j, Finset.mem_filter.mpr ⟨hsub_mem j hj'.1, by omega⟩,
        Nat.sub_sub_self (by omega)⟩
    · intro _ _; rfl
  have hpair_sum : ∀ f : ℕ → ZMod N,
      ∑ j ∈ S, f j = ∑ j ∈ Sh, (f j + f (N - j)) := by
    intro f
    rw [← Finset.sum_filter_add_sum_filter_not S (fun j => 2 * j < N) f]
    rw [Finset.sum_add_distrib]
    congr 1
    symm
    refine Finset.sum_bij (fun j _ => N - j) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := Finset.mem_filter.mp hj
      have hjI := Finset.mem_Ico.mp (Finset.mem_filter.mp hj'.1).1
      exact Finset.mem_filter.mpr ⟨hsub_mem j hj'.1, by omega⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj₁).1).1
      have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj₂).1).1
      omega
    · intro j hj
      have hj' := Finset.mem_filter.mp hj
      have hjI := Finset.mem_Ico.mp (Finset.mem_filter.mp hj'.1).1
      have hne := hno_mid j hj'.1
      refine ⟨N - j, Finset.mem_filter.mpr ⟨hsub_mem j hj'.1, by omega⟩,
        Nat.sub_sub_self (by omega)⟩
    · intro _ _; rfl
  -- Step 1: Prove p^2 divides the linear coefficient ∑_{x ∈ Sh} ∏_{y ∈ Sh.erase x} y * (N - y).
  have hlin_dvd : N ∣ ∑ x ∈ Sh, ∏ y ∈ Sh.erase x, (y * (N - y)) := by
    rw [← ZMod.natCast_eq_zero_iff]
    let invU : ℕ → ZMod N := fun j =>
      if h : ¬ p ∣ j then
        (((ZMod.unitOfCoprime j (((hp.coprime_iff_not_dvd.mpr h).symm).pow_right 2))⁻¹ : (ZMod N)ˣ) : ZMod N)
      else 0
    have hmul_inv : ∀ j ∈ S, (j : ZMod N) * invU j = 1 := by
      intro j hj
      have hnd : ¬ p ∣ j := (Finset.mem_filter.mp hj).2
      have hinv : invU j =
          (((ZMod.unitOfCoprime j (((hp.coprime_iff_not_dvd.mpr hnd).symm).pow_right 2))⁻¹ : (ZMod N)ˣ) : ZMod N) := by
        dsimp only [invU]
        rw [dif_pos hnd]
      have hcoe : (j : ZMod N) =
          ((ZMod.unitOfCoprime j (((hp.coprime_iff_not_dvd.mpr hnd).symm).pow_right 2) : (ZMod N)ˣ) : ZMod N) :=
        (ZMod.coe_unitOfCoprime j _).symm
      rw [hcoe, hinv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hsub_cast : ∀ j ∈ S, ((N - j : ℕ) : ZMod N) = -(j : ZMod N) := by
      intro j hj
      have hjI := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
      have hadd : ((j + (N - j) : ℕ) : ZMod N) = (N : ZMod N) := by
        rw [Nat.add_sub_of_le (by omega)]
      rw [Nat.cast_add, ZMod.natCast_self] at hadd
      exact eq_neg_of_add_eq_zero_right hadd
    have hinv_sub : ∀ j ∈ S, invU (N - j) = -invU j := by
      intro j hj
      have h1 := hmul_inv j hj
      have h2 := hmul_inv (N - j) (hsub_mem j hj)
      rw [hsub_cast j hj] at h2
      calc invU (N - j) = invU (N - j) * ((j : ZMod N) * invU j) := by rw [h1, mul_one]
        _ = -((-(j : ZMod N)) * invU (N - j)) * invU j := by ring
        _ = -1 * invU j := by rw [h2]
        _ = -invU j := by ring
    have hsum_inv_S : ∑ j ∈ S, (invU j) ^ 2 = 0 := by
      have hbij : ∑ u : (ZMod N)ˣ, ((u⁻¹ : (ZMod N)ˣ) : ZMod N) ^ 2 =
          ∑ j ∈ S, (invU j) ^ 2 := by
        refine Finset.sum_bij (fun u _ => (u : ZMod N).val) ?_ ?_ ?_ ?_
        · intro u _
          have hcop : Nat.Coprime (u : ZMod N).val N := ZMod.val_coe_unit_coprime u
          have hnd : ¬ p ∣ (u : ZMod N).val := by
            intro hd
            have hd1 : p ∣ Nat.gcd (u : ZMod N).val N := Nat.dvd_gcd hd hp_dvd_N
            rw [hcop.gcd_eq_one] at hd1
            exact hp.not_dvd_one hd1
          have hpos : 0 < (u : ZMod N).val := by
            by_contra h0
            exact hnd ((by omega : (u : ZMod N).val = 0) ▸ dvd_zero p)
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpos, ZMod.val_lt _⟩, hnd⟩
        · intro u₁ _ u₂ _ h
          exact Units.ext (ZMod.val_injective N h)
        · intro j hj
          have hj' := Finset.mem_filter.mp hj
          have hlt : j < N := (Finset.mem_Ico.mp hj'.1).2
          have hcop : Nat.Coprime j N := ((hp.coprime_iff_not_dvd.mpr hj'.2).symm).pow_right 2
          refine ⟨ZMod.unitOfCoprime j hcop, Finset.mem_univ _, ?_⟩
          rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hlt]
        · intro u _
          have hcop : Nat.Coprime (u : ZMod N).val N := ZMod.val_coe_unit_coprime u
          have hnd : ¬ p ∣ (u : ZMod N).val := by
            intro hd
            have hd1 : p ∣ Nat.gcd (u : ZMod N).val N := Nat.dvd_gcd hd hp_dvd_N
            rw [hcop.gcd_eq_one] at hd1
            exact hp.not_dvd_one hd1
          have hu_eq : ZMod.unitOfCoprime (u : ZMod N).val (((hp.coprime_iff_not_dvd.mpr hnd).symm).pow_right 2) = u := by
            apply Units.ext
            rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
          have hinv : invU (u : ZMod N).val = ((u⁻¹ : (ZMod N)ˣ) : ZMod N) := by
            dsimp only [invU]
            rw [dif_pos hnd, hu_eq]
          rw [hinv]
      rw [← hbij]
      have hinv_eq : ∑ u : (ZMod N)ˣ, ((u⁻¹ : (ZMod N)ˣ) : ZMod N) ^ 2 =
          ∑ u : (ZMod N)ˣ, ((u : ZMod N) ^ 2) :=
        Equiv.sum_comp (Equiv.inv (ZMod N)ˣ) (fun u : (ZMod N)ˣ => ((u : ZMod N) ^ 2))
      rw [hinv_eq]
      exact sum_units_sq_eq_zero p hp hp5
    have hsum_inv_Sh : ∑ j ∈ Sh, (invU j) ^ 2 = 0 := by
      have h2 : (2 : ZMod N) * ∑ j ∈ Sh, (invU j) ^ 2 = 0 := by
        rw [← hsum_inv_S, hpair_sum (fun j => (invU j) ^ 2), Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjS := (Finset.mem_filter.mp hj).1
        rw [hinv_sub j hjS, neg_sq]
        ring
      have hcop2 : Nat.Coprime 2 N := (Nat.coprime_two_left.mpr (hp.odd_of_ne_two (by omega))).pow_right 2
      let u2 : (ZMod N)ˣ := ZMod.unitOfCoprime 2 hcop2
      have hu2 : ((u2 : (ZMod N)ˣ) : ZMod N) = (2 : ZMod N) := by
        simp [u2, ZMod.coe_unitOfCoprime]
      calc ∑ j ∈ Sh, (invU j) ^ 2
          = ((u2⁻¹ : (ZMod N)ˣ) : ZMod N) * ((2 : ZMod N) * ∑ j ∈ Sh, (invU j) ^ 2) := by
              rw [← mul_assoc, ← hu2, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
        _ = 0 := by rw [h2, mul_zero]
    set aN : ℕ → ZMod N := fun y => ((y * (N - y) : ℕ) : ZMod N)
    set Ph : ZMod N := ∏ y ∈ Sh, aN y
    have hcast_sum : ((∑ x ∈ Sh, ∏ y ∈ Sh.erase x, (y * (N - y)) : ℕ) : ZMod N) =
        ∑ x ∈ Sh, ∏ y ∈ Sh.erase x, aN y := by
      simp only [aN, Nat.cast_sum, Nat.cast_prod]
    rw [hcast_sum]
    have hterm : ∀ x ∈ Sh, ∏ y ∈ Sh.erase x, aN y = -Ph * (invU x) ^ 2 := by
      intro x hx
      have hxS := (Finset.mem_filter.mp hx).1
      have ha_eq : aN x = -((x : ZMod N) ^ 2) := by
        simp only [aN, Nat.cast_mul, hsub_cast x hxS]
        ring
      have hprod_inv : -(invU x) ^ 2 * aN x = 1 := by
        rw [ha_eq]
        have h1 := hmul_inv x hxS
        calc -(invU x) ^ 2 * -(x : ZMod N) ^ 2 = ((x : ZMod N) * invU x) ^ 2 := by ring
          _ = 1 := by rw [h1, one_pow]
      calc ∏ y ∈ Sh.erase x, aN y
          = 1 * ∏ y ∈ Sh.erase x, aN y := (one_mul _).symm
        _ = (-(invU x) ^ 2 * aN x) * ∏ y ∈ Sh.erase x, aN y := by rw [hprod_inv]
        _ = -(invU x) ^ 2 * (aN x * ∏ y ∈ Sh.erase x, aN y) := by ring
        _ = -(invU x) ^ 2 * Ph := by rw [Finset.mul_prod_erase Sh aN hx]
        _ = -Ph * (invU x) ^ 2 := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum_inv_Sh, mul_zero]
  -- Step 2: Expand Q = ∏_{j ∈ Sh} (j * (N - j) + 2 * N^2) in ZMod (p^6).
  rw [hpair_prod (fun j => N + j), hpair_prod (fun j => j)]
  rw [← ZMod.natCast_eq_natCast_iff]
  have hQ_eq : ∀ j ∈ Sh, (N + j) * (N + (N - j)) = j * (N - j) + 2 * N ^ 2 := by
    intro j hj
    have hjI := Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).1
    have hadd : j + (N - j) = N := Nat.add_sub_of_le (by omega)
    nlinarith
  rw [Finset.prod_congr rfl hQ_eq]
  push_cast
  have hc_sq : (2 * (N : ZMod (p ^ 6)) ^ 2) ^ 2 = 0 := by
    have hdiv : p ^ 6 ∣ 4 * N ^ 4 := by
      rw [hN_def]
      exact ⟨4 * p ^ 2, by ring⟩
    have h0 : ((4 * N ^ 4 : ℕ) : ZMod (p ^ 6)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    push_cast at h0
    calc (2 * (N : ZMod (p ^ 6)) ^ 2) ^ 2 = 4 * (N : ZMod (p ^ 6)) ^ 4 := by ring
      _ = 0 := h0
  rw [prod_add_sq_zero hc_sq]
  obtain ⟨k, hk⟩ := hlin_dvd
  have hlin_cast : (∑ x ∈ Sh, ∏ y ∈ Sh.erase x, ((y : ZMod (p ^ 6)) * ((N - y : ℕ) : ZMod (p ^ 6)))) =
      ((∑ x ∈ Sh, ∏ y ∈ Sh.erase x, (y * (N - y)) : ℕ) : ZMod (p ^ 6)) := by
    push_cast; rfl
  rw [hlin_cast, hk]
  have hzero : 2 * (N : ZMod (p ^ 6)) ^ 2 * ((N * k : ℕ) : ZMod (p ^ 6)) = 0 := by
    have hdiv : p ^ 6 ∣ 2 * N ^ 2 * (N * k) := by
      rw [hN_def]
      exact ⟨2 * k, by ring⟩
    have h0 : ((2 * N ^ 2 * (N * k) : ℕ) : ZMod (p ^ 6)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
    simpa [Nat.cast_mul, Nat.cast_pow] using h0
  rw [hzero, add_zero]

end OMA.E_oeis_a267824_R1_H1

open OMA.R_oeis_a267824_R1 OMA.E_oeis_a267824_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a267824_R1.H1 := by
  intro p hp hp5
  have hid := choose_mul_step_identity p p hp.pos hp.pos
  have hp2 : p * p = p ^ 2 := by ring
  rw [hp2] at hid
  set P := ∏ j ∈ (Finset.Ico 1 (p ^ 2)).filter (fun j => ¬ p ∣ j), j
  set Q := ∏ j ∈ (Finset.Ico 1 (p ^ 2)).filter (fun j => ¬ p ∣ j), (p ^ 2 + j)
  have hPQ : Q ≡ P [MOD p ^ 6] := prod_Ico_add_modEq_six p hp hp5
  have hmul : P * (2 * p ^ 2 - 1).choose (p ^ 2 - 1) ≡
      P * (2 * p - 1).choose (p - 1) [MOD p ^ 6] := by
    rw [hid]
    calc (2 * p - 1).choose (p - 1) * Q
        ≡ (2 * p - 1).choose (p - 1) * P [MOD p ^ 6] := Nat.ModEq.mul_left _ hPQ
      _ = P * (2 * p - 1).choose (p - 1) := mul_comm _ _
  have hcop : Nat.Coprime (p ^ 6) P := by
    refine Nat.Coprime.prod_right fun j hj => ?_
    exact (hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hj).2).pow_left 6
  exact Nat.ModEq.cancel_left_of_coprime hcop hmul
