import OMAStatements.S_mo_177482
import Mathlib

/-!
# Proof for MO 177482 (Prüfer 2-group as an infinite group with linearly ordered subgroups)

We take the Prüfer 2-group `G = {z ∈ ℂˣ | ∃ n : ℕ, z ^ (2 ^ n) = 1}`. It is infinite via the
roots of unity `exp (2 * π * I / 2^n)`, and any two subgroups `H, K ≤ G` are comparable by
comparing the 2-adic valuation of the order of generators inside a common `2^N`-th root subgroup.
-/

private lemma pow_two_pow_of_le {z : ℂˣ} {m k : ℕ} (hmk : m ≤ k)
    (hm : z ^ (2 ^ m) = 1) : z ^ (2 ^ k) = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  rw [pow_add, pow_mul, hm, one_pow]

private lemma exists_pow_two_mul_odd :
    ∀ m : ℕ, m ≠ 0 → ∃ v o : ℕ, Odd o ∧ m = 2 ^ v * o := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm0
    rcases Nat.even_or_odd m with ⟨k, hk⟩ | hodd
    · have hk0 : k ≠ 0 := by omega
      have hkm : k < m := by omega
      obtain ⟨v, o, ho, hk_eq⟩ := ih k hkm hk0
      refine ⟨v + 1, o, ho, ?_⟩
      calc
        m = k + k := hk
        _ = 2 * (2 ^ v * o) := by rw [hk_eq]; ring
        _ = 2 ^ (v + 1) * o := by rw [pow_succ']; ring
    · exact ⟨0, m, hodd, by simp⟩

/-- Proof of `OMA.S_mo_177482.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_177482.main := by
  let G : Subgroup ℂˣ :=
    { carrier := {z : ℂˣ | ∃ n : ℕ, z ^ (2 ^ n) = 1}
      mul_mem' := by
        rintro x y ⟨m, hm⟩ ⟨n, hn⟩
        refine ⟨max m n, ?_⟩
        rw [mul_pow, pow_two_pow_of_le (le_max_left m n) hm,
          pow_two_pow_of_le (le_max_right m n) hn, one_mul]
      one_mem' := ⟨0, one_pow _⟩
      inv_mem' := by
        rintro x ⟨n, hn⟩
        exact ⟨n, by rw [inv_pow, hn, inv_one]⟩ }
  refine ⟨G, ?_, ?_⟩
  · let u : ℕ → ℂˣ := fun n =>
      Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (2 ^ n : ℕ))) (Complex.exp_ne_zero _)
    have hu_pow : ∀ n : ℕ, u n ^ (2 ^ n) = 1 := by
      intro n
      apply Units.ext
      dsimp only [u]
      simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one]
      rw [← Complex.exp_nat_mul]
      have hne : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n (by norm_num))
      have harg :
          ((2 ^ n : ℕ) : ℂ) * (2 * ↑Real.pi * Complex.I / ((2 ^ n : ℕ) : ℂ)) =
            2 * ↑Real.pi * Complex.I :=
        mul_div_cancel₀ _ hne
      rw [harg]
      exact Complex.exp_two_pi_mul_I
    let f : ℕ → G := fun n => ⟨u n, n, hu_pow n⟩
    have hf_lt : ∀ m n : ℕ, m < n → f m ≠ f n := by
      intro m n hmn heq
      have hpow : (u n : ℂ) ^ (2 ^ m) = 1 := by
        have hum : (u n : ℂ) = (u m : ℂ) := by
          have := congr_arg (fun g : G => (g : ℂˣ)) heq
          exact congr_arg Units.val this.symm
        rw [hum]
        exact congr_arg Units.val (hu_pow m)
      obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = m + k + 1 := ⟨n - m - 1, by omega⟩
      have hexp :
          Complex.exp (2 * ↑Real.pi * Complex.I / ((2 ^ (k + 1) : ℕ) : ℂ)) = 1 := by
        rw [← hpow, Units.val_mk0, ← Complex.exp_nat_mul]
        congr 1
        rw [Nat.add_assoc m k 1, pow_add 2 m (k + 1)]
        push_cast
        have hm0 : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
        have hk0 : (2 : ℂ) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) (by norm_num)
        field_simp [hm0, hk0]
      obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.mp hexp
      have hpi : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hdiv :
          (1 : ℂ) / ((2 ^ (k + 1) : ℕ) : ℂ) = (z : ℂ) := by
        apply mul_left_cancel₀ hpi
        calc
          2 * ↑Real.pi * Complex.I * (1 / ((2 ^ (k + 1) : ℕ) : ℂ))
              = 2 * ↑Real.pi * Complex.I / ((2 ^ (k + 1) : ℕ) : ℂ) := by ring
          _ = ↑z * (2 * ↑Real.pi * Complex.I) := hz
          _ = 2 * ↑Real.pi * Complex.I * ↑z := by ring
      have hmul : (1 : ℂ) = (z : ℂ) * ((2 ^ (k + 1) : ℕ) : ℂ) := by
        have hk0 : ((2 ^ (k + 1) : ℕ) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (pow_ne_zero (k + 1) (by norm_num))
        exact (div_eq_iff hk0).mp hdiv
      have hmul_re := congr_arg Complex.re hmul
      simp only [Complex.one_re, Complex.mul_re, Complex.intCast_re,
        Complex.intCast_im, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero] at hmul_re
      have hZ : (1 : ℤ) = z * ((2 ^ (k + 1) : ℕ) : ℤ) := by exact_mod_cast hmul_re
      have hdvd : (2 : ℤ) ∣ 1 := by
        refine ⟨z * (2 ^ k : ℤ), ?_⟩
        rw [hZ, pow_succ']
        push_cast
        ring
      norm_num at hdvd
    have hf_inj : Function.Injective f := by
      intro m n hmn
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · exact False.elim (hf_lt m n hlt hmn)
      · rfl
      · exact False.elim (hf_lt n m hgt hmn.symm)
    exact Infinite.of_injective f hf_inj
  · intro H K
    by_cases hHK : H ≤ K
    · exact Or.inl hHK
    · right
      rw [SetLike.not_le_iff_exists] at hHK
      obtain ⟨x, hxH, hxK⟩ := hHK
      have hx1 : x ≠ 1 := by
        intro hx1
        subst hx1
        exact hxK K.one_mem
      intro y hyK
      by_cases hy1 : y = 1
      · subst hy1
        exact H.one_mem
      obtain ⟨nx, hnx⟩ := x.2
      obtain ⟨ny, hny⟩ := y.2
      let N := max nx ny
      have hN0 : 2 ^ N ≠ 0 := pow_ne_zero N (by norm_num)
      have hxN : (x : ℂˣ) ^ (2 ^ N) = 1 := pow_two_pow_of_le (le_max_left nx ny) hnx
      have hyN : (y : ℂˣ) ^ (2 ^ N) = 1 := pow_two_pow_of_le (le_max_right nx ny) hny
      let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (2 ^ N : ℕ))
      have hprim : IsPrimitiveRoot ω (2 ^ N) := Complex.isPrimitiveRoot_exp (2 ^ N) hN0
      have : NeZero (2 ^ N) := ⟨hN0⟩
      have hxC : ((x : ℂˣ) : ℂ) ^ (2 ^ N) = 1 := by
        simpa using congr_arg Units.val hxN
      have hyC : ((y : ℂˣ) : ℂ) ^ (2 ^ N) = 1 := by
        simpa using congr_arg Units.val hyN
      obtain ⟨a, _, ha⟩ := hprim.eq_pow_of_pow_eq_one hxC
      obtain ⟨b, _, hb⟩ := hprim.eq_pow_of_pow_eq_one hyC
      have ha0 : a ≠ 0 := by
        intro h0
        subst h0
        rw [pow_zero] at ha
        exact hx1 (Subtype.ext (Units.ext ha.symm))
      have hb0 : b ≠ 0 := by
        intro h0
        subst h0
        rw [pow_zero] at hb
        exact hy1 (Subtype.ext (Units.ext hb.symm))
      obtain ⟨va, oa, hoa, ha_eq⟩ := exists_pow_two_mul_odd a ha0
      obtain ⟨vb, ob, hob, hb_eq⟩ := exists_pow_two_mul_odd b hb0
      let ωu : ℂˣ := Units.mk0 ω (hprim.ne_zero hN0)
      have hωu_pow : ωu ^ (2 ^ N) = 1 := Units.ext (by
        dsimp only [ωu]
        simpa using hprim.pow_eq_one)
      have hωu_zpow : ∀ (e : ℤ), ωu ^ (e * (2 ^ N : ℤ)) = 1 := by
        intro e
        rw [mul_comm, zpow_mul]
        have : ωu ^ (2 ^ N : ℤ) = 1 := by
          norm_cast
        rw [this, one_zpow]
      have gen_of_odd : ∀ (g : G) (v o : ℕ), Odd o → ((g : ℂˣ) : ℂ) = ω ^ (2 ^ v * o) →
          ∃ u : ℤ, (g : ℂˣ) ^ u = ωu ^ (2 ^ v : ℤ) := by
        intro g v o ho hg
        have hndvd : ¬ 2 ∣ o := by
          rw [Nat.odd_iff] at ho
          omega
        have hcop : Nat.Coprime o (2 ^ N) :=
          Nat.Coprime.pow_right N (Nat.prime_two.coprime_iff_not_dvd.mpr hndvd).symm
        have hbez : (1 : ℤ) = (o : ℤ) * Nat.gcdA o (2 ^ N) + (2 ^ N : ℤ) * Nat.gcdB o (2 ^ N) := by
          have := Nat.gcd_eq_gcd_ab o (2 ^ N)
          rw [hcop.gcd_eq_one] at this
          exact_mod_cast this
        refine ⟨Nat.gcdA o (2 ^ N), ?_⟩
        have hg_u : (g : ℂˣ) = ωu ^ ((2 ^ v * o : ℕ) : ℤ) := by
          apply Units.ext
          rw [zpow_natCast]
          dsimp only [ωu]
          simpa using hg
        rw [hg_u, ← zpow_mul]
        have hexp :
            ((2 ^ v * o : ℕ) : ℤ) * Nat.gcdA o (2 ^ N) =
              (2 ^ v : ℤ) + (-(2 ^ v : ℤ) * Nat.gcdB o (2 ^ N)) * (2 ^ N : ℤ) := by
          push_cast
          linear_combination (2 ^ v : ℤ) * hbez.symm
        rw [hexp, zpow_add, hωu_zpow, mul_one]
      have hx_eq : ((x : ℂˣ) : ℂ) = ω ^ (2 ^ va * oa) := ha_eq ▸ ha.symm
      have hy_eq : ((y : ℂˣ) : ℂ) = ω ^ (2 ^ vb * ob) := hb_eq ▸ hb.symm
      rcases le_total va vb with hv | hv
      · obtain ⟨ux, hux⟩ := gen_of_odd x va oa hoa hx_eq
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hv
        let expY : ℤ := ux * ((2 ^ d * ob : ℕ) : ℤ)
        have hy_zpow : y = x ^ expY := by
          apply Subtype.ext
          apply Units.ext
          have hl : ((y : ℂˣ) : ℂ) = ω ^ (2 ^ va * (2 ^ d * ob)) := by
            rw [hy_eq, hd, pow_add, mul_assoc]
          have hr : (((x ^ expY : G) : ℂˣ) : ℂ) = ω ^ (2 ^ va * (2 ^ d * ob)) := by
            have hxe : ((x ^ expY : G) : ℂˣ) = (x : ℂˣ) ^ expY := Subgroup.coe_zpow G x expY
            rw [hxe]
            dsimp only [expY]
            rw [zpow_mul, hux, ← zpow_mul]
            have : (2 ^ va : ℤ) * ((2 ^ d * ob : ℕ) : ℤ) = ((2 ^ va * (2 ^ d * ob) : ℕ) : ℤ) := by
              push_cast
              rfl
            rw [this, zpow_natCast]
            simp [ωu]
          exact hl.trans hr.symm
        rw [hy_zpow]
        exact zpow_mem hxH expY
      · obtain ⟨uy, huy⟩ := gen_of_odd y vb ob hob hy_eq
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hv
        let expX : ℤ := uy * ((2 ^ d * oa : ℕ) : ℤ)
        have hx_zpow : x = y ^ expX := by
          apply Subtype.ext
          apply Units.ext
          have hl : ((x : ℂˣ) : ℂ) = ω ^ (2 ^ vb * (2 ^ d * oa)) := by
            rw [hx_eq, hd, pow_add, mul_assoc]
          have hr : (((y ^ expX : G) : ℂˣ) : ℂ) = ω ^ (2 ^ vb * (2 ^ d * oa)) := by
            have hye : ((y ^ expX : G) : ℂˣ) = (y : ℂˣ) ^ expX := Subgroup.coe_zpow G y expX
            rw [hye]
            dsimp only [expX]
            rw [zpow_mul, huy, ← zpow_mul]
            have : (2 ^ vb : ℤ) * ((2 ^ d * oa : ℕ) : ℤ) = ((2 ^ vb * (2 ^ d * oa) : ℕ) : ℤ) := by
              push_cast
              rfl
            rw [this, zpow_natCast]
            simp [ωu]
          exact hl.trans hr.symm
        exfalso
        apply hxK
        rw [hx_zpow]
        exact zpow_mem hyK expX
