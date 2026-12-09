import OMAStatements.S_mo_484164

namespace OMA.P_mo_484164

open OMA.S_mo_484164

private lemma two_three_indep :
    ∀ m n : ℤ, (2 : ℂ) ^ m * (3 : ℂ) ^ n = 1 → m = 0 ∧ n = 0 := by
  have hq : ∀ m n : ℤ, (2 : ℚ) ^ m * (3 : ℚ) ^ n = 1 → m = 0 ∧ n = 0 := by
    have hpos : ∀ (a b : ℤ), 0 ≤ a → 0 ≤ b →
        (2 : ℚ) ^ a * (3 : ℚ) ^ b = 1 → a = 0 ∧ b = 0 := by
      intro a b ha hb h
      rcases ha.eq_or_lt with rfl | ha_pos
      · simp only [zpow_zero, one_mul] at h
        rcases hb.eq_or_lt with rfl | hb_pos
        · exact ⟨rfl, rfl⟩
        · have hlt : (1 : ℚ) < (3 : ℚ) ^ b := by
            have hm : b = ((b - 1).toNat + 1 : ℕ) := by omega
            rw [hm, zpow_natCast]
            exact one_lt_pow₀ (by norm_num : (1 : ℚ) < 3) (Nat.succ_ne_zero _)
          linarith
      · have h2 : (1 : ℚ) < (2 : ℚ) ^ a := by
          have hm : a = ((a - 1).toNat + 1 : ℕ) := by omega
          rw [hm, zpow_natCast]
          exact one_lt_pow₀ (by norm_num : (1 : ℚ) < 2) (Nat.succ_ne_zero _)
        have h3 : (1 : ℚ) ≤ (3 : ℚ) ^ b := by
          have hm : b = (b.toNat : ℤ) := by omega
          rw [hm, zpow_natCast]
          exact one_le_pow₀ (by norm_num : (1 : ℚ) ≤ 3)
        have hmul : (1 : ℚ) < (2 : ℚ) ^ a * (3 : ℚ) ^ b := by nlinarith
        linarith
    have hcross : ∀ (a b : ℕ), 0 < a → 0 < b → (2 : ℚ) ^ a ≠ (3 : ℚ) ^ b := by
      intro a b ha hb h
      have hnat : (2 : ℕ) ^ a = 3 ^ b := by exact_mod_cast h
      have hdvd : 2 ∣ 3 ^ b := hnat ▸ dvd_pow_self 2 ha.ne'
      have hdvd23 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two hdvd
      norm_num at hdvd23
    have inv_eq_one : ∀ a b : ℤ, (2 : ℚ) ^ a * (3 : ℚ) ^ b = 1 →
        (2 : ℚ) ^ (-a) * (3 : ℚ) ^ (-b) = 1 := by
      intro a b hab
      have h2 : (2 : ℚ) ^ (-a) * (2 : ℚ) ^ a = 1 := by
        rw [← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), neg_add_cancel, zpow_zero]
      have h3 : (3 : ℚ) ^ (-b) * (3 : ℚ) ^ b = 1 := by
        rw [← zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0), neg_add_cancel, zpow_zero]
      calc
        (2 : ℚ) ^ (-a) * (3 : ℚ) ^ (-b) =
            ((2 : ℚ) ^ (-a) * (3 : ℚ) ^ (-b)) * ((2 : ℚ) ^ a * (3 : ℚ) ^ b) := by
          rw [hab, mul_one]
        _ = ((2 : ℚ) ^ (-a) * (2 : ℚ) ^ a) * ((3 : ℚ) ^ (-b) * (3 : ℚ) ^ b) := by ring
        _ = 1 := by rw [h2, h3, mul_one]
    intro m n h
    rcases le_total 0 m with hm | hm <;> rcases le_total 0 n with hn | hn
    · exact hpos m n hm hn h
    · rcases hn.eq_or_lt with rfl | hn_neg
      · exact hpos m 0 hm le_rfl h
      · have hmn : (2 : ℚ) ^ m = (3 : ℚ) ^ (-n) := by
          calc
            (2 : ℚ) ^ m = (2 : ℚ) ^ m * (3 : ℚ) ^ n * (3 : ℚ) ^ (-n) := by
              rw [mul_assoc, ← zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0), add_neg_cancel, zpow_zero,
                mul_one]
            _ = (3 : ℚ) ^ (-n) := by rw [h, one_mul]
        rcases hm.eq_or_lt with rfl | hm_pos
        · have h0 := hpos 0 (-n) le_rfl (by omega) (by simpa using hmn.symm)
          exact ⟨rfl, by omega⟩
        · have hm_nat : m = (m.toNat : ℤ) := by omega
          have hn_nat : -n = ((-n).toNat : ℤ) := by omega
          rw [hm_nat, hn_nat, zpow_natCast, zpow_natCast] at hmn
          exact absurd hmn (hcross m.toNat (-n).toNat (by omega) (by omega))
    · rcases hm.eq_or_lt with rfl | hm_neg
      · exact hpos 0 n le_rfl hn h
      · have hinv := inv_eq_one m n h
        have hmn : (2 : ℚ) ^ (-m) = (3 : ℚ) ^ n := by
          calc
            (2 : ℚ) ^ (-m) = (2 : ℚ) ^ (-m) * (3 : ℚ) ^ (-n) * (3 : ℚ) ^ n := by
              rw [mul_assoc, ← zpow_add₀ (by norm_num : (3 : ℚ) ≠ 0), neg_add_cancel, zpow_zero,
                mul_one]
            _ = (3 : ℚ) ^ n := by rw [hinv, one_mul]
        rcases hn.eq_or_lt with rfl | hn_pos
        · have h0 := hpos (-m) 0 (by omega) le_rfl (by simpa using hmn)
          exact ⟨by omega, rfl⟩
        · have hm_nat : -m = ((-m).toNat : ℤ) := by omega
          have hn_nat : n = (n.toNat : ℤ) := by omega
          rw [hm_nat, hn_nat, zpow_natCast, zpow_natCast] at hmn
          exact absurd hmn (hcross (-m).toNat n.toNat (by omega) (by omega))
    · have h0 := hpos (-m) (-n) (by omega) (by omega) (inv_eq_one m n h)
      exact ⟨by omega, by omega⟩
  intro m n h
  have hq_eq : (((2 : ℚ) ^ m * (3 : ℚ) ^ n : ℚ) : ℂ) = ((1 : ℚ) : ℂ) := by
    simpa using h
  exact hq m n (Rat.cast_injective hq_eq)

private lemma point_isMaximal {K : Type} [Field K] (u : Kˣ × Kˣ) : (point u).IsMaximal := by
  have hsurj : Function.Surjective (evaluate u).toRingHom := by
    intro c
    refine ⟨AddMonoidAlgebra.single (0, 0) c, ?_⟩
    simp [evaluate]
  exact RingHom.ker_isMaximal_of_surjective (evaluate u).toRingHom hsurj

private lemma point_injective {K : Type} [Field K] : Function.Injective (@point K _) := by
  intro u v huv
  have h1mem : AddMonoidAlgebra.single (1, 0) (1 : K) -
      AddMonoidAlgebra.single (0, 0) (u.1 : K) ∈ point u := by
    change evaluate u (AddMonoidAlgebra.single (1, 0) 1 -
      AddMonoidAlgebra.single (0, 0) (u.1 : K)) = 0
    simp [evaluate]
  have h2mem : AddMonoidAlgebra.single (0, 1) (1 : K) -
      AddMonoidAlgebra.single (0, 0) (u.2 : K) ∈ point u := by
    change evaluate u (AddMonoidAlgebra.single (0, 1) 1 -
      AddMonoidAlgebra.single (0, 0) (u.2 : K)) = 0
    simp [evaluate]
  rw [huv] at h1mem h2mem
  have h1val : (v.1 : K) - (u.1 : K) = 0 := by
    have hv : evaluate v (AddMonoidAlgebra.single (1, 0) 1 -
        AddMonoidAlgebra.single (0, 0) (u.1 : K)) = 0 := h1mem
    simpa [evaluate] using hv
  have h2val : (v.2 : K) - (u.2 : K) = 0 := by
    have hv : evaluate v (AddMonoidAlgebra.single (0, 1) 1 -
        AddMonoidAlgebra.single (0, 0) (u.2 : K)) = 0 := h2mem
    simpa [evaluate] using hv
  exact Prod.ext (Units.ext (sub_eq_zero.mp h1val).symm)
    (Units.ext (sub_eq_zero.mp h2val).symm)

private lemma support_card_two_sub {p q : ℤ × ℤ} (hpq : p ≠ q) :
    1 < (AddMonoidAlgebra.single p (1 : ℂ) - AddMonoidAlgebra.single q (1 : ℂ)).coeff.support.card := by
  let f : Laurent ℂ := AddMonoidAlgebra.single p (1 : ℂ) - AddMonoidAlgebra.single q (1 : ℂ)
  have hp : p ∈ f.coeff.support := by
    rw [Finsupp.mem_support_iff]
    simp [f, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, hpq]
  have hq : q ∈ f.coeff.support := by
    rw [Finsupp.mem_support_iff]
    simp [f, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_single, hpq.symm]
  have hsub : {p, q} ⊆ f.coeff.support := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hp
    · rw [Finset.mem_singleton] at hx'
      subst hx'
      exact hq
  have hcard : ({p, q} : Finset (ℤ × ℤ)).card = 2 := Finset.card_pair hpq
  have hle : 2 ≤ f.coeff.support.card := hcard ▸ Finset.card_le_card hsub
  exact Nat.lt_of_lt_of_le (by decide : 1 < 2) hle

/-- Proves that `fullOrbit` acts transitively across all coordinate points while
`FiniteFixedOrbits` fails over `ℂ` for `(2, 3)` using the coordinate-pair polynomials
`X₁ - 1` and `X₂ - 1`. -/
theorem solution_main : type_of% @OMA.S_mo_484164.main := by
  refine ⟨fun K _ _ u v => ?_, fun hfin => ?_⟩
  · have hfull : ∀ w : Kˣ × Kˣ, fullOrbit w = Set.range point := by
      intro w
      ext I
      constructor
      · rintro ⟨a, rfl⟩
        exact ⟨a * w, rfl⟩
      · rintro ⟨z, rfl⟩
        exact ⟨z * w⁻¹, by dsimp only; rw [mul_assoc, inv_mul_cancel, mul_one]⟩
    rw [hfull u, hfull v]
  · let a : ℂˣ × ℂˣ := (Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num))
    have ha_indep : ∀ m n : ℤ, (a.1 : ℂ) ^ m * (a.2 : ℂ) ^ n = 1 → m = 0 ∧ n = 0 :=
      fun m n h => two_three_indep m n (by simpa [a] using h)
    let f : Laurent ℂ :=
      AddMonoidAlgebra.single (1, 0) (1 : ℂ) - AddMonoidAlgebra.single (0, 0) (1 : ℂ)
    let g : Laurent ℂ :=
      AddMonoidAlgebra.single (0, 1) (1 : ℂ) - AddMonoidAlgebra.single (0, 0) (1 : ℂ)
    have hf_supp : 1 < f.coeff.support.card := support_card_two_sub (by decide)
    have hg_supp : 1 < g.coeff.support.card := support_card_two_sub (by decide)
    have hfinite := hfin ℂ a ha_indep f g hf_supp hg_supp
    let O_of : ℤ → Set (Ideal (Laurent ℂ)) := fun k => orbit a (1, a.2 ^ k)
    have hinj : Function.Injective O_of := by
      intro k l hkl
      have hk_mem : point (1, a.2 ^ k) ∈ O_of l := by
        rw [← hkl]
        exact ⟨0, by simp⟩
      obtain ⟨m, hm⟩ := hk_mem
      have hu := point_injective hm
      have h1 : (a.1 : ℂ) ^ m * (a.2 : ℂ) ^ (0 : ℤ) = 1 := by
        have hfst := congrArg (fun x : ℂˣ × ℂˣ => (x.1 : ℂ)) hu
        simpa using hfst
      have hm0 : m = 0 := (ha_indep m 0 h1).1
      subst hm0
      have h2 : (a.1 : ℂ) ^ (0 : ℤ) * (a.2 : ℂ) ^ (l - k) = 1 := by
        have hsnd : a.2 ^ l = a.2 ^ k := by simpa using congrArg Prod.snd hu
        have hdiv : a.2 ^ (l - k) = 1 := by rw [zpow_sub, hsnd, mul_inv_cancel]
        have hdivc : (a.2 : ℂ) ^ (l - k) = 1 := by
          rw [← Units.val_zpow_eq_zpow_val, hdiv, Units.val_one]
        rw [zpow_zero, one_mul, hdivc]
      have hlk : l - k = 0 := (ha_indep 0 (l - k) h2).2
      omega
    have hmem : ∀ k : ℤ, O_of k ∈ {O | (∀ P ∈ O, Ideal.IsMaximal P) ∧
        ∃ u, O = orbit a u ∧ (∃ P ∈ O, f ∈ P) ∧ (∃ Q ∈ O, g ∈ Q)} := by
      intro k
      refine ⟨?_, ⟨(1, a.2 ^ k), rfl, ?_, ?_⟩⟩
      · rintro P ⟨m, rfl⟩
        exact point_isMaximal _
      · refine ⟨point (1, a.2 ^ k), ⟨0, by simp⟩, ?_⟩
        change evaluate (1, a.2 ^ k) f = 0
        simp [f, evaluate]
      · refine ⟨point (a ^ (-k) * (1, a.2 ^ k)), ⟨-k, rfl⟩, ?_⟩
        change evaluate (a ^ (-k) * (1, a.2 ^ k)) g = 0
        simp [g, evaluate]
    exact (Set.infinite_of_injective_forall_mem hinj hmem) hfinite

end OMA.P_mo_484164

theorem OMA.solution : type_of% @OMA.S_mo_484164.main :=
  OMA.P_mo_484164.solution_main
