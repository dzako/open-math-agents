import OMAStatements.S_mo_397393
import Mathlib

open Matrix

theorem OMA.mo397393_cube {K : Type} [Field K] (a b c d : K) :
    (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) K) ^ 3 = 1 ↔
      (a * (a * a + b * c) + b * (c * a + d * c) = 1 ∧
       a * (a * b + b * d) + b * (c * b + d * d) = 0 ∧
       c * (a * a + b * c) + d * (c * a + d * c) = 0 ∧
       c * (a * b + b * d) + d * (c * b + d * d) = 1) := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ', sq, Matrix.mul_fin_two, Matrix.mul_fin_two,
    Matrix.one_fin_two]
  constructor
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    have h01 := congrFun (congrFun h 0) 1
    have h10 := congrFun (congrFun h 1) 0
    have h11 := congrFun (congrFun h 1) 1
    simp at h00 h01 h10 h11
    exact ⟨by linear_combination h00, by linear_combination h01, by linear_combination h10,
      by linear_combination h11⟩
  · rintro ⟨h00, h01, h10, h11⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simp; linear_combination h00
    · simp; linear_combination h01
    · simp; linear_combination h10
    · simp; linear_combination h11

/-- In characteristic different from three, a 2x2 matrix of determinant one has cube one exactly
when it is the identity or has trace minus one. -/
theorem OMA.mo397393_char {K : Type} [Field K] (h3 : (3 : K) ≠ 0) (a b c d : K) :
    (a * d - b * c = 1 ∧ (!![a, b; c, d] : Matrix (Fin 2) (Fin 2) K) ^ 3 = 1) ↔
      ((a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨ (a + d = -1 ∧ a * d - b * c = 1)) := by
  rw [OMA.mo397393_cube]
  constructor
  · rintro ⟨hdet, E00, E01, E10, E11⟩
    have F01 : (a + d + 1) * ((a + d - 1) * b) = 0 := by linear_combination E01 + b * hdet
    have F10 : (a + d + 1) * ((a + d - 1) * c) = 0 := by linear_combination E10 + c * hdet
    have F00 : (a + d + 1) * ((a + d - 1) * a - 1) = 0 := by
      linear_combination E00 + (a + (a + d)) * hdet
    have F11 : (a + d + 1) * ((a + d - 1) * d - 1) = 0 := by
      linear_combination E11 + (d + (a + d)) * hdet
    by_cases ht : a + d + 1 = 0
    · right
      exact ⟨by linear_combination ht, hdet⟩
    · left
      have G01 := (mul_eq_zero.mp F01).resolve_left ht
      have G10 := (mul_eq_zero.mp F10).resolve_left ht
      have G00 : (a + d - 1) * a = 1 := by
        have := (mul_eq_zero.mp F00).resolve_left ht
        linear_combination this
      have G11 : (a + d - 1) * d = 1 := by
        have := (mul_eq_zero.mp F11).resolve_left ht
        linear_combination this
      have hne : a + d - 1 ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at G00
        exact zero_ne_one G00
      have hb : b = 0 := (mul_eq_zero.mp G01).resolve_left hne
      have hc : c = 0 := (mul_eq_zero.mp G10).resolve_left hne
      have had : a = d := by
        have : (a + d - 1) * (a - d) = 0 := by linear_combination G00 - G11
        have := (mul_eq_zero.mp this).resolve_left hne
        linear_combination this
      subst had
      have hq : (2 * a + 1) * (a - 1) = 0 := by linear_combination G00
      rcases mul_eq_zero.mp hq with h1 | h1
      · exact absurd (by linear_combination h1) ht
      · have ha : a = 1 := by linear_combination h1
        exact ⟨ha, hb, hc, ha⟩
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨htr, hdet⟩)
    · norm_num
    · refine ⟨hdet, ?_, ?_, ?_, ?_⟩
      · linear_combination ((a + d - 1) * a - (a * d - b * c)) * htr + (1 - a) * hdet
      · linear_combination ((a + d - 1) * b) * htr - b * hdet
      · linear_combination ((a + d - 1) * c) * htr - c * hdet
      · linear_combination ((a + d - 1) * d - (a * d - b * c)) * htr + (1 - d) * hdet

/-- Solutions of `b * c = k` for nonzero `k`. -/
theorem OMA.mo397393_pairs_ne {K : Type} [Field K] [Fintype K] [DecidableEq K] (k : K) (hk : k ≠ 0) :
    Fintype.card {y : K × K // y.1 * y.2 = k} = Fintype.card K - 1 := by
  classical
  have e : {y : K × K // y.1 * y.2 = k} ≃ {x : K // x ≠ 0} :=
    { toFun := fun y => ⟨y.1.1, fun h => hk (by rw [← y.2, h, zero_mul])⟩
      invFun := fun x => ⟨(x.1, k / x.1), by field_simp [x.2]⟩
      left_inv := by
        rintro ⟨⟨b, c⟩, h⟩
        have hb : b ≠ 0 := fun h0 => hk (by rw [← h, h0, zero_mul])
        apply Subtype.ext
        simp only
        ext
        · rfl
        · simp only
          field_simp
          exact h.symm
      right_inv := by intro x; rfl }
  rw [Fintype.card_congr e]
  have := Set.card_ne_eq (0 : K)
  simpa using this

theorem OMA.mo397393_pairs_zero {K : Type} [Field K] [Fintype K] [DecidableEq K] :
    Fintype.card K ≤ Fintype.card {y : K × K // y.1 * y.2 = 0} := by
  classical
  refine Fintype.card_le_of_injective (fun b => ⟨(0, b), by simp⟩) ?_
  intro x y h
  simp only [Subtype.mk.injEq, Prod.mk.injEq, true_and] at h
  exact h

/-- The count of matrices of determinant one and cube one, as a sum over the top-left entry. -/
theorem OMA.mo397393_count {K : Type} [Field K] [Fintype K] [DecidableEq K] (h3 : (3 : K) ≠ 0) :
    Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} =
      1 + ∑ a : K, Fintype.card {y : K × K // y.1 * y.2 = -(a ^ 2 + a + 1)} := by
  classical
  rw [Nat.card_eq_fintype_card]
  -- step 1: coordinates
  have e1 : {A : Matrix.SpecialLinearGroup (Fin 2) K // A ^ 3 = 1} ≃
      {x : K × K × K × K // x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = 1 ∧
        (!![x.1, x.2.1; x.2.2.1, x.2.2.2] : Matrix (Fin 2) (Fin 2) K) ^ 3 = 1} :=
    { toFun := fun A => ⟨((A.1 : Matrix (Fin 2) (Fin 2) K) 0 0, (A.1 : Matrix (Fin 2) (Fin 2) K) 0 1,
          (A.1 : Matrix (Fin 2) (Fin 2) K) 1 0, (A.1 : Matrix (Fin 2) (Fin 2) K) 1 1), by
          constructor
          · have := A.1.2
            rw [Matrix.det_fin_two] at this
            exact this
          · have h := A.2
            have h' : ((A.1 ^ 3 : Matrix.SpecialLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) =
                1 := by rw [h]; rfl
            rw [Matrix.SpecialLinearGroup.coe_pow] at h'
            rw [← Matrix.eta_fin_two (A.1 : Matrix (Fin 2) (Fin 2) K)]
            exact h'⟩
      invFun := fun x => ⟨(⟨!![x.1.1, x.1.2.1; x.1.2.2.1, x.1.2.2.2], by
          rw [Matrix.det_fin_two_of]; exact x.2.1⟩ : Matrix.SpecialLinearGroup (Fin 2) K), by
          apply Matrix.SpecialLinearGroup.ext
          intro i j
          have h := x.2.2
          simp only [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_one,
            Matrix.SpecialLinearGroup.coe_mk]
          exact congrFun (congrFun h i) j⟩
      left_inv := by
        intro A
        apply Subtype.ext
        apply Subtype.ext
        simp only
        exact (Matrix.eta_fin_two _).symm
      right_inv := by
        intro x
        rfl }
  rw [Fintype.card_congr e1]
  -- step 2: characterize
  have e2 : {x : K × K × K × K // x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = 1 ∧
        (!![x.1, x.2.1; x.2.2.1, x.2.2.2] : Matrix (Fin 2) (Fin 2) K) ^ 3 = 1} ≃
      {x : K × K × K × K // x = (1, 0, 0, 1) ∨
        (x.1 + x.2.2.2 = -1 ∧ x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = 1)} := by
    refine Equiv.subtypeEquivRight fun x => ?_
    rw [OMA.mo397393_char h3]
    obtain ⟨a, b, c, d⟩ := x
    simp only [Prod.mk.injEq]
  rw [Fintype.card_congr e2, Fintype.card_subtype, Finset.filter_or, Finset.card_union_of_disjoint]
  · congr 1
    · rw [Finset.card_eq_one]
      exact ⟨(1, 0, 0, 1), by ext x; simp⟩
    · -- step 3: sum over the top-left entry
      rw [← Fintype.card_subtype]
      have e3 : {x : K × K × K × K // x.1 + x.2.2.2 = -1 ∧ x.1 * x.2.2.2 - x.2.1 * x.2.2.1 = 1} ≃
          (Σ a : K, {y : K × K // y.1 * y.2 = -(a ^ 2 + a + 1)}) :=
        { toFun := fun x => ⟨x.1.1, ⟨(x.1.2.1, x.1.2.2.1), by
            have h1 := x.2.1
            have h2 := x.2.2
            have hd : x.1.2.2.2 = -1 - x.1.1 := by linear_combination h1
            rw [hd] at h2
            linear_combination -h2⟩⟩
          invFun := fun s => ⟨(s.1, s.2.1.1, s.2.1.2, -1 - s.1), by
            constructor
            · ring
            · have := s.2.2
              simp only
              linear_combination -this⟩
          left_inv := by
            rintro ⟨⟨a, b, c, d⟩, h1, h2⟩
            apply Subtype.ext
            simp only [Prod.mk.injEq, true_and]
            linear_combination -h1
          right_inv := by
            rintro ⟨a, ⟨b, c⟩, h⟩
            rfl }
      rw [Fintype.card_congr e3, Fintype.card_sigma]
  · rw [Finset.disjoint_filter]
    intro x _ hx h
    rw [hx] at h
    apply h3
    linear_combination h.1

theorem OMA.mo397393_three {p : ℕ} (hp : p.Prime) (h3 : 3 < p) : (3 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have := Nat.le_of_dvd (by norm_num) h'
  omega

theorem OMA.mo397393_fam2 (p : ℕ) (hp : p.Prime) (h3 : 3 < p) (hmod : p % 3 = 2) :
    Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) // A ^ 3 = 1} = p * (p - 1) + 1 := by
  haveI := Fact.mk hp
  rw [OMA.mo397393_count (OMA.mo397393_three hp h3)]
  have hroot : ∀ a : ZMod p, -(a ^ 2 + a + 1) ≠ 0 := by
    intro a ha
    have ha' : a ^ 2 + a + 1 = 0 := neg_eq_zero.mp ha
    have ha0 : a ≠ 0 := by
      intro h0; rw [h0] at ha'; norm_num at ha'
    have ha1 : a ≠ 1 := by
      intro h1; rw [h1] at ha'
      apply OMA.mo397393_three hp h3
      linear_combination ha'
    have hcube : a ^ 3 = 1 := by linear_combination (a - 1) * ha'
    set u : (ZMod p)ˣ := Units.mk0 a ha0
    have hu3 : u ^ 3 = 1 := by
      apply Units.ext; simp [u, hcube]
    have hu1 : u ≠ 1 := by
      intro h; apply ha1
      have := congrArg Units.val h
      simpa [u] using this
    have hord : orderOf u = 3 := orderOf_eq_prime hu3 hu1
    have hdvd := orderOf_dvd_card (x := u)
    rw [hord, ZMod.card_units] at hdvd
    omega
  simp_rw [OMA.mo397393_pairs_ne _ (hroot _)]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
  ring

theorem OMA.mo397393_fam1 (p : ℕ) (hp : p.Prime) (h3 : 3 < p) (hmod : p % 3 = 1) :
    p * (p - 1) + 2 ≤
      Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) // A ^ 3 = 1} := by
  haveI := Fact.mk hp
  rw [OMA.mo397393_count (OMA.mo397393_three hp h3)]
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card (G := (ZMod p)ˣ) 3
    (by rw [ZMod.card_units]; omega)
  set a0 : ZMod p := (u : ZMod p)
  have hu3 : u ^ 3 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
  have hu1 : u ≠ 1 := by
    intro h; rw [h, orderOf_one] at hu; norm_num at hu
  have hcube : a0 ^ 3 = 1 := by
    have := congrArg Units.val hu3
    simpa [a0] using this
  have ha1 : a0 ≠ 1 := by
    intro h; apply hu1; apply Units.ext; simpa [a0] using h
  have hroot : -(a0 ^ 2 + a0 + 1) = 0 := by
    have : (a0 - 1) * (a0 ^ 2 + a0 + 1) = 0 := by linear_combination hcube
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (by linear_combination h) ha1
    · rw [h, neg_zero]
  have hge : ∀ a : ZMod p, p - 1 ≤
      Fintype.card {y : ZMod p × ZMod p // y.1 * y.2 = -(a ^ 2 + a + 1)} := by
    intro a
    by_cases hk : -(a ^ 2 + a + 1) = 0
    · have := OMA.mo397393_pairs_zero (K := ZMod p)
      rw [ZMod.card] at this
      have e : Fintype.card {y : ZMod p × ZMod p // y.1 * y.2 = -(a ^ 2 + a + 1)} =
          Fintype.card {y : ZMod p × ZMod p // y.1 * y.2 = 0} := by
        rw [hk]
      omega
    · rw [OMA.mo397393_pairs_ne _ hk, ZMod.card]
  have hge0 : p ≤ Fintype.card {y : ZMod p × ZMod p // y.1 * y.2 = -(a0 ^ 2 + a0 + 1)} := by
    have := OMA.mo397393_pairs_zero (K := ZMod p)
    rw [ZMod.card] at this
    have e : Fintype.card {y : ZMod p × ZMod p // y.1 * y.2 = -(a0 ^ 2 + a0 + 1)} =
        Fintype.card {y : ZMod p × ZMod p // y.1 * y.2 = 0} := by
      rw [hroot]
    omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a0)]
  have hsum : ∑ a ∈ Finset.univ.erase a0, (p - 1) ≤
      ∑ a ∈ Finset.univ.erase a0,
        Fintype.card {y : ZMod p × ZMod p // y.1 * y.2 = -(a ^ 2 + a + 1)} :=
    Finset.sum_le_sum fun a _ => hge a
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a0), Finset.card_univ,
    ZMod.card, smul_eq_mul] at hsum
  have hp5 : 4 ≤ p := by omega
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hsum ⊢
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_397393.main := by
  rintro ⟨P, N, hP⟩
  have hcnt : ∀ p : ℕ, p.Prime → N < p →
      (Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) // A ^ 3 = 1} : ℝ) =
        P.eval (p : ℝ) := by
    intro p hp hN
    haveI := Fact.mk hp
    have := hP (ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hN)
    rw [ZMod.card] at this
    exact this
  have hPeq : P = Polynomial.X ^ 2 - Polynomial.X + 1 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_of_not_bddAbove
    rintro ⟨M, hM⟩
    obtain ⟨p, hpgt, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 3)
      (a := (2 : ZMod 3)) (by decide) (max (max N 3) ⌈M⌉₊)
    have hmod2 : p % 3 = 2 := by
      have := congrArg ZMod.val hpmod
      rw [ZMod.val_natCast] at this
      exact this
    have hp3 : 3 < p := by omega
    have hpN : N < p := by omega
    have h1 := hcnt p hp hpN
    rw [OMA.mo397393_fam2 p hp hp3 hmod2] at h1
    have hmem : (p : ℝ) ∈ {x | Polynomial.eval x P =
        Polynomial.eval x (Polynomial.X ^ 2 - Polynomial.X + 1)} := by
      simp only [Set.mem_setOf_eq, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
      rw [← h1]
      push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
      ring
    have hle := hM hmem
    have hc : (⌈M⌉₊ : ℝ) < p := by
      exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hpgt)
    linarith [Nat.le_ceil M]
  obtain ⟨p, hpgt, hp, hpmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod (q := 3)
    (a := (1 : ZMod 3)) isUnit_one (max N 3)
  have hmod1 : p % 3 = 1 := by
    have := congrArg ZMod.val hpmod
    rw [ZMod.val_natCast] at this
    exact this
  have hp3 : 3 < p := by omega
  have h1 := hcnt p hp (by omega)
  have h2 := OMA.mo397393_fam1 p hp hp3 hmod1
  rw [hPeq] at h1
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at h1
  have h2' : ((p * (p - 1) + 2 : ℕ) : ℝ) ≤
      (Nat.card {A : Matrix.SpecialLinearGroup (Fin 2) (ZMod p) // A ^ 3 = 1} : ℝ) := by
    exact_mod_cast h2
  rw [h1] at h2'
  push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at h2'
  nlinarith
