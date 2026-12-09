import OMAStatements.S_mo_237817
import Mathlib

theorem Y237817_shpow (R : Type) [CommRing R] (n m : ℕ) :
    (OMA.S_mo_237817.shift R n) ^ m = Matrix.of fun i j : Fin n => if j.val = i.val + m then (1 : R) else 0 := by
  induction m with
  | zero =>
    ext i j
    simp only [pow_zero, Matrix.one_apply, Matrix.of_apply, add_zero]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg h, if_neg (fun e => h (Fin.ext e.symm))]
  | succ m ih =>
    ext i j
    rw [pow_succ, ih, Matrix.mul_apply]
    simp only [Matrix.of_apply, OMA.S_mo_237817.shift]
    by_cases h : i.val + m < n
    · rw [Finset.sum_eq_single (⟨i.val + m, h⟩ : Fin n)]
      · simp only [if_true, one_mul]
        rw [add_assoc]
      · intro l _ hl
        rw [if_neg (fun e => hl (Fin.ext e)), zero_mul]
      · intro hh; exact absurd (Finset.mem_univ _) hh
    · rw [Finset.sum_eq_zero]
      · rw [if_neg (by omega)]
      · intro l _
        rw [if_neg (by omega), zero_mul]

theorem Y237817_zero (R : Type) [CommRing R] (n m : ℕ) (h : n ≤ m) :
    (OMA.S_mo_237817.shift R n) ^ m = 0 := by
  rw [Y237817_shpow]
  ext i j
  simp only [Matrix.of_apply, Matrix.zero_apply]
  rw [if_neg (by omega)]

theorem Y237817_exp (R : Type) [CommRing R] (n : ℕ) (e X : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    (OMA.S_mo_237817.ad e)^[k] X =
      ∑ m ∈ Finset.range (k + 1), e ^ m * ((k.choose m • X) * (-e) ^ (k - m)) := by
  have hfun : OMA.S_mo_237817.ad e =
      ⇑(LinearMap.mulLeft R e + LinearMap.mulRight R (-e)) := by
    funext Y
    simp [OMA.S_mo_237817.ad, sub_eq_add_neg, mul_neg]
  rw [hfun, ← Module.End.coe_pow, (LinearMap.commute_mulLeft_right e (-e)).add_pow,
    LinearMap.coe_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro m _
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.natCast_apply,
    LinearMap.pow_mulLeft, LinearMap.pow_mulRight, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]

theorem Y237817_single (n : ℕ) (hn : 2 ≤ n) :
    (OMA.S_mo_237817.shift ℚ n) ^ (n - 1) =
      Matrix.single (⟨0, by omega⟩ : Fin n) (⟨n - 1, by omega⟩ : Fin n) (1 : ℚ) := by
  rw [Y237817_shpow]
  ext i j
  simp only [Matrix.of_apply, Matrix.single_apply]
  by_cases h : j.val = i.val + (n - 1)
  · rw [if_pos h, if_pos]
    constructor <;> apply Fin.ext <;> simp <;> omega
  · rw [if_neg h, if_neg]
    rintro ⟨h1, h2⟩
    apply h
    rw [← h1, ← h2]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_237817.main := by
  refine ⟨fun n hn => ⟨?_, ?_⟩, ?_⟩
  · intro X _
    rw [Y237817_exp]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    by_cases h : n ≤ m
    · rw [Y237817_zero ℚ n m h, zero_mul]
    · rw [neg_pow, Y237817_zero ℚ n (2 * n - 1 - m) (by omega), mul_zero, mul_zero, mul_zero]
  · let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨n - 1, by omega⟩
    have hne : i1 ≠ i0 := by
      intro h; have := congrArg Fin.val h; simp [i0, i1] at this; omega
    refine ⟨Matrix.single i1 i0 1, Matrix.trace_single_eq_of_ne _ _ _ hne, ?_⟩
    rw [Y237817_exp, Finset.sum_eq_single (n - 1)]
    · rw [show 2 * n - 2 - (n - 1) = n - 1 by omega, Y237817_single n hn]
      have key : Matrix.single i0 i1 (1 : ℚ) * (Matrix.single i1 i0 1 * Matrix.single i0 i1 1) =
          Matrix.single i0 i1 1 := by
        rw [Matrix.single_mul_single_same, Matrix.single_mul_single_same, mul_one, mul_one]
      have hc : 0 < (2 * n - 2).choose (n - 1) := Nat.choose_pos (by omega)
      rcases Nat.even_or_odd (n - 1) with he | ho
      · rw [he.neg_pow, Y237817_single n hn, smul_mul_assoc, mul_smul_comm, key]
        intro h
        have := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M i0 i1) h
        simp [Matrix.single_apply] at this
        omega
      · rw [ho.neg_pow, Y237817_single n hn, smul_mul_assoc, mul_smul_comm, mul_neg, mul_neg, key]
        intro h
        have := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M i0 i1) h
        simp [Matrix.single_apply] at this
        omega
    · intro m hm hne
      rw [Finset.mem_range] at hm
      by_cases h : n ≤ m
      · rw [Y237817_zero ℚ n m h, zero_mul]
      · rw [neg_pow, Y237817_zero ℚ n (2 * n - 2 - m) (by omega), mul_zero, mul_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · intro n p hn hp hnp X _
    haveI := Fact.mk hp
    rw [Y237817_exp]
    apply Finset.sum_eq_zero
    intro m hm
    rw [Finset.mem_range] at hm
    by_cases h0 : m = 0
    · subst h0
      rw [neg_pow, Y237817_zero (ZMod p) n (p - 0) (by omega), mul_zero, mul_zero, mul_zero]
    by_cases hp' : m = p
    · rw [hp', Y237817_zero (ZMod p) n p hnp, zero_mul]
    · have hdvd : p ∣ p.choose m := hp.dvd_choose_self h0 (by omega)
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), (ZMod.natCast_eq_zero_iff _ _).2 hdvd, zero_smul,
        zero_mul, mul_zero]
