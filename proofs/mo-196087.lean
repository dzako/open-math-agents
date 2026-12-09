import OMAStatements.S_mo_196087
import Mathlib

theorem OMA.mo196087.summ (x : ℝ) (hx : |x| < 1) : Summable (fun i : ℕ => x ^ (2 ^ i)) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg x) hx) (fun i => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_of_le_one (abs_nonneg x) hx.le (Nat.lt_two_pow_self).le

theorem OMA.mo196087.inj : Function.Injective (fun p : ℕ × ℕ => (2 * p.1 + 1) * 2 ^ p.2) := by
  have key : ∀ m i m' k : ℕ, (2 * m + 1) * 2 ^ i = (2 * m' + 1) * 2 ^ (i + k) → k = 0 ∧ m = m' := by
    intro m i m' k h
    have h' : 2 ^ i * (2 * m + 1) = 2 ^ i * ((2 * m' + 1) * 2 ^ k) := by
      calc 2 ^ i * (2 * m + 1) = (2 * m + 1) * 2 ^ i := by ring
        _ = (2 * m' + 1) * 2 ^ (i + k) := h
        _ = _ := by rw [pow_add]; ring
    have h2 := Nat.eq_of_mul_eq_mul_left (pow_pos two_pos i) h'
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp at h2; omega
    · exfalso
      have he : Even ((2 * m' + 1) * 2 ^ k) := (Nat.even_pow.mpr ⟨even_two, hk.ne'⟩).mul_left _
      rw [← h2] at he
      exact (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩) he
  rintro ⟨m, i⟩ ⟨m', i'⟩ h
  simp only at h
  rcases le_total i i' with hii | hii
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hii
    obtain ⟨hk, hm⟩ := key m i m' k h
    subst hk hm; rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hii
    obtain ⟨hk, hm⟩ := key m' i' m k h.symm
    subst hk hm; rfl

theorem OMA.solution : type_of% @OMA.S_mo_196087.main := by
  intro x hx
  have hs := OMA.mo196087.summ x hx
  refine ⟨hs, ?_, ?_⟩
  · rw [hs.tsum_eq_zero_add]
    simp only [pow_zero, pow_one]
    have : ∀ i : ℕ, (x ^ 2) ^ (2 ^ i) = x ^ (2 ^ (i + 1)) := by
      intro i; rw [← pow_mul, pow_succ, mul_comm]
    simp only [this]
    ring
  · -- the double series is a reindexing of `∑_{n ≥ 1} x^n`
    set f : ℕ → ℝ := fun n => if n = 0 then 0 else x ^ n with hf
    have hgeo : HasSum (fun n : ℕ => x ^ n) (1 - x)⁻¹ := hasSum_geometric_of_abs_lt_one hx
    have hfs : HasSum f (x / (1 - x)) := by
      have h1 : HasSum (fun n : ℕ => x ^ (n + 1)) (x / (1 - x)) := by
        have := hgeo.mul_left x
        simp only [← pow_succ'] at this
        rwa [div_eq_mul_inv]
      rw [← hasSum_nat_add_iff' 1]
      simpa [hf] using h1
    set φ : ℕ × ℕ → ℕ := fun p => (2 * p.1 + 1) * 2 ^ p.2 with hφ
    have hrange : ∀ n, n ∉ Set.range φ → f n = 0 := by
      intro n hn
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · simp [hf, h0]
      · exfalso
        obtain ⟨k, m, ⟨j, rfl⟩, hnk⟩ := Nat.exists_eq_two_pow_mul_odd hpos.ne'
        exact hn ⟨(j, k), by simp only [hφ]; rw [hnk]; ring⟩
    have hg : HasSum (f ∘ φ) (x / (1 - x)) := (OMA.mo196087.inj.hasSum_iff hrange).mpr hfs
    have hg' : HasSum (fun p : ℕ × ℕ => x ^ ((2 * p.1 + 1) * 2 ^ p.2)) (x / (1 - x)) := by
      refine hg.congr_fun (fun p => ?_)
      simp only [Function.comp, hf, hφ]
      rw [if_neg (by positivity)]
    have hin : ∀ m : ℕ, HasSum (fun i : ℕ => x ^ ((2 * m + 1) * 2 ^ i))
        (∑' i : ℕ, (x ^ (2 * m + 1)) ^ (2 ^ i)) := by
      intro m
      have hy : |x ^ (2 * m + 1)| < 1 := by
        rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg x) hx (by omega)
      have := (OMA.mo196087.summ _ hy).hasSum
      simpa only [← pow_mul] using this
    have htot := hg'.prod_fiberwise hin
    exact ⟨htot.summable, htot.tsum_eq⟩
