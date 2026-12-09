import OMAStatements.S_mo_252059
import Mathlib

namespace OMA.W250A

open Real

def sa : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => (3 * (sa n).1 - 4 * (sa n).2, 4 * (sa n).1 + 3 * (sa n).2)

lemma sa_pow (n : ℕ) : ((3 : ℂ) + 4 * Complex.I) ^ n = ((sa n).1 : ℂ) + ((sa n).2 : ℂ) * Complex.I := by
  induction n with
  | zero => simp [sa]
  | succ n ih =>
    rw [pow_succ, ih]
    simp only [sa]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

lemma sa_mod (n : ℕ) : (sa (n + 1)).1 % 5 = 3 ∧ (sa (n + 1)).2 % 5 = 4 := by
  induction n with
  | zero => simp [sa]
  | succ n ih =>
    have e : sa (n + 1 + 1) = (3 * (sa (n+1)).1 - 4 * (sa (n+1)).2,
      4 * (sa (n+1)).1 + 3 * (sa (n+1)).2) := rfl
    rw [e]
    simp only
    omega

lemma not_root (k : ℕ) (hk : 0 < k) :
    (((3 : ℂ) + 4 * Complex.I) / 5) ^ k ≠ 1 := by
  intro h
  rw [div_pow, div_eq_one_iff_eq (by norm_num), sa_pow] at h
  have h2 := congrArg Complex.im h
  simp at h2
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have := (sa_mod m).2
  have h3 : ((5 : ℂ) ^ (m + 1)).im = 0 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_pow, Complex.ofReal_im]
  rw [h3] at h2
  have h4 : (sa (m + 1)).2 = 0 := by exact_mod_cast h2
  omega

lemma alg_root (t : ℝ) (q : ℤ) (M : ℕ) (hM : 0 < M) (ht : t * M = π * q) :
    IsAlgebraic ℚ (Complex.exp (t * Complex.I)) := by
  apply IsAlgebraic.of_pow (n := 2 * M) (by omega)
  rw [← Complex.exp_nat_mul]
  have : ((2 * M : ℕ) : ℂ) * ((t : ℂ) * Complex.I) = (q : ℂ) * (2 * π * Complex.I) := by
    have ht' : (t : ℂ) * (M : ℂ) = (π : ℂ) * (q : ℂ) := by exact_mod_cast ht
    push_cast
    linear_combination (2 * Complex.I) * ht'
  rw [this, Complex.exp_int_mul_two_pi_mul_I]
  exact isAlgebraic_one

end OMA.W250A

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_252059.main := by
  intro X hX
  -- the set S of good angles is countable
  set S : Set ℝ := {θ : ℝ | IsAlgebraic ℚ (Complex.exp (θ * Complex.I)) ∧ θ ∈ Set.Ioc (-π) π}
    with hS
  have hSc : S.Countable := by
    have hmaps : Set.MapsTo (fun θ : ℝ => Complex.exp (θ * Complex.I)) S
        {z : ℂ | IsAlgebraic ℚ z} := fun θ hθ => hθ.1
    refine hmaps.countable_of_injOn ?_ (Algebraic.countable ℚ ℂ)
    intro a ha b hb hab
    have h1 := congrArg Complex.arg hab
    simp only at h1
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ha.2,
      Complex.arg_cos_add_sin_mul_I hb.2] at h1
    exact h1
  have hXc : X.Countable := by
    have : X ⊆ (fun p : ℝ × ℝ => p.1 / p.2) '' (S ×ˢ S) := by
      rw [hX]
      rintro r ⟨θ, φ, h1, h2, h3, h4, _, rfl⟩
      exact ⟨(θ, φ), ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩, rfl⟩
    exact ((hSc.prod hSc).image _).mono this
  have hsub : Set.range ((↑) : ℚ → ℝ) ⊆ X := by
    rintro _ ⟨q, rfl⟩
    rw [hX]
    set M : ℕ := q.den + q.num.natAbs with hMdef
    have hden := q.den_pos
    have hM : 0 < M := by omega
    have hMR : (0 : ℝ) < M := by exact_mod_cast hM
    have hlt : -(M : ℤ) < q.num ∧ q.num < M := by omega
    have hlt1 : -(M : ℝ) < q.num := by exact_mod_cast hlt.1
    have hlt2 : (q.num : ℝ) < M := by exact_mod_cast hlt.2
    have hdenle : (q.den : ℝ) ≤ M := by
      have : q.den ≤ M := by omega
      exact_mod_cast this
    have hdenR : (0 : ℝ) < q.den := by exact_mod_cast hden
    have hpi := Real.pi_pos
    refine ⟨π * q.num / M, π * q.den / M, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply OMA.W250A.alg_root _ q.num M hM
      field_simp
    · apply OMA.W250A.alg_root _ q.den M hM
      field_simp
      push_cast
      ring
    · constructor
      · rw [lt_div_iff₀ hMR]; nlinarith
      · rw [div_le_iff₀ hMR]; nlinarith
    · constructor
      · rw [lt_div_iff₀ hMR]; nlinarith
      · rw [div_le_iff₀ hMR]; nlinarith
    · positivity
    · rw [Rat.cast_def]
      field_simp
  refine ⟨(Set.ssubset_iff_of_subset hsub).2 ?_, Set.ssubset_univ_iff.2 ?_⟩
  · refine ⟨Real.arccos (3 / 5) / π, ?_, ?_⟩
    · rw [hX]
      have hpi := Real.pi_pos
      have hexp : Complex.exp ((Real.arccos (3 / 5) : ℂ) * Complex.I)
          = ((3 : ℂ) + 4 * Complex.I) / 5 := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_arccos (by norm_num) (by norm_num), Real.sin_arccos]
        have : √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
          rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
        rw [this]
        push_cast
        ring
      refine ⟨Real.arccos (3 / 5), π, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · rw [hexp]
        have hI : IsIntegral ℚ Complex.I := by
          apply IsIntegral.of_pow (n := 2) (by norm_num)
          rw [Complex.I_sq]
          have := isIntegral_algebraMap (R := ℚ) (A := ℂ) (x := -1)
          simpa using this
        have he : ((3 : ℂ) + 4 * Complex.I) / 5
            = algebraMap ℚ ℂ (3 / 5) + algebraMap ℚ ℂ (4 / 5) * Complex.I := by
          simp only [map_div₀, map_ofNat]
          ring
        rw [he]
        exact (isIntegral_algebraMap.add (isIntegral_algebraMap.mul hI)).isAlgebraic
      · rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi,
          Real.sin_pi]
        simpa using (isAlgebraic_algebraMap (-1 : ℚ) : IsAlgebraic ℚ (algebraMap ℚ ℂ (-1)))
      · exact ⟨by linarith [Real.arccos_nonneg (3 / 5)], Real.arccos_le_pi _⟩
      · exact ⟨by linarith, le_refl _⟩
      · exact hpi.ne'
    · rintro ⟨q, hq⟩
      have hpi := Real.pi_pos
      have ht : Real.arccos (3 / 5) * q.den = π * q.num := by
        have h1 : Real.arccos (3 / 5) = π * q := by
          rw [hq]; field_simp
        rw [h1, Rat.cast_def]
        have : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
        field_simp
      have hexp : Complex.exp ((Real.arccos (3 / 5) : ℂ) * Complex.I)
          = ((3 : ℂ) + 4 * Complex.I) / 5 := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.cos_arccos (by norm_num) (by norm_num), Real.sin_arccos]
        have : √(1 - (3 / 5 : ℝ) ^ 2) = 4 / 5 := by
          rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
        rw [this]
        push_cast
        ring
      apply OMA.W250A.not_root (2 * q.den) (by have := q.den_pos; omega)
      rw [← hexp, ← Complex.exp_nat_mul]
      have : ((2 * q.den : ℕ) : ℂ) * ((Real.arccos (3 / 5) : ℂ) * Complex.I)
          = (q.num : ℂ) * (2 * π * Complex.I) := by
        have ht' : (Real.arccos (3 / 5) : ℂ) * (q.den : ℂ) = (π : ℂ) * (q.num : ℂ) := by
          exact_mod_cast ht
        push_cast
        linear_combination (2 * Complex.I) * ht'
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
  · intro h
    exact Cardinal.not_countable_real (h ▸ hXc)
