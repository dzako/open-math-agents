import OMAStatements.S_arxiv_2207_03685

open OMA.S_arxiv_2207_03685

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_03685.main := by
  intro r hr μ hsum hdiff
  have hr_pos : 0 < r := by omega
  haveI : NeZero r := ⟨by omega⟩
  have hrQ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let i0 : Fin r := ⟨0, hr_pos⟩
  choose a ha using fun i : Fin r => hdiff i i0
  have hrμ0_eq : (r : ℚ) * μ i0 = -((∑ i : Fin r, a i : ℤ) : ℚ) := by
    have h1 : ∑ i : Fin r, (μ i - μ i0) = ∑ i : Fin r, (a i : ℚ) :=
      Finset.sum_congr rfl fun i _ => ha i
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, zero_sub] at h1
    push_cast
    linarith
  let m0 : ℤ := -(∑ i : Fin r, a i)
  have hm0 : (r : ℚ) * μ i0 = (m0 : ℚ) := by
    change (r : ℚ) * μ i0 = ((-(∑ i : Fin r, a i) : ℤ) : ℚ)
    rw [Int.cast_neg]
    exact hrμ0_eq
  let m : Fin r → ℤ := fun i => m0 + (r : ℤ) * a i
  have hm_eq : ∀ i : Fin r, (r : ℚ) * μ i = (m i : ℚ) := fun i => by
    dsimp [m]
    push_cast
    have h := ha i
    have h1 : (r : ℚ) * (μ i - μ i0) = (r : ℚ) * (a i : ℚ) := congrArg ((r : ℚ) * ·) h
    linarith [hm0]
  have hm0_nonneg : 0 ≤ m0 % (r : ℤ) := Int.emod_nonneg m0 (by omega)
  have hm0_lt : m0 % (r : ℤ) < (r : ℤ) := Int.emod_lt_of_pos m0 (by omega)
  let c : Fin r := ⟨(m0 % (r : ℤ)).toNat, by omega⟩
  let w : Equiv.Perm (Fin r) := Equiv.subRight c
  have hw_symm : ∀ i : Fin r, w.symm i = i + c := fun _ => rfl
  have hc_mod : ((c : ℕ) : ℤ) = m0 % (r : ℤ) := by
    change ((m0 % (r : ℤ)).toNat : ℤ) = m0 % (r : ℤ)
    exact Int.toNat_of_nonneg hm0_nonneg
  have hdvd : ∀ i : Fin r, (r : ℤ) ∣ (m i + (i : ℤ) - ((w.symm i : ℕ) : ℤ)) := by
    intro i
    rw [Int.dvd_iff_emod_eq_zero, hw_symm]
    have hval : ((i + c : Fin r) : ℕ) = ((i : ℕ) + (c : ℕ)) % r := Fin.val_add i c
    have hvalZ : (((i + c : Fin r) : ℕ) : ℤ) % (r : ℤ) = ((i : ℤ) + ((c : ℕ) : ℤ)) % (r : ℤ) := by
      rw [hval, Int.natCast_emod, Int.natCast_add, Int.emod_emod]
    have hm_mod : m i % (r : ℤ) = m0 % (r : ℤ) := by
      dsimp [m]
      rw [Int.add_mul_emod_self_left]
    have hc_self : ((c : ℕ) : ℤ) % (r : ℤ) = ((c : ℕ) : ℤ) := by
      rw [hc_mod, Int.emod_emod]
    rw [Int.sub_emod, hvalZ, Int.add_emod (m i) (i : ℤ), hm_mod, ← hc_mod, ← hc_self,
      add_comm (((c : ℕ) : ℤ) % (r : ℤ)) ((i : ℤ) % (r : ℤ)),
      ← Int.add_emod (i : ℤ) ((c : ℕ) : ℤ), hc_self, sub_self, Int.zero_emod]
  choose v hv using hdvd
  refine ⟨w, v, ?_, ?_⟩
  · have hsum_rv : (r : ℤ) * ∑ i : Fin r, v i = 0 := by
      rw [Finset.mul_sum]
      have hterm : ∀ i : Fin r, (r : ℤ) * v i = m i + (i : ℤ) - ((w.symm i : ℕ) : ℤ) := fun i => (hv i).symm
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hperm : ∑ i : Fin r, ((w.symm i : ℕ) : ℤ) = ∑ i : Fin r, ((i : ℕ) : ℤ) :=
        Equiv.sum_comp w.symm (fun j : Fin r => ((j : ℕ) : ℤ))
      have hm_sum : ∑ i : Fin r, m i = 0 := by
        have hQ : ((∑ i : Fin r, m i : ℤ) : ℚ) = 0 := by
          push_cast
          simp_rw [← hm_eq]
          rw [← Finset.mul_sum, hsum, mul_zero]
        exact_mod_cast hQ
      rw [hperm, hm_sum]
      ring
    have hrZ : (r : ℤ) ≠ 0 := by omega
    exact (mul_eq_zero.mp hsum_rv).resolve_left hrZ
  · intro i
    unfold weylVector
    have hq : (m i : ℚ) + (i : ℚ) - ((w.symm i : ℕ) : ℚ) = (r : ℚ) * (v i : ℚ) := by
      have h := hv i
      exact_mod_cast h
    rw [hm_eq i]
    linarith
