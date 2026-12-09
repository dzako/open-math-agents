import OMAStatements.S_mo_313576
import Mathlib

open Polynomial

theorem OMA.zset_eq (p : ℂ[X]) (hp : p ≠ 0) :
    {x : ℂ | p.eval x = 0} = ((p.roots.toFinset : Finset ℂ) : Set ℂ) := by
  ext x
  simp [Multiset.mem_toFinset, mem_roots hp]

theorem OMA.ncard_le (p : ℂ[X]) (hp : p ≠ 0) :
    {x : ℂ | p.eval x = 0}.ncard ≤ p.natDegree := by
  rw [OMA.zset_eq p hp, Set.ncard_coe_finset]
  exact (Multiset.toFinset_card_le _).trans (card_roots' p)

theorem OMA.natDeg (k : ℕ) (z y : ℂ) (hz : z ≠ 0) :
    (C z * X ^ (k + 2) + (X - C y)).natDegree = k + 2 := by
  rw [natDegree_add_eq_left_of_natDegree_lt]
  · exact natDegree_C_mul_X_pow _ _ hz
  · rw [natDegree_C_mul_X_pow _ _ hz, natDegree_X_sub_C]
    omega

theorem OMA.ne0 (k : ℕ) (z y : ℂ) (hz : z ≠ 0) :
    (C z * X ^ (k + 2) + (X - C y)) ≠ 0 := by
  intro h
  have := OMA.natDeg k z y hz
  rw [h, natDegree_zero] at this
  omega

theorem OMA.solution : type_of% @OMA.S_mo_313576.main := by
  intro d hd
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  refine ⟨?_, ?_⟩
  · simp only [zero_mul, zero_add]
    exact Function.bijective_id
  intro z hz
  refine ⟨?_, ?_⟩
  · intro y
    have h := OMA.ncard_le _ (OMA.ne0 k z y hz)
    rw [OMA.natDeg k z y hz] at h
    convert h using 3
    simp [sub_eq_zero, add_sub_assoc', ← add_sub_assoc]
  · set p : ℂ[X] := C z * X ^ (k + 2) + (X - C 0) with hpdef
    have hp : p ≠ 0 := OMA.ne0 k z 0 hz
    have hdeg : p.natDegree = k + 2 := OMA.natDeg k z 0 hz
    have hset : {x : ℂ | z * x ^ (k + 2) + x = 0} = {x : ℂ | p.eval x = 0} := by
      ext x; simp [hpdef]
    rw [hset, OMA.zset_eq p hp, Set.ncard_coe_finset]
    have hnd : p.roots.Nodup := by
      classical
      rw [Multiset.nodup_iff_count_le_one]
      intro a
      rw [count_roots]
      by_contra hc
      rw [not_le] at hc
      rw [one_lt_rootMultiplicity_iff_isRoot hp] at hc
      obtain ⟨h1, h2⟩ := hc
      simp only [hpdef, IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_sub,
        sub_zero, derivative_add, derivative_mul, derivative_C, derivative_X_pow,
        derivative_sub, derivative_X, zero_mul, zero_add, map_zero] at h1 h2
      push_cast at h2
      by_cases ha : a = 0
      · subst ha
        simp at h2
      · have e1 : a * (z * a ^ (k + 1) + 1) = 0 := by
          rw [← h1]; ring
        have e2 : z * a ^ (k + 1) = -1 := by
          have := (mul_eq_zero.mp e1).resolve_left ha
          linear_combination this
        have : z * (((k:ℂ) + 2) * a ^ (k + 1)) + 1 = 0 := by
          simpa using h2
        have h3 : ((k:ℂ) + 1) = 0 := by
          linear_combination -this + ((k:ℂ) + 2) * e2
        have : ((k + 1 : ℕ) : ℂ) = 0 := by push_cast; exact h3
        exact absurd (Nat.cast_eq_zero.mp this) (by omega)
    rw [Multiset.toFinset_card_of_nodup hnd, IsAlgClosed.card_roots_eq_natDegree, hdeg]
