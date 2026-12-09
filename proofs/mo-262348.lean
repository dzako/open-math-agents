import OMAStatements.S_mo_262348
import Mathlib

open OMA.S_mo_262348

private lemma nilpotent_of_sl2_fix {g : Matrix.SpecialLinearGroup (Fin 2) ℂ}
    {v : Fin 2 → ℂ} (hv : v ≠ 0) (hfix : (g : Matrix (Fin 2) (Fin 2) ℂ).mulVec v = v) :
    ((g : Matrix (Fin 2) (Fin 2) ℂ) - 1) ^ 2 = 0 := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := g
  have hdet : M.det = 1 := g.prop
  have hdet_exp : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by
    simpa [Matrix.det_fin_two] using hdet
  have hfix0 : (M 0 0 - 1) * v 0 + M 0 1 * v 1 = 0 := by
    have h0 := congrFun hfix 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
    linear_combination h0
  have hfix1 : M 1 0 * v 0 + (M 1 1 - 1) * v 1 = 0 := by
    have h1 := congrFun hfix 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    linear_combination h1
  have hdet_sub : (M 0 0 - 1) * (M 1 1 - 1) - M 0 1 * M 1 0 = 0 := by
    have h0' : ((M 0 0 - 1) * (M 1 1 - 1) - M 0 1 * M 1 0) * v 0 = 0 := by
      linear_combination (M 1 1 - 1) * hfix0 - M 0 1 * hfix1
    have h1' : ((M 0 0 - 1) * (M 1 1 - 1) - M 0 1 * M 1 0) * v 1 = 0 := by
      linear_combination -M 1 0 * hfix0 + (M 0 0 - 1) * hfix1
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := by
        intro h1; apply hv; ext i; fin_cases i <;> assumption
      exact (mul_eq_zero.mp h1').resolve_right hv1
    · exact (mul_eq_zero.mp h0').resolve_right hv0
  have htr : M 0 0 + M 1 1 = 2 := by linear_combination hdet_exp - hdet_sub
  change (M - 1) ^ 2 = 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination M 0 0 * htr - hdet_exp
  · linear_combination M 0 1 * htr
  · linear_combination M 1 0 * htr
  · linear_combination M 1 1 * htr - hdet_exp

private lemma one_add_nilp_pow {N : Matrix (Fin 2) (Fin 2) ℂ} (hN : N ^ 2 = 0) :
    ∀ m : ℕ, (1 + N) ^ m = 1 + (m : ℂ) • N
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, one_add_nilp_pow hN m, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
      smul_mul_assoc, ← sq, hN, smul_zero, add_zero, add_assoc]
    congr 1
    push_cast
    rw [add_smul, one_smul, add_comm]

theorem OMA.solution : type_of% @OMA.S_mo_262348.main := by
  intro G hfin hGne ⟨S, hSrefl, hSgen⟩
  have hSempty : S = ∅ := by
    ext s
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hsS
    obtain ⟨hsne, v, hvne, hfix⟩ := hSrefl s hsS
    have hsG : s ∈ G := hSgen ▸ Subgroup.subset_closure hsS
    have : Fintype G := Fintype.ofFinite G
    let m : ℕ := Fintype.card G
    have hm_pos : 0 < m := Fintype.card_pos
    have hsm : s ^ m = 1 := by
      have hpow : (⟨s, hsG⟩ : G) ^ m = 1 := pow_card_eq_one
      exact congrArg Subtype.val hpow
    let N : Matrix (Fin 2) (Fin 2) ℂ := (s : Matrix (Fin 2) (Fin 2) ℂ) - 1
    have hN2 : N ^ 2 = 0 := nilpotent_of_sl2_fix hvne hfix
    have hs_eq : (s : Matrix (Fin 2) (Fin 2) ℂ) = 1 + N := by simp [N]
    have hpowM : (1 + N) ^ m = 1 := by
      rw [← hs_eq]
      simpa using congrArg (fun x : Matrix.SpecialLinearGroup (Fin 2) ℂ =>
        (x : Matrix (Fin 2) (Fin 2) ℂ)) hsm
    rw [one_add_nilp_pow hN2 m] at hpowM
    have hmN : (m : ℂ) • N = 0 := by
      have := congrArg (· - 1) hpowM
      simpa using this
    have hN0 : N = 0 := (smul_eq_zero.mp hmN).resolve_left (Nat.cast_ne_zero.mpr hm_pos.ne')
    have hs1 : (s : Matrix (Fin 2) (Fin 2) ℂ) = 1 := sub_eq_zero.mp hN0
    exact hsne (Subtype.ext hs1)
  rw [hSempty, Subgroup.closure_empty] at hSgen
  exact hGne hSgen.symm
