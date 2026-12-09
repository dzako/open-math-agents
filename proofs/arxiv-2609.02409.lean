import OMAStatements.S_arxiv_2609_02409
import Mathlib

namespace OMA.P_arxiv_2609_02409

open OMA.S_arxiv_2609_02409 PowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R] [IsAddTorsionFree R]

noncomputable def E (f : PowerSeries R) : PowerSeries R :=
  (PowerSeries.exp R).subst f

theorem E_const {f : PowerSeries R} (hf : constantCoeff f = 0) :
    constantCoeff (E f) = 1 := by
  have ha : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  have h1 : (exp R) = 1 + (exp R - 1) := by ring
  have h2 : ((1 : PowerSeries R).subst f : PowerSeries R) = 1 := by
    have := map_one (substAlgHom (R := R) (τ := Unit) (S := R) ha)
    rwa [coe_substAlgHom] at this
  have h3 : constantCoeff (((exp R - 1).subst f : PowerSeries R)) = 0 :=
    constantCoeff_subst_eq_zero hf _ (by simp)
  unfold E
  rw [h1, subst_add ha, h2, map_add, h3]
  simp

theorem E_deriv {f : PowerSeries R} (hf : constantCoeff f = 0) :
    derivative R (E f) = E f * derivative R f := by
  have ha : HasSubst f := HasSubst.of_constantCoeff_zero' hf
  unfold E
  rw [derivative_subst ha, derivative_exp]

theorem E_neg_mul {f : PowerSeries R} (hf : constantCoeff f = 0) :
    E (-f) * E f = 1 := by
  have hf' : constantCoeff (-f) = 0 := by simp [hf]
  apply derivative.ext
  · rw [Derivation.leibniz, E_deriv hf, E_deriv hf', derivative_one, map_neg]
    simp only [smul_eq_mul]
    ring
  · rw [map_mul, E_const hf, E_const hf', map_one, one_mul]

theorem E_add {f g : PowerSeries R} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) : E (f + g) = E f * E g := by
  have hf' : constantCoeff (-f) = 0 := by simp [hf]
  have hg' : constantCoeff (-g) = 0 := by simp [hg]
  have hfg : constantCoeff (f + g) = 0 := by simp [hf, hg]
  have hQ : E (f + g) * E (-f) * E (-g) = 1 := by
    apply derivative.ext
    · rw [Derivation.leibniz, Derivation.leibniz, E_deriv hfg, E_deriv hf', E_deriv hg',
        derivative_one, map_neg, map_neg, map_add]
      simp only [smul_eq_mul]
      ring
    · rw [map_mul, map_mul, E_const hfg, E_const hf', E_const hg', map_one]
      ring
  calc E (f + g) = E (f + g) * (E (-f) * E f) * (E (-g) * E g) := by
        rw [E_neg_mul hf, E_neg_mul hg]; ring
    _ = (E (f + g) * E (-f) * E (-g)) * (E f * E g) := by ring
    _ = E f * E g := by rw [hQ, one_mul]

theorem E_zero : E (0 : PowerSeries R) = 1 := by
  apply derivative.ext
  · rw [E_deriv (by simp), map_zero, mul_zero, derivative_one]
  · rw [E_const (by simp), map_one]

theorem E_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries R)
    (hf : ∀ i, constantCoeff (f i) = 0) : E (∑ i ∈ s, f i) = ∏ i ∈ s, E (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using E_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, E_add (hf a), ih]
    rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => hf i

theorem E_neg_eq_inv {f : PowerSeries R} (hf : constantCoeff f = 0) :
    E (-f) = (E f).invOfUnit 1 := by
  have h1 := mul_invOfUnit (E f) 1 (by rw [E_const hf]; simp)
  calc E (-f) = E (-f) * (E f * (E f).invOfUnit 1) := by rw [h1, mul_one]
    _ = (E (-f) * E f) * (E f).invOfUnit 1 := by ring
    _ = (E f).invOfUnit 1 := by rw [E_neg_mul hf, one_mul]

theorem gammaLog_const (x : Coeff) : constantCoeff (gammaLog x) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, gammaLog, coeff_mk]
  simp

theorem sLog_const (x : Coeff) : constantCoeff (sLog x) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, sLog, coeff_mk]
  simp

theorem bern_reflect (x : Coeff) (m : ℕ) :
    Polynomial.aeval (-x) (Polynomial.bernoulli m) =
      (-1) ^ m * Polynomial.aeval (x + 1) (Polynomial.bernoulli m) := by
  have h := congrArg (Polynomial.aeval (x + 1)) (Polynomial.bernoulli_comp_one_sub_X m)
  rw [Polynomial.aeval_comp] at h
  simp only [map_sub, map_one, Polynomial.aeval_X, map_mul, map_pow, map_neg] at h
  rw [show (1 : Coeff) - (x + 1) = -x by ring] at h
  exact h

theorem bern_shift (y : Coeff) (m : ℕ) :
    Polynomial.aeval (y + 1) (Polynomial.bernoulli m) =
      Polynomial.aeval y (Polynomial.bernoulli m) + (m : ℚ) • y ^ (m - 1) := by
  have h := congrArg (Polynomial.aeval y) (Polynomial.bernoulli_comp_one_add_X m)
  rw [Polynomial.aeval_comp] at h
  simp only [map_add, map_one, Polynomial.aeval_X, map_nsmul, map_pow] at h
  rw [add_comm y 1, h, Nat.cast_smul_eq_nsmul]

theorem gammaLog_reflect (x : Coeff) : gammaLog (-x) = -gammaLog (x + 1) := by
  ext n
  simp only [gammaLog, coeff_mk, map_neg]
  split_ifs with h
  · rw [bern_reflect]
    have hodd : Odd (n + 1) := by
      rcases h with ⟨_, h2⟩
      exact Even.add_one (Nat.even_iff.mpr h2)
    rw [hodd.neg_one_pow, neg_one_mul, smul_neg]
  · simp

theorem gammaLog_step (y : Coeff) : gammaLog y - gammaLog (y + 1) = -sLog y := by
  ext n
  simp only [gammaLog, sLog, coeff_mk, map_sub, map_neg]
  split_ifs with h
  · rw [bern_shift, smul_add, sub_add_cancel_left, smul_smul, Nat.add_sub_cancel]
    congr 2
    have hn : (n : ℚ) ≠ 0 := by exact_mod_cast h.1.ne'
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  · simp

theorem gammaLog_tele (x : Coeff) (m : ℕ) :
    gammaLog x - gammaLog (x + m) = -∑ k ∈ Finset.range m, sLog (x + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, neg_add, ← ih, ← gammaLog_step (x + m)]
    push_cast
    rw [add_assoc]
    ring

theorem solution_main : type_of% @OMA.S_arxiv_2609_02409.main := by
  intro x d _
  have hg : ∀ y : Coeff, gamma y = E (gammaLog y) := fun _ => rfl
  have hs : ∀ y : Coeff, seriesS y = E (sLog y) := fun _ => rfl
  refine ⟨?_, ?_⟩
  · rw [hg, hg, gammaLog_reflect, E_neg_eq_inv (gammaLog_const _)]
  · rw [hg, hg, show -x - (d : Coeff) = -(x + d) by ring, gammaLog_reflect,
      ← E_add (gammaLog_const _) (by simp [gammaLog_const]), ← sub_eq_add_neg,
      show x + (d : Coeff) + 1 = x + ((d + 1 : ℕ) : Coeff) by push_cast; ring,
      gammaLog_tele, ← Finset.sum_neg_distrib, E_sum _ _ (fun k => by simp [sLog_const])]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [hs, E_neg_eq_inv (sLog_const _)]

end OMA.P_arxiv_2609_02409

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_02409.main :=
  OMA.P_arxiv_2609_02409.solution_main
