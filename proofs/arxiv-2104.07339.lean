import OMAStatements.S_arxiv_2104_07339
import Mathlib

namespace OMA.P_arxiv_2104_07339

open MvPolynomial

theorem aeval_cast (P : MvPolynomial (Fin 2) ℚ) (x y : ℕ) :
    aeval ![(x : ℝ), (y : ℝ)] P = ((eval ![(x : ℚ), (y : ℚ)] P : ℚ) : ℝ) := by
  have h : ![(x : ℝ), (y : ℝ)] = (algebraMap ℚ ℝ) ∘ ![(x : ℚ), (y : ℚ)] := by
    funext i
    fin_cases i <;> simp
  rw [h, MvPolynomial.aeval_algebraMap_apply, MvPolynomial.aeval_eq_eval]
  rfl

theorem eq_zero_of_nat (P : MvPolynomial (Fin 2) ℚ)
    (h : ∀ x y : ℕ, eval ![(x : ℚ), (y : ℚ)] P = 0) : P = 0 := by
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P
    (fun i => (Finset.range (P.degreeOf i + 1)).image (fun n : ℕ => (n : ℚ))) ?_ ?_
  · intro i
    rw [Finset.card_image_of_injective _ Nat.cast_injective]
    simp
  · intro v hv
    obtain ⟨n0, -, h0⟩ := Finset.mem_image.mp (hv 0)
    obtain ⟨n1, -, h1⟩ := Finset.mem_image.mp (hv 1)
    have hv' : v = ![(n0 : ℚ), (n1 : ℚ)] := by
      funext i
      fin_cases i
      · simp [h0]
      · simp [h1]
    rw [hv']
    exact h n0 n1

theorem solution_main : type_of% @OMA.S_arxiv_2104_07339.main := by
  intro s a Q _ hli hval i
  by_contra hne
  push Not at hne
  let p : Submodule ℚ ℝ := Submodule.span ℚ {1}
  have hnot : a i ∉ p := by
    intro hm
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp hm
    exact hne q (by rw [← hq, Rat.smul_def, mul_one])
  obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hfone : f 1 = 0 := by
    have hm : f 1 ∈ p.map f :=
      Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self 1)
    rw [hmap] at hm
    simpa using hm
  have hf1 : ∀ q : ℚ, f (q : ℝ) = 0 := by
    intro q
    have hq : (q : ℝ) = q • (1 : ℝ) := by rw [Rat.smul_def, mul_one]
    rw [hq, map_smul, hfone, smul_zero]
  have hP : (∑ j, f (a j) • Q j) = 0 := by
    apply eq_zero_of_nat
    intro x y
    obtain ⟨r, hr⟩ := hval x y
    have := congrArg f hr
    rw [hf1] at this
    simp_rw [aeval_cast] at this
    have e : ∀ j, a j * ((eval ![(x : ℚ), (y : ℚ)] (Q j) : ℚ) : ℝ)
        = (eval ![(x : ℚ), (y : ℚ)] (Q j)) • a j := by
      intro j; rw [Rat.smul_def, mul_comm]
    simp_rw [e, map_sum, map_smul, smul_eq_mul] at this
    rw [map_sum]
    simp_rw [smul_eval]
    rw [← this]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  exact hf (Fintype.linearIndependent_iff.mp hli _ hP i)

end OMA.P_arxiv_2104_07339

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_07339.main :=
  OMA.P_arxiv_2104_07339.solution_main
