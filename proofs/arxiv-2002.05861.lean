import OMAStatements.S_arxiv_2002_05861
import Mathlib

open OMA.S_arxiv_2002_05861

private lemma denominator_eq_sum {l : ℕ} (x : Fin (l + 1) → ℝ) (u : ℝ) :
    denominator x u =
      ∑ s ∈ (Finset.univ : Finset (Fin (l + 1))).powerset,
        (∏ i ∈ s, -x i) * u ^ s.card := by
  unfold denominator
  have h1 : ∀ i : Fin (l + 1), 1 - x i * u = 1 + (-x i * u) := fun i => by ring
  simp_rw [h1, Finset.prod_one_add]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const]

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_05861.main := by
  intro l x t _ ht0 hden0
  let D : ℝ :=
    ∑ s ∈ (Finset.univ : Finset (Fin (l + 1))).powerset,
      (∏ i ∈ s, -x i) * ((s.card : ℝ) * t ^ (s.card - 1))
  have hden_deriv : HasDerivAt (denominator x) D t := by
    have hfun : denominator x = fun u =>
        ∑ s ∈ (Finset.univ : Finset (Fin (l + 1))).powerset,
          (∏ i ∈ s, -x i) * u ^ s.card :=
      funext (denominator_eq_sum x)
    rw [hfun]
    exact HasDerivAt.fun_sum fun s _ => (hasDerivAt_pow s.card t).const_mul (∏ i ∈ s, -x i)
  have hpar_deriv :
      HasDerivAt (parameter x)
        ((-1 * denominator x t - -t * D) / (denominator x t) ^ 2) t :=
    (hasDerivAt_id t).neg.div hden_deriv hden0
  have hderiv : deriv (parameter x) t =
      (-1 * denominator x t - -t * D) / (denominator x t) ^ 2 :=
    hpar_deriv.deriv
  have hlhs : -((parameter x t / t) ^ 2)⁻¹ * deriv (parameter x) t = denominator x t - t * D := by
    rw [hderiv]
    unfold parameter
    field_simp
    ring
  rw [hlhs, denominator_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  cases hs : s.card with
  | zero => simp [hs]
  | succ k =>
    simp only [Nat.succ_sub_succ_eq_sub, tsub_zero, Nat.cast_succ]
    rw [pow_succ']
    ring
