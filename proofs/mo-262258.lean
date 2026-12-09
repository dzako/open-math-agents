import OMAStatements.S_mo_262258
import Mathlib

/-!
# Proof of `OMA.S_mo_262258.main`

We verify both parts of `OMA.S_mo_262258.main`:
1. For any `k`, bilinearity of `covariance` on `L²` random variables gives
   `variance (∑ w, walk x w) μ = ∑ a, ∑ b, covariance (walk x a) (walk x b) μ`.
2. For `k = 2`, conjugate symmetry `x j i ω = star (x i j ω)` implies
   `(x i j ω * x j i ω).re = square x (i, j) ω = square x (j, i) ω`.
   Grouping `{p : Fin n × Fin n | p.1 ≤ p.2}` yields diagonal terms with coefficient `1`
   and upper-triangular terms with coefficient `2`. By pairwise independence of `square x p`
   on `{p | p.1 ≤ p.2}` and `variance (c * X) = c ^ 2 * variance X`, the variance equals
   `∑ p with p.1 ≤ p.2, (if p.1 = p.2 then 1 else 4) * variance (square x p) μ`.
-/

namespace OMA.P_mo_262258

open MeasureTheory ProbabilityTheory

private lemma square_symm {Ω : Type*} {n : ℕ} (x : Fin n → Fin n → Ω → ℂ)
    (hsym : ∀ i j ω, x j i ω = star (x i j ω)) (i j : Fin n) (ω : Ω) :
    OMA.S_mo_262258.square x (j, i) ω = OMA.S_mo_262258.square x (i, j) ω := by
  dsimp [OMA.S_mo_262258.square]
  rw [hsym i j ω]
  exact Complex.normSq_conj (x i j ω)

private lemma re_mul_symm_eq_square {Ω : Type*} {n : ℕ} (x : Fin n → Fin n → Ω → ℂ)
    (hsym : ∀ i j ω, x j i ω = star (x i j ω)) (i j : Fin n) (ω : Ω) :
    (x i j ω * x j i ω).re = OMA.S_mo_262258.square x (i, j) ω := by
  dsimp [OMA.S_mo_262258.square]
  rw [hsym i j ω]
  simp [Complex.mul_conj, Complex.normSq_apply]

private lemma variance_sum_eq_sum_sum_cov {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {ι : Type*} [Fintype ι] (f : ι → Ω → ℝ) (hf : ∀ i, MemLp (f i) 2 μ) :
    variance (fun ω => ∑ i : ι, f i ω) μ = ∑ a : ι, ∑ b : ι, covariance (f a) (f b) μ := by
  have hfun : (fun ω => ∑ i : ι, f i ω) = ∑ i : ι, f i := by
    ext ω
    simp
  have hsum_mem : MemLp (∑ i : ι, f i) 2 μ := by
    simpa [← hfun] using memLp_finsetSum (Finset.univ : Finset ι) fun i _ => hf i
  rw [hfun, ← covariance_self hsum_mem.aestronglyMeasurable.aemeasurable]
  rw [covariance_sum_left (X := f) (Y := ∑ b : ι, f b) hf hsum_mem]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [covariance_comm (f a), covariance_sum_left (X := f) (Y := f a) hf (hf a)]
  exact Finset.sum_congr rfl fun b _ => covariance_comm (f b) (f a)

private lemma solution_aux : type_of% @OMA.S_mo_262258.main := by
  intro Ω _ μ _ n x hsym
  constructor
  · intro k _ hw
    exact variance_sum_eq_sum_sum_cov μ (OMA.S_mo_262258.walk x) hw
  · intro hmem hindep
    let S : Finset (Fin n × Fin n) :=
      (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≤ p.2)
    let w : (Fin n × Fin n) → ℝ := fun p => if p.1 = p.2 then 1 else 2
    have hsum_eq : ∀ ω : Ω,
        (∑ i : Fin n, ∑ j : Fin n, (x i j ω * x j i ω).re) =
          ∑ p ∈ S, w p * OMA.S_mo_262258.square x p ω := by
      intro ω
      have hsq :
          (∑ i : Fin n, ∑ j : Fin n, (x i j ω * x j i ω).re) =
            ∑ p : Fin n × Fin n, OMA.S_mo_262258.square x p ω := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        exact re_mul_symm_eq_square x hsym i j ω
      rw [hsq]
      let g : Fin n × Fin n → Fin n × Fin n := fun p =>
        if p.1 ≤ p.2 then p else (p.2, p.1)
      have hg_maps : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)), g p ∈ S := by
        intro p _
        dsimp [S, g]
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_cases hle : p.1 ≤ p.2
        · simp [hle]
        · have hle' : p.2 ≤ p.1 := le_of_not_ge hle
          simp [hle, hle']
      rw [← Finset.sum_fiberwise_of_maps_to hg_maps]
      refine Finset.sum_congr rfl fun p hp => ?_
      dsimp [S] at hp
      rw [Finset.mem_filter] at hp
      have hp_le : p.1 ≤ p.2 := hp.2
      by_cases heq : p.1 = p.2
      · have hfib : (Finset.univ.filter fun q : Fin n × Fin n => g q = p) = {p} := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, g]
          constructor
          · intro hq
            by_cases hle : q.1 ≤ q.2
            · simpa [hle] using hq
            · have hle' : q.2 ≤ q.1 := le_of_not_ge hle
              simp only [hle, ↓reduceIte] at hq
              have hq1 : q.2 = p.1 := congrArg Prod.fst hq
              have hq2 : q.1 = p.2 := congrArg Prod.snd hq
              omega
          · rintro rfl
            simp [hp_le]
        rw [hfib, Finset.sum_singleton]
        simp [w, heq]
      · have hlt : p.1 < p.2 := lt_of_le_of_ne hp_le heq
        let p' : Fin n × Fin n := (p.2, p.1)
        have hpp' : p ≠ p' := by
          intro h
          have h1 : p.1 = p.2 := congrArg Prod.fst h
          exact heq h1
        have hfib : (Finset.univ.filter fun q : Fin n × Fin n => g q = p) = {p, p'} := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, g]
          constructor
          · intro hq
            by_cases hle : q.1 ≤ q.2
            · left
              simpa [hle] using hq
            · right
              simp only [hle, ↓reduceIte] at hq
              refine Prod.ext ?_ ?_
              · exact congrArg Prod.snd hq
              · exact congrArg Prod.fst hq
          · rintro (rfl | rfl)
            · simp [hp_le]
            · have hnot : ¬ (p'.1 ≤ p'.2) := by
                dsimp [p']
                omega
              simp [hnot, p']
        rw [hfib, Finset.sum_pair hpp']
        have hsq_p' : OMA.S_mo_262258.square x p' ω = OMA.S_mo_262258.square x p ω := by
          dsimp [p']
          exact square_symm x hsym p.1 p.2 ω
        rw [hsq_p']
        simp only [w, heq, ↓reduceIte]
        ring
    simp_rw [hsum_eq]
    let Y : (Fin n × Fin n) → Ω → ℝ := fun p ω => w p * OMA.S_mo_262258.square x p ω
    have hY_mem : ∀ p, MemLp (Y p) 2 μ := fun p => (hmem p).const_mul (w p)
    have hcov_zero : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → covariance (Y p) (Y q) μ = 0 := by
      intro p hp q hq hpq
      dsimp [S] at hp hq
      rw [Finset.mem_filter] at hp hq
      have hind := hindep p q hp.2 hq.2 hpq
      have hindY : IndepFun (Y p) (Y q) μ :=
        hind.comp (measurable_const_mul (w p)) (measurable_const_mul (w q))
      exact hindY.covariance_eq_zero (hY_mem p) (hY_mem q)
    have hvar_sum :
        variance (fun ω => ∑ p ∈ S, Y p ω) μ = ∑ p ∈ S, variance (Y p) μ := by
      have hfun_eq : (fun ω => ∑ p ∈ S, Y p ω) = fun ω => ∑ p : S, Y p.1 ω := by
        ext ω
        exact (Finset.sum_coe_sort S fun p => Y p ω).symm
      rw [hfun_eq]
      rw [variance_sum_eq_sum_sum_cov μ (fun p : S => Y p.1) (fun p => hY_mem p.1)]
      have hdiag :
          (∑ a : S, ∑ b : S, covariance (Y a.1) (Y b.1) μ) = ∑ a : S, variance (Y a.1) μ := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a]
        · exact covariance_self (hY_mem a.1).aestronglyMeasurable.aemeasurable
        · intro b _ hba
          exact hcov_zero a.1 a.2 b.1 b.2 (fun h => hba (Subtype.ext h.symm))
        · intro ha
          exact absurd (Finset.mem_univ a) ha
      rw [hdiag]
      exact Finset.sum_coe_sort S fun p => variance (Y p) μ
    rw [hvar_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    dsimp [Y]
    rw [variance_const_mul]
    dsimp [w]
    split_ifs <;> ring

end OMA.P_mo_262258

theorem OMA.solution : type_of% @OMA.S_mo_262258.main := OMA.P_mo_262258.solution_aux
