import OMAStatements.S_mo_478074
import Mathlib

namespace OMA.Aux_mo478074
open MeasureTheory Filter OMA.S_mo_478074

lemma theta_mono (σ : ℝ → ℝ) (hσ : ∀ t, 0 < σ t ∧ σ t < 1) (z : Path) (N : ℕ)
    (hz : ∀ i ≥ N, z i = false) : ∀ k, theta σ z N ≤ theta σ z (N + k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : theta σ z (N + (k+1)) = theta σ z (N+k) + 2 * (σ (theta σ z (N+k)) - (if z (N+k) then 1 else 0)) := rfl
    rw [h1, hz (N+k) (by omega)]
    have := (hσ (theta σ z (N+k))).1
    simp
    linarith

lemma null_single (σ : ℝ → ℝ) (hm : Monotone σ) (hσ : ∀ t, 0 < σ t ∧ σ t < 1)
    (μ : Measure Path) [IsProbabilityMeasure μ]
    (hμ : ∀ x n, μ.real (cylinder x (n+1)) = μ.real (cylinder x n) *
      (if x n then σ (theta σ x n) else 1 - σ (theta σ x n)))
    (z : Path) (N : ℕ) (hz : ∀ i ≥ N, z i = false) : μ {z} = 0 := by
  set c := σ (theta σ z N) with hc
  have hc0 : 0 < c := (hσ _).1
  have hc1 : c < 1 := (hσ _).2
  have key : ∀ k, μ.real (cylinder z (N+k)) ≤ (1-c)^k := by
    intro k
    induction k with
    | zero =>
      simp only [add_zero, pow_zero]
      exact measureReal_le_one
    | succ k ih =>
      have h1 := hμ z (N+k)
      rw [← add_assoc, h1, hz (N+k) (by omega)]
      simp only [Bool.false_eq_true, if_false, pow_succ]
      have hs : c ≤ σ (theta σ z (N+k)) := hm (theta_mono σ hσ z N hz k)
      have hnn : 0 ≤ μ.real (cylinder z (N+k)) := measureReal_nonneg
      have h2 : 1 - σ (theta σ z (N+k)) ≤ 1 - c := by linarith
      calc μ.real (cylinder z (N+k)) * (1 - σ (theta σ z (N+k)))
          ≤ μ.real (cylinder z (N+k)) * (1 - c) := mul_le_mul_of_nonneg_left h2 hnn
        _ ≤ (1-c)^k * (1-c) := mul_le_mul_of_nonneg_right ih (by linarith)
  have hsub : ∀ k, μ.real {z} ≤ (1-c)^k := by
    intro k
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (key k)
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    intro i _; rfl
  have hlim : Tendsto (fun k : ℕ => (1-c)^k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have h0 : μ.real {z} ≤ 0 := ge_of_tendsto' hlim hsub
  have h0' : μ.real {z} = 0 := le_antisymm h0 measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0'

lemma total_mono (x : Path) : Monotone (total x) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold total
  rw [Finset.sum_range_succ]
  omega

end OMA.Aux_mo478074

open OMA.Aux_mo478074 OMA.S_mo_478074 MeasureTheory Filter in
theorem OMA.solution : type_of% @OMA.S_mo_478074.main := by
  intro σ hm hσ μ _ hμ
  let f : (Σ N : ℕ, (Fin N → Bool)) → Path := fun p i => if h : i < p.1 then p.2 ⟨i, h⟩ else false
  have hcount : (Set.range f).Countable := Set.countable_range f
  have h0 : μ (Set.range f) = 0 := by
    have : Set.range f = ⋃ p, {f p} := by
      ext y; simp [eq_comm]
    rw [this]
    refine measure_iUnion_null (fun p => ?_)
    refine null_single σ hm hσ μ hμ (f p) p.1 ?_
    intro i hi
    simp [f, show ¬ i < p.1 by omega]
  have hnull : ∀ᵐ x ∂μ, x ∉ Set.range f := by
    have := (compl_mem_ae_iff (μ := μ) (s := Set.range f)).2 h0
    exact this
  filter_upwards [hnull] with x hx
  have hinf : ∀ N, ∃ i ≥ N, x i = true := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨N, hN⟩ := hcon
    apply hx
    refine ⟨⟨N, fun j => x j⟩, ?_⟩
    funext i
    by_cases h : i < N
    · simp [f, h]
    · simp [f, h]
      have := hN i (by omega)
      simpa using this.symm
  have hex : ∀ k, ∃ n, k ≤ total x n := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨i, hi, hxi⟩ := hinf n
      refine ⟨i+1, ?_⟩
      have h1 : total x n ≤ total x i := total_mono x hi
      have h2 : total x (i+1) = total x i + 1 := by
        unfold total
        rw [Finset.sum_range_succ]; simp [hxi]
      omega
  exact tendsto_atTop_atTop_of_monotone (total_mono x) (fun k => by
    obtain ⟨n, hn⟩ := hex k; exact ⟨n, hn⟩)
