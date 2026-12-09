import OMAStatements.S_arxiv_2608_11325
import Mathlib

open Polynomial OMA.S_arxiv_2608_11325

theorem OMA.deg_2608 (K : Type) [Field K] (C : ℕ → Type) [∀ k, AddCommGroup (C k)]
    [∀ k, Module K (C k)] [∀ k, Module.Finite K (C k)] (d : ∀ k, C (k + 1) →ₗ[K] C k)
    (hdd : ∀ k, d k ∘ₗ d (k + 1) = 0) (k : ℕ) :
    Module.finrank K (C k) = Module.finrank K (H C d k) + r C d k + r C d (k + 1) := by
  have hle : LinearMap.range (d k) ≤ Z C d k := by
    cases k with
    | zero => exact le_top
    | succ k =>
      rintro _ ⟨y, rfl⟩
      show d k (d (k + 1) y) = 0
      have := congrArg (fun f => f y) (hdd k)
      simpa using this
  have h1 := Submodule.finrank_quotient_add_finrank
    ((LinearMap.range (d k)).comap (Z C d k).subtype)
  have h2 : Module.finrank K ((LinearMap.range (d k)).comap (Z C d k).subtype) =
      Module.finrank K (LinearMap.range (d k)) :=
    (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have h3 : Module.finrank K (Z C d k) + r C d k = Module.finrank K (C k) := by
    cases k with
    | zero =>
      show Module.finrank K (⊤ : Submodule K (C 0)) + 0 = Module.finrank K (C 0)
      rw [finrank_top, add_zero]
    | succ k =>
      have := LinearMap.finrank_range_add_finrank_ker (d k)
      show Module.finrank K (LinearMap.ker (d k)) + Module.finrank K (LinearMap.range (d k)) = _
      rw [add_comm]; exact this
  have h4 : r C d (k + 1) = Module.finrank K (LinearMap.range (d k)) := rfl
  have h1' : Module.finrank K (H C d k) + Module.finrank K (LinearMap.range (d k)) =
      Module.finrank K (Z C d k) := by rw [← h2]; exact h1
  rw [h4]
  omega

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_11325.main := by
  intro K _ C _ _ _ d hdd n hn
  have hdeg := OMA.deg_2608 K C d hdd
  have hrn : r C d (n + 1) = 0 := by
    show Module.finrank K (LinearMap.range (d n)) = 0
    have := hn (n + 1) (by omega)
    have h1 := LinearMap.finrank_range_le (d n)
    rw [Module.finrank_zero_of_subsingleton (R := K) (M := C (n + 1))] at h1
    omega
  have hpoly : ∑ k ∈ Finset.range (n + 1), (Module.finrank K (C k) : ℤ[X]) * X ^ k =
      ∑ k ∈ Finset.range (n + 1), (Module.finrank K (H C d k) : ℤ[X]) * X ^ k +
        (1 + X) * ∑ k ∈ Finset.range (n + 1), (r C d (k + 1) : ℤ[X]) * X ^ k := by
    have e1 : ∑ k ∈ Finset.range (n + 1), (Module.finrank K (C k) : ℤ[X]) * X ^ k =
        ∑ k ∈ Finset.range (n + 1), (Module.finrank K (H C d k) : ℤ[X]) * X ^ k +
        ∑ k ∈ Finset.range (n + 1), (r C d k : ℤ[X]) * X ^ k +
        ∑ k ∈ Finset.range (n + 1), (r C d (k + 1) : ℤ[X]) * X ^ k := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [hdeg k]; push_cast; ring
    have e2 : ∑ k ∈ Finset.range (n + 1), (r C d k : ℤ[X]) * X ^ k =
        X * ∑ k ∈ Finset.range (n + 1), (r C d (k + 1) : ℤ[X]) * X ^ k := by
      have hr0 : r C d 0 = 0 := rfl
      rw [Finset.sum_range_succ', Finset.sum_range_succ, hrn, hr0]
      simp only [Nat.cast_zero, zero_mul, add_zero, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      ring
    rw [e1, e2]; ring
  refine ⟨hdeg, hpoly, ?_⟩
  have := congrArg (Polynomial.eval (-1 : ℤ)) hpoly
  simp only [eval_finset_sum, eval_add, eval_mul, eval_natCast, eval_pow, eval_X, eval_one] at this
  rw [this]
  ring
