import OMAStatements.S_arxiv_2105_06043
import Mathlib

open Finset OMA.S_arxiv_2105_06043

theorem OMA.inner_06043 {S Λ : Type} [Fintype S] [DecidableEq S] [Fintype Λ] [DecidableEq Λ]
    (ν : S → ℝ) (hν : ∑ s, ν s = 1) (A B : Finset Λ) (η ζ : Λ → S) :
    ∑ ξ ∈ univ.filter (fun ξ : Λ → S => ∀ x ∈ A, ξ x = η x),
      (if ∀ x ∈ B, ζ x = ξ x then (1 : ℝ) else 0) * ∏ x ∈ Aᶜ, ν (ξ x) =
    (if ∀ x ∈ A ∩ B, ζ x = η x then (1 : ℝ) else 0) * ∏ x ∈ B \ A, ν (ζ x) := by
  let g : Λ → S → ℝ := fun x s => (if x ∈ A then (if s = η x then 1 else 0) else ν s) *
      (if x ∈ B then (if ζ x = s then 1 else 0) else 1)
  have h1 : ∀ ξ : Λ → S, (if ∀ x ∈ A, ξ x = η x then
      (if ∀ x ∈ B, ζ x = ξ x then (1 : ℝ) else 0) * ∏ x ∈ Aᶜ, ν (ξ x) else 0) =
      ∏ x, g x (ξ x) := by
    intro ξ
    simp only [g, prod_mul_distrib]
    rw [prod_ite, prod_ite_mem univ B, prod_boole, prod_boole]
    simp only [filter_mem_eq_inter, univ_inter, filter_not, compl_eq_univ_sdiff]
    split_ifs <;> simp_all
  have h2 : ∀ x, ∑ s, g x s = (if x ∈ A ∩ B then (if ζ x = η x then (1 : ℝ) else 0) else 1) *
      (if x ∈ B \ A then ν (ζ x) else 1) := by
    intro x
    by_cases hA : x ∈ A <;> by_cases hB : x ∈ B <;>
      simp [g, hA, hB, hν, ite_mul, mul_ite, eq_comm]
  rw [sum_filter]
  simp only [h1]
  rw [← Fintype.prod_sum]
  simp only [h2]
  rw [prod_mul_distrib, prod_ite_mem univ (A ∩ B), prod_ite_mem univ (B \ A), prod_boole]
  simp only [univ_inter]

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_06043.main := by
  intro S Λ _ _ _ _ ν hpos hν A B f
  funext η
  unfold condExp
  have hw : ∀ ζ : Λ → S, (∏ x ∈ Bᶜ, ν (ζ x)) * ∏ x ∈ B \ A, ν (ζ x) = ∏ x ∈ (A ∩ B)ᶜ, ν (ζ x) := by
    intro ζ
    rw [← prod_union]
    · congr 1; ext x; simp; tauto
    · rw [disjoint_left]; intro x h1 h2; simp at h1 h2; exact h1 h2.1
  calc _ = ∑ ξ ∈ univ.filter (fun ξ : Λ → S => ∀ x ∈ A, ξ x = η x), ∑ ζ : Λ → S,
        (f ζ * ∏ x ∈ Bᶜ, ν (ζ x)) *
          ((if ∀ x ∈ B, ζ x = ξ x then (1 : ℝ) else 0) * ∏ x ∈ Aᶜ, ν (ξ x)) := by
        refine sum_congr rfl (fun ξ _ => ?_)
        rw [sum_filter, sum_mul]
        refine sum_congr rfl (fun ζ _ => ?_)
        split_ifs <;> ring
    _ = ∑ ζ : Λ → S, (f ζ * ∏ x ∈ Bᶜ, ν (ζ x)) *
          ∑ ξ ∈ univ.filter (fun ξ : Λ → S => ∀ x ∈ A, ξ x = η x),
            ((if ∀ x ∈ B, ζ x = ξ x then (1 : ℝ) else 0) * ∏ x ∈ Aᶜ, ν (ξ x)) := by
        rw [sum_comm]
        exact sum_congr rfl (fun ζ _ => (mul_sum _ _ _).symm)
    _ = _ := by
        rw [sum_filter]
        refine sum_congr rfl (fun ζ _ => ?_)
        rw [OMA.inner_06043 ν hν A B η ζ]
        split_ifs with h
        · rw [← hw]; ring
        · ring
