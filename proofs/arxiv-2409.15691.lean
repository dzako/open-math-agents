import OMAStatements.S_arxiv_2409_15691
import Mathlib

namespace Arxiv240915691

open OMA.S_arxiv_2409_15691

private lemma perm_fin2_cases (σ : Equiv.Perm (Fin 2)) :
    σ = 1 ∨ σ = Equiv.swap 0 1 := by
  by_cases h : σ 0 = 0
  · left
    ext i
    have h1 : σ 1 = 1 := by
      have hne : σ 1 ≠ 0 := by intro h0; exact absurd (σ.injective (h0.trans h.symm)) (by decide)
      omega
    fin_cases i <;> simp [h, h1]
  · right
    have h0 : σ 0 = 1 := by omega
    have h1 : σ 1 = 0 := by
      have hne : σ 1 ≠ 1 := by intro h'; exact absurd (σ.injective (h'.trans h0.symm)) (by decide)
      omega
    ext i
    fin_cases i <;> simp [h0, h1]

private lemma image_fin2 (e : Fin 2 → ℕ) :
    (Finset.univ : Finset (Equiv.Perm (Fin 2))).image (fun σ : Equiv.Perm (Fin 2) => e ∘ ⇑σ) =
      {e, e ∘ ⇑(Equiv.swap (0 : Fin 2) 1)} := by
  ext d
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨σ, rfl⟩
    rcases perm_fin2_cases σ with rfl | rfl
    · left; rfl
    · right; rfl
  · rintro (rfl | rfl)
    · exact ⟨1, rfl⟩
    · exact ⟨Equiv.swap 0 1, rfl⟩

private theorem disproof_main :
    ¬ (∀ (N : ℕ) (μ : Fin N → ℕ), Antitone μ → ∀ α : Fin (N + 1) → ℚ,
      ∑ k ∈ Finset.range (N + 2),
        (-1 : ℚ) ^ (N + 1 - k) * MvPolynomial.eval α (MvPolynomial.esymm (Fin (N + 1)) ℚ (N + 1 - k)) *
          m (Fin.cons k μ) α = 0) := by
  intro h
  have h1 := h 1 ![1] (fun i j _ => by fin_cases i; fin_cases j; exact le_rfl) ![1, 2]
  have he2 : MvPolynomial.eval (![1, 2] : Fin 2 → ℚ) (MvPolynomial.esymm (Fin 2) ℚ 2) = 2 := by
    rw [MvPolynomial.esymm, map_sum]
    have hpc : (Finset.univ : Finset (Fin 2)).powersetCard 2 = {Finset.univ} := by
      simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin 2))
    rw [hpc, Finset.sum_singleton]
    simp [Fin.prod_univ_two]
  have hne0 : (![0, 1] : Fin 2 → ℕ) ≠ ![0, 1] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) := by
    intro heq
    have := congrFun heq 0
    simp at this
  have hne2 : (![2, 1] : Fin 2 → ℕ) ≠ ![2, 1] ∘ ⇑(Equiv.swap (0 : Fin 2) 1) := by
    intro heq
    have := congrFun heq 0
    simp at this
  have heq1 : (![1, 1] : Fin 2 → ℕ) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = ![1, 1] := by
    ext i; fin_cases i <;> rfl
  have hm0 : m (![0, 1] : Fin 2 → ℕ) (![1, 2] : Fin 2 → ℚ) = 3 := by
    unfold m
    rw [image_fin2, Finset.sum_pair hne0]
    simp [Fin.prod_univ_two]
    norm_num
  have hm1 : m (![1, 1] : Fin 2 → ℕ) (![1, 2] : Fin 2 → ℚ) = 2 := by
    unfold m
    rw [image_fin2, heq1, Finset.pair_eq_singleton, Finset.sum_singleton]
    simp [Fin.prod_univ_two]
  have hm2 : m (![2, 1] : Fin 2 → ℕ) (![1, 2] : Fin 2 → ℚ) = 6 := by
    unfold m
    rw [image_fin2, Finset.sum_pair hne2]
    simp [Fin.prod_univ_two]
    norm_num
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h1
  norm_num [he2, hm0, hm1, hm2] at h1
  rw [Fin.sum_univ_two] at h1
  norm_num at h1

end Arxiv240915691

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2409_15691.main) := Arxiv240915691.disproof_main
