import OMAStatements.S_arxiv_2006_04927
import Mathlib

namespace OMA.P_arxiv_2006_04927

open Finset OMA.S_arxiv_2006_04927

theorem upper (a : ℝ) (g : ℕ) (hg : 0 < g) : (latticeCount a g : ℝ) ≤ 4 * (g : ℝ) ^ 2 := by
  have h1 : latticeCount a g ≤ (g + 1) * (g + 1) := by
    unfold latticeCount
    refine (card_filter_le _ _).trans ?_
    simp [card_product]
  have h2 : ((g : ℝ) + 1) ^ 2 ≤ 4 * (g : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ g := by exact_mod_cast hg
    nlinarith
  have h3 : (latticeCount a g : ℝ) ≤ ((g : ℝ) + 1) ^ 2 := by
    have : ((latticeCount a g : ℕ) : ℝ) ≤ (((g + 1) * (g + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at this; nlinarith
  linarith

theorem lower (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a < 1) (g : ℕ) (hg : 0 < g) :
    (⌈(1 - a) * g / 4⌉₊ : ℝ) ^ 2 ≤ (latticeCount a g : ℝ) := by
  set K := ⌈(1 - a) * g / 4⌉₊ with hK
  have hpos : 0 ≤ (1 - a) * g / 4 := by positivity
  have hKlt : (K : ℝ) < (1 - a) * g / 4 + 1 := Nat.ceil_lt_add_one hpos
  have hgR : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have key : K * K ≤ latticeCount a g := by
    unfold latticeCount
    have hc : (range K ×ˢ range K).card = K * K := by simp [card_product]
    rw [← hc]
    refine card_le_card_of_injOn (fun p : ℕ × ℕ => (g - p.1, p.2)) ?_ ?_
    · intro p hp
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hp
      have hi : (p.1 : ℝ) + 1 ≤ K := by exact_mod_cast hp.1
      have hj : (p.2 : ℝ) + 1 ≤ K := by exact_mod_cast hp.2
      have hig : p.1 ≤ g := by
        have : (p.1 : ℝ) ≤ g := by nlinarith
        exact_mod_cast this
      have hjg : p.2 ≤ g := by
        have : (p.2 : ℝ) ≤ g := by nlinarith
        exact_mod_cast this
      simp only [coe_filter, mem_product, mem_range, Set.mem_setOf_eq]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Nat.cast_sub hig]
      nlinarith
    · intro p hp q hq hpq
      simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hp hq
      simp only [Prod.mk.injEq] at hpq
      have hp1 : (p.1 : ℝ) + 1 ≤ K := by exact_mod_cast hp.1
      have hq1 : (q.1 : ℝ) + 1 ≤ K := by exact_mod_cast hq.1
      have hpg : p.1 ≤ g := by
        have : (p.1 : ℝ) ≤ g := by nlinarith
        exact_mod_cast this
      have hqg : q.1 ≤ g := by
        have : (q.1 : ℝ) ≤ g := by nlinarith
        exact_mod_cast this
      exact Prod.ext (by omega) hpq.2
  have : ((K * K : ℕ) : ℝ) ≤ (latticeCount a g : ℝ) := by exact_mod_cast key
  push_cast at this
  nlinarith

end OMA.P_arxiv_2006_04927

open OMA.S_arxiv_2006_04927 OMA.P_arxiv_2006_04927 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_04927.main := by
  intro a ha0 ha1
  refine ⟨(1 - a) ^ 2 / 16, 4, by have : 0 < 1 - a := by linarith
                                  positivity, by norm_num, ?_⟩
  intro g hg
  refine ⟨?_, upper a g hg⟩
  have h1 := lower a ha0 ha1 g hg
  have h2 : (1 - a) * g / 4 ≤ (⌈(1 - a) * g / 4⌉₊ : ℝ) := Nat.le_ceil _
  have h3 : 0 ≤ (1 - a) * g / 4 := by
    have : 0 ≤ 1 - a := by linarith
    positivity
  have h4 : ((1 - a) * g / 4) ^ 2 ≤ (⌈(1 - a) * g / 4⌉₊ : ℝ) ^ 2 := by
    exact pow_le_pow_left₀ h3 h2 2
  have e : (1 - a) ^ 2 / 16 * (g : ℝ) ^ 2 = ((1 - a) * g / 4) ^ 2 := by ring
  linarith
