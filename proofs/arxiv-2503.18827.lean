import OMAStatements.S_arxiv_2503_18827
import Mathlib

namespace AS250318827

theorem frob_sum {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [CharP F p] [Algebra (ZMod p) F]
    {ι : Type} [Fintype ι] (c : ι → ZMod p) (y : ι → F) :
    (∑ i, c i • y i) ^ p - (∑ i, c i • y i) = ∑ i, c i • (y i ^ p - y i) := by
  rw [sum_pow_char]
  simp only [smul_sub, Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, ZMod.pow_card]

end AS250318827

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_18827.main := by
  intro p _ K L ι _ _ _ _ _ _ _ _ _ a α hα
  have hmap : ∀ c : ι → ZMod p,
      algebraMap K L (∑ i, c i • a i) = ∑ i, c i • algebraMap K L (a i) := by
    intro c
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
  have hfrob : ∀ c : ι → ZMod p,
      (∑ i, c i • α i) ^ p - (∑ i, c i • α i) = algebraMap K L (∑ i, c i • a i) := by
    intro c
    rw [AS250318827.frob_sum, hmap]
    simp only [hα]
  constructor
  · intro H c hc
    obtain ⟨x, hx⟩ := hc
    dsimp only at hx
    apply H c
    set β := (∑ i, c i • α i) - algebraMap K L x with hβ
    have key : β ^ p - β = ((∑ i, c i • α i) ^ p - ∑ i, c i • α i) -
        ((algebraMap K L x) ^ p - algebraMap K L x) := by
      rw [hβ, sub_pow_char]; ring
    rw [hfrob, ← hx, map_sub, map_pow, sub_self] at key
    have hβp : β ^ p = β := sub_eq_zero.mp key
    have hmem : β ∈ (⊥ : Subfield L) := (Subfield.mem_bot_iff_pow_eq_self L p).mpr hβp
    have hmem2 : β ∈ (algebraMap K L).fieldRange := (bot_le (a := (algebraMap K L).fieldRange)) hmem
    obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp hmem2
    refine ⟨y + x, ?_⟩
    rw [map_add, hy, hβ]; ring
  · intro H c hc
    obtain ⟨y, hy⟩ := hc
    apply H c
    refine ⟨y, ?_⟩
    apply (algebraMap K L).injective
    show algebraMap K L (y ^ p - y) = _
    rw [map_sub, map_pow, hy]
    exact hfrob c
