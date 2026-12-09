import OMAStatements.S_mo_466282
import Mathlib

-- Problem: joint rank sequences
-- Upstream: formal-conjectures statements/mo-466282.lean:0 (declaration OMA.S_mo_466282.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_466282.main := by
  intro f g hf hg
  set c := OMA.S_mo_466282.code f g with hc
  have hinj : Function.Injective c := by
    rintro (i|i) (j|j) h
    · simp only [hc, OMA.S_mo_466282.code] at h
      have hfij : f i = f j := by omega
      rw [hf.injective hfij]
    · simp only [hc, OMA.S_mo_466282.code] at h
      omega
    · simp only [hc, OMA.S_mo_466282.code] at h
      omega
    · simp only [hc, OMA.S_mo_466282.code] at h
      have hgij : g i = g j := by omega
      rw [hg.injective hgij]
  have : Infinite (Set.range c) := Set.infinite_coe_iff.mpr (Set.infinite_range_of_injective hinj)
  let e1 : (ℕ ⊕ ℕ) ≃ Set.range c := Equiv.ofInjective c hinj
  let e2 : Set.range c ≃o ℕ := (Nat.Subtype.orderIsoOfNat (Set.range c)).symm
  let rank : (ℕ ⊕ ℕ) ≃ ℕ := e1.trans e2.toEquiv
  have key : ∀ a b, rank a < rank b ↔ c a < c b := by
    intro a b
    show e2 (e1 a) < e2 (e1 b) ↔ _
    rw [e2.lt_iff_lt]
    exact Iff.rfl
  refine ⟨rank, ?_, ?_, ?_, ?_, key⟩
  · intro i j hij
    rw [key]
    simp only [hc, OMA.S_mo_466282.code]
    have := hf hij
    omega
  · intro i j hij
    rw [key]
    simp only [hc, OMA.S_mo_466282.code]
    have := hg hij
    omega
  · intro i j
    rw [key]
    simp only [hc, OMA.S_mo_466282.code]
    omega
  · intro i j
    rw [key]
    simp only [hc, OMA.S_mo_466282.code]
    omega

