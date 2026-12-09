import OMAStatements.S_mo_404602
import Mathlib

-- mo-404602: every row lies among the eight sign vectors with first entry 1; a finite check
-- over four such rows settles the claim.

namespace OMA.P_mo_404602

def L8 : List (Fin 4 → ℤ) :=
  [![1, 1, 1, 1], ![1, 1, 1, -1], ![1, 1, -1, 1], ![1, 1, -1, -1],
   ![1, -1, 1, 1], ![1, -1, 1, -1], ![1, -1, -1, 1], ![1, -1, -1, -1]]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 100000 in
theorem key : ∀ a ∈ L8, ∀ b ∈ L8, (∑ k, a k * b k = 0) → ∀ c ∈ L8,
    (∑ k, a k * c k = 0) → (∑ k, b k * c k = 0) → ∀ d ∈ L8,
    (∑ k, a k * d k = 0) → (∑ k, b k * d k = 0) → (∑ k, c k * d k = 0) →
    ({a, b, c, d} : Finset (Fin 4 → ℤ)) = OMA.S_mo_404602.rows₁ ∨
      ({a, b, c, d} : Finset (Fin 4 → ℤ)) = OMA.S_mo_404602.rows₂ := by
  decide +kernel

end OMA.P_mo_404602

theorem OMA.solution : type_of% @OMA.S_mo_404602.main := by
  intro X hpm h0 horth
  have mem : ∀ i, X i ∈ OMA.P_mo_404602.L8 := by
    intro i
    have e : X i = ![1, X i 1, X i 2, X i 3] := by
      funext k; fin_cases k <;> simp [h0]
    rw [e]
    rcases hpm i 1 with h1 | h1 <;> rcases hpm i 2 with h2 | h2 <;>
      rcases hpm i 3 with h3 | h3 <;> rw [h1, h2, h3] <;> decide
  have himg : Finset.univ.image X = {X 0, X 1, X 2, X 3} := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
    · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  rw [himg]
  exact OMA.P_mo_404602.key _ (mem 0) _ (mem 1) (horth 0 1 (by decide)) _ (mem 2)
    (horth 0 2 (by decide)) (horth 1 2 (by decide)) _ (mem 3) (horth 0 3 (by decide))
    (horth 1 3 (by decide)) (horth 2 3 (by decide))
