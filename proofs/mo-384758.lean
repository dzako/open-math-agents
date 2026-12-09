import OMAStatements.S_mo_384758
import Mathlib.Tactic

namespace OMA.Proof_mo_384758

open OMA.S_mo_384758

private lemma eval_zero_of_eval_nat_succ {g : Polynomial ℂ}
    (hg : ∀ n : ℕ, Polynomial.eval ((n : ℂ) + 1) g = 0) :
    Polynomial.eval 0 g = 0 := by
  by_cases hg0 : g = 0
  · simp [hg0]
  · exfalso
    have hsub : Finset.image (fun n : ℕ => (n : ℂ) + 1) (Finset.range (g.natDegree + 1)) ⊆
        g.roots.toFinset := by
      intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨n, _, rfl⟩ := hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hg0]
      exact hg n
    have hinj : Function.Injective (fun n : ℕ => (n : ℂ) + 1) := fun a b h => by
      have h' : (a : ℂ) = (b : ℂ) := add_right_cancel h
      exact Nat.cast_injective h'
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hcard
    have hle : g.roots.toFinset.card ≤ g.roots.card := Multiset.toFinset_card_le g.roots
    have hcr := Polynomial.card_roots' g
    omega

private lemma eval_zero_of_vanish_line (v : Fin 2 → Polynomial ℂ)
    (hv_zero : ∀ i, Polynomial.eval 0 (v i) = 0)
    {S : Set (Fin 2 → ℂ)}
    (hS : ∀ n : ℕ, (fun i => Polynomial.eval ((n : ℂ) + 1) (v i)) ∈ S) :
    (0 : Fin 2 → ℂ) ∈ zcl S := by
  intro f hf
  let g : Polynomial ℂ := MvPolynomial.eval₂ Polynomial.C v f
  have hg_eval : ∀ t : ℂ, Polynomial.eval t g =
      MvPolynomial.eval (fun i => Polynomial.eval t (v i)) f := by
    intro t
    change Polynomial.evalRingHom t (MvPolynomial.eval₂ Polynomial.C v f) = _
    rw [MvPolynomial.hom_eval₂]
    have hC : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id ℂ := by
      ext c
      simp
    rw [hC]
    rfl
  have hg0 : Polynomial.eval 0 g = 0 := eval_zero_of_eval_nat_succ fun n => by
    rw [hg_eval]
    exact hf _ (hS n)
  rw [hg_eval] at hg0
  have h0eq : (fun i => Polynomial.eval 0 (v i)) = 0 := funext hv_zero
  rwa [h0eq] at hg0

end OMA.Proof_mo_384758

theorem OMA.solution : type_of% @OMA.S_mo_384758.main := by
  intro heq
  have h1 : (0 : Fin 2 → ℂ) ∈ OMA.S_mo_384758.zcl (OMA.S_mo_384758.Z₁ \ OMA.S_mo_384758.Y) := by
    refine OMA.Proof_mo_384758.eval_zero_of_vanish_line ![0, Polynomial.X]
      (fun i => by fin_cases i <;> simp) (fun n => ?_)
    refine ⟨?_, ?_⟩
    · simp [OMA.S_mo_384758.Z₁]
    · simp only [OMA.S_mo_384758.Y, Set.mem_ofPred_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Polynomial.eval_X]
      exact Nat.cast_add_one_ne_zero n
  have h2 : (0 : Fin 2 → ℂ) ∈ OMA.S_mo_384758.zcl (OMA.S_mo_384758.Z₂ \ OMA.S_mo_384758.Y) := by
    refine OMA.Proof_mo_384758.eval_zero_of_vanish_line ![Polynomial.X, Polynomial.X]
      (fun i => by fin_cases i <;> simp) (fun n => ?_)
    refine ⟨?_, ?_⟩
    · simp [OMA.S_mo_384758.Z₂]
    · simp only [OMA.S_mo_384758.Y, Set.mem_ofPred_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Polynomial.eval_X]
      exact Nat.cast_add_one_ne_zero n
  have hmem : (0 : Fin 2 → ℂ) ∈
      OMA.S_mo_384758.zcl ((OMA.S_mo_384758.Z₁ ∩ OMA.S_mo_384758.Z₂) \ OMA.S_mo_384758.Y) := by
    rw [← heq]
    exact ⟨h1, h2⟩
  have hzero : MvPolynomial.eval (0 : Fin 2 → ℂ) (1 : MvPolynomial (Fin 2) ℂ) = 0 := by
    refine hmem 1 fun s hs => ?_
    exfalso
    exact hs.2 (show s 1 = 0 by rw [← hs.1.2, hs.1.1])
  simp at hzero
