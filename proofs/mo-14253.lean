import OMAStatements.S_mo_14253
import Mathlib

open OMA.S_mo_14253

def OMA.matA : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]
def OMA.matB : Matrix (Fin 2) (Fin 2) ℤ := !![1, 2; 0, 0]

def OMA.gens : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ := fun i => if i = 0 then OMA.matA else OMA.matB

theorem OMA.hrel : ∀ a b : FreeMonoid (Fin 2), rels a b →
    FreeMonoid.lift OMA.gens a = FreeMonoid.lift OMA.gens b := by
  rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · simp [OMA.gens, OMA.matA]
    decide
  · simp [OMA.gens, OMA.matB]
    decide

noncomputable def OMA.psi : M →* Matrix (Fin 2) (Fin 2) ℤ := PresentedMonoid.lift _ OMA.hrel

theorem OMA.hBAB : OMA.matB * OMA.matA * OMA.matB = (2:ℤ) • OMA.matB := by
  simp [OMA.matA, OMA.matB]
  decide

theorem OMA.psi_w (k : ℕ) : OMA.psi ((g2 * g1) ^ k * g2) = (2:ℤ) ^ k • OMA.matB := by
  induction k with
  | zero => simp [OMA.psi, OMA.gens]
  | succ k ih =>
    rw [pow_succ', mul_assoc, map_mul, ih, map_mul]
    have h1 : OMA.psi g2 = OMA.matB := by simp [OMA.psi, OMA.gens]
    have h0 : OMA.psi g1 = OMA.matA := by simp [OMA.psi, OMA.gens]
    rw [h1, h0, Matrix.mul_smul, OMA.hBAB, smul_smul, pow_succ]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_14253.main) := by
  rintro ⟨g3, hg3⟩
  classical
  let w : ℕ → M := fun k => (g2 * g1) ^ k * g2
  have hinj : Function.Injective w := by
    intro k m h
    have h2 := congrArg (fun x => OMA.psi x 0 0) h
    simp only [w, OMA.psi_w] at h2
    simp [OMA.matB] at h2
    exact_mod_cast h2
  have hli : LinearIndependent ℝ (fun k => MonoidAlgebra.of ℝ M (w k)) := by
    have := (MonoidAlgebra.basis M ℝ).linearIndependent.comp w hinj
    convert this using 1
    funext k
    simp
  let S : Finset (MonoidAlgebra ℝ M) := {1, MonoidAlgebra.of ℝ M g1, MonoidAlgebra.of ℝ M g2, g3}
  have hspan : Submodule.span ℝ (S : Set (MonoidAlgebra ℝ M)) = ⊤ := by
    rw [eq_top_iff]
    intro r _
    obtain ⟨a, b, c, d, rfl⟩ := hg3 r
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> apply Submodule.smul_mem <;>
      apply Submodule.subset_span <;> simp [S]
  have := linearIndependent_le_span_finset _ hli S hspan
  rw [Cardinal.mk_nat] at this
  exact absurd this (not_le.mpr Cardinal.natCast_lt_aleph0)
