import OMAStatements.S_arxiv_1907_08344
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1907_08344.main := by
  intro R _ _ _ I _ N
  set J := IsLocalRing.maximalIdeal R ^ N
  let φ : (R ⧸ (I ⊓ J)) →ₗ[R] (R ⧸ I) × (R ⧸ J) :=
    LinearMap.prod (Submodule.factor (inf_le_left : I ⊓ J ≤ I))
      (Submodule.factor (inf_le_right : I ⊓ J ≤ J))
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      have h1 : Submodule.factor (inf_le_left : I ⊓ J ≤ I) (Submodule.Quotient.mk x) = 0 :=
        congrArg Prod.fst hx
      have h2 : Submodule.factor (inf_le_right : I ⊓ J ≤ J) (Submodule.Quotient.mk x) = 0 :=
        congrArg Prod.snd hx
      change (Submodule.Quotient.mk x : R ⧸ I) = 0 at h1
      change (Submodule.Quotient.mk x : R ⧸ J) = 0 at h2
      rw [Submodule.Quotient.mk_eq_zero] at h1 h2
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨h1, h2⟩
  calc Module.length R (R ⧸ (I ⊓ J)) ≤ Module.length R ((R ⧸ I) × (R ⧸ J)) :=
        Module.length_le_of_injective φ hinj
    _ = _ := Module.length_prod R _ _
