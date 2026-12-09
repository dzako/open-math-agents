import OMAStatements.S_mo_336313
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.SetTheory.Cardinal.Rat
import Mathlib.Tactic.FinCases

namespace OMA.P_mo_336313

open scoped Cardinal
open Cardinal

/-- The cardinality of `ℚ_[p]` is at most the continuum `𝔠`. -/
private lemma mk_padic_le_continuum (p : ℕ) [Fact p.Prime] : #ℚ_[p] ≤ 𝔠 := by
  have hq : #ℚ_[p] ≤ #(CauSeq ℚ (padicNorm p)) := Cardinal.mk_quotient_le
  have hseq : #(CauSeq ℚ (padicNorm p)) ≤ #(ℕ → ℚ) :=
    Cardinal.mk_le_of_injective (f := fun f n => f n) fun f g h =>
      CauSeq.ext fun n => congr_fun h n
  have hfun : #(ℕ → ℚ) = 𝔠 := by
    rw [Cardinal.mk_pi, Cardinal.prod_const, Cardinal.lift_id, Cardinal.mkRat,
      Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.aleph0_power_aleph0]
  exact hq.trans (hseq.trans hfun.le)

/-- Forgets the `R`-algebra structure on an `AlgHom` without re-synthesizing `Algebra` instances. -/
private def forgetAlg {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
    {hA : Algebra R A} {hB : Algebra R B} (f : @AlgHom R A B _ _ _ hA hB) : A →+* B :=
  @AlgHom.toRingHom R A B _ _ _ hA hB f

/-- Every `p`-adic field admits a ring homomorphism into `ℂ`, obtained by mapping a
transcendence basis of `ℚ_[p]/ℚ` injectively into one of `ℂ/ℚ` and extending over the
algebraic closure `ℂ`. -/
private lemma exists_ringHom_padic_complex (p : ℕ) [Fact p.Prime] :
    Nonempty (ℚ_[p] →+* ℂ) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℚ_[p]
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis ℚ ℂ
  have hs_le : #s ≤ 𝔠 := (Cardinal.mk_set_le s).trans (mk_padic_le_continuum p)
  have ht_eq : #t = 𝔠 := by
    have h1 : #ℂ = #t := IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      ((↑) : t → ℂ) ht (by rw [Cardinal.mkRat])
      (by rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum)
    exact h1.symm.trans Cardinal.mk_complex
  obtain ⟨e⟩ := (Cardinal.le_def s t).mp (hs_le.trans ht_eq.symm.le)
  have hw : AlgebraicIndependent ℚ (fun x : s => (e x : ℂ)) := ht.1.comp e e.injective
  let fL := IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial s ℚ))
    (algebraicIndependent_iff_injective_aeval.2 hw)
  let L := IntermediateField.adjoin ℚ (Set.range ((↑) : s → ℚ_[p]))
  let fRing : L →+* ℂ := (forgetAlg fL).comp (forgetAlg hs.1.reprField)
  have : Algebra.IsAlgebraic L ℚ_[p] := hs.isAlgebraic_field
  obtain ⟨φ, _⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic
    (K := ℚ) (L := L) (E := ℚ_[p]) (M := ℂ)
    { toRingHom := fRing
      commutes' := fun q => by
        change fRing (algebraMap ℚ L q) = algebraMap ℚ ℂ q
        rw [← Rat.cast_id q, map_ratCast (algebraMap ℚ L), map_ratCast fRing,
          map_ratCast (algebraMap ℚ ℂ)] }
  exact ⟨φ.toRingHom⟩

/-- Base-change of the standard 2-dimensional representation of `SL₂(ℚ_[p])` along any field
embedding `ℚ_[p] →+* ℂ` is irreducible over `ℂ`. -/
theorem solution_main : type_of% @OMA.S_mo_336313.main := by
  intro p _
  obtain ⟨σ⟩ := exists_ringHom_padic_complex p
  let ρ : Representation ℂ (Matrix.SpecialLinearGroup (Fin 2) ℚ_[p]) (Fin 2 → ℂ) :=
    { toFun := fun g => Matrix.toLin' (σ.mapMatrix g.1)
      map_one' := by
        change Matrix.toLin' (σ.mapMatrix (1 : Matrix (Fin 2) (Fin 2) ℚ_[p])) = 1
        rw [map_one, Matrix.toLin'_one]
        rfl
      map_mul' := fun g h => by
        change Matrix.toLin' (σ.mapMatrix (g.1 * h.1)) =
          Matrix.toLin' (σ.mapMatrix g.1) * Matrix.toLin' (σ.mapMatrix h.1)
        rw [map_mul, Matrix.toLin'_mul]
        rfl }
  refine ⟨ρ, ?_⟩
  let e0 : Fin 2 → ℂ := ![1, 0]
  let e1 : Fin 2 → ℂ := ![0, 1]
  have : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⟨⊥, ⊤, fun h => ?_⟩⟩
    have he0 : e0 ∈ (⊤ : Subrepresentation ρ) := trivial
    rw [← h] at he0
    have h0 : e0 = 0 := (Submodule.mem_bot ℂ).mp he0
    have h00 := congr_fun h0 0
    simp [e0] at h00
  refine IsSimpleOrder.of_forall_eq_top fun W hW => ?_
  have hex : ∃ v ∈ W, v ≠ 0 := by
    by_contra! h
    apply hW
    ext v
    constructor
    · intro hv
      have hv0 := h v hv
      subst hv0
      exact (Submodule.mem_bot ℂ).mpr rfl
    · intro hv
      have hv0 : v = 0 := (Submodule.mem_bot ℂ).mp hv
      subst hv0
      exact W.toSubmodule.zero_mem
  obtain ⟨v, hvW, hv0⟩ := hex
  let T1 : Matrix.SpecialLinearGroup (Fin 2) ℚ_[p] :=
    ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let T2 : Matrix.SpecialLinearGroup (Fin 2) ℚ_[p] :=
    ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  have hT1 : ∀ u : Fin 2 → ℂ, ρ T1 u - u = ![u 1, 0] := by
    intro u
    ext i
    fin_cases i <;>
      simp [ρ, T1, Matrix.toLin'_apply]
  have hT2 : ρ T2 e0 - e0 = e1 := by
    ext i
    fin_cases i <;>
      simp [ρ, T2, e0, e1, Matrix.toLin'_apply]
  have he0_mem : e0 ∈ W := by
    by_cases hv1 : v 1 = 0
    · have hv0' : v 0 ≠ 0 := by
        intro h0
        apply hv0
        ext i
        fin_cases i <;> assumption
      have hsmul : (v 0)⁻¹ • v ∈ W.toSubmodule := W.toSubmodule.smul_mem (v 0)⁻¹ hvW
      have hvec : (v 0)⁻¹ • v = e0 := by
        ext i
        fin_cases i
        · simp [e0, inv_mul_cancel₀ hv0']
        · simp [e0, hv1]
      rwa [← hvec]
    · have hsub : ρ T1 v - v ∈ W.toSubmodule :=
        W.toSubmodule.sub_mem (W.apply_mem_toSubmodule T1 hvW) hvW
      have hsmul : (v 1)⁻¹ • (ρ T1 v - v) ∈ W.toSubmodule :=
        W.toSubmodule.smul_mem (v 1)⁻¹ hsub
      have hvec : (v 1)⁻¹ • (ρ T1 v - v) = e0 := by
        rw [hT1]
        ext i
        fin_cases i
        · simp [e0, inv_mul_cancel₀ hv1]
        · simp [e0]
      rwa [← hvec]
  have he1_mem : e1 ∈ W := by
    rw [← hT2]
    exact W.toSubmodule.sub_mem (W.apply_mem_toSubmodule T2 he0_mem) he0_mem
  refine le_top.antisymm fun w _ => ?_
  have hw : w = w 0 • e0 + w 1 • e1 := by
    ext i
    fin_cases i <;> simp [e0, e1]
  rw [hw]
  exact W.toSubmodule.add_mem (W.toSubmodule.smul_mem (w 0) he0_mem)
    (W.toSubmodule.smul_mem (w 1) he1_mem)

end OMA.P_mo_336313

theorem OMA.solution : type_of% @OMA.S_mo_336313.main :=
  OMA.P_mo_336313.solution_main
