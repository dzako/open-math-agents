import OMAStatements.S_mo_168909
import Mathlib

open scoped Manifold ContDiff TensorProduct BoundedContinuousFunction
open OMA.S_mo_168909

private abbrev E0 : Type := Fin 0 → ℝ

private def natChart (n : ℕ) : OpenPartialHomeomorph ℕ E0 where
  toFun := fun _ => 0
  invFun := fun _ => n
  source := {n}
  target := Set.univ
  map_source' := fun _ _ => trivial
  map_target' := fun _ _ => rfl
  left_inv' := fun _ hx => hx.symm
  right_inv' := fun _ _ => Subsingleton.elim _ _
  open_source := isOpen_discrete _
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_const
  continuousOn_invFun := continuousOn_const

private local instance : ChartedSpace E0 ℕ where
  atlas := Set.range natChart
  chartAt := natChart
  mem_chart_source := fun _ => rfl
  chart_mem_atlas := fun n => ⟨n, rfl⟩

private local instance : HasGroupoid ℕ (contDiffGroupoid ∞ (𝓘(ℝ, E0))) :=
  ⟨fun {e₁ e₂} he₁ he₂ => by
    rcases he₁ with ⟨n₁, rfl⟩
    rcases he₂ with ⟨n₂, rfl⟩
    refine ⟨?_, ?_⟩
    · change ContDiffOn ℝ ∞ _ _
      simpa [Function.comp_def, natChart] using
        (contDiffOn_const (c := (0 : E0)) (n := (∞ : WithTop ℕ∞)))
    · change ContDiffOn ℝ ∞ _ _
      simpa [Function.comp_def, natChart] using
        (contDiffOn_const (c := (0 : E0)) (n := (∞ : WithTop ℕ∞)))⟩

private local instance : IsManifold (𝓘(ℝ, E0)) ∞ ℕ := ⟨⟩

private noncomputable def basisFn (n : ℕ) : ℕ →ᵇ ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun m => if m = n then (1 : ℂ) else 0, continuous_of_discreteTopology⟩ 1
    (fun m₁ m₂ => by
      by_cases h1 : m₁ = n <;> by_cases h2 : m₂ = n <;> simp [h1, h2])

private lemma basisFn_apply (n m : ℕ) : basisFn n m = if m = n then (1 : ℂ) else 0 := rfl

private noncomputable def targetMap : C^∞⟮𝓘(ℝ, E0), ℕ; 𝓘(ℝ, ℕ →ᵇ ℂ), ℕ →ᵇ ℂ⟯ :=
  ⟨basisFn, fun n => by
    rw [contMDiffAt_iff]
    refine ⟨continuous_of_discreteTopology.continuousAt, ?_⟩
    have hconst : (extChartAt (𝓘(ℝ, ℕ →ᵇ ℂ)) (basisFn n)) ∘ basisFn ∘
        (extChartAt (𝓘(ℝ, E0)) n).symm = fun _ => basisFn n := by
      ext x m
      rfl
    rw [hconst]
    exact contDiffWithinAt_const⟩

private lemma range_in_finSpan
    (z : C^∞⟮𝓘(ℝ, E0), ℕ; 𝓘(ℝ), ℝ⟯ ⊗[ℝ] (ℕ →ᵇ ℂ)) :
    ∃ S : Finset (ℕ →ᵇ ℂ),
      ∀ n : ℕ, canonical (𝓘(ℝ, E0)) ℕ (ℕ →ᵇ ℂ) z n ∈
        Submodule.span ℝ (S : Set (ℕ →ᵇ ℂ)) := by
  classical
  induction z using TensorProduct.induction_on with
  | zero =>
    refine ⟨∅, fun n => ?_⟩
    simp [map_zero]
  | tmul f a =>
    refine ⟨{a}, fun n => ?_⟩
    have hval : canonical (𝓘(ℝ, E0)) ℕ (ℕ →ᵇ ℂ) (f ⊗ₜ[ℝ] a) n = f n • a := rfl
    rw [hval]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  | add z₁ z₂ h₁ h₂ =>
    obtain ⟨S₁, hS₁⟩ := h₁
    obtain ⟨S₂, hS₂⟩ := h₂
    refine ⟨S₁ ∪ S₂, fun n => ?_⟩
    rw [map_add]
    exact Submodule.add_mem _
      (Submodule.span_mono (by simp) (hS₁ n))
      (Submodule.span_mono (by simp) (hS₂ n))

private lemma disproof_aux : ¬ Function.Bijective (canonical (𝓘(ℝ, E0)) ℕ (ℕ →ᵇ ℂ)) := by
  intro hbij
  obtain ⟨z, hz⟩ := hbij.2 targetMap
  obtain ⟨S, hS⟩ := range_in_finSpan z
  let W : Submodule ℝ (ℕ →ᵇ ℂ) := Submodule.span ℝ (S : Set (ℕ →ᵇ ℂ))
  have : Module.Finite ℝ W := Module.Finite.span_of_finite ℝ S.finite_toSet
  let k : ℕ := Module.finrank ℝ W
  have hmem : ∀ n : ℕ, basisFn n ∈ W := fun n => by
    have h := hS n
    rw [hz] at h
    exact h
  let v : Fin (k + 1) → W := fun i => ⟨basisFn i.val, hmem i.val⟩
  have hli : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc_val : (∑ j : Fin (k + 1), c j • basisFn j.val : ℕ →ᵇ ℂ) = 0 := by
      have h1 := congrArg Subtype.val hc
      simpa [v] using h1
    have heval := congrArg (fun f : ℕ →ᵇ ℂ => f i.val) hc_val
    simp only [BoundedContinuousFunction.coe_sum, BoundedContinuousFunction.coe_smul,
      BoundedContinuousFunction.coe_zero, Finset.sum_apply, Pi.zero_apply,
      basisFn_apply] at heval
    have hsingle : (∑ j : Fin (k + 1), c j • (if i.val = j.val then (1 : ℂ) else 0)) =
        c i • (1 : ℂ) := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        have hne : i.val ≠ j.val := fun h => hji (Fin.ext h).symm
        simp [hne]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsingle, Complex.real_smul, mul_one] at heval
    exact Complex.ofReal_eq_zero.mp heval
  have hle : Fintype.card (Fin (k + 1)) ≤ Module.finrank ℝ W :=
    hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168909.main) := by
  intro hall
  exact disproof_aux (hall E0 E0 (𝓘(ℝ, E0)) ℕ (ℕ →ᵇ ℂ))
