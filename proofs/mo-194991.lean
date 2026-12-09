import OMAStatements.S_mo_194991
import Mathlib

open MeasureTheory Filter Topology
open scoped NNReal

namespace OMA.P_mo_194991

theorem floor_tendsto (y : ℝ) :
    Tendsto (fun n : ℕ => ((⌊(2 : ℝ) ^ n * y⌋ : ℤ) : ℝ) / 2 ^ n) atTop (𝓝 y) := by
  have hlow : Tendsto (fun n : ℕ => y - ((2 : ℝ) ^ n)⁻¹) atTop (𝓝 y) := by
    have := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
    simpa using tendsto_const_nhds.sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_) (fun n => ?_)
  · have hp : (0 : ℝ) < 2 ^ n := by positivity
    have h := Int.lt_floor_add_one ((2 : ℝ) ^ n * y)
    show y - ((2 : ℝ) ^ n)⁻¹ ≤ ((⌊(2 : ℝ) ^ n * y⌋ : ℤ) : ℝ) / 2 ^ n
    rw [le_div_iff₀ hp, sub_mul, inv_mul_cancel₀ hp.ne']
    linarith
  · have hp : (0 : ℝ) < 2 ^ n := by positivity
    have h := Int.floor_le ((2 : ℝ) ^ n * y)
    show ((⌊(2 : ℝ) ^ n * y⌋ : ℤ) : ℝ) / 2 ^ n ≤ y
    rw [div_le_iff₀ hp]
    linarith

theorem subst {Ω : Type*} {m : MeasurableSpace Ω} (d : ℕ) (𝓕 : Filtration ℝ≥0 m)
    (f : (Fin d → ℝ) → ℝ≥0 → Ω → ℝ) (hc : ∀ t ω, Continuous fun x => f x t ω)
    (hf : ∀ x, IsProgressive 𝓕 (f x)) (X : ℝ≥0 → Ω → Fin d → ℝ) (hX : IsProgressive 𝓕 X) :
    IsProgressive 𝓕 (fun t ω => f (X t ω) t ω) := by
  intro i
  letI mP : MeasurableSpace (Set.Iic i × Ω) := Subtype.instMeasurableSpace.prod (𝓕 i)
  let r : ℕ → (Fin d → ℝ) → (Fin d → ℤ) := fun n y j => ⌊(2 : ℝ) ^ n * y j⌋
  let q : ℕ → (Fin d → ℤ) → (Fin d → ℝ) := fun n k j => (k j : ℝ) / 2 ^ n
  have hXm : Measurable (fun p : Set.Iic i × Ω => X p.1 p.2) := hX i
  have hFn : ∀ n, Measurable (fun p : Set.Iic i × Ω => f (q n (r n (X p.1 p.2))) p.1 p.2) := by
    intro n
    have hG : Measurable (fun z : (Fin d → ℤ) × (Set.Iic i × Ω) => f (q n z.1) z.2.1 z.2.2) :=
      measurable_from_prod_countable_right (fun k => hf (q n k) i)
    have hr : Measurable (fun p : Set.Iic i × Ω => r n (X p.1 p.2)) := by
      apply measurable_pi_lambda
      intro j
      exact Int.measurable_floor.comp (measurable_const.mul ((measurable_pi_apply j).comp hXm))
    exact hG.comp (hr.prodMk measurable_id)
  refine measurable_of_tendsto_metrizable hFn (tendsto_pi_nhds.2 (fun p => ?_))
  have hy : Tendsto (fun n => q n (r n (X p.1 p.2))) atTop (𝓝 (X p.1 p.2)) := by
    rw [tendsto_pi_nhds]
    intro j
    exact floor_tendsto (X p.1 p.2 j)
  exact ((hc p.1 p.2).tendsto _).comp hy

end OMA.P_mo_194991

open OMA.P_mo_194991 in
theorem OMA.solution : type_of% @OMA.S_mo_194991.main := by
  refine ⟨?_, ?_⟩
  · intro Ω m d 𝓕 f hc
    constructor
    · intro hf X hX
      exact subst d 𝓕 f hc hf X hX
    · intro h x
      exact h (fun _ _ => x) (isProgressive_const 𝓕 x)
  · let 𝓕 : Filtration ℝ≥0 (⊤ : MeasurableSpace Bool) :=
      ⟨fun _ => ⊥, fun _ _ _ => le_rfl, fun _ => bot_le⟩
    refine ⟨𝓕, fun _ _ ω => if ω then 1 else 0, fun _ _ => 0, fun _ _ => continuous_const,
      isProgressive_const 𝓕 _, ?_⟩
    intro hP
    have h1 := hP 0
    change Measurable[Subtype.instMeasurableSpace.prod (⊥ : MeasurableSpace Bool)]
      (fun p : Set.Iic (0 : ℝ≥0) × Bool => if p.2 then (1 : ℝ) else 0) at h1
    have hm : Measurable[⊥, Subtype.instMeasurableSpace.prod (⊥ : MeasurableSpace Bool)]
        (fun ω : Bool => ((⟨0, Set.mem_Iic.2 (le_refl 0)⟩ : Set.Iic (0 : ℝ≥0)), ω)) := by
      apply Measurable.prodMk
      · exact measurable_const
      · exact measurable_id
    have h2 := h1.comp hm
    have h3 := h2 (measurableSet_singleton (1 : ℝ))
    rw [MeasurableSpace.measurableSet_bot_iff] at h3
    rcases h3 with h | h
    · have : true ∈ ((fun p : Set.Iic (0 : ℝ≥0) × Bool => if p.2 then (1 : ℝ) else 0) ∘
          (fun ω : Bool => ((⟨0, Set.mem_Iic.2 (le_refl 0)⟩ : Set.Iic (0 : ℝ≥0)), ω))) ⁻¹' {1} := by simp
      rw [h] at this
      exact this
    · have : false ∈ ((fun p : Set.Iic (0 : ℝ≥0) × Bool => if p.2 then (1 : ℝ) else 0) ∘
          (fun ω : Bool => ((⟨0, Set.mem_Iic.2 (le_refl 0)⟩ : Set.Iic (0 : ℝ≥0)), ω))) ⁻¹' {1} := by
        rw [h]; trivial
      simp at this
