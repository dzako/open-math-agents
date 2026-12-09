import OMAStatements.S_mo_19025
import Mathlib

namespace OMA.P19025

theorem hom_any {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [ContractibleSpace Y]
    (a b : C(X, Y)) : a.Homotopic b := by
  obtain ⟨y, hy⟩ := id_nullhomotopic Y
  have h1 : a.Homotopic (ContinuousMap.const X y) := by
    have := hy.comp (ContinuousMap.Homotopic.refl a)
    simpa using this
  have h2 : b.Homotopic (ContinuousMap.const X y) := by
    have := hy.comp (ContinuousMap.Homotopic.refl b)
    simpa using this
  exact h1.trans h2.symm

theorem surj (y : ℝ) : ∃ x : ℝ, 0 ≤ x ∧ x * Real.cos (Real.pi * x) = y := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, |y| ≤ k := ⟨⌈|y|⌉₊, Nat.le_ceil _⟩
  have hc : ContinuousOn (fun x : ℝ => x * Real.cos (Real.pi * x))
      (Set.Icc (2 * (k : ℝ)) (2 * k + 1)) := by fun_prop
  have hiv := intermediate_value_Icc' (by linarith : 2 * (k : ℝ) ≤ 2 * k + 1) hc
  have h0 : Real.cos (Real.pi * (2 * (k : ℝ))) = 1 := by
    rw [show Real.pi * (2 * (k : ℝ)) = (k : ℝ) * (2 * Real.pi) by ring]
    exact Real.cos_nat_mul_two_pi k
  have h1 : Real.cos (Real.pi * (2 * (k : ℝ) + 1)) = -1 := by
    rw [show Real.pi * (2 * (k : ℝ) + 1) = (k : ℝ) * (2 * Real.pi) + Real.pi by ring,
      Real.cos_add_pi, Real.cos_nat_mul_two_pi]
  have hy : y ∈ Set.Icc ((2 * (k : ℝ) + 1) * Real.cos (Real.pi * (2 * k + 1)))
      (2 * (k : ℝ) * Real.cos (Real.pi * (2 * k))) := by
    rw [h0, h1]
    constructor <;> nlinarith [abs_le.1 hk, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  obtain ⟨x, hx, hxy⟩ := hiv hy
  exact ⟨x, by linarith [hx.1, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)], hxy⟩

theorem not_homeo (E : ℝ ≃ₜ Set.Ici (0 : ℝ)) : False := by
  set p := E.symm ⟨0, Set.mem_Ici.2 le_rfl⟩ with hp
  let φ : ℝ → Set.Ici (0 : ℝ) := fun t => ⟨Real.exp t, (Real.exp_pos t).le⟩
  have hφ : Continuous φ := by fun_prop
  have hB : IsPreconnected (Set.range (E.symm ∘ φ)) :=
    isPreconnected_range (E.symm.continuous.comp hφ)
  have hmem : ∀ q : ℝ, q ≠ p → q ∈ Set.range (E.symm ∘ φ) := by
    intro q hq
    have hEq : E q ≠ ⟨0, Set.mem_Ici.2 le_rfl⟩ := by
      intro h
      apply hq
      rw [hp, ← h, Homeomorph.symm_apply_apply]
    have hpos : 0 < (E q : ℝ) := by
      rcases (Set.mem_Ici.1 (E q).2).lt_or_eq with h | h
      · exact h
      · exact absurd (Subtype.ext h.symm) hEq
    refine ⟨Real.log (E q), ?_⟩
    simp only [Function.comp_apply]
    have : φ (Real.log (E q)) = E q := Subtype.ext (Real.exp_log hpos)
    rw [this, Homeomorph.symm_apply_apply]
  have hsub := hB.Icc_subset (hmem (p - 1) (by linarith)) (hmem (p + 1) (by linarith))
  obtain ⟨t, ht⟩ := hsub ⟨by linarith, by linarith⟩
  simp only [Function.comp_apply] at ht
  have h2 : φ t = ⟨0, Set.mem_Ici.2 le_rfl⟩ := by
    have := congrArg E ht
    rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at this
    exact this
  have h3 := congrArg Subtype.val h2
  simp only [φ] at h3
  exact (Real.exp_pos t).ne' h3

end OMA.P19025

open OMA.P19025 in
theorem OMA.solution : type_of% @OMA.S_mo_19025.main := by
  have : ContractibleSpace (Set.Ici (0 : ℝ)) :=
    (convex_Ici (0 : ℝ)).contractibleSpace ⟨0, Set.mem_Ici.2 le_rfl⟩
  have : LocallyCompactSpace (Set.Ici (0 : ℝ)) :=
    (isClosed_Ici.isClosedEmbedding_subtypeVal).locallyCompactSpace
  let f : C(ℝ, Set.Ici (0 : ℝ)) := ⟨fun x => ⟨|x|, abs_nonneg x⟩, by fun_prop⟩
  let g : C(Set.Ici (0 : ℝ), ℝ) := ⟨fun y => (y : ℝ) * Real.cos (Real.pi * y), by fun_prop⟩
  have hgf : Function.Surjective (⇑g ∘ ⇑f) := by
    intro y
    obtain ⟨x, hx, hxy⟩ := surj y
    refine ⟨x, ?_⟩
    simp [f, g, abs_of_nonneg hx, hxy]
  have hfg : Function.Surjective (⇑f ∘ ⇑g) := by
    intro z
    obtain ⟨x, hx, hxy⟩ := surj z
    refine ⟨⟨x, hx⟩, ?_⟩
    apply Subtype.ext
    simp [f, g, hxy, abs_of_nonneg (Set.mem_Ici.1 z.2)]
  have hS : (⋂ n : ℕ, Set.range ((⇑g ∘ ⇑f)^[n + 1])) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    rw [Set.mem_iInter]
    intro n
    exact (hgf.iterate (n + 1)) x
  have hS' : (⋂ n : ℕ, Set.range ((⇑f ∘ ⇑g)^[n + 1])) = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro x
    rw [Set.mem_iInter]
    intro n
    exact (hfg.iterate (n + 1)) x
  refine ⟨ℝ, Set.Ici (0 : ℝ), inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, f, g, hom_any _ _, hom_any _ _, ?_, ?_⟩
  · rintro ⟨N, N', hN, -⟩
    have h1 : (1 : ℝ) ∈ Set.range ((⇑g ∘ ⇑f)^[N]) := (hgf.iterate N) 1
    have := hN 1 h1
    simp only [f, g, ContinuousMap.coe_mk, abs_one, mul_one, Real.cos_pi, one_mul] at this
    norm_num at this
  · rintro ⟨e⟩
    apply not_homeo
    exact (Homeomorph.Set.univ ℝ).symm.trans ((Homeomorph.setCongr hS).symm.trans
      (e.trans ((Homeomorph.setCongr hS').trans (Homeomorph.Set.univ _))))
