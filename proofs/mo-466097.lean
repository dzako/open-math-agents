import OMAStatements.S_mo_466097
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_466097.main := by
  intro p q m a b
  constructor
  · rintro ⟨c, d, hk, hb⟩
    refine ⟨c, fun hmem => ?_⟩
    let L : (Fin q → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun v => ∑ j, v j * d j
        map_add' := by
          intro x y
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := by
          intro r x
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc] }
    have hle : Submodule.span (ZMod 2) (Set.range (fun k => OMA.S_mo_466097.row (a k) c))
        ≤ LinearMap.ker L := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hk k
    have h0 := hle hmem
    rw [LinearMap.mem_ker] at h0
    have h1 : L (OMA.S_mo_466097.row b c) = 1 := hb
    rw [h0] at h1
    exact zero_ne_one h1
  · rintro ⟨c, hc⟩
    obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hc inferInstance
    refine ⟨c, fun j => f (fun i => if j = i then 1 else 0), ?_, ?_⟩
    · intro k
      have hmem : OMA.S_mo_466097.row (a k) c ∈
          Submodule.span (ZMod 2) (Set.range (fun k => OMA.S_mo_466097.row (a k) c)) :=
        Submodule.subset_span ⟨k, rfl⟩
      have h0 : f (OMA.S_mo_466097.row (a k) c) = 0 := by
        have : f (OMA.S_mo_466097.row (a k) c) ∈ Submodule.map f
            (Submodule.span (ZMod 2) (Set.range (fun k => OMA.S_mo_466097.row (a k) c))) :=
          Submodule.mem_map_of_mem hmem
        rw [hmap] at this
        simpa using this
      rw [LinearMap.pi_apply_eq_sum_univ f] at h0
      simpa [smul_eq_mul] using h0
    · have h1 : f (OMA.S_mo_466097.row b c) = 1 := by
        generalize f (OMA.S_mo_466097.row b c) = x at hf
        fin_cases x
        · exact absurd rfl hf
        · rfl
      rw [LinearMap.pi_apply_eq_sum_univ f] at h1
      simpa [smul_eq_mul] using h1
