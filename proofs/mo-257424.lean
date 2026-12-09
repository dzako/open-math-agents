import OMAStatements.S_mo_257424

theorem OMA.solution : type_of% @OMA.S_mo_257424.main := by
  intro R _ _ _ a b c f g hfg
  have hR0 : Module.length R R ≠ 0 := Module.length_pos.ne'
  obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (Module.length_ne_top (R := R) (M := R))
  have hpi : ∀ n : ℕ, Module.length R (Fin n → R) = ((n * k : ℕ) : ℕ∞) := by
    intro n
    rw [Module.length_pi, ← hk]
    simp
  have h1 := Module.length_eq_add_of_exact (LinearMap.ker g.rangeRestrict).subtype g.rangeRestrict
    (Submodule.subtype_injective _) g.surjective_rangeRestrict (LinearMap.exact_subtype_ker_map _)
  have hsurj : Function.Surjective (f.codRestrict (LinearMap.ker g.rangeRestrict) (fun x => by
      rw [LinearMap.ker_rangeRestrict, LinearMap.mem_ker]
      exact (hfg (f x)).2 ⟨x, rfl⟩)) := by
    rintro ⟨y, hy⟩
    rw [LinearMap.ker_rangeRestrict, LinearMap.mem_ker] at hy
    obtain ⟨x, rfl⟩ := (hfg y).1 hy
    exact ⟨x, rfl⟩
  have h2 := Module.length_le_of_surjective _ hsurj
  have h3 := Module.length_le_of_injective (LinearMap.range g).subtype (Submodule.subtype_injective _)
  have hle : ((b * k : ℕ) : ℕ∞) ≤ ((a * k + c * k : ℕ) : ℕ∞) := by
    rw [← hpi b, h1, Nat.cast_add, ← hpi a, ← hpi c]
    exact add_le_add h2 h3
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact hR0 hk.symm)
  exact Nat.le_of_mul_le_mul_right (by rw [add_mul]; exact ENat.natCast_le_natCast.mp hle) hk0
