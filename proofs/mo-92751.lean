import OMAStatements.S_mo_92751

open OMA.S_mo_92751

theorem OMA.solution : type_of% @OMA.S_mo_92751.main := by
  classical
  intro K _ _ n k P hP
  let G := (Fin n → K) ≃ₗ[K] (Fin n → K)
  refine ⟨(Equiv.subtypeEquivRight ?_).trans (MulAction.orbitEquivQuotientStabilizer G P)⟩
  intro Q
  change Module.finrank K Q = k ↔ Q ∈ MulAction.orbit G P
  rw [MulAction.mem_orbit_iff]
  constructor
  · intro hQ
    let f : P ≃ₗ[K] Q := LinearEquiv.ofFinrankEq _ _ (hP.trans hQ.symm)
    obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
    refine ⟨g,?_⟩
    change P.map g.toLinearMap = Q
    ext y
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨x,hx,rfl⟩
      change g x ∈ Q
      have hh := hg ⟨x,hx⟩
      change (f ⟨x,hx⟩ : Fin n → K) = g x at hh
      rw [← hh]
      exact (f ⟨x,hx⟩).property
    · intro hy
      let x := f.symm ⟨y,hy⟩
      refine ⟨x,x.property,?_⟩
      change g (x : Fin n → K) = y
      rw [← hg]
      exact congrArg Subtype.val (f.apply_symm_apply ⟨y,hy⟩)
  · rintro ⟨g,rfl⟩
    exact (g.finrank_map_eq P).trans hP
