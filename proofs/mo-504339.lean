import OMAStatements.S_mo_504339

open CategoryTheory CategoryTheory.Functor

theorem OMA.solution : type_of% @OMA.S_mo_504339.main := by
  intro C _
  refine ⟨NatIso.ofComponents (fun P => NatIso.ofComponents (fun X => ?_) ?_) ?_⟩
  · refine
      { hom := TypeCat.ofHom (fun x => yonedaEquiv.symm x.down)
        inv := TypeCat.ofHom (fun η => ULift.up (yonedaEquiv η))
        hom_inv_id := by
          ext x
          change ULift.up (yonedaEquiv (yonedaEquiv.symm x.down)) = x
          simp
          rfl
        inv_hom_id := by
          ext η
          change yonedaEquiv.symm (yonedaEquiv η) = η
          simp }
  · intro X Y f
    ext x
    apply NatTrans.ext
    funext Z
    ext g
    change (P.map g.op) ((P.map f) x.down) = (P.map (g ≫ f.unop).op) x.down
    simp [op_comp, Functor.map_comp]
  · intro P Q α
    ext X x
    apply NatTrans.ext
    funext Z
    ext g
    change (Q.map g.op) ((α.app X) x.down) = (α.app Z) ((P.map g.op) x.down)
    have h := α.naturality g.op
    replace h := congr_arg (fun m => m x.down) h
    simpa using h.symm
