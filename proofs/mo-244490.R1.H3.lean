import OMAReductions.R_mo_244490_R1

open OMA.S_mo_244490 Matrix Finset

private theorem linmul (R S : Rotation) (x : Cell) :
    (R*S).val *ᵥ x = R.val *ᵥ (S.val *ᵥ x) :=
  (Matrix.mulVec_mulVec x R.val S.val).symm

private theorem linone (x : Cell) : (1 : Rotation).val *ᵥ x = x :=
  Matrix.one_mulVec x

private theorem lin_inj (R : Rotation) (t : Cell) :
    Function.Injective (fun x : Cell => R.val *ᵥ x + t) := by
  intro x y he
  have eq : R.val *ᵥ x = R.val *ᵥ y := add_right_cancel he
  have h := congrArg (fun z => (R⁻¹).val *ᵥ z) eq
  rwa [← linmul, ← linmul, inv_mul_cancel, linone, linone] at h

private theorem composeMove (R S : Rotation) (t u : Cell) (A : Finset Cell) :
    move R t (move S u A) = move (R*S) (R.val *ᵥ u + t) A := by
  unfold move
  rw [image_image]
  congr 1
  funext x
  simp only [Function.comp_apply, mulVec_add, linmul,add_assoc]

private theorem transSame {a b c : Assembly}
    (h : SameUpToRotation a b) (k : SameUpToRotation b c) : SameUpToRotation a c := by
  obtain ⟨R,t,ht,hr⟩ := h
  obtain ⟨S,u,hu,hs⟩ := k
  refine ⟨S*R,S.val *ᵥ t + u,?_,fun i => ?_⟩
  · rw [← composeMove, ht, hu]
  · rw [← composeMove, hr, hs]

private theorem reverse {a b : Assembly}
    (h : SameUpToRotation a b) : SameUpToRotation b a := by
  obtain ⟨R,t,ht,hr⟩ := h
  let S := R⁻¹
  let v := -(S.val *ᵥ t)
  have inv (A : Finset Cell) : move S v (move R t A) = A := by
    rw [composeMove,show S*R = 1 from inv_mul_cancel R]
    simp [move,v]
  exact ⟨S,v,by have e := inv OMA.S_mo_244490.box; rw [ht] at e; exact e,fun i => by rw [← hr i]; exact inv _⟩

private theorem moved (a : Assembly) (R : Rotation) (t : Cell)
    (ht : move R t box = box) :
    IsAssembly (fun i => move R t (a.val i)) := by
  obtain ⟨legal,dis,cov⟩ := a.property
  refine ⟨fun i => ?_,fun i j ne => ?_,?_⟩
  · obtain ⟨S,u,h⟩ := legal i
    exact ⟨R*S,R.val *ᵥ u+t,by dsimp only; rw [h,composeMove]⟩
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,he⟩ := mem_image.mp hy
    have := lin_inj R t he
    exact disjoint_left.mp (dis i j ne) hu (this ▸ hv)
  · calc
      _ = move R t (univ.biUnion a.val) := by
        ext x
        simp only [mem_biUnion, mem_image, move, mem_univ,true_and]
        constructor
        · rintro ⟨i,u,hu,he⟩
          exact ⟨u,⟨i,hu⟩,he⟩
        · rintro ⟨u,⟨i,hu⟩,he⟩
          exact ⟨i,u,hu,he⟩
      _ = OMA.S_mo_244490.box := by rw [cov,ht]

private theorem zeroShift (t : Cell) (h : move 1 t box = box) : t = 0 := by
  have act (x : Fin 3 → Fin 4) : ∀ i, 0 ≤ (x i:ℤ)+t i ∧ (x i:ℤ)+t i ≤ 3 := by
    let y : Cell := fun i => x i
    have mem : y ∈ box := mem_image.mpr ⟨x,mem_univ _,rfl⟩
    have hy : y+t ∈ box := by
      rw [← h]
      exact mem_image.mpr ⟨y,mem,by rw [linone]⟩
    obtain ⟨z,_,he⟩ := mem_image.mp hy
    intro i
    have heq : (z i : ℤ) = (x i:ℤ)+t i := congrFun he i
    omega
  funext i
  have l := (act (fun _ => 0) i).1
  have u := (act (fun _ => 3) i).2
  norm_num at l u
  change t i = 0
  omega

theorem OMA.solution : OMA.R_mo_244490_R1.H3 := by
  intro i whole rigid
  let Good := fun a : Assembly => ∃ t : Cell, a.val i = move 1 t (pieces i)
  have pick (a : Assembly) : ∃ b : Subtype Good, SameUpToRotation a b.val := by
    obtain ⟨R,t,ht⟩ := a.property.1 i
    obtain ⟨u,hu⟩ := whole R⁻¹
    let b : Assembly := ⟨_,moved a R⁻¹ u hu⟩
    have hg : Good b := by
      refine ⟨(R⁻¹).val *ᵥ t + u,?_⟩
      change move R⁻¹ u (a.val i) = _
      rw [ht,composeMove,inv_mul_cancel]
    exact ⟨⟨b,hg⟩,R⁻¹,u,hu,fun _ => rfl⟩
  have unique (a b : Subtype Good) (h : SameUpToRotation a.val b.val) : a = b := by
    obtain ⟨R,t,ht,hr⟩ := h
    obtain ⟨u,hu⟩ := a.property
    obtain ⟨v,hv⟩ := b.property
    have e := hr i
    rw [hu,hv,composeMove,mul_one] at e
    have fixed := congrArg (move 1 (-v)) e
    rw [composeMove,composeMove,one_mul,one_mul,linone,linone,add_neg_cancel] at fixed
    have triv (s : Finset Cell) : move 1 0 s = s := by simp [move]
    rw [triv] at fixed
    have := rigid R _ fixed
    subst R
    have := zeroShift t ht
    subst t
    apply Subtype.ext
    apply Subtype.ext
    funext j
    exact (triv _).symm.trans (hr j)
  choose f hf using pick
  have hrespect (a b : Assembly) (h : SameUpToRotation a b) : f a = f b :=
    unique _ _ (transSame (reverse (hf a)) (transSame h (hf b)))
  refine ⟨⟨Quot.lift f hrespect, fun a => Quot.mk _ a.val, ?_, ?_⟩⟩
  · intro q
    induction q using Quot.inductionOn with
    | _ a => exact (Quot.sound (hf a)).symm
  · intro a
    exact unique _ _ (reverse (hf a.val))
