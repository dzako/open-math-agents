import OMAStatements.S_mo_248275

namespace OMA.P_mo_248275

private structure LowerTri (K : Type) : Type where
  a : K
  b : K
  c : K

private lemma LowerTri.ext {K : Type} {x y : LowerTri K}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x
  cases y
  subst ha hb hc
  rfl

private instance {K : Type} [Zero K] : Zero (LowerTri K) :=
  ⟨⟨0, 0, 0⟩⟩

private instance {K : Type} [One K] [Zero K] : One (LowerTri K) :=
  ⟨⟨1, 0, 1⟩⟩

private instance {K : Type} [Add K] : Add (LowerTri K) :=
  ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩⟩

private instance {K : Type} [Neg K] : Neg (LowerTri K) :=
  ⟨fun x => ⟨-x.a, -x.b, -x.c⟩⟩

private instance {K : Type} [Sub K] : Sub (LowerTri K) :=
  ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩⟩

private instance {K : Type} [Mul K] [Add K] : Mul (LowerTri K) :=
  ⟨fun x y => ⟨x.a * y.a, x.b * y.a + x.c * y.b, x.c * y.c⟩⟩

private instance {K : Type} [Mul K] : SMul K (LowerTri K) :=
  ⟨fun r x => ⟨r * x.a, r * x.b, r * x.c⟩⟩

private instance {K : Type} [Field K] : AddCommGroup (LowerTri K) where
  add_assoc x y z := by apply LowerTri.ext <;> exact add_assoc _ _ _
  zero_add x := by apply LowerTri.ext <;> exact zero_add _
  add_zero x := by apply LowerTri.ext <;> exact add_zero _
  neg_add_cancel x := by apply LowerTri.ext <;> exact neg_add_cancel _
  add_comm x y := by apply LowerTri.ext <;> exact add_comm _ _
  sub_eq_add_neg x y := by apply LowerTri.ext <;> exact sub_eq_add_neg _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

private instance {K : Type} [Field K] : Ring (LowerTri K) where
  mul_assoc x y z := by
    apply LowerTri.ext
    · exact mul_assoc _ _ _
    · change (x.b * y.a + x.c * y.b) * z.a + (x.c * y.c) * z.b =
          x.b * (y.a * z.a) + x.c * (y.b * z.a + y.c * z.b)
      simp only [add_mul, mul_add, mul_assoc, add_assoc]
    · exact mul_assoc _ _ _
  one_mul x := by
    apply LowerTri.ext
    · exact one_mul _
    · change 0 * x.a + 1 * x.b = x.b
      rw [zero_mul, zero_add, one_mul]
    · exact one_mul _
  mul_one x := by
    apply LowerTri.ext
    · exact mul_one _
    · change x.b * 1 + x.c * 0 = x.b
      rw [mul_one, mul_zero, add_zero]
    · exact mul_one _
  zero_mul x := by
    apply LowerTri.ext
    · exact zero_mul _
    · change 0 * x.a + 0 * x.b = 0
      rw [zero_mul, zero_mul, add_zero]
    · exact zero_mul _
  mul_zero x := by
    apply LowerTri.ext
    · exact mul_zero _
    · change x.b * 0 + x.c * 0 = 0
      rw [mul_zero, mul_zero, add_zero]
    · exact mul_zero _
  left_distrib x y z := by
    apply LowerTri.ext
    · exact left_distrib _ _ _
    · change x.b * (y.a + z.a) + x.c * (y.b + z.b) =
          (x.b * y.a + x.c * y.b) + (x.b * z.a + x.c * z.b)
      simp only [mul_add]
      rw [add_assoc, add_assoc, add_left_comm (x.c * y.b) (x.b * z.a) (x.c * z.b)]
    · exact left_distrib _ _ _
  right_distrib x y z := by
    apply LowerTri.ext
    · exact right_distrib _ _ _
    · change (x.b + y.b) * z.a + (x.c + y.c) * z.b =
          (x.b * z.a + x.c * z.b) + (y.b * z.a + y.c * z.b)
      simp only [add_mul]
      rw [add_assoc, add_assoc, add_left_comm (x.c * z.b) (y.b * z.a) (y.c * z.b)]
    · exact right_distrib _ _ _

private instance {K : Type} [Field K] : Algebra K (LowerTri K) where
  algebraMap :=
    { toFun := fun r => ⟨r, 0, r⟩
      map_one' := rfl
      map_mul' := fun r s => by
        apply LowerTri.ext
        · rfl
        · change 0 = 0 * s + r * 0
          rw [zero_mul, mul_zero, add_zero]
        · rfl
      map_zero' := rfl
      map_add' := fun r s => by
        apply LowerTri.ext
        · rfl
        · change 0 = 0 + 0
          rw [add_zero]
        · rfl }
  commutes' r x := by
    apply LowerTri.ext
    · exact mul_comm _ _
    · change 0 * x.a + r * x.b = x.b * r + x.c * 0
      rw [zero_mul, zero_add, mul_zero, add_zero, mul_comm]
    · exact mul_comm _ _
  smul_def' r x := by
    apply LowerTri.ext
    · rfl
    · change r * x.b = 0 * x.a + r * x.b
      rw [zero_mul, zero_add]
    · rfl

/-- Over any field `K`, the `K`-algebra `LowerTri K` of `2 × 2` lower-triangular matrices
has two-sided ideals `I = {[a, 0; b, 0]}` and `J = {[0, 0; b, c]}` satisfying
`I^2 = I`, `J^2 = J`, `I * J = 0`, `J * I = I ⊓ J ≠ 0`, and `(I ⊓ J)^2 = 0`. -/
theorem solution_main : type_of% @OMA.S_mo_248275.main := by
  intro K _
  let I : Submodule K (LowerTri K) :=
    { carrier := {x | x.c = 0}
      zero_mem' := rfl
      add_mem' := fun {x y} hx hy => by
        change x.c + y.c = 0
        rw [hx, hy, add_zero]
      smul_mem' := fun r {x} hx => by
        change r * x.c = 0
        rw [hx, mul_zero] }
  let J : Submodule K (LowerTri K) :=
    { carrier := {x | x.a = 0}
      zero_mem' := rfl
      add_mem' := fun {x y} hx hy => by
        change x.a + y.a = 0
        rw [hx, hy, add_zero]
      smul_mem' := fun r {x} hx => by
        change r * x.a = 0
        rw [hx, mul_zero] }
  refine ⟨LowerTri K, inferInstance, inferInstance, I, J, ?_⟩
  have hItwo : OMA.S_mo_248275.IsTwoSided I := by
    intro u x hx
    refine ⟨?_, ?_⟩
    · change u.c * x.c = 0; rw [hx, mul_zero]
    · change x.c * u.c = 0; rw [hx, zero_mul]
  have hJtwo : OMA.S_mo_248275.IsTwoSided J := by
    intro u x hx
    refine ⟨?_, ?_⟩
    · change u.a * x.a = 0; rw [hx, mul_zero]
    · change x.a * u.a = 0; rw [hx, zero_mul]
  have hII : I * I = I := by
    refine le_antisymm (Submodule.mul_le.mpr fun x hx y _ => ?_) (fun x hx => ?_)
    · change x.c * y.c = 0; rw [hx, zero_mul]
    · have he : (⟨1, 0, 0⟩ : LowerTri K) ∈ I := rfl
      have hmul : x * ⟨1, 0, 0⟩ = x := by
        apply LowerTri.ext
        · change x.a * 1 = x.a; rw [mul_one]
        · change x.b * 1 + x.c * 0 = x.b; rw [mul_one, mul_zero, add_zero]
        · change x.c * 0 = x.c; rw [mul_zero, hx]
      rw [← hmul]
      exact Submodule.mul_mem_mul hx he
  have hJJ : J * J = J := by
    refine le_antisymm (Submodule.mul_le.mpr fun x hx y _ => ?_) (fun x hx => ?_)
    · change x.a * y.a = 0; rw [hx, zero_mul]
    · have hf : (⟨0, 0, 1⟩ : LowerTri K) ∈ J := rfl
      have hmul : ⟨0, 0, 1⟩ * x = x := by
        apply LowerTri.ext
        · change 0 * x.a = x.a; rw [zero_mul, hx]
        · change 0 * x.a + 1 * x.b = x.b; rw [zero_mul, zero_add, one_mul]
        · change 1 * x.c = x.c; rw [one_mul]
      rw [← hmul]
      exact Submodule.mul_mem_mul hf hx
  have hIJ : I * J = ⊥ := by
    refine le_antisymm (Submodule.mul_le.mpr fun x hx y hy => ?_) bot_le
    rw [Submodule.mem_bot]
    apply LowerTri.ext
    · change x.a * y.a = 0; rw [hy, mul_zero]
    · change x.b * y.a + x.c * y.b = 0; rw [hy, hx, mul_zero, zero_mul, add_zero]
    · change x.c * y.c = 0; rw [hx, zero_mul]
  have hJI : J * I = I ⊓ J := by
    refine le_antisymm (Submodule.mul_le.mpr fun y hy x hx => ?_) (fun z hz => ?_)
    · refine ⟨?_, ?_⟩
      · change y.c * x.c = 0; rw [hx, mul_zero]
      · change y.a * x.a = 0; rw [hy, zero_mul]
    · rcases hz with ⟨hzc, hza⟩
      have hf : (⟨0, 0, 1⟩ : LowerTri K) ∈ J := rfl
      have he : (⟨1, z.b, 0⟩ : LowerTri K) ∈ I := rfl
      have hmul : (⟨0, 0, 1⟩ : LowerTri K) * ⟨1, z.b, 0⟩ = z := by
        apply LowerTri.ext
        · change 0 * 1 = z.a; rw [zero_mul, hza]
        · change 0 * 1 + 1 * z.b = z.b; rw [zero_mul, zero_add, one_mul]
        · change 1 * 0 = z.c; rw [mul_zero, hzc]
      rw [← hmul]
      exact Submodule.mul_mem_mul hf he
  have hne : I ⊓ J ≠ ⊥ := by
    intro heq
    have hmem : (⟨0, 1, 0⟩ : LowerTri K) ∈ I ⊓ J := ⟨rfl, rfl⟩
    rw [heq, Submodule.mem_bot] at hmem
    have h10 : (1 : K) = 0 := congrArg LowerTri.b hmem
    exact one_ne_zero h10
  have hsq0 : (I ⊓ J) * (I ⊓ J) = ⊥ := by
    refine le_antisymm (Submodule.mul_le.mpr fun x hx y hy => ?_) bot_le
    rw [Submodule.mem_bot]
    apply LowerTri.ext
    · change x.a * y.a = 0; rw [hx.2, zero_mul]
    · change x.b * y.a + x.c * y.b = 0; rw [hy.2, hx.1, mul_zero, zero_mul, add_zero]
    · change x.c * y.c = 0; rw [hx.1, zero_mul]
  exact ⟨hItwo, hJtwo, hII, hJJ, hIJ, hJI, hne, hsq0⟩

end OMA.P_mo_248275

theorem OMA.solution : type_of% @OMA.S_mo_248275.main :=
  OMA.P_mo_248275.solution_main
