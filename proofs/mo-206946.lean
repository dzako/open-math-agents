import OMAStatements.S_mo_206946

-- Adapted from the Apache-2.0 open batch PR #192098 by xor2k.

namespace OMA.Mo206946Counterexample

open OMA.S_mo_206946

private abbrev R := ZMod 3
private abbrev U := ℤˣ

private def a : F := FreeGroup.of 0
private def b : F := FreeGroup.of 1

-- adapted from `singleElem` in proofs/mo-506481.lean
private def lamp : U ≀ᵣ U := ⟨fun u => if u = 1 then -1 else 1, 1⟩

private def wreathMap : F →* U ≀ᵣ U :=
  FreeGroup.lift (fun n => if n = 0 then RegularWreathProduct.inl (-1)
                          else if n = 1 then lamp else 1)

private lemma wreathMap_a : wreathMap a = RegularWreathProduct.inl (-1) := by
  simp [a, wreathMap]

private lemma wreathMap_b : wreathMap b = lamp := by
  simp [b, wreathMap]

private def parity : F →* U := RegularWreathProduct.rightHom.comp wreathMap

private abbrev L : Subgroup F := parity.ker

private lemma parity_a : parity a = -1 := by
  simp [parity, wreathMap_a]

private lemma b_mem : b ∈ L := by
  simp [MonoidHom.mem_ker, parity, wreathMap_b, lamp]

/-- On the kernel of the permutation action, evaluation at the second coordinate is a character. -/
private def coord : L →* U where
  toFun x := (wreathMap x).left (-1)
  map_one' := by simp
  map_mul' x y := by
    have hx : (wreathMap x).right = 1 := x.property
    change (wreathMap ((x : F) * (y : F))).left (-1) =
      (wreathMap x).left (-1) * (wreathMap y).left (-1)
    simp [hx]

private def χu : L →* Rˣ :=
  (Units.map (Int.castRingHom R).toMonoidHom).comp coord

private def χ : L →* R := (Units.coeHom R).comp χu

private def σ : L →* Matrix.GeneralLinearGroup (Fin 1) R :=
  (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp χu

private lemma act_apply (x : L) (v : Fin 1 → R) (i : Fin 1) :
    act σ x v i = χ x * v i := by
  simp [act, σ, χ, Matrix.scalar, Matrix.mulVec_diagonal]

private lemma irreducible : IsIrred σ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : IsSimpleModule R (Fin 1 → R) :=
    isSimpleModule_iff_finrank_eq_one.mpr (by simp)
  exact ⟨by decide, fun W _ => IsSimpleOrder.eq_bot_or_eq_top W⟩

private lemma chi_cases (x : L) : χ x = 1 ∨ χ x = -1 := by
  rcases Int.units_eq_one_or (coord x) with h | h
  · left
    simp [χ, χu, h]
  · right
    simp [χ, χu, h]

private lemma chi_b : χ ⟨b, b_mem⟩ = 1 := by
  simp [χ, χu, coord, wreathMap_b, lamp]

private def c : L :=
  ⟨a * b ^ 3 * a⁻¹, (inferInstance : L.Normal).conj_mem _ (L.pow_mem b_mem 3) a⟩

private lemma chi_c : χ c = -1 := by
  have hl : lamp ^ 3 = lamp := by
    have hsq : lamp * lamp = 1 := by
      ext u
      · by_cases hu : u = 1 <;> simp [lamp, hu]
      · rfl
    rw [pow_succ, pow_succ, pow_one, hsq, one_mul]
  change (((Int.castRingHom R) ((wreathMap (a * b ^ 3 * a⁻¹)).left (-1) : U) : R)) = -1
  simp only [map_mul, map_pow, map_inv, wreathMap_a, wreathMap_b, hl]
  simp [lamp]

private def IsScalarCrossed (f : L → R) : Prop :=
  ∀ x y, f (x * y) = f x + χ x * f y

private lemma mem_M_iff (x : L) :
    (x : F) ∈ M σ ↔ ∀ f : L → R, IsScalarCrossed f → f x = 0 := by
  constructor
  · rintro ⟨_, hx⟩ f hf
    have he := hx (fun y _ => f y) (by
      intro y z
      funext i
      simpa [act_apply] using hf y z)
    exact congrFun he 0
  · intro hx
    refine ⟨x.property, fun f hf => ?_⟩
    funext i
    apply hx (fun y => f y i)
    intro y z
    simpa [act_apply, Pi.add_apply] using congrFun (hf y z) i

/-- Principal crossed homomorphisms detect the linear character. -/
private lemma chi_eq_one_of_mem {x : L} (hx : (x : F) ∈ M σ) : χ x = 1 := by
  have h := (mem_M_iff x).mp hx (fun y => χ y - 1) (by
    intro y z
    change χ (y * z) - 1 = χ y - 1 + χ y * (χ z - 1)
    rw [map_mul]
    ring)
  exact sub_eq_zero.mp h

private lemma crossed_conj {f : L → R} (hf : IsScalarCrossed f)
    (g x : L) (hx : χ x = 1) :
    f (g * x * g⁻¹) = χ g * f x := by
  have h1 : f 1 = 0 := by
    have h := hf 1 1
    rw [one_mul, map_one, one_mul] at h
    linear_combination -h
  have hgi : f g + χ g * f g⁻¹ = 0 := by
    rw [← hf, mul_inv_cancel, h1]
  rw [hf, hf, map_mul, hx, mul_one]
  linear_combination hgi

private lemma conj_mem_M (g x : L) (hx : (x : F) ∈ M σ) :
    ((g * x * g⁻¹ : L) : F) ∈ M σ := by
  refine (mem_M_iff _).mpr fun f hf => ?_
  rw [crossed_conj hf g x (chi_eq_one_of_mem hx), (mem_M_iff x).mp hx f hf, mul_zero]

private lemma cube_mem_M (x : L) (hx : χ x = 1) : ((x ^ 3 : L) : F) ∈ M σ := by
  refine (mem_M_iff _).mpr fun f hf => ?_
  rw [pow_succ, pow_succ, pow_one, hf, hf, map_mul, hx, one_mul, one_mul]
  have hthree : (3 : R) = 0 := by decide
  linear_combination (f x) * hthree

private theorem generates : Subgroup.closure (M σ ∪ {a}) = ⊤ := by
  let H : Subgroup F := Subgroup.closure (M σ ∪ {a})
  let K : Subgroup L := H.comap L.subtype
  have hM {x : F} (hx : x ∈ M σ) : x ∈ H := Subgroup.subset_closure (Or.inl hx)
  have ha : a ∈ H := Subgroup.subset_closure (Or.inr rfl)
  let bL : L := ⟨b, b_mem⟩
  have hb3 : b ^ 3 ∈ M σ := cube_mem_M bL chi_b
  have hc : c ∈ K := H.mul_mem (H.mul_mem ha (hM hb3)) (H.inv_mem ha)
  have hcConj (x : L) : x * c * x⁻¹ ∈ K := by
    let y : L := ⟨a⁻¹ * x * a, (inferInstance : L.Normal).conj_mem' _ x.property a⟩
    have hy : (a⁻¹ * (x : F) * a) * b ^ 3 * (a⁻¹ * (x : F) * a)⁻¹ ∈ M σ :=
      conj_mem_M y (bL ^ 3) hb3
    change (x : F) * (a * b ^ 3 * a⁻¹) * (x : F)⁻¹ ∈ H
    convert H.mul_mem (H.mul_mem ha (hM hy)) (H.inv_mem ha) using 1
    group
  -- The two words with final factors x and x⁻¹ give x² in the generated subgroup.
  have hker (x : L) (hx : χ x = 1) : x ∈ K := by
    have hd : c * x * c⁻¹ * x⁻¹ ∈ K := by
      convert K.mul_mem hc (K.inv_mem (hcConj x)) using 1
      group
    have hg : c * x * c⁻¹ * x ∈ K := by
      refine hM ((mem_M_iff (c * x * c⁻¹ * x)).mpr fun f hf => ?_)
      have ht : χ (c * x * c⁻¹) = 1 := by
        calc
          χ (c * x * c⁻¹) = χ (c * c⁻¹) := by simp only [map_mul, hx, mul_one]
          _ = 1 := by simp
      rw [hf, crossed_conj hf c x hx, chi_c, ht]
      ring
    have hx2 : x * x ∈ K := by
      convert K.mul_mem (K.inv_mem hd) hg using 1
      group
    have hx3 : x ^ 3 ∈ K := hM (cube_mem_M x hx)
    convert K.mul_mem (K.inv_mem hx2) hx3 using 1
    group
  have hL (x : L) : (x : F) ∈ H := by
    rcases chi_cases x with hx | hx
    · exact hker x hx
    · have hxc : χ (x * c) = 1 := by simp [map_mul, hx, chi_c]
      have hxK : x ∈ K := by
        simpa using K.mul_mem (hker (x * c) hxc) (K.inv_mem hc)
      exact hxK
  change H = ⊤
  apply top_le_iff.mp
  intro x _
  rcases Int.units_eq_one_or (parity x) with hx | hx
  · exact hL ⟨x, hx⟩
  · have hxa : x * a ∈ L := by simp [MonoidHom.mem_ker, hx, parity_a]
    simpa using H.mul_mem (hL ⟨x * a, hxa⟩) (H.inv_mem ha)

end OMA.Mo206946Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_206946.main) := by
  intro h
  exact h 3 1 _ _ (by decide) inferInstance OMA.Mo206946Counterexample.irreducible
    ⟨_, OMA.Mo206946Counterexample.generates⟩
