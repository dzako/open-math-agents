import OMAStatements.S_mo_376523

/-!
# Proof for MathOverflow 376523

Suppose `n ≥ 2` and a commutative `ℝ`-algebra `A` represents `Milnor n` on finite field extensions
of `ℝ`. Naturality along the injective `ℝ`-algebra map `f = Algebra.ofId ℝ ℂ : ℝ →ₐ[ℝ] ℂ` forces
the induced map `Milnor n ℝ → Milnor n ℂ` to be injective.

However, the symbol `x₀ = {-1, …, -1} ∈ Milnor n ℝ` is nonzero (detected by the homomorphism
`v ↦ ∏ i, (v i < 0 ? 1 : 0) : Milnor n ℝ →+ ZMod 2`, which vanishes on Steinberg relations since
`a + b = 1` forbids `a < 0 ∧ b < 0`), whereas its image in `Milnor n ℂ` vanishes because `n ≥ 2`,
`-1 = i * i` in `ℂˣ`, `(-1) * (-1) = 1`, and any symbol with a `1` coordinate is zero.
-/

namespace OMA.S_mo_376523_Proof

open OMA.S_mo_376523 (Words Relation relations Milnor classOf Represents)

private noncomputable def sgnFactor (u : ℝˣ) : ZMod 2 :=
  if (u : ℝ) < 0 then 1 else 0

private lemma sgnFactor_mul (a b : ℝˣ) :
    sgnFactor (a * b) = sgnFactor a + sgnFactor b := by
  have ha0 : (a : ℝ) ≠ 0 := a.ne_zero
  have hb0 : (b : ℝ) ≠ 0 := b.ne_zero
  simp only [sgnFactor, Units.val_mul]
  by_cases ha : (a : ℝ) < 0 <;> by_cases hb : (b : ℝ) < 0
  · have hpos : ¬ (a : ℝ) * (b : ℝ) < 0 := not_lt.mpr (mul_pos_of_neg_of_neg ha hb).le
    simp [ha, hb, hpos]
    decide
  · have hb_pos : 0 < (b : ℝ) := lt_of_le_of_ne (not_lt.mp hb) hb0.symm
    have hneg : (a : ℝ) * (b : ℝ) < 0 := mul_neg_of_neg_of_pos ha hb_pos
    simp [ha, hb, hneg]
  · have ha_pos : 0 < (a : ℝ) := lt_of_le_of_ne (not_lt.mp ha) ha0.symm
    have hneg : (a : ℝ) * (b : ℝ) < 0 := mul_neg_of_pos_of_neg ha_pos hb
    simp [ha, hb, hneg]
  · have ha_nonneg : 0 ≤ (a : ℝ) := not_lt.mp ha
    have hb_nonneg : 0 ≤ (b : ℝ) := not_lt.mp hb
    have hpos : ¬ (a : ℝ) * (b : ℝ) < 0 := not_lt.mpr (mul_nonneg ha_nonneg hb_nonneg)
    simp [ha, hb, hpos]

private noncomputable def sgnProd (n : ℕ) (v : Fin n → ℝˣ) : ZMod 2 :=
  ∏ i : Fin n, sgnFactor (v i)

private lemma classOf_multilinear {n : ℕ} {K : Type} [Field K]
    (v : Fin n → Kˣ) (i : Fin n) (a b : Kˣ) :
    classOf (FreeAbelianGroup.of (Function.update v i (a * b))) =
      classOf (FreeAbelianGroup.of (Function.update v i a)) +
      classOf (FreeAbelianGroup.of (Function.update v i b)) := by
  have hrel : FreeAbelianGroup.of (Function.update v i (a * b)) -
      FreeAbelianGroup.of (Function.update v i a) -
      FreeAbelianGroup.of (Function.update v i b) ∈ relations n K :=
    AddSubgroup.subset_closure (Relation.multilinear v i a b)
  have hq : classOf (FreeAbelianGroup.of (Function.update v i (a * b)) -
      FreeAbelianGroup.of (Function.update v i a) -
      FreeAbelianGroup.of (Function.update v i b)) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr hrel
  simp only [map_sub] at hq
  exact eq_of_sub_eq_zero (by simpa [sub_sub] using hq)

private lemma milnor_all_neg_one_ne_zero (n : ℕ) :
    (classOf (FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℝˣ))) : Milnor n ℝ) ≠ 0 := by
  let Φ₀ : Words n ℝ →+ ZMod 2 := FreeAbelianGroup.lift (sgnProd n)
  have hΦ₀ : relations n ℝ ≤ Φ₀.ker := by
    change AddSubgroup.closure (Set.ofPred (Relation n ℝ)) ≤ Φ₀.ker
    rw [AddSubgroup.closure_le]
    intro x (hx : Relation n ℝ x)
    have hof : ∀ v : Fin n → ℝˣ, Φ₀ (FreeAbelianGroup.of v) = sgnProd n v := by
      intro v
      dsimp [Φ₀]
      simp
    change Φ₀ x = 0
    induction hx with
    | multilinear v i a b =>
        simp only [map_sub, hof]
        have hsplit : ∀ c : ℝˣ,
            sgnProd n (Function.update v i c) =
              sgnFactor c * ∏ j ∈ Finset.univ.erase i, sgnFactor (v j) := by
          intro c
          dsimp [sgnProd]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun j hj => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [hsplit (a * b), hsplit a, hsplit b, sgnFactor_mul, add_mul]
        ring
    | steinberg v i j hij hs =>
        rw [hof]
        dsimp [sgnProd]
        have hnot : ¬ (v i : ℝ) < 0 ∨ ¬ (v j : ℝ) < 0 := by
          by_contra h
          push Not at h
          linarith
        rcases hnot with hi | hj
        · exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [sgnFactor, hi])
        · exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [sgnFactor, hj])
  let Φ : Milnor n ℝ →+ ZMod 2 := QuotientAddGroup.lift (relations n ℝ) Φ₀ hΦ₀
  intro h0
  have h1 : Φ (classOf (FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℝˣ)))) = 1 := by
    change Φ₀ (FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℝˣ))) = 1
    have hof : Φ₀ (FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℝˣ))) =
        sgnProd n (fun _ : Fin n => (-1 : ℝˣ)) := by
      dsimp [Φ₀]
      simp
    rw [hof]
    dsimp [sgnProd]
    have hs : sgnFactor (-1 : ℝˣ) = 1 := by simp [sgnFactor]
    simp [hs]
  rw [h0, map_zero] at h1
  exact absurd h1 (by decide)

private lemma milnor_complex_all_neg_one_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    (classOf (FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℂˣ))) : Milnor n ℂ) = 0 := by
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne : i₁ ≠ i₀ := by
    intro h
    have := congrArg Fin.val h
    simp [i₀, i₁] at this
  let v₀ : Fin n → ℂˣ := fun _ => -1
  let Iu : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero
  have hII : Iu * Iu = -1 := Units.ext (by simp [Iu])
  let w : Fin n → ℂˣ := Function.update v₀ i₀ Iu
  have hv₀_eq : Function.update v₀ i₀ (Iu * Iu) = v₀ := by
    rw [hII]
    exact Function.update_eq_self i₀ v₀
  have h1 : (classOf (FreeAbelianGroup.of v₀) : Milnor n ℂ) =
      classOf (FreeAbelianGroup.of w) + classOf (FreeAbelianGroup.of w) := by
    simpa [hv₀_eq, w] using classOf_multilinear v₀ i₀ Iu Iu
  have hw1 : w i₁ = -1 := by
    simp [w, v₀, Function.update_of_ne hne]
  have hneg1 : (-1 : ℂˣ) * (-1 : ℂˣ) = 1 := Units.ext (by simp)
  have hw_eq : Function.update w i₁ (-1) = w := by
    rw [← hw1]
    exact Function.update_eq_self i₁ w
  have h2 : (classOf (FreeAbelianGroup.of (Function.update w i₁ 1)) : Milnor n ℂ) =
      classOf (FreeAbelianGroup.of w) + classOf (FreeAbelianGroup.of w) := by
    simpa [hneg1, hw_eq] using classOf_multilinear w i₁ (-1) (-1)
  have h3 : (classOf (FreeAbelianGroup.of (Function.update w i₁ 1)) : Milnor n ℂ) =
      classOf (FreeAbelianGroup.of (Function.update w i₁ 1)) +
      classOf (FreeAbelianGroup.of (Function.update w i₁ 1)) := by
    simpa using classOf_multilinear w i₁ (1 : ℂˣ) (1 : ℂˣ)
  have hzero : (classOf (FreeAbelianGroup.of (Function.update w i₁ 1)) : Milnor n ℂ) = 0 := by
    have hsub := congrArg (· - classOf (FreeAbelianGroup.of (Function.update w i₁ 1))) h3
    simpa using hsub.symm
  rw [h1, ← h2, hzero]

end OMA.S_mo_376523_Proof

theorem OMA.solution : type_of% @OMA.S_mo_376523.main := by
  intro n hn h
  obtain ⟨A, _, _, e, he_nat⟩ := h ℝ
  let f : ℝ →ₐ[ℝ] ℂ := Algebra.ofId ℝ ℂ
  let x₀ : OMA.S_mo_376523.Words n ℝ := FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℝˣ))
  have hf_inj : Function.Injective f := f.toRingHom.injective
  have himg : FreeAbelianGroup.map (fun v i => Units.map f.toMonoidHom (v i)) x₀ =
      FreeAbelianGroup.of (fun _ : Fin n => (-1 : ℂˣ)) := by
    dsimp [x₀]
    congr 1
    funext i
    apply Units.ext
    change (f (-1 : ℝ) : ℂ) = (-1 : ℂ)
    simp
  have h0_eq : (OMA.S_mo_376523.classOf
      (FreeAbelianGroup.map (fun v i => Units.map f.toMonoidHom (v i)) x₀) :
      OMA.S_mo_376523.Milnor n ℂ) =
      OMA.S_mo_376523.classOf
        (FreeAbelianGroup.map (fun v i => Units.map f.toMonoidHom (v i)) (0 : OMA.S_mo_376523.Words n ℝ)) := by
    rw [himg, map_zero, map_zero]
    exact OMA.S_mo_376523_Proof.milnor_complex_all_neg_one_eq_zero hn
  have he1 := he_nat ℝ ℂ f x₀
  have he2 := he_nat ℝ ℂ f 0
  rw [h0_eq, he2] at he1
  have hcomp : e ℝ (OMA.S_mo_376523.classOf x₀) = e ℝ (OMA.S_mo_376523.classOf 0) := by
    ext a
    have h := (AlgHom.congr_fun he1 a).symm
    simp only [AlgHom.comp_apply] at h
    exact hf_inj h
  have hx_zero : (OMA.S_mo_376523.classOf x₀ : OMA.S_mo_376523.Milnor n ℝ) = 0 := by
    simpa using (e ℝ).injective hcomp
  exact OMA.S_mo_376523_Proof.milnor_all_neg_one_ne_zero n hx_zero
