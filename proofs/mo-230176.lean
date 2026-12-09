import OMAStatements.S_mo_230176

namespace OMA.P_mo_230176

open scoped Cardinal

private def FwdReal : Type := ℝ

private noncomputable def fwdPack (e : FwdReal ≃ ℝ) :
    Σ G : AddCommGroup FwdReal,
      @Module ℚ FwdReal (inferInstance : Semiring ℚ) G.toAddCommMonoid :=
  let G : AddCommGroup FwdReal :=
    { add := fun x y => e.symm (e x + e y)
      add_assoc := fun x y z => by
        change e.symm (e (e.symm (e x + e y)) + e z) = e.symm (e x + e (e.symm (e y + e z)))
        simp [add_assoc]
      zero := e.symm 0
      zero_add := fun x => by
        change e.symm (e (e.symm 0) + e x) = x
        simp
      add_zero := fun x => by
        change e.symm (e x + e (e.symm 0)) = x
        simp
      neg := fun x => e.symm (- e x)
      sub := fun x y => e.symm (e x - e y)
      sub_eq_add_neg := fun x y => by
        change e.symm (e x - e y) = e.symm (e x + e (e.symm (- e y)))
        simp [sub_eq_add_neg]
      neg_add_cancel := fun x => by
        change e.symm (e (e.symm (- e x)) + e x) = e.symm 0
        simp
      add_comm := fun x y => by
        change e.symm (e x + e y) = e.symm (e y + e x)
        simp [add_comm]
      nsmul := fun n x => e.symm (n • e x)
      nsmul_zero := fun x => by
        change e.symm ((0 : ℕ) • e x) = e.symm 0
        simp
      nsmul_succ := fun n x => by
        change e.symm ((n + 1) • e x) = e.symm (e (e.symm (n • e x)) + e x)
        simp [add_smul]
      zsmul := fun n x => e.symm (n • e x)
      zsmul_zero' := fun x => by
        change e.symm ((0 : ℤ) • e x) = e.symm 0
        simp
      zsmul_succ' := fun n x => by
        change e.symm (((n.succ : ℕ) : ℤ) • e x) = e.symm (e (e.symm ((n : ℤ) • e x)) + e x)
        rw [Nat.cast_succ, add_zsmul, one_zsmul, e.apply_symm_apply]
      zsmul_neg' := fun n x => by
        change e.symm (Int.negSucc n • e x) = e.symm (- e (e.symm (((n + 1 : ℕ) : ℤ) • e x)))
        rw [Int.negSucc_eq, neg_zsmul, e.apply_symm_apply, Nat.cast_succ] }
  ⟨G,
    let _ : AddCommGroup FwdReal := G
    { smul := fun q x => e.symm (q • e x)
      one_smul := fun x => by
        change e.symm ((1 : ℚ) • e x) = x
        simp
      mul_smul := fun q r x => by
        change e.symm ((q * r) • e x) = e.symm (q • e (e.symm (r • e x)))
        simp [mul_smul]
      smul_zero := fun q => by
        change e.symm (q • e (e.symm 0)) = e.symm 0
        simp
      smul_add := fun q x y => by
        change e.symm (q • e (e.symm (e x + e y))) =
          e.symm (e (e.symm (q • e x)) + e (e.symm (q • e y)))
        simp [smul_add]
      add_smul := fun q r x => by
        change e.symm ((q + r) • e x) =
          e.symm (e (e.symm (q • e x)) + e (e.symm (r • e x)))
        simp [add_smul]
      zero_smul := fun x => by
        change e.symm ((0 : ℚ) • e x) = e.symm 0
        simp }⟩

private def RealWith (_G : AddCommGroup ℝ) : Type := ℝ

private instance instAddCommGroupRealWith (G : AddCommGroup ℝ) : AddCommGroup (RealWith G) := G

private def StdReal : Type := ℝ

private noncomputable instance instAddCommGroupStdReal : AddCommGroup StdReal :=
  inferInstanceAs (AddCommGroup ℝ)

private noncomputable instance instModuleStdReal : Module ℚ StdReal :=
  inferInstanceAs (Module ℚ ℝ)

private lemma basis_card_eq {V : Type} [AddCommGroup V] [Module ℚ V] [Uncountable V]
    {ι : Type} (b : Module.Basis ι ℚ V) : #ι = #V := by
  classical
  have hnotcnt : ¬ Countable ι := by
    intro hcnt
    have hcntF : Countable (ι →₀ ℚ) := inferInstance
    have hcntV : Countable V := b.repr.toEquiv.countable_iff.mpr hcntF
    exact (@not_countable V _ hcntV)
  have hun : Uncountable ι := ⟨hnotcnt⟩
  have hinf : Infinite ι := inferInstance
  have hle_ι : #ι ≤ #V := by
    rw [Cardinal.mk_congr b.repr.toEquiv]
    refine Cardinal.mk_le_of_injective (f := fun i => Finsupp.single i (1 : ℚ)) ?_
    exact Finsupp.single_left_injective one_ne_zero
  have hle_V : #V ≤ #ι := by
    rw [Cardinal.mk_congr b.repr.toEquiv]
    let toFinset : (ι →₀ ℚ) → Finset (ι × ℚ) :=
      fun f => f.support.image (fun i => (i, f i))
    have hinj : Function.Injective toFinset := by
      intro f g hfg
      ext i
      by_cases hf : i ∈ f.support
      · have hmem : (i, f i) ∈ toFinset g := by
          rw [← hfg]
          dsimp only [toFinset]
          exact Finset.mem_image_of_mem _ hf
        dsimp only [toFinset] at hmem
        rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
        have hij : j = i := congrArg Prod.fst hj
        subst hij
        exact (congrArg Prod.snd hj).symm
      · have hf0 : f i = 0 := Finsupp.notMem_support_iff.mp hf
        by_cases hg : i ∈ g.support
        · have hmem : (i, g i) ∈ toFinset f := by
            rw [hfg]
            dsimp only [toFinset]
            exact Finset.mem_image_of_mem _ hg
          dsimp only [toFinset] at hmem
          rcases Finset.mem_image.mp hmem with ⟨j, hj_sup, hj⟩
          have hij : j = i := congrArg Prod.fst hj
          subst hij
          exact absurd hj_sup hf
        · have hg0 : g i = 0 := Finsupp.notMem_support_iff.mp hg
          rw [hf0, hg0]
    have hle1 : #(ι →₀ ℚ) ≤ #(Finset (ι × ℚ)) := Cardinal.mk_le_of_injective hinj
    have hinf_prod : Infinite (ι × ℚ) := inferInstance
    have hfinset : #(Finset (ι × ℚ)) = #(ι × ℚ) := Cardinal.mk_finset_of_infinite _
    have hprod : #(ι × ℚ) = #ι := by
      rw [Cardinal.mk_prod, Cardinal.mk_eq_aleph0 ℚ, Cardinal.lift_id, Cardinal.lift_id]
      have haleph : (ℵ₀ : Cardinal.{0}) ≤ #ι := le_of_lt (Cardinal.aleph0_lt_mk_iff.mpr hun)
      exact Cardinal.mul_eq_left haleph haleph Cardinal.aleph0_ne_zero
    exact hle1.trans (hfinset.trans hprod).le
  exact le_antisymm hle_ι hle_V

end OMA.P_mo_230176

section
open scoped Cardinal

/-- Equivalence between symmetric addition-formula kernels on `ℝ` and rational vector-space additions on `ℝ`. -/
theorem OMA.solution : type_of% @OMA.S_mo_230176.main := by
  intro U
  constructor
  · rintro ⟨f, hf⟩
    let e : OMA.P_mo_230176.FwdReal ≃ ℝ := f.symm
    let pack := OMA.P_mo_230176.fwdPack e
    let G : AddCommGroup ℝ := pack.1
    have hadd : ∀ x y : ℝ, G.add x y = U x y := fun x y => by
      change f (f.symm x + f.symm y) = U x y
      rw [hf, f.apply_symm_apply, f.apply_symm_apply]
    let M : @Module ℚ ℝ (inferInstance : Semiring ℚ) G.toAddCommMonoid := pack.2
    exact ⟨G, hadd, ⟨M⟩⟩
  · rintro ⟨G, hadd, ⟨M⟩⟩
    let _ : AddCommGroup (OMA.P_mo_230176.RealWith G) := OMA.P_mo_230176.instAddCommGroupRealWith G
    let _ : Module ℚ (OMA.P_mo_230176.RealWith G) := M
    have _ : Uncountable (OMA.P_mo_230176.RealWith G) :=
      show Uncountable ℝ from inferInstance
    have _ : Uncountable OMA.P_mo_230176.StdReal :=
      show Uncountable ℝ from inferInstance
    let b1 := Module.Free.chooseBasis ℚ OMA.P_mo_230176.StdReal
    let b2 := Module.Free.chooseBasis ℚ (OMA.P_mo_230176.RealWith G)
    have hcard : #(Module.Free.ChooseBasisIndex ℚ OMA.P_mo_230176.StdReal) =
        #(Module.Free.ChooseBasisIndex ℚ (OMA.P_mo_230176.RealWith G)) := by
      have h1 := OMA.P_mo_230176.basis_card_eq b1
      have h2 := OMA.P_mo_230176.basis_card_eq b2
      have hr : #(OMA.P_mo_230176.StdReal) = #(OMA.P_mo_230176.RealWith G) := rfl
      exact h1.trans (hr.trans h2.symm)
    obtain ⟨eIdx⟩ := Cardinal.eq.mp hcard
    let eLin : OMA.P_mo_230176.StdReal ≃ₗ[ℚ] OMA.P_mo_230176.RealWith G := b1.equiv b2 eIdx
    let f : ℝ ≃ ℝ := eLin.toEquiv
    refine ⟨f, fun x y => ?_⟩
    have hm : eLin ((x : OMA.P_mo_230176.StdReal) + y) = eLin x + eLin y := eLin.map_add x y
    change f (x + y) = U (f x) (f y)
    have hm' : f (x + y) = G.add (f x) (f y) := hm
    rw [hm', hadd]
end
