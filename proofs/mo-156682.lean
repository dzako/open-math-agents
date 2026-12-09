import OMAStatements.S_mo_156682
import Mathlib

open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups commutatorElement

namespace OMA.Aux156682

variable {F : Type*} [Field F] {ι : Type*} [DecidableEq ι] [Fintype ι]

lemma comm_tv {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a : F) :
    ⁅(transvection hij a : SpecialLinearGroup ι F), transvection hjk (1 : F)⁆ =
      transvection hik a := by
  rw [commutatorElement_def, transvection_inv, transvection_inv]
  exact Subtype.ext <| by
    simp [transvection_coe, mul_add, add_mul, single_mul_single_same,
      single_mul_single_of_ne _ _ _ _ hij.symm,
      single_mul_single_of_ne _ _ _ _ hjk.symm, single_mul_single_of_ne _ _ _ _ hik.symm,
      single_mul_single_of_ne _ _ _ _ hjk, single_mul_single_of_ne _ _ _ _ hij,
      single_mul_single_of_ne _ _ _ _ hik, add_assoc]
    simp only [← single_neg]
    abel

lemma w_coe {i j : ι} (hij : i ≠ j) (a : F) (ha : a ≠ 0) :
    ((transvection hij a * transvection hij.symm (-a⁻¹) * transvection hij a :
      SpecialLinearGroup ι F) : Matrix ι ι F) =
      1 - single i i 1 - single j j 1 + single i j a + single j i (-a⁻¹) := by
  simp [transvection_coe, mul_add, add_mul, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ hij.symm, single_mul_single_of_ne _ _ _ _ hij, ha]
  simp only [← single_neg]
  abel

lemma w_mul_w {i j : ι} (hij : i ≠ j) (a : F) (ha : a ≠ 0) :
    (1 - single i i 1 - single j j 1 + single i j a + single j i (-a⁻¹) : Matrix ι ι F) *
      (1 - single i i 1 - single j j 1 + single i j (-1) + single j i (-(-1 : F)⁻¹)) =
      diagonal (fun k ↦ if k = i then a else if k = j then a⁻¹ else 1) := by
  simp [mul_add, add_mul, mul_sub, sub_mul, single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ hij.symm, single_mul_single_of_ne _ _ _ _ hij, ha]
  ext k l
  simp only [Matrix.sub_apply, Matrix.add_apply, single_apply, one_apply, diagonal_apply]
  by_cases h1 : k = l
  · subst h1
    by_cases h2 : k = i
    · subst h2; simp [hij, Ne.symm hij]
    · by_cases h3 : k = j
      · subst h3; simp [h2, Ne.symm h2]
      · simp [h2, h3, Ne.symm h2, Ne.symm h3]
  · simp only [h1, if_false]
    by_cases h2 : i = k <;> by_cases h3 : j = k <;> simp_all

lemma diag2n_eq {i j : ι} (hij : i ≠ j) (a : F) (ha : a ≠ 0) :
    diag2n hij a ha = (transvection hij a * transvection hij.symm (-a⁻¹) * transvection hij a) *
      (transvection hij (-1) * transvection hij.symm (-(-1 : F)⁻¹) * transvection hij (-1)) := by
  have H : ((transvection hij a * transvection hij.symm (-a⁻¹) * transvection hij a :
      SpecialLinearGroup ι F) : Matrix ι ι F) *
      ((transvection hij (-1) * transvection hij.symm (-(-1 : F)⁻¹) * transvection hij (-1) :
      SpecialLinearGroup ι F) : Matrix ι ι F) =
      ((diag2n hij a ha : SpecialLinearGroup ι F) : Matrix ι ι F) := by
    rw [w_coe hij a ha, w_coe hij (-1) (by simp), w_mul_w hij a ha, diag2n_coe]
  exact Subtype.ext H.symm

lemma mem_of_tv [Nontrivial ι] (H : Subgroup (SpecialLinearGroup ι F))
    (hT : ∀ (i j : ι) (hij : i ≠ j) (a : F), transvection hij a ∈ H)
    (M : SpecialLinearGroup ι F) : M ∈ H := by
  refine diagonal_transvection_induction' (· ∈ H) M (fun i j hij c hc => ?_) hT
    (fun A B hA hB => mul_mem hA hB)
  rw [diag2n_eq hij c hc]
  exact mul_mem (mul_mem (mul_mem (hT _ _ _ _) (hT _ _ _ _)) (hT _ _ _ _))
    (mul_mem (mul_mem (hT _ _ _ _) (hT _ _ _ _)) (hT _ _ _ _))

lemma tv_mem_comm (i k : Fin 5) (hik : i ≠ k) (a : F) :
    transvection hik a ∈ commutator (SpecialLinearGroup (Fin 5) F) := by
  obtain ⟨j, hji, hjk⟩ : ∃ j : Fin 5, j ≠ i ∧ j ≠ k := by
    revert i k; decide
  rw [← comm_tv (Ne.symm hji) hjk hik a]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

lemma SL5_perfect : commutator (SpecialLinearGroup (Fin 5) F) = ⊤ :=
  eq_top_iff.2 fun M _ => mem_of_tv _ (fun i k hik a => tv_mem_comm i k hik a) M

lemma PSL5_perfect : commutator (Matrix.ProjectiveSpecialLinearGroup (Fin 5) F) = ⊤ := by
  have : Group.IsPerfect (SpecialLinearGroup (Fin 5) F) := ⟨SL5_perfect⟩
  have : Group.IsPerfect (Matrix.ProjectiveSpecialLinearGroup (Fin 5) F) := inferInstance
  exact this.commutator_eq_top

open scoped LinearAlgebra.Projectivization

lemma iSup_lineStab5 :
    (⨆ p : ℙ F (Fin 5 → F), lineStab p.submodule) =
      (⊤ : Subgroup (SpecialLinearGroup (Fin 5) F)) := by
  refine eq_top_iff.2 fun M _ => mem_of_tv _ (fun i j hij a => ?_) M
  have hmem := SL2Gen.transvection_mem_lineStab (F := F) hij a
  rw [← Projectivization.submodule_mk (K := F) _ (Pi.single_ne_zero_iff.2 one_ne_zero)] at hmem
  exact Subgroup.mem_iSup_of_mem _ hmem

noncomputable abbrev PSL5Iwasawa : MulAction.IwasawaStructure
    (Matrix.ProjectiveSpecialLinearGroup (Fin 5) F) (ℙ F (Fin 5 → F)) where
  T := PSL.iwasawaT
  is_comm p := by
    have hSL : IsMulCommutative (lineStab (F := F) (ι := Fin 5) p.submodule) := by
      rw [← Projectivization.mk_rep p, Projectivization.submodule_mk]
      exact lineStab_isMulCommutative_of_span p.rep p.rep_nonzero
    exact Subgroup.map_isMulCommutative _ _
  is_conj g p := by
    obtain ⟨g_SL, rfl⟩ := QuotientGroup.mk_surjective g
    rw [Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk]
    change Subgroup.map _ _ = _
    rw [PSL.smul_submodule, Matrix.SpecialLinearGroup.lineStab_smul,
      PSL.iwasawaT_map_conj]
  is_generator := by
    have step1 : iSup (PSL.iwasawaT (F := F) (ι := Fin 5)) =
        Subgroup.map (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 5) F)))
          (⨆ p : ℙ F (Fin 5 → F), lineStab (F := F) (ι := Fin 5) p.submodule) := by
      rw [Subgroup.map_iSup]
    rw [step1, iSup_lineStab5]
    exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _)

theorem PSL5_simple : IsSimpleGroup (Matrix.ProjectiveSpecialLinearGroup (Fin 5) F) :=
  MulAction.IwasawaStructure.isSimpleGroup PSL5_perfect PSL5Iwasawa inferInstance


instance fact17 : Fact (Nat.Prime 17) := ⟨by norm_num⟩

def dv : Fin 5 → ZMod 17 := ![2, 4, 4, 8, 1]

lemma dv_det : (diagonal dv).det = 1 := by
  rw [det_diagonal]; decide

def D : Matrix.SpecialLinearGroup (Fin 5) (ZMod 17) := ⟨diagonal dv, dv_det⟩

lemma D_pow (k : ℕ) : ((D ^ k : Matrix.SpecialLinearGroup (Fin 5) (ZMod 17)) :
    Matrix (Fin 5) (Fin 5) (ZMod 17)) = diagonal (dv ^ k) :=
  diagonal_pow dv k

lemma r5 : ∀ r : ZMod 17, r ^ 5 = 1 → r = 1 := by decide

lemma center_trivial (z : Matrix.SpecialLinearGroup (Fin 5) (ZMod 17))
    (hz : z ∈ Subgroup.center (Matrix.SpecialLinearGroup (Fin 5) (ZMod 17))) : z = 1 := by
  obtain ⟨r, hr, hz⟩ := (Matrix.SpecialLinearGroup.mem_center_iff (n := Fin 5) (R := ZMod 17)
    (A := z)).1 hz
  have hr1 : r = 1 := r5 r (by simpa using hr)
  ext i j
  rw [← hz, hr1]
  show (scalar (Fin 5) (1 : ZMod 17)) i j = (1 : Matrix (Fin 5) (Fin 5) (ZMod 17)) i j
  simp

lemma dv8 : dv ^ 8 = 1 := by decide

lemma D8 : D ^ 8 = 1 := by
  apply Subtype.ext
  show ((D ^ 8 : Matrix.SpecialLinearGroup (Fin 5) (ZMod 17)) : Matrix (Fin 5) (Fin 5) (ZMod 17)) =
    (1 : Matrix (Fin 5) (Fin 5) (ZMod 17))
  rw [D_pow, dv8]; exact diagonal_one

lemma D4 : ¬ (QuotientGroup.mk D : Matrix.ProjectiveSpecialLinearGroup (Fin 5) (ZMod 17)) ^ 2 ^ 2
    = 1 := by
  intro h
  have h' : (QuotientGroup.mk (D ^ 4) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 5) (ZMod 17)) = 1 := h
  have h1 := center_trivial _ ((QuotientGroup.eq_one_iff _).mp h')
  have h2 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 5) (ZMod 17) =>
    (M : Matrix (Fin 5) (Fin 5) (ZMod 17)) 0 0) h1
  rw [D_pow] at h2
  have h3 : diagonal (dv ^ 4) 0 0 = (1 : Matrix (Fin 5) (Fin 5) (ZMod 17)) 0 0 := h2
  revert h3; decide

lemma ordD : orderOf (QuotientGroup.mk D :
    Matrix.ProjectiveSpecialLinearGroup (Fin 5) (ZMod 17)) = 8 := by
  have h8 : (QuotientGroup.mk D : Matrix.ProjectiveSpecialLinearGroup (Fin 5) (ZMod 17)) ^ 2 ^ (2 + 1)
      = 1 := by
    have : (QuotientGroup.mk (D ^ 8) :
        Matrix.ProjectiveSpecialLinearGroup (Fin 5) (ZMod 17)) = 1 := by
      rw [D8]; rfl
    exact this
  have h := orderOf_eq_prime_pow (p := 2) (n := 2) D4 h8
  exact h.trans (by norm_num)

lemma h03 : (0 : Fin 5) ≠ 3 := by decide

def W : Matrix.SpecialLinearGroup (Fin 5) (ZMod 17) := transvection h03 (1 : ZMod 17) *
  transvection h03.symm (-(1 : ZMod 17)⁻¹) * transvection h03 1

lemma key_mat : (diagonal (dv ^ 2) * ((1 - single 0 0 1 - single 3 3 1 + single 0 3 1 +
    single 3 0 (-(1 : ZMod 17)⁻¹)) * diagonal (dv ^ 2)) : Matrix (Fin 5) (Fin 5) (ZMod 17)) =
    1 - single 0 0 1 - single 3 3 1 + single 0 3 1 + single 3 0 (-(1 : ZMod 17)⁻¹) := by
  simp only [inv_one]
  decide +kernel

lemma key : D ^ 2 * (W * D ^ 2) = W := by
  have hW : ((W : Matrix.SpecialLinearGroup (Fin 5) (ZMod 17)) : Matrix (Fin 5) (Fin 5) (ZMod 17)) =
      1 - single 0 0 1 - single 3 3 1 + single 0 3 1 + single 3 0 (-(1 : ZMod 17)⁻¹) :=
    w_coe h03 1 one_ne_zero
  have h1 : ((D ^ 2 : Matrix.SpecialLinearGroup (Fin 5) (ZMod 17)) : Matrix (Fin 5) (Fin 5) (ZMod 17)) *
      (((W : Matrix.SpecialLinearGroup (Fin 5) (ZMod 17)) : Matrix (Fin 5) (Fin 5) (ZMod 17)) *
      ((D ^ 2 : Matrix.SpecialLinearGroup (Fin 5) (ZMod 17)) : Matrix (Fin 5) (Fin 5) (ZMod 17))) =
      ((W : Matrix.SpecialLinearGroup (Fin 5) (ZMod 17)) : Matrix (Fin 5) (Fin 5) (ZMod 17)) := by
    rw [D_pow, hW]; exact key_mat
  exact Subtype.ext h1

lemma conj_sq : IsConj
    ((QuotientGroup.mk D : Matrix.ProjectiveSpecialLinearGroup (Fin 5) (ZMod 17)) ^ 2)
    ((QuotientGroup.mk D : Matrix.ProjectiveSpecialLinearGroup (Fin 5) (ZMod 17)) ^ 2)⁻¹ := by
  rw [isConj_iff]
  refine ⟨QuotientGroup.mk W, ?_⟩
  have e : W * D ^ 2 * W⁻¹ = (D ^ 2)⁻¹ := by
    rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq, key]
  exact congrArg (fun g : Matrix.SpecialLinearGroup (Fin 5) (ZMod 17) =>
    (QuotientGroup.mk g : Matrix.ProjectiveSpecialLinearGroup (Fin 5) (ZMod 17))) e

lemma trace_conj (g A : Matrix.SpecialLinearGroup (Fin 5) (ZMod 17)) :
    ((g * A * g⁻¹ : Matrix.SpecialLinearGroup (Fin 5) (ZMod 17)) : Matrix (Fin 5) (Fin 5) (ZMod 17)).trace =
    (A : Matrix (Fin 5) (Fin 5) (ZMod 17)).trace := by
  calc ((g * A * g⁻¹ : Matrix.SpecialLinearGroup (Fin 5) (ZMod 17)) :
        Matrix (Fin 5) (Fin 5) (ZMod 17)).trace
      = (((g * A : Matrix.SpecialLinearGroup (Fin 5) (ZMod 17)) : Matrix (Fin 5) (Fin 5) (ZMod 17)) *
          ((g⁻¹ : Matrix.SpecialLinearGroup (Fin 5) (ZMod 17)) : Matrix (Fin 5) (Fin 5) (ZMod 17))).trace :=
        rfl
    _ = (((g⁻¹ : Matrix.SpecialLinearGroup (Fin 5) (ZMod 17)) : Matrix (Fin 5) (Fin 5) (ZMod 17)) *
          ((g * A : Matrix.SpecialLinearGroup (Fin 5) (ZMod 17)) : Matrix (Fin 5) (Fin 5) (ZMod 17))).trace :=
        Matrix.trace_mul_comm _ _
    _ = ((g⁻¹ * (g * A) : Matrix.SpecialLinearGroup (Fin 5) (ZMod 17)) :
          Matrix (Fin 5) (Fin 5) (ZMod 17)).trace := rfl
    _ = (A : Matrix (Fin 5) (Fin 5) (ZMod 17)).trace :=
        congrArg (fun M : Matrix.SpecialLinearGroup (Fin 5) (ZMod 17) =>
          (M : Matrix (Fin 5) (Fin 5) (ZMod 17)).trace) (inv_mul_cancel_left g A)

lemma not_conj (k : ℕ) (hk : (diagonal (dv ^ k)).trace ≠ (diagonal dv).trace) :
    ¬ IsConj (QuotientGroup.mk D : Matrix.ProjectiveSpecialLinearGroup (Fin 5) (ZMod 17))
      ((QuotientGroup.mk D : Matrix.ProjectiveSpecialLinearGroup (Fin 5) (ZMod 17)) ^ k) := by
  rw [isConj_iff]
  rintro ⟨c, hc⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
  have hc' : (QuotientGroup.mk (g * D * g⁻¹) :
      Matrix.ProjectiveSpecialLinearGroup (Fin 5) (ZMod 17)) = QuotientGroup.mk (D ^ k) := hc
  have h1 := center_trivial _ (QuotientGroup.eq.mp hc')
  rw [inv_mul_eq_one] at h1
  apply hk
  have h3 := congrArg (fun M : Matrix.SpecialLinearGroup (Fin 5) (ZMod 17) =>
    (M : Matrix (Fin 5) (Fin 5) (ZMod 17)).trace) h1
  rw [trace_conj, D_pow] at h3
  exact h3.symm

end OMA.Aux156682

theorem OMA.solution : type_of% @OMA.S_mo_156682.main := by
  refine ⟨Matrix.ProjectiveSpecialLinearGroup (Fin 5) (ZMod 17), inferInstance, inferInstance,
    OMA.Aux156682.PSL5_simple, QuotientGroup.mk OMA.Aux156682.D, OMA.Aux156682.ordD,
    OMA.Aux156682.conj_sq, OMA.Aux156682.not_conj 3 (by decide),
    OMA.Aux156682.not_conj 5 (by decide), OMA.Aux156682.not_conj 7 (by decide)⟩
