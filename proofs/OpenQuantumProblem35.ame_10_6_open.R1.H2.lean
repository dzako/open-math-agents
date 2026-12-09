import OMAReductions.R_OpenQuantumProblem35_ame_10_6_open_R1
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

-- Credit: @longvvy

/-!
# Proof of `OpenQuantumProblem35.ame_10_6_open.R1.H2`

Proves the general even-party perfect-tensor cut-reduction and normalization theorem
(Goyeneche et al. 2015, Prop. 1; Helwig et al. 2012): for all `k ≥ 1`, `d ≥ 2`, and every
`(2k)`-qudit state `ψ` whose canonical cut matrix `A_S` satisfies `A_S * A_Sᴴ = maximallyMixed k d`
for every `k`-element subset `S ⊆ Fin (2k)` containing `0`, the state `ψ` is normalized and
`IsAME ψ` holds across all `(2k)!` party permutations.
-/

namespace OMA.Proof_OpenQuantumProblem35_ame_10_6_open_R1_H2

open scoped BigOperators
open OpenQuantumProblem35

private noncomputable def cutMatrix {k d : ℕ} (ψ : StateVector (2 * k) d)
    (S : Finset (Fin (2 * k))) (hS : S.card = k) (hSc : Sᶜ.card = k) :
    Matrix (Config k d) (Config k d) ℂ :=
  fun x z =>
    ψ (fun t =>
      if ht : t ∈ S then
        x ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
      else
        z ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩))

private lemma orderIsoOfFin_symm_eq_of_eq {n k : ℕ} {A B : Finset (Fin n)}
    (hAB : A = B) (hA : A.card = k) (hB : B.card = k)
    (t : Fin n) (htA : t ∈ A) (htB : t ∈ B) :
    (A.orderIsoOfFin hA).symm ⟨t, htA⟩ = (B.orderIsoOfFin hB).symm ⟨t, htB⟩ := by
  subst hAB
  rfl

private lemma cutMatrix_eq_transpose_compl {k d : ℕ} (ψ : StateVector (2 * k) d)
    (S : Finset (Fin (2 * k))) (hS : S.card = k) (hSc : Sᶜ.card = k) (hScc : Sᶜᶜ.card = k) :
    cutMatrix ψ S hS hSc = (cutMatrix ψ Sᶜ hSc hScc).transpose := by
  ext x z
  dsimp [cutMatrix, Matrix.transpose_apply]
  apply congrArg (fun c : Config (2 * k) d => ψ c)
  funext t
  by_cases ht : t ∈ S
  · have htnc : t ∉ Sᶜ := by simpa using ht
    rw [dif_pos ht, dif_neg htnc]
    congr 1
    exact orderIsoOfFin_symm_eq_of_eq (compl_compl S).symm hS hScc t ht (by simpa using htnc)
  · have htc : t ∈ Sᶜ := by simpa using ht
    rw [dif_neg ht, dif_pos htc]

private lemma transpose_mul_conjTranspose_of_mul_conjTranspose
    {α : Type*} [Fintype α] [DecidableEq α] {c : ℂ} (hc : c ≠ 0)
    (B : Matrix α α ℂ) (hB : B * B.conjTranspose = c • (1 : Matrix α α ℂ)) :
    B.transpose * B.transpose.conjTranspose = c • (1 : Matrix α α ℂ) := by
  have h1 : B * (c⁻¹ • B.conjTranspose) = 1 := by
    rw [Matrix.mul_smul, hB, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have h2 : (c⁻¹ • B.conjTranspose) * B = 1 := mul_eq_one_comm.mp h1
  have h3 : B.conjTranspose * B = c • (1 : Matrix α α ℂ) := by
    rw [Matrix.smul_mul] at h2
    calc
      B.conjTranspose * B = c • (c⁻¹ • (B.conjTranspose * B)) := by
        rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
      _ = c • (1 : Matrix α α ℂ) := by rw [h2]
  ext x y
  have hentry := congrArg (fun M : Matrix α α ℂ => M y x) h3
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at hentry ⊢
  calc
    ∑ z : α, B z x * star (B z y) = ∑ z : α, star (B z y) * B z x :=
      Finset.sum_congr rfl fun z _ => mul_comm _ _
    _ = c * if y = x then 1 else 0 := hentry
    _ = c * if x = y then 1 else 0 := by
      by_cases hxy : x = y
      · simp [hxy]
      · have hyx : y ≠ x := Ne.symm hxy
        simp [hxy, hyx]

private lemma card_compl_fin {k : ℕ} {S : Finset (Fin (2 * k))} (hS : S.card = k) :
    Sᶜ.card = k := by
  have hc := Finset.card_compl S
  simp only [Fintype.card_fin] at hc
  omega

private lemma card_config_ne_zero {k d : ℕ} (hd : 2 ≤ d) :
    (Fintype.card (Config k d) : ℂ) ≠ 0 := by
  have hd0 : d ≠ 0 := by omega
  have hnat : Fintype.card (Config k d) ≠ 0 := by
    simpa [card_config] using pow_ne_zero k hd0
  exact_mod_cast hnat

private lemma cutMatrix_mul_conjTranspose_all {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d)
    (ψ : StateVector (2 * k) d)
    (hcut : ∀ (S : Finset (Fin (2 * k))) (hS : S.card = k),
      (⟨0, by omega⟩ : Fin (2 * k)) ∈ S →
      cutMatrix ψ S hS (card_compl_fin hS) *
        (cutMatrix ψ S hS (card_compl_fin hS)).conjTranspose = maximallyMixed k d)
    (S : Finset (Fin (2 * k))) (hS : S.card = k) :
    cutMatrix ψ S hS (card_compl_fin hS) *
      (cutMatrix ψ S hS (card_compl_fin hS)).conjTranspose = maximallyMixed k d := by
  by_cases h0 : (⟨0, by omega⟩ : Fin (2 * k)) ∈ S
  · exact hcut S hS h0
  · have hSc : Sᶜ.card = k := card_compl_fin hS
    have h0c : (⟨0, by omega⟩ : Fin (2 * k)) ∈ Sᶜ := by simpa using h0
    have hB := hcut Sᶜ hSc h0c
    have hc : ((Fintype.card (Config k d) : ℂ)⁻¹) ≠ 0 := inv_ne_zero (card_config_ne_zero hd)
    rw [cutMatrix_eq_transpose_compl ψ S hS hSc (card_compl_fin hSc)]
    exact transpose_mul_conjTranspose_of_mul_conjTranspose hc _ hB

private noncomputable def splitConfigEquiv {k d : ℕ} (S : Finset (Fin (2 * k)))
    (hS : S.card = k) (hSc : Sᶜ.card = k) :
    Config k d × Config k d ≃ Config (2 * k) d where
  toFun p t :=
    if ht : t ∈ S then
      p.1 ((S.orderIsoOfFin hS).symm ⟨t, ht⟩)
    else
      p.2 ((Sᶜ.orderIsoOfFin hSc).symm ⟨t, by simpa using ht⟩)
  invFun c :=
    (fun i => c (S.orderIsoOfFin hS i), fun j => c (Sᶜ.orderIsoOfFin hSc j))
  left_inv p := by
    apply Prod.ext
    · funext i
      have hm : (S.orderIsoOfFin hS i : Fin (2 * k)) ∈ S := (S.orderIsoOfFin hS i).2
      dsimp only
      rw [dif_pos hm]
      exact congrArg p.1 ((S.orderIsoOfFin hS).symm_apply_apply i)
    · funext j
      have hmc : (Sᶜ.orderIsoOfFin hSc j : Fin (2 * k)) ∈ Sᶜ := (Sᶜ.orderIsoOfFin hSc j).2
      have hnm : (Sᶜ.orderIsoOfFin hSc j : Fin (2 * k)) ∉ S := Finset.mem_compl.mp hmc
      dsimp only
      rw [dif_neg hnm]
      exact congrArg p.2 ((Sᶜ.orderIsoOfFin hSc).symm_apply_apply j)
  right_inv c := by
    funext t
    by_cases ht : t ∈ S
    · dsimp only
      rw [dif_pos ht]
      exact congrArg c (congrArg Subtype.val ((S.orderIsoOfFin hS).apply_symm_apply ⟨t, ht⟩))
    · dsimp only
      rw [dif_neg ht]
      have htc : t ∈ Sᶜ := Finset.mem_compl.mpr ht
      exact congrArg c (congrArg Subtype.val ((Sᶜ.orderIsoOfFin hSc).apply_symm_apply ⟨t, htc⟩))

private lemma isNormalized_of_cutMatrix {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d)
    (ψ : StateVector (2 * k) d)
    (hcut : ∀ (S : Finset (Fin (2 * k))) (hS : S.card = k),
      (⟨0, by omega⟩ : Fin (2 * k)) ∈ S →
      cutMatrix ψ S hS (card_compl_fin hS) *
        (cutMatrix ψ S hS (card_compl_fin hS)).conjTranspose = maximallyMixed k d) :
    IsNormalized ψ := by
  let S₀ : Finset (Fin (2 * k)) := Finset.univ.filter (fun t : Fin (2 * k) => t.1 < k)
  have hS₀_eq : S₀ = Finset.univ.image (leftIndex (m := k) (n := 2 * k) (by omega)) := by
    ext t
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, leftIndex]
    constructor
    · intro ht
      exact ⟨⟨t.1, ht⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.2
  have hleft_inj : Function.Injective (leftIndex (m := k) (n := 2 * k) (by omega)) := by
    intro a b hab
    apply Fin.ext
    simpa [leftIndex] using congrArg Fin.val hab
  have hS₀ : S₀.card = k := by
    rw [hS₀_eq, Finset.card_image_of_injective _ hleft_inj]
    simp
  have h0 : (⟨0, by omega⟩ : Fin (2 * k)) ∈ S₀ := by
    simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hA := hcut S₀ hS₀ h0
  let e := splitConfigEquiv (d := d) S₀ hS₀ (card_compl_fin hS₀)
  have hsum_c : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = 1 := by
    have hnorm : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = ∑ c : Config (2 * k) d, ψ c * star (ψ c) := by
      rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      simpa [RCLike.star_def] using (RCLike.mul_conj (ψ c)).symm
    rw [hnorm]
    have hbij :
        ∑ c : Config (2 * k) d, ψ c * star (ψ c) =
          ∑ p : Config k d × Config k d, ψ (e p) * star (ψ (e p)) := by
      exact Fintype.sum_equiv e.symm _ _ fun c => by simp
    rw [hbij, Fintype.sum_prod_type]
    have htrace :
        (∑ x : Config k d, ∑ z : Config k d, ψ (e (x, z)) * star (ψ (e (x, z)))) =
          ∑ x : Config k d,
            (cutMatrix ψ S₀ hS₀ (card_compl_fin hS₀) *
              (cutMatrix ψ S₀ hS₀ (card_compl_fin hS₀)).conjTranspose) x x := by
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rfl
    rw [htrace, hA]
    simp only [maximallyMixed_apply, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ (card_config_ne_zero hd)
  have hnorm_sq : ‖ψ‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using hsum_c)
  exact (isNormalized_iff_norm_sq_eq_one ψ).2 hnorm_sq

private lemma hasMaximallyMixed_permute {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d)
    (ψ : StateVector (2 * k) d)
    (hcut : ∀ (S : Finset (Fin (2 * k))) (hS : S.card = k),
      (⟨0, by omega⟩ : Fin (2 * k)) ∈ S →
      cutMatrix ψ S hS (card_compl_fin hS) *
        (cutMatrix ψ S hS (card_compl_fin hS)).conjTranspose = maximallyMixed k d)
    (π : Equiv.Perm (Fin (2 * k))) :
    HasMaximallyMixedFirstReduction (n := 2 * k) (d := d)
      ((2 * k) / 2) (Nat.div_le_self (2 * k) 2) (permuteState π ψ) := by
  let m : ℕ := (2 * k) / 2
  have hm_eq : m = k := by omega
  have hm : m ≤ 2 * k := Nat.div_le_self (2 * k) 2
  let S : Finset (Fin (2 * k)) := Finset.univ.filter (fun t : Fin (2 * k) => (π t).1 < m)
  have hS_eq : S = Finset.univ.image (fun i : Fin m => π.symm (leftIndex hm i)) := by
    ext t
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ht
      refine ⟨⟨(π t).1, ht⟩, ?_⟩
      apply π.injective
      simp [leftIndex]
    · rintro ⟨i, rfl⟩
      simp [leftIndex, i.2]
  have hf_inj : Function.Injective (fun i : Fin m => π.symm (leftIndex hm i)) := by
    intro a b hab
    have h1 := π.symm.injective hab
    apply Fin.ext
    simpa [leftIndex] using congrArg Fin.val h1
  have hS : S.card = k := by
    rw [hS_eq, Finset.card_image_of_injective _ hf_inj]
    simp [hm_eq]
  have hSc : Sᶜ.card = k := card_compl_fin hS
  have hA := cutMatrix_mul_conjTranspose_all hk hd ψ hcut S hS
  have hmem_S_lt : ∀ {t : Fin (2 * k)}, t ∈ S → (π t).1 < m := fun ht =>
    (Finset.mem_filter.mp ht).2
  have hmem_Sc_ge : ∀ {t : Fin (2 * k)}, t ∈ Sᶜ → ¬ (π t).1 < m := by
    intro t ht
    have hnot : t ∉ S := Finset.mem_compl.mp ht
    intro hlt
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hlt⟩)
  let eL : Fin m ≃ Fin k :=
    { toFun := fun i => (S.orderIsoOfFin hS).symm ⟨π.symm (leftIndex hm i), by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [leftIndex, i.2]⟩⟩
      invFun := fun j => ⟨(π (S.orderIsoOfFin hS j)).1, hmem_S_lt (S.orderIsoOfFin hS j).2⟩
      left_inv := fun i => by
        apply Fin.ext
        simp [leftIndex]
      right_inv := fun j => by
        apply (S.orderIsoOfFin hS).injective
        apply Subtype.ext
        apply π.injective
        simp [leftIndex] }
  let eR : Fin (2 * k - m) ≃ Fin k :=
    { toFun := fun i => (Sᶜ.orderIsoOfFin hSc).symm ⟨π.symm (rightIndex hm i), by
        refine Finset.mem_compl.mpr ?_
        intro hmem
        have hlt := hmem_S_lt hmem
        simp only [Equiv.apply_symm_apply, rightIndex] at hlt
        omega⟩
      invFun := fun j => ⟨(π (Sᶜ.orderIsoOfFin hSc j)).1 - m, by
        have hnot := hmem_Sc_ge (Sᶜ.orderIsoOfFin hSc j).2
        have hlt : (π (Sᶜ.orderIsoOfFin hSc j)).1 < 2 * k := (π _).2
        omega⟩
      left_inv := fun i => by
        apply Fin.ext
        simp [rightIndex]
      right_inv := fun j => by
        apply (Sᶜ.orderIsoOfFin hSc).injective
        apply Subtype.ext
        apply π.injective
        have hnot := hmem_Sc_ge (Sᶜ.orderIsoOfFin hSc j).2
        apply Fin.ext
        simp only [OrderIso.apply_symm_apply, Equiv.apply_symm_apply, rightIndex]
        omega }
  have hval : ∀ (x : Config m d) (z : Config (2 * k - m) d),
      permuteState π ψ (combineFirst (n := 2 * k) (d := d) m hm x z) =
        cutMatrix ψ S hS hSc (fun j => x (eL.symm j)) (fun j => z (eR.symm j)) := by
    intro x z
    rw [permuteState_apply]
    dsimp only [cutMatrix]
    apply congrArg (fun c : Config (2 * k) d => ψ c)
    funext t
    by_cases ht : t ∈ S
    · have hlt : (π t).1 < m := hmem_S_lt ht
      rw [dif_pos ht]
      simp only [permuteConfig, combineFirst, dif_pos hlt, eL, Equiv.coe_fn_symm_mk]
      congr 1
      apply Fin.ext
      simp
    · have htc : t ∈ Sᶜ := Finset.mem_compl.mpr ht
      have hnot : ¬ (π t).1 < m := hmem_Sc_ge htc
      rw [dif_neg ht]
      simp only [permuteConfig, combineFirst, dif_neg hnot, eR, Equiv.coe_fn_symm_mk]
      congr 1
      apply Fin.ext
      simp
  let eZ : Config (2 * k - m) d ≃ Config k d :=
    { toFun := fun z j => z (eR.symm j)
      invFun := fun z' i => z' (eR i)
      left_inv := fun z => by funext i; simp
      right_inv := fun z' => by funext j; simp }
  rw [HasMaximallyMixedFirstReduction]
  refine Matrix.ext fun x y => ?_
  change reducedDensityFirst (n := 2 * k) (d := d) m hm (permuteState π ψ) x y =
    maximallyMixed m d x y
  dsimp only [reducedDensityFirst]
  simp_rw [hval]
  have hreindex :
      (∑ z : Config (2 * k - m) d,
          cutMatrix ψ S hS hSc (fun j => x (eL.symm j)) (fun j => z (eR.symm j)) *
            star (cutMatrix ψ S hS hSc (fun j => y (eL.symm j)) (fun j => z (eR.symm j)))) =
        ∑ z' : Config k d,
          cutMatrix ψ S hS hSc (fun j => x (eL.symm j)) z' *
            star (cutMatrix ψ S hS hSc (fun j => y (eL.symm j)) z') := by
    exact Fintype.sum_equiv eZ _ _ fun z => rfl
  rw [hreindex]
  have hmul :
      (∑ z' : Config k d,
          cutMatrix ψ S hS hSc (fun j => x (eL.symm j)) z' *
            star (cutMatrix ψ S hS hSc (fun j => y (eL.symm j)) z')) =
        (cutMatrix ψ S hS hSc * (cutMatrix ψ S hS hSc).conjTranspose)
          (fun j => x (eL.symm j)) (fun j => y (eL.symm j)) := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hmul, hA, maximallyMixed_apply, maximallyMixed_apply]
  have hiff : (fun j => x (eL.symm j)) = (fun j => y (eL.symm j)) ↔ x = y := by
    constructor
    · intro h
      funext i
      have hi := congrFun h (eL i)
      simpa using hi
    · intro h
      rw [h]
  simp [hiff, hm_eq]

end OMA.Proof_OpenQuantumProblem35_ame_10_6_open_R1_H2

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_10_6_open_R1.H2 := by
  intro k d hk hd ψ hcut
  exact ⟨OMA.Proof_OpenQuantumProblem35_ame_10_6_open_R1_H2.isNormalized_of_cutMatrix hk hd ψ hcut,
    fun π => OMA.Proof_OpenQuantumProblem35_ame_10_6_open_R1_H2.hasMaximallyMixed_permute hk hd ψ hcut π⟩
