import OMAStatements.S_mo_415003
import Mathlib.Tactic

namespace OMA.P_mo_415003

open OMA.S_mo_415003 Classical

private lemma signed_ext {n : ℕ} {g h : Signed n}
    (hp : g.perm = h.perm) (hs : g.sign = h.sign) : g = h := by
  cases g; cases h; subst hp; subst hs; rfl

private lemma perm_mul_symm {n : ℕ} (p q : Equiv.Perm (Fin n)) (i : Fin n) :
    (p * q).symm i = q.symm (p.symm i) := by
  rw [Equiv.symm_apply_eq, Equiv.Perm.mul_apply]
  simp

private def signedOne (n : ℕ) : Signed n := ⟨1, fun _ => 1⟩

private def signedMul {n : ℕ} (g h : Signed n) : Signed n :=
  ⟨g.perm * h.perm, fun i => g.sign i * h.sign (g.perm.symm i)⟩

private def signedInv {n : ℕ} (g : Signed n) : Signed n :=
  ⟨g.perm.symm, fun i => (g.sign (g.perm i))⁻¹⟩

private lemma signedMul_assoc {n : ℕ} (g h k : Signed n) :
    signedMul (signedMul g h) k = signedMul g (signedMul h k) := by
  apply signed_ext
  · exact mul_assoc g.perm h.perm k.perm
  · funext i
    dsimp only [signedMul]
    rw [perm_mul_symm, mul_assoc]

private lemma signedOne_mul {n : ℕ} (g : Signed n) :
    signedMul (signedOne n) g = g := by
  apply signed_ext
  · exact one_mul g.perm
  · funext i
    dsimp only [signedMul, signedOne]
    rw [show (1 : Equiv.Perm (Fin n)).symm i = i from rfl, one_mul]

private lemma signedMul_one {n : ℕ} (g : Signed n) :
    signedMul g (signedOne n) = g := by
  apply signed_ext
  · exact mul_one g.perm
  · funext i
    dsimp only [signedMul, signedOne]
    exact mul_one _

private lemma signedInv_mul_cancel {n : ℕ} (g : Signed n) :
    signedMul (signedInv g) g = signedOne n := by
  apply signed_ext
  · exact inv_mul_cancel g.perm
  · funext i
    dsimp only [signedMul, signedInv, signedOne]
    rw [Equiv.symm_symm, inv_mul_cancel]

private instance {n : ℕ} : Group (Signed n) where
  one := signedOne n
  mul := signedMul
  inv := signedInv
  mul_assoc := signedMul_assoc
  one_mul := signedOne_mul
  mul_one := signedMul_one
  inv_mul_cancel := signedInv_mul_cancel

private lemma card_units_int : Fintype.card ℤˣ = 2 := by
  have e : ℤˣ ≃ Bool :=
    { toFun := fun u => decide (u = 1)
      invFun := fun b => if b then 1 else -1
      left_inv := fun u => by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
      right_inv := fun b => by cases b <;> decide }
  rw [Fintype.card_congr e, Fintype.card_bool]

private lemma card_signed (n : ℕ) : Fintype.card (Signed n) = 2 ^ n * n.factorial := by
  rw [Fintype.card_congr (signedEquiv n), Fintype.card_prod, Fintype.card_perm,
    Fintype.card_fun, Fintype.card_fin, card_units_int, mul_comm]

private lemma col_one {z n} (v : Row z n) : col (1 : Signed n) v = v := by
  funext i
  change (1 : ℤˣ) • v ((1 : Equiv.Perm (Fin n)).symm i) = v i
  rw [show (1 : Equiv.Perm (Fin n)).symm i = i from rfl, one_smul]

private lemma col_mul {z n} (g h : Signed n) (v : Row z n) :
    col (g * h) v = col g (col h v) := by
  funext i
  change (g.sign i * h.sign (g.perm.symm i)) • v ((g.perm * h.perm).symm i) =
    g.sign i • (h.sign (g.perm.symm i) • v (h.perm.symm (g.perm.symm i)))
  rw [perm_mul_symm, mul_smul]

private lemma col_smul {z n} (g : Signed n) (u : ℤˣ) (v : Row z n) :
    col g (u • v) = u • col g v := by
  funext i
  change g.sign i • (u • v (g.perm.symm i)) = u • (g.sign i • v (g.perm.symm i))
  rw [← mul_smul, ← mul_smul, mul_comm]

private lemma transform_mul {z n} (r₁ r₂ c₁ c₂ : Signed n) (A : Square z n) :
    transform (r₁ * r₂) (c₁ * c₂) A = transform r₁ c₁ (transform r₂ c₂ A) := by
  ext i j
  change (((r₁.sign i * r₂.sign (r₁.perm.symm i)) •
      col (c₁ * c₂) (A ((r₁.perm * r₂.perm).symm i))) j).val =
    ((r₁.sign i • col c₁ (r₂.sign (r₁.perm.symm i) •
      col c₂ (A (r₂.perm.symm (r₁.perm.symm i))))) j).val
  rw [perm_mul_symm, col_mul, col_smul, mul_smul]

private lemma colDirection_one {z n} : colDirection (z := z) (1 : Signed n) = id := by
  funext d
  refine Quotient.inductionOn d fun v => ?_
  change Quotient.mk _ (col 1 v) = Quotient.mk _ v
  rw [col_one]

private lemma colDirection_mul {z n} (g h : Signed n) :
    colDirection (z := z) (g * h) = colDirection g ∘ colDirection h := by
  funext d
  refine Quotient.inductionOn d fun v => ?_
  change Quotient.mk _ (col (g * h) v) = Quotient.mk _ (col g (col h v))
  rw [col_mul]

private lemma direction_col {z n} (g : Signed n) (v : Row z n) :
    direction (col g v) = colDirection g (direction v) :=
  rfl

private def rowTransform {n : ℕ} (r : Signed n) (M : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (r.sign i : ℤ) * M (r.perm.symm i) j

private lemma det_rowTransform_ne_zero {n : ℕ} (r : Signed n) (M : Matrix (Fin n) (Fin n) ℤ) :
    (rowTransform r M).det ≠ 0 ↔ M.det ≠ 0 := by
  have hfac : rowTransform r M =
      Matrix.diagonal (fun i => (r.sign i : ℤ)) * (M.submatrix r.perm.symm id) := by
    ext i j
    simp [rowTransform, Matrix.diagonal_mul]
  rw [hfac, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_permute]
  have hprod : (∏ i : Fin n, (r.sign i : ℤ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Units.ne_zero (r.sign i)
  simp [mul_eq_zero, hprod]

private lemma intMatrix_transform_eq {z n} (r c : Signed n) (A : Square z n) :
    intMatrix (transform r c A) =
      Matrix.transpose (rowTransform c (Matrix.transpose (rowTransform r (intMatrix A)))) := by
  ext i j
  simp only [intMatrix, transform, rowTransform, Matrix.transpose_apply,
    Matrix.map_apply, Matrix.of_apply]
  change (r.sign i : ℤ) * ((c.sign j : ℤ) * (A (r.perm.symm i) (c.perm.symm j)).val) =
    (c.sign j : ℤ) * ((r.sign i : ℤ) * (A (r.perm.symm i) (c.perm.symm j)).val)
  ring

private lemma det_transform_ne_zero {z n} (r c : Signed n) (A : Square z n) :
    (intMatrix (transform r c A)).det ≠ 0 ↔ (intMatrix A).det ≠ 0 := by
  rw [intMatrix_transform_eq, Matrix.det_transpose, det_rowTransform_ne_zero,
    Matrix.det_transpose, det_rowTransform_ne_zero]

private lemma direction_inj_of_det_ne_zero {z n} {A : Square z n}
    (hdet : (intMatrix A).det ≠ 0) :
    Function.Injective (fun i => direction (A i)) := by
  intro i j hij
  by_contra hne
  obtain ⟨u, hu⟩ : ∃ u : ℤˣ, u • A j = A i := Quotient.eq.mp hij
  let r : Signed n := ⟨1, fun k => if k = i then u⁻¹ else 1⟩
  let N := rowTransform r (intMatrix A)
  have hN_det : N.det ≠ 0 := (det_rowTransform_ne_zero r (intMatrix A)).mpr hdet
  have hN_swap : N.submatrix (Equiv.swap i j) id = N := by
    ext a b
    change (r.sign (Equiv.swap i j a) : ℤ) * (A (r.perm.symm (Equiv.swap i j a)) b).val =
      (r.sign a : ℤ) * (A (r.perm.symm a) b).val
    have hperm : ∀ x : Fin n, r.perm.symm x = x := fun _ => rfl
    rw [hperm, hperm]
    have hrow : (u : ℤ) * (A j b).val = (A i b).val :=
      congrArg (fun v : Row z n => (v b).val) hu
    have hu1 : ((u⁻¹ : ℤˣ) : ℤ) * (u : ℤ) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    by_cases hai : a = i
    · rw [hai, Equiv.swap_apply_left]
      dsimp only [r]
      rw [if_neg (Ne.symm hne), if_pos rfl, Units.val_one, one_mul, ← hrow, ← mul_assoc, hu1, one_mul]
    · by_cases haj : a = j
      · rw [haj, Equiv.swap_apply_right]
        dsimp only [r]
        rw [if_pos rfl, if_neg (Ne.symm hne), Units.val_one, one_mul, ← hrow, ← mul_assoc, hu1, one_mul]
      · rw [Equiv.swap_apply_of_ne_of_ne hai haj]
  have hswap := Matrix.det_permute (Equiv.swap i j) N
  rw [hN_swap, Equiv.Perm.sign_swap hne] at hswap
  have hz : N.det = 0 := by
    have : N.det = -N.det := by simpa using hswap
    omega
  exact hN_det hz

private lemma equiv_rows_of_same_basis {z n} {A B : Square z n}
    (hA : (intMatrix A).det ≠ 0) (hB : (intMatrix B).det ≠ 0)
    (hsame : Finset.univ.image (fun i => direction (A i)) =
      Finset.univ.image (fun i => direction (B i))) :
    ∃ r : Signed n, transform r 1 A = B := by
  have hAinj := direction_inj_of_det_ne_zero hA
  have hBinj := direction_inj_of_det_ne_zero hB
  let s := Finset.univ.image (fun i => direction (A i))
  have hmemB : ∀ i : Fin n, direction (B i) ∈ s := fun i => by
    change direction (B i) ∈ Finset.univ.image (fun k => direction (A k))
    rw [hsame]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hmemB_surj : ∀ d ∈ s, ∃ i : Fin n, direction (B i) = d := fun d hd => by
    change d ∈ Finset.univ.image (fun k => direction (A k)) at hd
    rw [hsame] at hd
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hd
    exact ⟨i, hi⟩
  let eA : Fin n ≃ s :=
    Equiv.ofBijective (fun i => ⟨direction (A i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      ⟨fun i j h => hAinj (congrArg Subtype.val h), fun ⟨d, hd⟩ => by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hd
        exact ⟨i, Subtype.ext hi⟩⟩
  let eB : Fin n ≃ s :=
    Equiv.ofBijective (fun i => ⟨direction (B i), hmemB i⟩)
      ⟨fun i j h => hBinj (congrArg Subtype.val h), fun ⟨d, hd⟩ => by
        obtain ⟨i, hi⟩ := hmemB_surj d hd
        exact ⟨i, Subtype.ext hi⟩⟩
  let σ : Equiv.Perm (Fin n) := eA.trans eB.symm
  have hdir : ∀ i : Fin n, direction (B i) = direction (A (σ.symm i)) := by
    intro i
    have h := eA.apply_symm_apply (eB i)
    have hσ : σ.symm i = eA.symm (eB i) := rfl
    rw [hσ]
    dsimp only [eA, eB] at h
    exact (congrArg Subtype.val h).symm
  choose u hu using fun i : Fin n => Quotient.eq.mp (hdir i)
  have hu' : ∀ i : Fin n, u i • A (σ.symm i) = B i := fun i => hu i
  refine ⟨⟨σ, u⟩, ?_⟩
  ext i j
  change ((u i • col (1 : Signed n) (A (σ.symm i))) j).val = (B i j).val
  rw [col_one, hu' i]

private lemma basis_of_valid {z n} (A : Valid z n) :
    basisTest (Finset.univ.image (fun i => direction (A.val i))) := by
  let s := Finset.univ.image (fun i => direction (A.val i))
  have hcard : s.card = n := by
    rw [Finset.card_image_of_injective _ (direction_inj_of_det_ne_zero A.prop), Finset.card_fin]
  refine ⟨hcard, ?_⟩
  let R := representativeMatrix s hcard
  have hdir : ∀ i : Fin n, direction (R i) = ((s.equivFinOfCardEq hcard).symm i).val :=
    fun i => Quotient.out_eq _
  have hAinj := direction_inj_of_det_ne_zero A.prop
  let eA : Fin n ≃ s :=
    Equiv.ofBijective (fun i => ⟨direction (A.val i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      ⟨fun i j h => hAinj (congrArg Subtype.val h), fun ⟨d, hd⟩ => by
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hd
        exact ⟨i, Subtype.ext hi⟩⟩
  let σ : Equiv.Perm (Fin n) := eA.trans (s.equivFinOfCardEq hcard)
  have hmatch : ∀ i : Fin n, direction (R i) = direction (A.val (σ.symm i)) := by
    intro i
    have hσ : σ.symm i = eA.symm ((s.equivFinOfCardEq hcard).symm i) := rfl
    rw [hσ, hdir i]
    have h := eA.apply_symm_apply ((s.equivFinOfCardEq hcard).symm i)
    dsimp only [eA] at h
    exact (congrArg Subtype.val h).symm
  choose u hu using fun i : Fin n => Quotient.eq.mp (hmatch i)
  have hu' : ∀ i : Fin n, u i • A.val (σ.symm i) = R i := fun i => hu i
  have hReq : R = transform ⟨σ, u⟩ 1 A.val := by
    ext i j
    change (R i j).val = ((u i • col (1 : Signed n) (A.val (σ.symm i))) j).val
    rw [col_one, hu' i]
  change (intMatrix R).det ≠ 0
  rw [hReq]
  exact (det_transform_ne_zero ⟨σ, u⟩ 1 A.val).mpr A.prop

private lemma representativeMatrix_basis {z n} {s : Finset (Direction z n)}
    (h : s.card = n) :
    Finset.univ.image (fun i => direction (representativeMatrix s h i)) = s := by
  ext d
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    unfold direction
    change Quotient.mk _ (((s.equivFinOfCardEq h).symm i).val.out) ∈ s
    rw [Quotient.out_eq]
    exact ((s.equivFinOfCardEq h).symm i).prop
  · intro hd
    refine ⟨(s.equivFinOfCardEq h) ⟨d, hd⟩, ?_⟩
    unfold direction
    change Quotient.mk _ (((s.equivFinOfCardEq h).symm ((s.equivFinOfCardEq h) ⟨d, hd⟩)).val.out) = d
    rw [(s.equivFinOfCardEq h).symm_apply_apply, Quotient.out_eq]

private lemma basisTest_image {z n} (g : Signed n) {s : Finset (Direction z n)}
    (hs : basisTest s) : basisTest (s.image (colDirection g)) := by
  obtain ⟨hcard, hdet⟩ := hs
  let A : Valid z n := ⟨representativeMatrix s hcard, hdet⟩
  let A' : Valid z n := ⟨transform 1 g A.val, (det_transform_ne_zero 1 g A.val).mpr A.prop⟩
  have himg : Finset.univ.image (fun i => direction (A'.val i)) = s.image (colDirection g) := by
    have hrow : ∀ i : Fin n, direction (A'.val i) = colDirection g (direction (A.val i)) := by
      intro i
      change direction ((1 : ℤˣ) • col g (A.val ((1 : Equiv.Perm (Fin n)).symm i))) =
        colDirection g (direction (A.val i))
      rw [show (1 : Equiv.Perm (Fin n)).symm i = i from rfl, one_smul, direction_col]
    calc Finset.univ.image (fun i => direction (A'.val i))
        = Finset.univ.image (fun i => colDirection g (direction (A.val i))) := by
            congr 1; funext i; exact hrow i
      _ = (Finset.univ.image (fun i => direction (A.val i))).image (colDirection g) := by
            rw [Finset.image_image]; rfl
      _ = s.image (colDirection g) := by
            rw [representativeMatrix_basis hcard]
  rw [← himg]
  exact basis_of_valid A'

private abbrev BasisSet (z : Bool) (n : ℕ) :=
  {s : Finset (Direction z n) // basisTest s}

private noncomputable instance {z n} : Fintype (Direction z n) :=
  letI : Finite (Direction z n) :=
    Finite.of_surjective (Quotient.mk (MulAction.orbitRel ℤˣ (Row z n))) Quotient.mk_surjective
  Fintype.ofFinite _

private noncomputable instance {z n} : Fintype (BasisSet z n) :=
  Fintype.ofFinite _

private noncomputable instance {z n} : MulAction (Signed n) (BasisSet z n) where
  smul g s := ⟨s.val.image (colDirection g), basisTest_image g s.prop⟩
  one_smul s := by
    apply Subtype.ext
    change s.val.image (colDirection (1 : Signed n)) = s.val
    rw [colDirection_one, Finset.image_id]
  mul_smul g h s := by
    apply Subtype.ext
    change s.val.image (colDirection (g * h)) = (s.val.image (colDirection h)).image (colDirection g)
    rw [colDirection_mul, ← Finset.image_image]

private noncomputable def toBasis {z n} (A : Valid z n) : BasisSet z n :=
  ⟨Finset.univ.image (fun i => direction (A.val i)), basis_of_valid A⟩

private lemma toBasis_transform {z n} (r c : Signed n) (A : Valid z n) :
    toBasis ⟨transform r c A.val, (det_transform_ne_zero r c A.val).mpr A.prop⟩ =
      c • toBasis A := by
  apply Subtype.ext
  ext d
  dsimp only [toBasis, HSMul.hSMul, SMul.smul]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨direction (A.val (r.perm.symm i)), ⟨r.perm.symm i, rfl⟩, ?_⟩
    change colDirection c (direction (A.val (r.perm.symm i))) =
      direction (r.sign i • col c (A.val (r.perm.symm i)))
    rw [← direction_col]
    refine Quotient.sound ⟨(r.sign i)⁻¹, ?_⟩
    change (r.sign i)⁻¹ • (r.sign i • col c (A.val (r.perm.symm i))) =
      col c (A.val (r.perm.symm i))
    rw [inv_smul_smul]
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    refine ⟨r.perm i, ?_⟩
    change direction (r.sign (r.perm i) • col c (A.val (r.perm.symm (r.perm i)))) =
      colDirection c (direction (A.val i))
    rw [r.perm.symm_apply_apply, ← direction_col]
    exact Quotient.sound ⟨r.sign (r.perm i), rfl⟩

private noncomputable def toValid {z n} (s : BasisSet z n) : Valid z n :=
  ⟨representativeMatrix s.val s.prop.choose, s.prop.choose_spec⟩

private lemma toBasis_toValid {z n} (s : BasisSet z n) :
    toBasis (toValid s) = s := by
  apply Subtype.ext
  exact representativeMatrix_basis s.prop.choose

private noncomputable def classesEquiv (z : Bool) (n : ℕ) :
    Classes z n ≃ MulAction.orbitRel.Quotient (Signed n) (BasisSet z n) where
  toFun := Quot.lift (fun A => Quotient.mk'' (toBasis A)) (by
    rintro A B ⟨r, c, hAB⟩
    apply Quotient.sound
    refine ⟨c⁻¹, ?_⟩
    have hB : toBasis B = c • toBasis A := by
      have h1 := toBasis_transform r c A
      convert h1 using 2
      exact Subtype.ext hAB.symm
    change c⁻¹ • toBasis B = toBasis A
    rw [hB, inv_smul_smul])
  invFun := Quotient.lift (fun s => Quot.mk _ (toValid s)) (by
    intro s₁ s₂ hs
    obtain ⟨g, hg⟩ : ∃ g : Signed n, g • s₂ = s₁ := hs
    have hg' : g⁻¹ • s₁ = s₂ := by
      rw [← hg, inv_smul_smul]
    apply Quot.sound
    let A₁g : Valid z n := ⟨transform 1 g⁻¹ (toValid s₁).val,
      (det_transform_ne_zero 1 g⁻¹ (toValid s₁).val).mpr (toValid s₁).prop⟩
    have hB : Finset.univ.image (fun i => direction (A₁g.val i)) =
        Finset.univ.image (fun i => direction ((toValid s₂).val i)) := by
      have h1 : toBasis A₁g = g⁻¹ • toBasis (toValid s₁) := toBasis_transform 1 g⁻¹ (toValid s₁)
      rw [toBasis_toValid s₁, hg', ← toBasis_toValid s₂] at h1
      exact congrArg Subtype.val h1
    obtain ⟨r, hr⟩ := equiv_rows_of_same_basis A₁g.prop (toValid s₂).prop hB
    refine ⟨r, g⁻¹, ?_⟩
    calc transform r g⁻¹ (toValid s₁).val
        = transform (r * 1) (1 * g⁻¹) (toValid s₁).val := by simp
      _ = transform r 1 A₁g.val := transform_mul r 1 1 g⁻¹ (toValid s₁).val
      _ = (toValid s₂).val := hr)
  left_inv q := by
    refine Quot.inductionOn q fun A => ?_
    apply Quot.sound
    have hB : Finset.univ.image (fun i => direction ((toValid (toBasis A)).val i)) =
        Finset.univ.image (fun i => direction (A.val i)) :=
      congrArg Subtype.val (toBasis_toValid (toBasis A))
    obtain ⟨r, hr⟩ := equiv_rows_of_same_basis (toValid (toBasis A)).prop A.prop hB
    exact ⟨r, 1, hr⟩
  right_inv q := by
    refine Quotient.inductionOn q fun s => ?_
    change Quotient.mk'' (toBasis (toValid s)) = Quotient.mk'' s
    rw [toBasis_toValid]

end OMA.P_mo_415003

open OMA.S_mo_415003 OMA.P_mo_415003 in
theorem OMA.solution : type_of% @OMA.S_mo_415003.main := by
  intro n z
  classical
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Signed n) (BasisSet z n)
  have hcard_cls : Nat.card (Classes z n) =
      Fintype.card (MulAction.orbitRel.Quotient (Signed n) (BasisSet z n)) := by
    rw [Nat.card_congr (classesEquiv z n), Nat.card_eq_fintype_card]
  have hcard_fix : ∀ g : Signed n,
      Fintype.card (MulAction.fixedBy (BasisSet z n) g) = fixedBasisCount z g := by
    intro g
    have e : MulAction.fixedBy (BasisSet z n) g ≃
        {s : Finset (Direction z n) // basisTest s ∧ s.image (colDirection g) = s} :=
      { toFun := fun ⟨⟨s, hs⟩, hg⟩ =>
          ⟨s, hs, show s.image (colDirection g) = s from congrArg Subtype.val hg⟩
        invFun := fun ⟨s, hs, hfix⟩ =>
          ⟨⟨s, hs⟩, Subtype.ext (show s.image (colDirection g) = s from hfix)⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← Nat.card_eq_fintype_card, Nat.card_congr e]
    rfl
  rw [hcard_cls]
  simp_rw [← hcard_fix]
  rw [hburn, card_signed n]
  have hpos : 0 < 2 ^ n * n.factorial := Nat.mul_pos (pow_pos (by norm_num) n) (Nat.factorial_pos n)
  exact (Nat.mul_div_cancel _ hpos).symm
