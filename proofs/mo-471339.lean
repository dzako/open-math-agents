import OMAStatements.S_mo_471339
import Mathlib

/-!
Disproof of mo-471339 as formalized. The formal `IsQuasitriangular` keeps only the two
coproduct identities for `R` and omits `R Δ(a) R⁻¹ = Δᵒᵖ(a)`. In the group algebra of the
dihedral group of order 6 take `s` a reflection, `r` a rotation and
`R = (1 ⊗ 1 + s ⊗ 1 + 1 ⊗ s - s ⊗ s) / 2` (so `R² = 1` and both coproduct identities hold);
its Drinfeld element is `s`. Take the gauge twist `J = Δ(x) (x⁻¹ ⊗ x⁻¹)` with
`x = 1 + (1 + s) r (1 - s)`, `x⁻¹ = 2 - x`. The twisted Drinfeld element works out to
`x m x⁻¹` with `m = Σ c_g g⁻¹ s g` (`x = Σ c_g g`), and its image in the
two-dimensional representation differs from that of `s`.
-/

namespace OMA471339Aux

open HopfAlgebra Bialgebra TensorProduct Algebra.TensorProduct OMA.S_mo_471339

noncomputable section

abbrev G := DihedralGroup 3
abbrev AA := MonoidAlgebra ℂ G

def of (g : G) : AA := MonoidAlgebra.single g 1

lemma of_mul (g h : G) : of g * of h = of (g * h) := by
  simp [of, MonoidAlgebra.single_mul_single]

lemma of_one : of 1 = 1 := rfl

lemma comul_of (g : G) : Coalgebra.comul (R := ℂ) (of g) = of g ⊗ₜ of g := by
  simp [of]

lemma counit_of (g : G) : Coalgebra.counit (R := ℂ) (of g) = 1 := by
  simp [of]

lemma antipode_of (g : G) : antipode ℂ (of g) = of g⁻¹ := by
  simp [of]

def sG : G := DihedralGroup.sr 0
def rG : G := DihedralGroup.r 1

lemma ss : of sG * of sG = 1 := by
  rw [of_mul]; rfl

/-- the nilpotent `n = (1 + s) r (1 - s)` -/
def nn : AA := (1 + of sG) * of rG * (1 - of sG)

lemma nn_sq : nn * nn = 0 := by
  have h : (1 - of sG) * (1 + of sG) = 0 := by
    rw [sub_mul, one_mul, mul_add, mul_one, ss]; abel
  simp only [nn]
  calc (1 + of sG) * of rG * (1 - of sG) * ((1 + of sG) * of rG * (1 - of sG))
      = (1 + of sG) * of rG * ((1 - of sG) * (1 + of sG)) * of rG * (1 - of sG) := by
        simp only [mul_assoc]
    _ = 0 := by rw [h]; simp

def xx : AA := 1 + nn
def xi : AA := 1 - nn

lemma x_xi : xx * xi = 1 := by
  simp only [xx, xi, add_mul, mul_sub, one_mul, mul_one, nn_sq]; abel
lemma xi_x : xi * xx = 1 := by
  simp only [xx, xi, sub_mul, mul_add, one_mul, mul_one, nn_sq]; abel

lemma counit_nn : Coalgebra.counit (R := ℂ) nn = 0 := by
  have : Coalgebra.counit (R := ℂ) nn = Bialgebra.counitAlgHom ℂ AA nn := rfl
  rw [this, nn, map_mul, map_mul, map_add, map_sub, map_one]
  simp [Bialgebra.counitAlgHom_apply, counit_of]

lemma counit_x : Coalgebra.counit (R := ℂ) xx = 1 := by
  simp [xx, counit_nn]
lemma counit_xi : Coalgebra.counit (R := ℂ) xi = 1 := by
  simp [xi, counit_nn]

end

end OMA471339Aux

namespace OMA471339Aux

open HopfAlgebra Bialgebra TensorProduct Algebra.TensorProduct OMA.S_mo_471339

noncomputable section

lemma cL_tmul (a b : AA) : comulLeft (a ⊗ₜ[ℂ] b) = Coalgebra.comul (R := ℂ) a ⊗ₜ b := rfl
lemma cR_tmul (a : AA) (g : G) : comulRight (a ⊗ₜ[ℂ] of g) = (a ⊗ₜ of g) ⊗ₜ of g := by
  simp [comulRight, comul_of]
lemma r12_def (x : AA ⊗[ℂ] AA) : r12 x = x ⊗ₜ 1 := rfl
lemma r13_tmul (a b : AA) : r13 (a ⊗ₜ[ℂ] b) = (a ⊗ₜ 1) ⊗ₜ b := by
  simp [r13]
lemma r23_tmul (a b : AA) : r23 (a ⊗ₜ[ℂ] b) = (1 ⊗ₜ a) ⊗ₜ b := by
  simp [r23]

lemma cL_add (x y : AA ⊗[ℂ] AA) : comulLeft (x + y) = comulLeft x + comulLeft y := by
  simp [comulLeft]
lemma cL_sub (x y : AA ⊗[ℂ] AA) : comulLeft (x - y) = comulLeft x - comulLeft y := by
  simp [comulLeft]
lemma cL_smul (c : ℂ) (x : AA ⊗[ℂ] AA) : comulLeft (c • x) = c • comulLeft x := by
  simp [comulLeft]
lemma cR_add (x y : AA ⊗[ℂ] AA) : comulRight (x + y) = comulRight x + comulRight y := by
  simp [comulRight]
lemma cR_sub (x y : AA ⊗[ℂ] AA) : comulRight (x - y) = comulRight x - comulRight y := by
  simp [comulRight]
lemma cR_smul (c : ℂ) (x : AA ⊗[ℂ] AA) : comulRight (c • x) = c • comulRight x := by
  simp [comulRight]
lemma r13_add (x y : AA ⊗[ℂ] AA) : r13 (x + y) = r13 x + r13 y := by
  simp [r13, add_tmul]
lemma r13_sub (x y : AA ⊗[ℂ] AA) : r13 (x - y) = r13 x - r13 y := by
  simp [r13, sub_tmul]
lemma r13_smul (c : ℂ) (x : AA ⊗[ℂ] AA) : r13 (c • x) = c • r13 x := by
  simp only [r13]
  rw [← TensorProduct.smul_tmul', map_smul, map_smul, map_smul]
lemma r12_tmul (a b : AA) : r12 (a ⊗ₜ[ℂ] b) = (a ⊗ₜ b) ⊗ₜ 1 := rfl
lemma r12_add (x y : AA ⊗[ℂ] AA) : r12 (x + y) = r12 x + r12 y := by
  simp [r12_def, add_tmul]
lemma r12_sub (x y : AA ⊗[ℂ] AA) : r12 (x - y) = r12 x - r12 y := by
  simp [r12_def, sub_tmul]
lemma r12_smul (c : ℂ) (x : AA ⊗[ℂ] AA) : r12 (c • x) = c • r12 x :=
  (TensorProduct.smul_tmul' c x 1).symm
lemma r23_add (x y : AA ⊗[ℂ] AA) : r23 (x + y) = r23 x + r23 y := by
  simp [r23, tmul_add]
lemma r23_sub (x y : AA ⊗[ℂ] AA) : r23 (x - y) = r23 x - r23 y := by
  simp [r23, tmul_sub]
lemma r23_smul (c : ℂ) (x : AA ⊗[ℂ] AA) : r23 (c • x) = c • r23 x := by
  simp [r23, tmul_smul]

def R0 : AA ⊗[ℂ] AA :=
  (1/2 : ℂ) • ((1 : AA) ⊗ₜ (1 : AA) + of sG ⊗ₜ 1 + 1 ⊗ₜ of sG - of sG ⊗ₜ of sG)

lemma R0_sq : R0 * R0 = 1 := by
  simp only [R0, smul_mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub, tmul_mul_tmul, one_mul,
    mul_one, ss, Algebra.TensorProduct.one_def]
  module

lemma R0_Q1 : comulLeft R0 = r13 R0 * r23 R0 := by
  have h1 : Coalgebra.comul (R := ℂ) (1 : AA) = 1 ⊗ₜ 1 := by
    rw [← of_one, comul_of, of_one]
  simp only [R0, cL_smul, cL_add, cL_sub, cL_tmul, r13_smul, r13_add, r13_sub, r13_tmul,
    r23_smul, r23_add, r23_sub, r23_tmul, h1, comul_of, smul_mul_smul_comm, add_mul, mul_add,
    sub_mul, mul_sub, tmul_mul_tmul, one_mul, mul_one, ss]
  module

lemma R0_Q2 : comulRight R0 = r13 R0 * r12 R0 := by
  have h1 : comulRight ((1 : AA) ⊗ₜ[ℂ] (1 : AA)) = ((1 : AA) ⊗ₜ (1 : AA)) ⊗ₜ (1 : AA) := by
    rw [← of_one, cR_tmul]
  have h2 : comulRight (of sG ⊗ₜ[ℂ] (1 : AA)) = (of sG ⊗ₜ (1 : AA)) ⊗ₜ (1 : AA) := by
    rw [← of_one, cR_tmul]
  simp only [R0, cR_smul, cR_add, cR_sub, cR_tmul, h1, h2, r13_smul, r13_add, r13_sub, r13_tmul,
    r12_smul, r12_add, r12_sub, r12_tmul, smul_mul_smul_comm, add_mul, mul_add,
    sub_mul, mul_sub, tmul_mul_tmul, one_mul, mul_one, ss]
  module

end

end OMA471339Aux

namespace OMA471339Aux

open HopfAlgebra Bialgebra TensorProduct Algebra.TensorProduct OMA.S_mo_471339

noncomputable section

lemma cL_eq (w : AA ⊗[ℂ] AA) :
    comulLeft w = Algebra.TensorProduct.map (Bialgebra.comulAlgHom ℂ AA) (AlgHom.id ℂ AA) w := rfl

lemma cL_mul (y z : AA ⊗[ℂ] AA) : comulLeft (y * z) = comulLeft y * comulLeft z := by
  rw [cL_eq, cL_eq, cL_eq, map_mul]

lemma lT_eq (w : AA ⊗[ℂ] AA) :
    (Bialgebra.comulAlgHom ℂ AA).toLinearMap.lTensor AA w =
      Algebra.TensorProduct.map (AlgHom.id ℂ AA) (Bialgebra.comulAlgHom ℂ AA) w := rfl

lemma cR_mul (y z : AA ⊗[ℂ] AA) : comulRight (y * z) = comulRight y * comulRight z := by
  simp only [comulRight, lT_eq, map_mul]

lemma comul_eq (a : AA) : Coalgebra.comul (R := ℂ) a = Bialgebra.comulAlgHom ℂ AA a := rfl

def J0 : AA ⊗[ℂ] AA := Coalgebra.comul (R := ℂ) xx * (xi ⊗ₜ xi)
def Ji0 : AA ⊗[ℂ] AA := (xx ⊗ₜ xx) * Coalgebra.comul (R := ℂ) xi

lemma comul_xi_x : Coalgebra.comul (R := ℂ) xi * Coalgebra.comul (R := ℂ) xx = 1 := by
  rw [comul_eq, comul_eq, ← map_mul, xi_x, map_one]

lemma comul_x_xi : Coalgebra.comul (R := ℂ) xx * Coalgebra.comul (R := ℂ) xi = 1 := by
  rw [comul_eq, comul_eq, ← map_mul, x_xi, map_one]

lemma J_Ji : J0 * Ji0 = 1 := by
  simp only [J0, Ji0]
  rw [mul_assoc, ← mul_assoc (xi ⊗ₜ xi), tmul_mul_tmul, xi_x, ← Algebra.TensorProduct.one_def,
    one_mul, comul_x_xi]

lemma Ji_J : Ji0 * J0 = 1 := by
  simp only [J0, Ji0]
  rw [mul_assoc, ← mul_assoc (Coalgebra.comul xi), comul_xi_x, one_mul, tmul_mul_tmul, x_xi,
    ← Algebra.TensorProduct.one_def]

lemma J_twist1 : comulLeft J0 * r12 J0 = comulRight J0 * r23 J0 := by
  have hL : comulLeft J0 * r12 J0 =
      comulLeft (Coalgebra.comul (R := ℂ) xx) * ((xi ⊗ₜ xi) ⊗ₜ xi) := by
    rw [J0, cL_mul, cL_tmul, r12_def, mul_assoc, tmul_mul_tmul, ← mul_assoc, comul_xi_x, one_mul,
      mul_one]
  have hR : comulRight J0 * r23 J0 =
      (Algebra.TensorProduct.assoc ℂ ℂ ℂ AA AA AA).symm
        ((Bialgebra.comulAlgHom ℂ AA).toLinearMap.lTensor AA (Coalgebra.comul (R := ℂ) xx)) *
        ((xi ⊗ₜ xi) ⊗ₜ xi) := by
    have h4 : (Algebra.TensorProduct.assoc ℂ ℂ ℂ AA AA AA).symm
          ((Bialgebra.comulAlgHom ℂ AA).toLinearMap.lTensor AA (xi ⊗ₜ xi)) *
        (Algebra.TensorProduct.assoc ℂ ℂ ℂ AA AA AA).symm
          ((1 : AA) ⊗ₜ (Coalgebra.comul (R := ℂ) xx * (xi ⊗ₜ xi))) = (xi ⊗ₜ xi) ⊗ₜ xi := by
      rw [← map_mul, lT_eq, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, tmul_mul_tmul,
        mul_one, ← comul_eq, ← mul_assoc, comul_xi_x, one_mul, Algebra.TensorProduct.assoc_symm_tmul]
    rw [J0, cR_mul]
    simp only [comulRight, r23]
    rw [mul_assoc, h4]
  rw [hL, hR]
  congr 1
  exact (Coalgebra.coassoc_symm_apply xx).symm

lemma J_twist2 : TensorProduct.lid ℂ AA ((counitAlgHom ℂ AA).toLinearMap.rTensor AA J0) = 1 := by
  have : (counitAlgHom ℂ AA).toLinearMap.rTensor AA J0 =
      Algebra.TensorProduct.map (counitAlgHom ℂ AA) (AlgHom.id ℂ AA) J0 := rfl
  rw [this, J0, map_mul, Algebra.TensorProduct.map_tmul]
  have h2 : Algebra.TensorProduct.map (counitAlgHom ℂ AA) (AlgHom.id ℂ AA)
      (Coalgebra.comul (R := ℂ) xx) = 1 ⊗ₜ xx := Coalgebra.rTensor_counit_comul xx
  rw [h2]
  have h3 : (counitAlgHom ℂ AA) xi = 1 := counit_xi
  rw [h3, AlgHom.id_apply, tmul_mul_tmul, one_mul, x_xi]
  simp

lemma J_twist3 : TensorProduct.rid ℂ AA ((counitAlgHom ℂ AA).toLinearMap.lTensor AA J0) = 1 := by
  have : (counitAlgHom ℂ AA).toLinearMap.lTensor AA J0 =
      Algebra.TensorProduct.map (AlgHom.id ℂ AA) (counitAlgHom ℂ AA) J0 := rfl
  rw [this, J0, map_mul, Algebra.TensorProduct.map_tmul]
  have h2 : Algebra.TensorProduct.map (AlgHom.id ℂ AA) (counitAlgHom ℂ AA)
      (Coalgebra.comul (R := ℂ) xx) = xx ⊗ₜ 1 := Coalgebra.lTensor_counit_comul xx
  rw [h2]
  have h3 : (counitAlgHom ℂ AA) xi = 1 := counit_xi
  rw [h3, AlgHom.id_apply, tmul_mul_tmul, one_mul, x_xi]
  simp

end

end OMA471339Aux

namespace OMA471339Aux

open HopfAlgebra Bialgebra TensorProduct Algebra.TensorProduct OMA.S_mo_471339

noncomputable section

def DS (T : AA ⊗[ℂ] AA) : AA := LinearMap.mul' ℂ AA ((antipode ℂ (A := AA)).rTensor AA T)

lemma DS_tmul (a b : AA) : DS (a ⊗ₜ b) = antipode ℂ a * b := by simp [DS]
lemma DS_add (x y : AA ⊗[ℂ] AA) : DS (x + y) = DS x + DS y := by simp [DS]
lemma DS_sub (x y : AA ⊗[ℂ] AA) : DS (x - y) = DS x - DS y := by simp [DS]

lemma flip_tmul (a b : AA) : flip (a ⊗ₜ[ℂ] b) = b ⊗ₜ a := rfl
lemma flip_eq (x : AA ⊗[ℂ] AA) : flip x = Algebra.TensorProduct.comm ℂ AA AA x := rfl
lemma flip_mul (x y : AA ⊗[ℂ] AA) : flip (x * y) = flip x * flip y := by
  simp only [flip_eq, map_mul]
lemma flip_add (x y : AA ⊗[ℂ] AA) : flip (x + y) = flip x + flip y := by
  simp only [flip_eq, map_add]
lemma flip_sub (x y : AA ⊗[ℂ] AA) : flip (x - y) = flip x - flip y := by
  simp only [flip_eq, map_sub]
lemma flip_one : flip (1 : AA ⊗[ℂ] AA) = 1 := by simp only [flip_eq, map_one]

lemma DS_left (g : G) (T : AA ⊗[ℂ] AA) : DS ((of g ⊗ₜ of g) * T) = DS T := by
  induction T using TensorProduct.induction_on with
  | zero => simp [DS]
  | tmul a b =>
    rw [tmul_mul_tmul, DS_tmul, DS_tmul, antipode_mul_antidistrib, antipode_of, mul_assoc,
      ← mul_assoc (of g⁻¹), of_mul, inv_mul_cancel, of_one, one_mul]
  | add x y hx hy => rw [mul_add, DS_add, DS_add, hx, hy]

lemma DS_right (g : G) (T : AA ⊗[ℂ] AA) : DS (T * (of g ⊗ₜ of g)) = of g⁻¹ * DS T * of g := by
  induction T using TensorProduct.induction_on with
  | zero => simp [DS]
  | tmul a b =>
    rw [tmul_mul_tmul, DS_tmul, DS_tmul, antipode_mul_antidistrib, antipode_of]
    simp only [mul_assoc]
  | add x y hx hy => rw [add_mul, DS_add, DS_add, hx, hy, mul_add, add_mul]

lemma gl_mul (g h : G) : (of g ⊗ₜ[ℂ] of g) * (of h ⊗ₜ of h) = of (g * h) ⊗ₜ of (g * h) := by
  rw [tmul_mul_tmul, of_mul]

lemma comul_one' : Coalgebra.comul (R := ℂ) (1 : AA) = of 1 ⊗ₜ of 1 := by
  rw [← comul_of, of_one]

lemma comul_nn : Coalgebra.comul (R := ℂ) nn =
    of rG ⊗ₜ of rG - of (rG * sG) ⊗ₜ of (rG * sG) + of (sG * rG) ⊗ₜ of (sG * rG)
      - of (sG * rG * sG) ⊗ₜ of (sG * rG * sG) := by
  rw [comul_eq, nn, map_mul, map_mul, map_add, map_sub, map_one, ← comul_eq, ← comul_eq,
    comul_of, comul_of, Algebra.TensorProduct.one_def]
  simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, tmul_mul_tmul, of_mul]
  abel

lemma DS_comul_left (T : AA ⊗[ℂ] AA) (c : AA) (hc : c = xx ∨ c = xi) :
    DS (Coalgebra.comul (R := ℂ) c * T) = DS T := by
  rcases hc with rfl | rfl
  · rw [xx, map_add, comul_one', comul_nn]
    simp only [add_mul, sub_mul, DS_add, DS_sub, DS_left]
    abel
  · rw [xi, map_sub, comul_one', comul_nn]
    simp only [add_mul, sub_mul, DS_add, DS_sub, DS_left]
    abel

lemma DS_comul_right_x (T : AA ⊗[ℂ] AA) :
    DS (T * Coalgebra.comul (R := ℂ) xx) = DS T + of rG⁻¹ * DS T * of rG
      - of (rG * sG)⁻¹ * DS T * of (rG * sG) + of (sG * rG)⁻¹ * DS T * of (sG * rG)
      - of (sG * rG * sG)⁻¹ * DS T * of (sG * rG * sG) := by
  rw [xx, map_add, comul_one', comul_nn]
  simp only [mul_add, mul_sub, DS_add, DS_sub, DS_right]
  simp only [inv_one, of_one, one_mul, mul_one]
  abel

lemma flip_comul_x : flip (Coalgebra.comul (R := ℂ) xx) = Coalgebra.comul (R := ℂ) xx := by
  rw [xx, map_add, comul_one', comul_nn]
  simp only [flip_add, flip_sub, flip_tmul]

lemma flip_J : flip J0 = J0 := by
  rw [J0, flip_mul, flip_comul_x, flip_tmul]

lemma flip_R : flip R0 = R0 := by
  simp only [R0, flip_eq, map_smul, map_add, map_sub, Algebra.TensorProduct.comm_tmul]
  congr 1
  abel

lemma flip_flip (x : AA ⊗[ℂ] AA) : flip (flip x) = x := by
  induction x using TensorProduct.induction_on with
  | zero => rfl
  | tmul a b => rfl
  | add x y hx hy => rw [flip_add, flip_add, hx, hy]

lemma w_eq : twistElement J0 = antipode ℂ xi * xi := by
  show DS (flip J0) = _
  rw [flip_J, J0, DS_comul_left _ _ (Or.inl rfl), DS_tmul]

lemma w_inv : twistElement J0 * (xx * antipode ℂ xx) = 1 := by
  rw [w_eq, mul_assoc, ← mul_assoc xi, xi_x, one_mul, ← antipode_mul_antidistrib, x_xi,
    antipode_one]

lemma hw0 : IsUnit (twistElement J0) := by
  refine ⟨⟨_, xx * antipode ℂ xx, w_inv, ?_⟩, rfl⟩
  rw [w_eq, mul_assoc, ← mul_assoc (antipode ℂ xx), ← antipode_mul_antidistrib, xi_x,
    antipode_one, one_mul, x_xi]

lemma DR : drinfeldElement R0 = of sG := by
  show DS (flip R0) = _
  rw [flip_R, R0]
  simp only [DS, map_smul, map_add, map_sub, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
    antipode_of, ← of_one, inv_one, of_mul, mul_one, one_mul]
  rw [show sG⁻¹ = sG from rfl, show sG * sG = 1 from rfl]
  module

end

end OMA471339Aux

namespace OMA471339Aux

open HopfAlgebra Bialgebra TensorProduct Algebra.TensorProduct OMA.S_mo_471339

noncomputable section

def Ru : (AA ⊗[ℂ] AA)ˣ := ⟨R0, R0, R0_sq, R0_sq⟩
def Ju : (AA ⊗[ℂ] AA)ˣ := ⟨J0, Ji0, J_Ji, Ji_J⟩

lemma unit_val : ((hw0.unit : AAˣ) : AA) = twistElement J0 := hw0.unit_spec

lemma unit_inv : ((hw0.unit⁻¹ : AAˣ) : AA) = xx * antipode ℂ xx :=
  Units.inv_eq_of_mul_eq_one_right (by rw [unit_val]; exact w_inv)

lemma twA (y : AA) : twistedAntipode hw0.unit y =
    xx * antipode ℂ xx * antipode ℂ y * (antipode ℂ xi * xi) := by
  simp only [twistedAntipode, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply]
  rw [unit_inv, unit_val, w_eq]

lemma DJ (T : AA ⊗[ℂ] AA) :
    LinearMap.mul' ℂ AA ((twistedAntipode hw0.unit).rTensor AA ((xx ⊗ₜ xx) * T * (xi ⊗ₜ xi))) =
      xx * DS T * xi := by
  have e1 : ∀ Z : AA, antipode ℂ xx * (antipode ℂ xi * Z) = Z := by
    intro Z; rw [← mul_assoc, ← antipode_mul_antidistrib, xi_x, antipode_one, one_mul]
  have e2 : ∀ Z : AA, xi * (xx * Z) = Z := by
    intro Z; rw [← mul_assoc, xi_x, one_mul]
  induction T using TensorProduct.induction_on with
  | zero => simp [DS]
  | tmul a b =>
    rw [tmul_mul_tmul, tmul_mul_tmul, LinearMap.rTensor_tmul, LinearMap.mul'_apply, twA, DS_tmul,
      antipode_mul_antidistrib, antipode_mul_antidistrib]
    simp only [mul_assoc, e1, e2]
  | add x y hx hy => rw [mul_add, add_mul, map_add, map_add, hx, hy, DS_add, mul_add, add_mul]

def mm : AA := of sG + of rG⁻¹ * of sG * of rG
      - of (rG * sG)⁻¹ * of sG * of (rG * sG) + of (sG * rG)⁻¹ * of sG * of (sG * rG)
      - of (sG * rG * sG)⁻¹ * of sG * of (sG * rG * sG)

lemma DS_R : DS R0 = of sG := by
  rw [← DR]; show DS R0 = DS (flip R0); rw [flip_R]

lemma uJ_eq : twistedDrinfeldElement Ru Ju hw0 = xx * mm * xi := by
  have ht : flip (twistedR Ru Ju) = (xx ⊗ₜ xx) *
      (Coalgebra.comul (R := ℂ) xi * R0 * Coalgebra.comul (R := ℂ) xx) * (xi ⊗ₜ xi) := by
    show flip (flip Ji0 * R0 * J0) = _
    rw [flip_mul, flip_mul, flip_flip, flip_R, flip_J, Ji0, J0]
    simp only [mul_assoc]
  show LinearMap.mul' ℂ AA ((twistedAntipode hw0.unit).rTensor AA (flip (twistedR Ru Ju))) = _
  rw [ht, DJ, mul_assoc (Coalgebra.comul (R := ℂ) xi), DS_comul_left _ _ (Or.inr rfl),
    DS_comul_right_x, DS_R]
  rfl

end

end OMA471339Aux

namespace OMA471339Aux

open HopfAlgebra Bialgebra TensorProduct Algebra.TensorProduct OMA.S_mo_471339

def Mr : Matrix (Fin 2) (Fin 2) ℤ := !![0, -1; 1, -1]
def Ms : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

def ρf : DihedralGroup 3 → Matrix (Fin 2) (Fin 2) ℤ
  | .r i => Mr ^ i.val
  | .sr i => Ms * Mr ^ i.val

lemma ρf_mul : ∀ a b : DihedralGroup 3, ρf (a * b) = ρf a * ρf b := by decide +kernel

def ρ : DihedralGroup 3 →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun := ρf
  map_one' := by decide +kernel
  map_mul' := ρf_mul

noncomputable section

def ρC : G →* Matrix (Fin 2) (Fin 2) ℂ := (Int.castRingHom ℂ).mapMatrix.toMonoidHom.comp ρ

def φ : AA →ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ := MonoidAlgebra.lift ℂ (Matrix (Fin 2) (Fin 2) ℂ) G ρC

lemma φ_of (g : G) : φ (of g) = (Int.castRingHom ℂ).mapMatrix (ρ g) := by
  simp [φ, of, MonoidAlgebra.lift_single, ρC]

def Zexpr : Matrix (Fin 2) (Fin 2) ℤ :=
  (1 + (1 + ρ sG) * ρ rG * (1 - ρ sG)) *
    (ρ sG + ρ rG⁻¹ * ρ sG * ρ rG - ρ (rG * sG)⁻¹ * ρ sG * ρ (rG * sG)
      + ρ (sG * rG)⁻¹ * ρ sG * ρ (sG * rG) - ρ (sG * rG * sG)⁻¹ * ρ sG * ρ (sG * rG * sG)) *
    (1 - (1 + ρ sG) * ρ rG * (1 - ρ sG))

lemma Zexpr_ne : Zexpr ≠ ρ sG := by decide +kernel

lemma final_ne : xx * mm * xi ≠ of sG := by
  intro h
  have h2 := congrArg φ h
  have key : φ (xx * mm * xi) = (Int.castRingHom ℂ).mapMatrix Zexpr := by
    simp only [xx, xi, nn, mm, Zexpr, map_mul, map_add, map_sub, map_one, φ_of]
  rw [key, φ_of] at h2
  exact Zexpr_ne (Matrix.map_injective (Int.cast_injective) h2)

end

end OMA471339Aux

open OMA471339Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_471339.main) := by
  intro h
  have := h AA Ru Ju ⟨R0_Q1, R0_Q2⟩ ⟨J_twist1, J_twist2, J_twist3⟩ hw0
  rw [uJ_eq] at this
  exact final_ne (this.trans DR)
