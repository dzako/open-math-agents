import OMAReductions.R_PartitionParity_ono_swaminathan_odd_bound_R1_H2_R1
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.NormTrace

open UpperHalfPlane ModularForm SlashInvariantForm SlashInvariantFormClass ModularFormClass
  MatrixGroups OnePoint Filter EisensteinSeries ArithmeticFunction

open scoped Topology MatrixGroups ModularForm

section Part1

private noncomputable def mkGL2Pos (a b c d : ℝ) (h : 0 < a * d - b * c) : GL (Fin 2) ℝ :=
  Units.mk !![a, b; c, d] ((a * d - b * c)⁻¹ • !![d, -b; -c, a])
    (by
      have hne : a * d - b * c ≠ 0 := h.ne'
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · rw [show a * ((a * d - b * c)⁻¹ * d) + -(b * ((a * d - b * c)⁻¹ * c)) =
            (a * d - b * c) * (a * d - b * c)⁻¹ by ring, mul_inv_cancel₀ hne]
      · ring
      · ring
      · rw [show -(c * ((a * d - b * c)⁻¹ * b)) + d * ((a * d - b * c)⁻¹ * a) =
            (a * d - b * c) * (a * d - b * c)⁻¹ by ring, mul_inv_cancel₀ hne])
    (by
      have hne : a * d - b * c ≠ 0 := h.ne'
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      · rw [show (a * d - b * c)⁻¹ * d * a + -((a * d - b * c)⁻¹ * b * c) =
            (a * d - b * c) * (a * d - b * c)⁻¹ by ring, mul_inv_cancel₀ hne]
      · ring
      · ring
      · rw [show -((a * d - b * c)⁻¹ * c * b) + (a * d - b * c)⁻¹ * a * d =
            (a * d - b * c) * (a * d - b * c)⁻¹ by ring, mul_inv_cancel₀ hne])

private lemma mkGL2Pos_coe (a b c d : ℝ) (h : 0 < a * d - b * c) :
    ((mkGL2Pos a b c d h : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![a, b; c, d] :=
  rfl

private lemma mkGL2Pos_det_val (a b c d : ℝ) (h : 0 < a * d - b * c) :
    ((mkGL2Pos a b c d h : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det = a * d - b * c := by
  simp [mkGL2Pos, Matrix.det_fin_two]

private lemma mkGL2Pos_det (a b c d : ℝ) (h : 0 < a * d - b * c) :
    (mkGL2Pos a b c d h).det.val = a * d - b * c :=
  mkGL2Pos_det_val a b c d h

private lemma mkGL2Pos_det_pos (a b c d : ℝ) (h : 0 < a * d - b * c) :
    0 < (mkGL2Pos a b c d h).det.val := by
  rw [mkGL2Pos_det]
  exact h

private lemma mkGL2Pos_sigma_apply (a b c d : ℝ) (h : 0 < a * d - b * c) (z : ℂ) :
    UpperHalfPlane.σ (mkGL2Pos a b c d h) z = z := by
  have hpos : 0 < ((mkGL2Pos a b c d h : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [mkGL2Pos_det_val]; exact h
  simp [UpperHalfPlane.σ, hpos]

private lemma mkGL2Pos_denom (a b c d : ℝ) (h : 0 < a * d - b * c) (τ : ℍ) :
    denom (mkGL2Pos a b c d h) τ = c * (τ : ℂ) + d := by
  simp [denom, mkGL2Pos]

private lemma mkGL2Pos_smul_coe (a b c d : ℝ) (h : 0 < a * d - b * c) (τ : ℍ) :
    ((mkGL2Pos a b c d h • τ : ℍ) : ℂ) = (a * (τ : ℂ) + b) / (c * (τ : ℂ) + d) := by
  rw [UpperHalfPlane.coe_smul, UpperHalfPlane.num, UpperHalfPlane.denom,
    mkGL2Pos_sigma_apply a b c d h]
  simp [mkGL2Pos]

private lemma pos_tri_mul (g b01 B11 : ℤ) (hg : 0 < g) (hB : 0 < B11) :
    0 < (g : ℝ) * (B11 : ℝ) - (b01 : ℝ) * 0 := by
  rw [mul_zero, sub_zero]
  exact_mod_cast mul_pos hg hB

private lemma pos_d1 (d : ℕ) (hd : 0 < d) : 0 < (d : ℝ) * 1 - 0 * 0 := by
  simpa using (by exact_mod_cast hd : (0 : ℝ) < (d : ℝ))

private lemma upper_tri_im (g b01 B11 : ℤ) (hg : 0 < g) (hB : 0 < B11) (τ : ℍ) :
    (mkGL2Pos (g : ℝ) (b01 : ℝ) 0 (B11 : ℝ) (pos_tri_mul g b01 B11 hg hB) • τ).im =
      ((g : ℝ) / (B11 : ℝ)) * τ.im := by
  have hcoe := mkGL2Pos_smul_coe (g : ℝ) (b01 : ℝ) 0 (B11 : ℝ) (pos_tri_mul g b01 B11 hg hB) τ
  change ((mkGL2Pos (g : ℝ) (b01 : ℝ) 0 (B11 : ℝ) (pos_tri_mul g b01 B11 hg hB) • τ : ℍ) : ℂ).im = _
  rw [hcoe]
  simp only [Complex.ofReal_zero, zero_mul, zero_add]
  have hBne : (B11 : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  rw [show ((g : ℝ) * (τ : ℂ) + (b01 : ℝ)) / ((B11 : ℝ) : ℂ) =
      (((g : ℝ) * (τ : ℂ) + (b01 : ℝ)) * (((B11 : ℝ)⁻¹ : ℝ) : ℂ)) by
    push_cast; rw [div_eq_mul_inv]]
  simp [Complex.add_im, Complex.mul_im]
  change (g : ℝ) * τ.im * (B11 : ℝ)⁻¹ = (g : ℝ) / (B11 : ℝ) * τ.im
  ring

private lemma tendsto_upper_tri_atImInfty (g b01 B11 : ℤ) (hg : 0 < g) (hB : 0 < B11) :
    Tendsto
      (fun τ : ℍ => mkGL2Pos (g : ℝ) (b01 : ℝ) 0 (B11 : ℝ) (pos_tri_mul g b01 B11 hg hB) • τ)
      atImInfty atImInfty := by
  rw [atImInfty, Filter.tendsto_comap_iff]
  simp only [Function.comp_def, upper_tri_im g b01 B11 hg hB]
  have hc : 0 < (g : ℝ) / (B11 : ℝ) := by positivity
  exact Tendsto.const_mul_atTop hc tendsto_comap

private lemma upper_tri_slash_E2_bdd (g b01 B11 : ℤ) (hg : 0 < g) (hB : 0 < B11) :
    IsBoundedAtImInfty
      (E2 ∣[(2 : ℤ)] mkGL2Pos (g : ℝ) (b01 : ℝ) 0 (B11 : ℝ) (pos_tri_mul g b01 B11 hg hB)) := by
  let B := mkGL2Pos (g : ℝ) (b01 : ℝ) 0 (B11 : ℝ) (pos_tri_mul g b01 B11 hg hB)
  have hcomp : IsBoundedAtImInfty (fun τ : ℍ => E2 (B • τ)) :=
    isBoundedAtImInfty_E2.comp_tendsto (tendsto_upper_tri_atImInfty g b01 B11 hg hB)
  have heq : (E2 ∣[(2 : ℤ)] B) =
      fun τ : ℍ => (((g : ℂ) * (B11 : ℂ)) * ((B11 : ℂ) ^ (-(2 : ℤ)))) * E2 (B • τ) := by
    ext τ
    rw [ModularForm.slash_apply, mkGL2Pos_sigma_apply, mkGL2Pos_det, mkGL2Pos_denom]
    simp only [mul_zero, sub_zero,
      abs_of_pos (by exact_mod_cast mul_pos hg hB : 0 < (g : ℝ) * (B11 : ℝ))]
    push_cast
    simp only [zpow_one]
    ring
  rw [heq]
  exact hcomp.const_mul_left _

private lemma SL_coe_matrix_entry (γ : SL(2, ℤ)) (i j : Fin 2) :
    ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j = (γ i j : ℝ) :=
  rfl

private def factorMat (d : ℕ) (hd : 0 < d) (γ : SL(2, ℤ)) :
    Σ' (γ' : SL(2, ℤ)) (g b01 B11 : ℤ) (hg : 0 < g) (hB : 0 < B11),
      g * B11 = (d : ℤ) ∧
      ((mkGL2Pos (d : ℝ) 0 0 1 (pos_d1 d hd) : GL (Fin 2) ℝ) * (γ : GL (Fin 2) ℝ) =
        (γ' : GL (Fin 2) ℝ) *
          (mkGL2Pos (g : ℝ) (b01 : ℝ) 0 (B11 : ℝ) (pos_tri_mul g b01 B11 hg hB) : GL (Fin 2) ℝ)) := by
  let a0 : ℤ := (d : ℤ) * γ 0 0
  let b0 : ℤ := (d : ℤ) * γ 0 1
  let c0 : ℤ := γ 1 0
  let d0 : ℤ := γ 1 1
  have hdetγ : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have hp := γ.prop
    rwa [Matrix.det_fin_two] at hp
  have hdet0 : a0 * d0 - b0 * c0 = (d : ℤ) := by
    dsimp [a0, b0, c0, d0]
    linear_combination (d : ℤ) * hdetγ
  let gNat : ℕ := Int.gcd a0 c0
  have hg_dvd_a : (gNat : ℤ) ∣ a0 := Int.gcd_dvd_left a0 c0
  have hg_dvd_c : (gNat : ℤ) ∣ c0 := Int.gcd_dvd_right a0 c0
  have hg_dvd_d : (gNat : ℤ) ∣ (d : ℤ) := by
    rw [← hdet0]
    exact dvd_sub (dvd_mul_of_dvd_left hg_dvd_a d0) (dvd_mul_of_dvd_right hg_dvd_c b0)
  have hg_ne : gNat ≠ 0 := by
    intro hg0
    have ha0 : a0 = 0 := zero_dvd_iff.mp (by simpa [hg0] using hg_dvd_a)
    have hc0 : c0 = 0 := zero_dvd_iff.mp (by simpa [hg0] using hg_dvd_c)
    rw [ha0, hc0, zero_mul, mul_zero, sub_zero] at hdet0
    omega
  have hg_pos : (0 : ℤ) < (gNat : ℤ) := Int.natCast_pos.mpr (Nat.pos_of_ne_zero hg_ne)
  let g : ℤ := (gNat : ℤ)
  let p : ℤ := a0 / g
  let q : ℤ := c0 / g
  have hpg : p * g = a0 := Int.ediv_mul_cancel hg_dvd_a
  have hqg : q * g = c0 := Int.ediv_mul_cancel hg_dvd_c
  let u : ℤ := Int.gcdA a0 c0
  let v : ℤ := Int.gcdB a0 c0
  have hbezout : g = a0 * u + c0 * v := Int.gcd_eq_gcd_ab a0 c0
  have hpq : p * u + q * v = 1 := by
    have h1 : (p * u + q * v) * g = 1 * g := by
      calc (p * u + q * v) * g
          = (p * g) * u + (q * g) * v := by ring
        _ = a0 * u + c0 * v := by rw [hpg, hqg]
        _ = g := hbezout.symm
        _ = 1 * g := by ring
    exact mul_right_cancel₀ hg_pos.ne' h1
  let B11 : ℤ := (d : ℤ) / g
  have hB11_mul : g * B11 = (d : ℤ) := Int.mul_ediv_cancel' hg_dvd_d
  have hB11_pos : 0 < B11 := by nlinarith
  let b01 : ℤ := u * b0 + v * d0
  let γ' : SL(2, ℤ) :=
    ⟨!![p, -v; q, u], by simp [Matrix.det_fin_two]; linear_combination hpq⟩
  refine ⟨γ', g, b01, B11, hg_pos, hB11_pos, hB11_mul, ?_⟩
  have hB11_eq : B11 = p * d0 - q * b0 := by
    have h1 : g * B11 = g * (p * d0 - q * b0) := by
      calc g * B11 = (d : ℤ) := hB11_mul
        _ = a0 * d0 - b0 * c0 := hdet0.symm
        _ = (p * g) * d0 - b0 * (q * g) := by rw [hpg, hqg]
        _ = g * (p * d0 - q * b0) := by ring
    exact mul_left_cancel₀ hg_pos.ne' h1
  have h01 : p * b01 - v * B11 = b0 := by
    dsimp [b01]
    rw [hB11_eq]
    linear_combination b0 * hpq
  have h11 : q * b01 + u * B11 = d0 := by
    dsimp [b01]
    rw [hB11_eq]
    linear_combination d0 * hpq
  ext i j
  simp only [Units.val_mul, mkGL2Pos_coe, Matrix.mul_apply, Fin.sum_univ_two, SL_coe_matrix_entry]
  fin_cases i <;> fin_cases j <;> simp [γ']
  · exact_mod_cast hpg.symm
  · exact_mod_cast h01.symm
  · exact_mod_cast hqg.symm
  · exact_mod_cast h11.symm

private noncomputable abbrev 𝒮ℒ_hom : SL(2, ℤ) →* GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ

private noncomputable abbrev 𝒮ℒ_sub : Subgroup (GL (Fin 2) ℝ) := 𝒮ℒ_hom.range

private lemma denom_SL (γ : SL(2, ℤ)) (z : ℂ) :
    denom (γ : GL (Fin 2) ℝ) z = (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) := by
  simp [UpperHalfPlane.denom, SL_coe_matrix_entry]

private lemma D2_slash_upper_tri {d : ℕ} (hd : 0 < d) {γ γ' : SL(2, ℤ)}
    {g b01 B11 : ℤ} (hg : 0 < g) (hB : 0 < B11) (_hmul : g * B11 = (d : ℤ))
    (hmat : (mkGL2Pos (d : ℝ) 0 0 1 (pos_d1 d hd) : GL (Fin 2) ℝ) * (γ : GL (Fin 2) ℝ) =
      (γ' : GL (Fin 2) ℝ) *
        (mkGL2Pos (g : ℝ) (b01 : ℝ) 0 (B11 : ℝ) (pos_tri_mul g b01 B11 hg hB) : GL (Fin 2) ℝ)) :
    D2 γ' ∣[(2 : ℤ)] mkGL2Pos (g : ℝ) (b01 : ℝ) 0 (B11 : ℝ) (pos_tri_mul g b01 B11 hg hB) = D2 γ := by
  have h10R : (γ 1 0 : ℝ) = (γ' 1 0 : ℝ) * (g : ℝ) := by
    have h := congrArg (fun M : GL (Fin 2) ℝ => (M : Matrix (Fin 2) (Fin 2) ℝ) 1 0) hmat
    simpa [Units.val_mul, mkGL2Pos_coe, Matrix.mul_apply, Fin.sum_univ_two,
      SL_coe_matrix_entry] using h
  have h11R : (γ 1 1 : ℝ) = (γ' 1 0 : ℝ) * (b01 : ℝ) + (γ' 1 1 : ℝ) * (B11 : ℝ) := by
    have h := congrArg (fun M : GL (Fin 2) ℝ => (M : Matrix (Fin 2) (Fin 2) ℝ) 1 1) hmat
    simpa [Units.val_mul, mkGL2Pos_coe, Matrix.mul_apply, Fin.sum_univ_two,
      SL_coe_matrix_entry] using h
  have h10 : (γ 1 0 : ℂ) = (γ' 1 0 : ℂ) * (g : ℂ) := by exact_mod_cast h10R
  have h11 : (γ 1 1 : ℂ) = (γ' 1 0 : ℂ) * (b01 : ℂ) + (γ' 1 1 : ℂ) * (B11 : ℂ) := by
    exact_mod_cast h11R
  let B := mkGL2Pos (g : ℝ) (b01 : ℝ) 0 (B11 : ℝ) (pos_tri_mul g b01 B11 hg hB)
  have hBne : (B11 : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  ext τ
  have hdenB : denom (γ' : GL (Fin 2) ℝ) ((B • τ : ℍ) : ℂ) =
      denom (γ : GL (Fin 2) ℝ) (τ : ℂ) / (B11 : ℂ) := by
    have hsmul := mkGL2Pos_smul_coe (g : ℝ) (b01 : ℝ) 0 (B11 : ℝ) (pos_tri_mul g b01 B11 hg hB) τ
    rw [denom_SL, denom_SL]
    rw [show ((B • τ : ℍ) : ℂ) = ((g : ℂ) * (τ : ℂ) + (b01 : ℂ)) / (B11 : ℂ) by
      simpa [B] using hsmul]
    rw [h10, h11]
    field_simp [hBne]
    ring
  rw [ModularForm.slash_apply, mkGL2Pos_sigma_apply, mkGL2Pos_det, mkGL2Pos_denom]
  simp only [mul_zero, sub_zero,
    abs_of_pos (by exact_mod_cast mul_pos hg hB : 0 < (g : ℝ) * (B11 : ℝ))]
  simp only [D2, h10]
  rw [hdenB]
  have hd_ne : denom (γ : GL (Fin 2) ℝ) τ ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  push_cast
  simp only [zero_mul, zero_add, zpow_one]
  field_simp [hBne, hd_ne]

private lemma F_slash_upper_tri {d : ℕ} (hd : 0 < d) {γ γ' : SL(2, ℤ)}
    {g b01 B11 : ℤ} (hg : 0 < g) (hB : 0 < B11) (hmul : g * B11 = (d : ℤ))
    (hmat : (mkGL2Pos (d : ℝ) 0 0 1 (pos_d1 d hd) : GL (Fin 2) ℝ) * (γ : GL (Fin 2) ℝ) =
      (γ' : GL (Fin 2) ℝ) *
        (mkGL2Pos (g : ℝ) (b01 : ℝ) 0 (B11 : ℝ) (pos_tri_mul g b01 B11 hg hB) : GL (Fin 2) ℝ)) :
    (E2 ∣[(2 : ℤ)] mkGL2Pos (d : ℝ) 0 0 1 (pos_d1 d hd) - E2) ∣[(2 : ℤ)] (γ : GL (Fin 2) ℝ) =
      E2 ∣[(2 : ℤ)] mkGL2Pos (g : ℝ) (b01 : ℝ) 0 (B11 : ℝ) (pos_tri_mul g b01 B11 hg hB) - E2 := by
  let B := mkGL2Pos (g : ℝ) (b01 : ℝ) 0 (B11 : ℝ) (pos_tri_mul g b01 B11 hg hB)
  rw [sub_eq_add_neg, SlashAction.add_slash, SlashAction.neg_slash,
    ← SlashAction.slash_mul, hmat, SlashAction.slash_mul]
  change (E2 ∣[(2 : ℤ)] γ') ∣[(2 : ℤ)] B + -(E2 ∣[(2 : ℤ)] γ) = E2 ∣[(2 : ℤ)] B - E2
  rw [E2_slash_action γ', E2_slash_action γ, sub_eq_add_neg, SlashAction.add_slash,
    SlashAction.neg_slash]
  have hsmul : ((1 / (2 * riemannZeta 2) : ℂ) • D2 γ') ∣[(2 : ℤ)] B =
      (1 / (2 * riemannZeta 2) : ℂ) • (D2 γ' ∣[(2 : ℤ)] B) := by
    ext τ
    simp only [ModularForm.slash_apply, Pi.smul_apply, smul_eq_mul]
    dsimp [B]
    rw [mkGL2Pos_sigma_apply, mkGL2Pos_sigma_apply]
    ring
  rw [hsmul, D2_slash_upper_tri hd hg hB hmul hmat]
  abel

private lemma F_bdd_at_cusps (d : ℕ) (hd : 0 < d) {c : OnePoint ℝ}
    (hc : IsCusp c (CongruenceSubgroup.Gamma0 6 : Subgroup (GL (Fin 2) ℝ))) :
    c.IsBoundedAt (E2 ∣[(2 : ℤ)] mkGL2Pos (d : ℝ) 0 0 1 (pos_d1 d hd) - E2) 2 := by
  have hcSL : IsCusp c (Matrix.SpecialLinearGroup.mapGL ℝ).range :=
    (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hcSL]
  intro γ _
  rcases factorMat d hd γ with ⟨γ', g, b01, B11, hg, hB, hmul, hmat⟩
  rw [ModularForm.SL_slash]
  rw [F_slash_upper_tri hd hg hB hmul hmat]
  exact (upper_tri_slash_E2_bdd g b01 B11 hg hB).sub isBoundedAtImInfty_E2

private lemma F_slash_Gamma0 (d : ℕ) (hd : 0 < d) (hd6 : d ∣ 6)
    (γ : GL (Fin 2) ℝ) (hγ : γ ∈ (CongruenceSubgroup.Gamma0 6 : Subgroup (GL (Fin 2) ℝ))) :
    (E2 ∣[(2 : ℤ)] mkGL2Pos (d : ℝ) 0 0 1 (pos_d1 d hd) - E2) ∣[(2 : ℤ)] γ =
      E2 ∣[(2 : ℤ)] mkGL2Pos (d : ℝ) 0 0 1 (pos_d1 d hd) - E2 := by
  rcases Subgroup.mem_map.mp hγ with ⟨A, hA0, rfl⟩
  rw [CongruenceSubgroup.Gamma0_mem] at hA0
  have h6 : (6 : ℤ) ∣ A 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd (A 1 0) 6).mp hA0
  have hdA : (d : ℤ) ∣ A 1 0 := dvd_trans (Int.natCast_dvd_natCast.mpr hd6) h6
  have hdetA : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have hp := A.prop
    rwa [Matrix.det_fin_two] at hp
  let A' : SL(2, ℤ) :=
    ⟨!![A 0 0, (d : ℤ) * A 0 1; A 1 0 / (d : ℤ), A 1 1], by
      simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      calc A 0 0 * A 1 1 - (d : ℤ) * A 0 1 * (A 1 0 / (d : ℤ))
          = A 0 0 * A 1 1 - A 0 1 * ((d : ℤ) * (A 1 0 / (d : ℤ))) := by ring
        _ = 1 := by rw [Int.mul_ediv_cancel' hdA]; exact hdetA⟩
  have hmat : (mkGL2Pos (d : ℝ) 0 0 1 (pos_d1 d hd) : GL (Fin 2) ℝ) * (A : GL (Fin 2) ℝ) =
      (A' : GL (Fin 2) ℝ) *
        (mkGL2Pos ((d : ℤ) : ℝ) ((0 : ℤ) : ℝ) 0 ((1 : ℤ) : ℝ)
          (pos_tri_mul (d : ℤ) 0 1 (by exact_mod_cast hd) zero_lt_one) : GL (Fin 2) ℝ) := by
    ext i j
    simp only [Units.val_mul, mkGL2Pos_coe, Matrix.mul_apply, Fin.sum_univ_two, SL_coe_matrix_entry]
    fin_cases i <;> fin_cases j <;> simp [A'] <;> try ring
    exact_mod_cast (Int.ediv_mul_cancel hdA).symm
  have h := F_slash_upper_tri hd (by exact_mod_cast hd : (0 : ℤ) < d) zero_lt_one (mul_one (d : ℤ)) hmat
  have hcoe : (Matrix.SpecialLinearGroup.mapGL ℝ A : GL (Fin 2) ℝ) = (A : GL (Fin 2) ℝ) := rfl
  rw [hcoe]
  simpa [Int.cast_natCast, Int.cast_zero, Int.cast_one] using h

private noncomputable def F_form (d : ℕ) (hd : 0 < d) (hd6 : d ∣ 6) :
    ModularForm (CongruenceSubgroup.Gamma0 6 : Subgroup (GL (Fin 2) ℝ)) 2 where
  toFun := E2 ∣[(2 : ℤ)] mkGL2Pos (d : ℝ) 0 0 1 (pos_d1 d hd) - E2
  slash_action_eq' γ hγ := F_slash_Gamma0 d hd hd6 γ hγ
  holo' := (E2_mdifferentiable.slash 2 _).sub E2_mdifferentiable
  bdd_at_cusps' {_} hc := F_bdd_at_cusps d hd hc

end Part1

section Part2

private def F_coeff (d m : ℕ) : ℤ :=
  if m = 0 then (d : ℤ) - 1
  else 24 * ((ArithmeticFunction.sigma 1 m : ℤ) -
    if d ∣ m then (d : ℤ) * (ArithmeticFunction.sigma 1 (m / d) : ℤ) else 0)

private lemma F_form_apply (d : ℕ) (hd : 0 < d) (hd6 : d ∣ 6) (τ : ℍ) :
    F_form d hd hd6 τ =
      (d : ℂ) * E2 (mkGL2Pos (d : ℝ) 0 0 1 (pos_d1 d hd) • τ) - E2 τ := by
  change (E2 ∣[(2 : ℤ)] mkGL2Pos (d : ℝ) 0 0 1 (pos_d1 d hd)) τ - E2 τ = _
  rw [ModularForm.slash_apply, mkGL2Pos_sigma_apply, mkGL2Pos_det, mkGL2Pos_denom]
  simp only [mul_zero, sub_zero, mul_one,
    abs_of_pos (by exact_mod_cast hd : (0 : ℝ) < d)]
  norm_num
  ring

private lemma qParam_one_alpha (d : ℕ) (hd : 0 < d) (τ : ℍ) :
    Complex.exp (2 * ↑Real.pi * Complex.I * ((mkGL2Pos (d : ℝ) 0 0 1 (pos_d1 d hd) • τ : ℍ) : ℂ)) =
      Function.Periodic.qParam 1 (τ : ℂ) ^ d := by
  rw [mkGL2Pos_smul_coe]
  simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_add, Complex.ofReal_one, div_one]
  rw [Function.Periodic.qParam]
  simp only [Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma qParam_one_eq (τ : ℍ) :
    Complex.exp (2 * ↑Real.pi * Complex.I * (τ : ℂ)) = Function.Periodic.qParam 1 (τ : ℂ) := by
  simp [Function.Periodic.qParam]

private lemma F_form_hasSum (d : ℕ) (hd : 0 < d) (hd6 : d ∣ 6) (τ : ℍ) :
    HasSum (fun m : ℕ => (F_coeff d m : ℂ) • Function.Periodic.qParam 1 (τ : ℂ) ^ m)
      (F_form d hd hd6 τ) := by
  let α := mkGL2Pos (d : ℝ) 0 0 1 (pos_d1 d hd)
  let q := Function.Periodic.qParam 1 (τ : ℂ)
  have hE1 : HasSum (fun k : ℕ =>
      (if k = 0 then (d : ℂ) else -24 * (d : ℂ) * (ArithmeticFunction.sigma 1 k : ℂ)) • q ^ (d * k))
      ((d : ℂ) * E2 (α • τ)) := by
    have h0 := (hasSum_qExpansion_E2 (α • τ)).mul_left (d : ℂ)
    refine h0.congr_fun fun k => ?_
    rw [qParam_one_alpha d hd τ, pow_mul]
    simp only [smul_eq_mul]
    split_ifs <;> ring
  have hE1_re : HasSum (fun m : ℕ =>
      (if d ∣ m then
        (if m / d = 0 then (d : ℂ) else -24 * (d : ℂ) * (ArithmeticFunction.sigma 1 (m / d) : ℂ)) else 0) • q ^ m)
      ((d : ℂ) * E2 (α • τ)) := by
    refine (Function.Injective.hasSum_iff (mul_right_injective₀ hd.ne') ?_).mp ?_
    · intro m hm
      by_cases hdm : d ∣ m
      · exfalso; exact hm ⟨m / d, Nat.mul_div_cancel' hdm⟩
      · simp [hdm]
    · refine hE1.congr_fun fun k => ?_
      have hdvd : d ∣ d * k := dvd_mul_right d k
      dsimp only [Function.comp_def]
      rw [if_pos hdvd, Nat.mul_div_cancel_left k hd]
  have hE2 : HasSum (fun m : ℕ =>
      (if m = 0 then (1 : ℂ) else -24 * (ArithmeticFunction.sigma 1 m : ℂ)) • q ^ m) (E2 τ) := by
    refine (hasSum_qExpansion_E2 τ).congr_fun fun m => ?_
    rw [qParam_one_eq]
  rw [F_form_apply d hd hd6 τ]
  refine (hE1_re.sub hE2).congr_fun fun m => ?_
  simp only [smul_eq_mul, F_coeff]
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte, dvd_zero, Nat.zero_div, Int.cast_sub, Int.cast_natCast, Int.cast_one]
    ring
  · have hdiv0 : ¬ (m / d = 0 ∧ d ∣ m) := by
      rintro ⟨h0, hdm⟩
      exact hm (by rw [← Nat.mul_div_cancel' hdm, h0, mul_zero])
    by_cases hdm : d ∣ m
    · have hmdiv : m / d ≠ 0 := fun h0 => hdiv0 ⟨h0, hdm⟩
      simp [hm, hdm, hmdiv]
      ring
    · simp [hm, hdm]
      ring

private lemma F_form_qExpansion_coeff (d : ℕ) (hd : 0 < d) (hd6 : d ∣ 6) (m : ℕ) :
    (qExpansion 1 (F_form d hd hd6)).coeff m = (F_coeff d m : ℂ) := by
  have hper : (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 6 : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples 1
  exact (ModularFormClass.qExpansion_coeff_unique zero_lt_one hper (F_form_hasSum d hd hd6) m).symm

private noncomputable def uForm : ModularForm (CongruenceSubgroup.Gamma0 6 : Subgroup (GL (Fin 2) ℝ)) 2 :=
  (1 / 2 : ℂ) • F_form 3 (by decide) (by decide)

private noncomputable def vForm : ModularForm (CongruenceSubgroup.Gamma0 6 : Subgroup (GL (Fin 2) ℝ)) 2 :=
  (1 / 12 : ℂ) • (F_form 2 (by decide) (by decide) - uForm)

private noncomputable def wForm : ModularForm (CongruenceSubgroup.Gamma0 6 : Subgroup (GL (Fin 2) ℝ)) 2 :=
  (1 / 144 : ℂ) •
    ((4 : ℂ) • F_form 3 (by decide) (by decide) - (3 : ℂ) • F_form 2 (by decide) (by decide) -
      F_form 6 (by decide) (by decide))

private def uℤ (m : ℕ) : ℤ :=
  if m = 0 then 1 else 12 * ((ArithmeticFunction.sigma 1 m : ℤ) -
    if 3 ∣ m then 3 * (ArithmeticFunction.sigma 1 (m / 3) : ℤ) else 0)

private def vℤ (m : ℕ) : ℤ :=
  if m = 0 then 0
  else (ArithmeticFunction.sigma 1 m : ℤ) -
    (if 2 ∣ m then 4 * (ArithmeticFunction.sigma 1 (m / 2) : ℤ) else 0) +
    (if 3 ∣ m then 3 * (ArithmeticFunction.sigma 1 (m / 3) : ℤ) else 0)

private def wℤ (m : ℕ) : ℤ :=
  if m = 0 then 0
  else (if 2 ∣ m then (ArithmeticFunction.sigma 1 (m / 2) : ℤ) else 0) -
    (if 3 ∣ m then 2 * (ArithmeticFunction.sigma 1 (m / 3) : ℤ) else 0) +
    (if 6 ∣ m then (ArithmeticFunction.sigma 1 (m / 6) : ℤ) else 0)

private lemma strictPeriod_one_Gamma0 :
    (1 : ℝ) ∈ (CongruenceSubgroup.Gamma0 6 : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [CongruenceSubgroup.strictPeriods_Gamma0]
  exact AddSubgroup.mem_zmultiples 1

private lemma uForm_coeff (m : ℕ) : (qExpansion 1 uForm).coeff m = (uℤ m : ℂ) := by
  rw [uForm, FunLike.coe_smul, ModularForm.qExpansion_smul zero_lt_one strictPeriod_one_Gamma0]
  simp only [PowerSeries.coeff_smul, smul_eq_mul, F_form_qExpansion_coeff]
  dsimp [F_coeff, uℤ]
  by_cases hm : m = 0
  · simp [hm]
  · simp [hm]; ring

private lemma vForm_coeff (m : ℕ) : (qExpansion 1 vForm).coeff m = (vℤ m : ℂ) := by
  rw [vForm, FunLike.coe_smul, ModularForm.qExpansion_smul zero_lt_one strictPeriod_one_Gamma0,
    FunLike.coe_sub, ModularForm.qExpansion_sub zero_lt_one strictPeriod_one_Gamma0]
  simp only [PowerSeries.coeff_smul, map_sub, smul_eq_mul, F_form_qExpansion_coeff, uForm_coeff]
  dsimp [F_coeff, uℤ, vℤ]
  by_cases hm : m = 0
  · simp [hm]
  · by_cases h2 : 2 ∣ m <;> by_cases h3 : 3 ∣ m <;>
      (simp [hm, h2, h3]; ring)

private lemma wForm_coeff (m : ℕ) : (qExpansion 1 wForm).coeff m = (wℤ m : ℂ) := by
  rw [wForm, FunLike.coe_smul, ModularForm.qExpansion_smul zero_lt_one strictPeriod_one_Gamma0,
    FunLike.coe_sub, ModularForm.qExpansion_sub zero_lt_one strictPeriod_one_Gamma0,
    FunLike.coe_sub, ModularForm.qExpansion_sub zero_lt_one strictPeriod_one_Gamma0,
    FunLike.coe_smul, ModularForm.qExpansion_smul zero_lt_one strictPeriod_one_Gamma0,
    FunLike.coe_smul, ModularForm.qExpansion_smul zero_lt_one strictPeriod_one_Gamma0]
  simp only [PowerSeries.coeff_smul, map_sub, smul_eq_mul, F_form_qExpansion_coeff]
  dsimp [F_coeff, wℤ]
  by_cases hm : m = 0
  · simp [hm]; norm_num
  · by_cases h2 : 2 ∣ m <;> by_cases h3 : 3 ∣ m <;> by_cases h6 : 6 ∣ m <;>
      (simp [hm, h2, h3, h6]; ring)

private lemma uℤ_zero : uℤ 0 = 1 := rfl
private lemma vℤ_zero : vℤ 0 = 0 := rfl
private lemma vℤ_one : vℤ 1 = 1 := by simp [vℤ]
private lemma wℤ_zero : wℤ 0 = 0 := rfl
private lemma wℤ_one : wℤ 1 = 0 := by simp [wℤ]
private lemma wℤ_two : wℤ 2 = 1 := by simp [wℤ]

private lemma ps_mul_lead (A B : PowerSeries ℂ) (a b : ℕ → ℤ) (m n : ℕ)
    (hA : ∀ i, A.coeff i = (a i : ℂ)) (hB : ∀ i, B.coeff i = (b i : ℂ))
    (ha_lt : ∀ i < m, a i = 0) (ham : a m = 1)
    (hb_lt : ∀ i < n, b i = 0) (hbn : b n = 1) :
    ∃ c : ℕ → ℤ, (∀ i, (A * B).coeff i = (c i : ℂ)) ∧ (∀ i < m + n, c i = 0) ∧ c (m + n) = 1 := by
  refine ⟨fun k => ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, a x.1 * b x.2, ?_, ?_, ?_⟩
  · intro k
    rw [PowerSeries.coeff_mul]
    simp only [Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hA x.1, hB x.2]
  · intro k hk
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rcases lt_or_ge x.1 m with h1 | h1
    · simp [ha_lt x.1 h1]
    · have h2 : x.2 < n := by omega
      simp [hb_lt x.2 h2]
  · dsimp only
    rw [Finset.sum_eq_single (m, n)]
    · simp [ham, hbn]
    · intro x hx hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      rcases lt_or_ge x.1 m with h1 | h1
      · simp [ha_lt x.1 h1]
      · have h2 : x.2 < n := by
          by_contra hge
          have h2' : n ≤ x.2 := le_of_not_gt hge
          have hxm : x.1 = m := by omega
          have hxn : x.2 = n := by omega
          exact hne (Prod.ext hxm hxn)
        simp [hb_lt x.2 h2]
    · intro hmem
      exfalso
      exact hmem (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)

private lemma ps_pow_lead (A : PowerSeries ℂ) (a : ℕ → ℤ) (s n : ℕ)
    (hA : ∀ i, A.coeff i = (a i : ℂ))
    (ha_lt : ∀ i < s, a i = 0) (has : a s = 1) :
    ∃ c : ℕ → ℤ, (∀ i, (A ^ n).coeff i = (c i : ℂ)) ∧
      (∀ i < n * s, c i = 0) ∧ c (n * s) = 1 := by
  induction n with
  | zero =>
    refine ⟨fun i => if i = 0 then 1 else 0, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = 0 <;> simp [hi, PowerSeries.coeff_one]
    · intro i hi; simp at hi
    · simp
  | succ n ih =>
    rcases ih with ⟨c, hc, hlt, hns⟩
    rcases ps_mul_lead (A ^ n) A c a (n * s) s hc hA hlt hns ha_lt has with
      ⟨c', hc', hlt', hns'⟩
    refine ⟨c', ?_, ?_, ?_⟩
    · intro i; simpa [pow_succ] using hc' i
    · intro i hi
      apply hlt'
      rw [Nat.succ_mul] at hi
      exact hi
    · simpa [Nat.succ_mul] using hns'

private lemma monom_exists (h j : ℕ) (hj : j ≤ 12 * h + 2) :
    ∃ (M : ModularForm (CongruenceSubgroup.Gamma0 6 : Subgroup (GL (Fin 2) ℝ)) ((12 * h + 2 : ℕ) : ℤ))
      (c : ℕ → ℤ),
      (∀ i, (qExpansion 1 M).coeff i = (c i : ℂ)) ∧ (∀ i < j, c i = 0) ∧ c j = 1 := by
  by_cases heven : j % 2 = 0
  · let k : ℕ := j / 2
    have hjk : j = 2 * k := by omega
    have hk : k ≤ 6 * h + 1 := by omega
    let M0 := (uForm.pow (6 * h + 1 - k)).mul (wForm.pow k)
    have hwt : ↑(6 * h + 1 - k) * (2 : ℤ) + ↑k * (2 : ℤ) = ((12 * h + 2 : ℕ) : ℤ) := by
      omega
    let M := ModularForm.mcast hwt M0 rfl
    rcases ps_pow_lead (qExpansion 1 uForm) uℤ 0 (6 * h + 1 - k) uForm_coeff
      (fun i hi => by omega) uℤ_zero with ⟨cu, hcu, _, hcu0⟩
    rcases ps_pow_lead (qExpansion 1 wForm) wℤ 2 k wForm_coeff
      (fun i hi => by
        interval_cases i
        · exact wℤ_zero
        · exact wℤ_one)
      wℤ_two with ⟨cw, hcw, hcw_lt, hcw2⟩
    rcases ps_mul_lead _ _ cu cw 0 (k * 2) hcu hcw (fun i hi => by omega) hcu0 hcw_lt hcw2 with
      ⟨c, hc, hc_lt, hc_j⟩
    refine ⟨M, c, ?_, fun i hi => hc_lt i (by omega), by simpa [show 0 + k * 2 = j by omega] using hc_j⟩
    intro i
    have hq : qExpansion 1 M = qExpansion 1 M0 := ModularForm.qExpansion_mcast hwt rfl M0
    rw [hq, ModularForm.qExpansion_mul zero_lt_one strictPeriod_one_Gamma0,
      ModularForm.qExpansion_pow zero_lt_one strictPeriod_one_Gamma0,
      ModularForm.qExpansion_pow zero_lt_one strictPeriod_one_Gamma0]
    exact hc i
  · let k : ℕ := j / 2
    have hjk : j = 2 * k + 1 := by omega
    have hk : k ≤ 6 * h := by omega
    let M0 := ((uForm.pow (6 * h - k)).mul vForm).mul (wForm.pow k)
    have hwt : (↑(6 * h - k) * (2 : ℤ) + (2 : ℤ)) + ↑k * (2 : ℤ) = ((12 * h + 2 : ℕ) : ℤ) := by
      omega
    let M := ModularForm.mcast hwt M0 rfl
    rcases ps_pow_lead (qExpansion 1 uForm) uℤ 0 (6 * h - k) uForm_coeff
      (fun i hi => by omega) uℤ_zero with ⟨cu, hcu, _, hcu0⟩
    rcases ps_mul_lead _ _ cu vℤ 0 1 hcu vForm_coeff (fun i hi => by omega) hcu0
      (fun i hi => by interval_cases i; exact vℤ_zero) vℤ_one with ⟨cuv, hcuv, hcuv_lt, hcuv1⟩
    rcases ps_pow_lead (qExpansion 1 wForm) wℤ 2 k wForm_coeff
      (fun i hi => by
        interval_cases i
        · exact wℤ_zero
        · exact wℤ_one)
      wℤ_two with ⟨cw, hcw, hcw_lt, hcw2⟩
    rcases ps_mul_lead _ _ cuv cw 1 (k * 2) hcuv hcw hcuv_lt (by simpa using hcuv1) hcw_lt hcw2 with
      ⟨c, hc, hc_lt, hc_j⟩
    refine ⟨M, c, ?_, fun i hi => hc_lt i (by omega), by simpa [show 1 + k * 2 = j by omega] using hc_j⟩
    intro i
    have hq : qExpansion 1 M = qExpansion 1 M0 := ModularForm.qExpansion_mcast hwt rfl M0
    rw [hq, ModularForm.qExpansion_mul zero_lt_one strictPeriod_one_Gamma0,
      ModularForm.qExpansion_mul zero_lt_one strictPeriod_one_Gamma0,
      ModularForm.qExpansion_pow zero_lt_one strictPeriod_one_Gamma0,
      ModularForm.qExpansion_pow zero_lt_one strictPeriod_one_Gamma0]
    exact hc i

end Part2

section Part3

private def reps12 : Fin 12 → ZMod 6 × ZMod 6 :=
  ![(1, 0), (0, 1), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 1), (2, 3), (2, 5), (3, 1), (3, 2)]

private def isPrim6 (p : ZMod 6 × ZMod 6) : Bool :=
  Nat.gcd p.1.val (Nat.gcd p.2.val 6) == 1

private def pairTag6 (p : ZMod 6 × ZMod 6) : Fin 12 :=
  if p.1 * (reps12 0).2 - (reps12 0).1 * p.2 == 0 then 0
  else if p.1 * (reps12 1).2 - (reps12 1).1 * p.2 == 0 then 1
  else if p.1 * (reps12 2).2 - (reps12 2).1 * p.2 == 0 then 2
  else if p.1 * (reps12 3).2 - (reps12 3).1 * p.2 == 0 then 3
  else if p.1 * (reps12 4).2 - (reps12 4).1 * p.2 == 0 then 4
  else if p.1 * (reps12 5).2 - (reps12 5).1 * p.2 == 0 then 5
  else if p.1 * (reps12 6).2 - (reps12 6).1 * p.2 == 0 then 6
  else if p.1 * (reps12 7).2 - (reps12 7).1 * p.2 == 0 then 7
  else if p.1 * (reps12 8).2 - (reps12 8).1 * p.2 == 0 then 8
  else if p.1 * (reps12 9).2 - (reps12 9).1 * p.2 == 0 then 9
  else if p.1 * (reps12 10).2 - (reps12 10).1 * p.2 == 0 then 10
  else 11

private lemma pairTag6_iff (p q : ZMod 6 × ZMod 6) (hp : isPrim6 p = true) (hq : isPrim6 q = true) :
    pairTag6 p = pairTag6 q ↔ p.1 * q.2 - q.1 * p.2 = 0 := by
  revert p q hp hq
  decide

private lemma dvd_of_zmod6_val_dvd {g : ℕ} (hg6 : g ∣ 6) {a : ℤ} (hga : (g : ℤ) ∣ ((a : ZMod 6).val : ℤ)) :
    (g : ℤ) ∣ a := by
  have h6 : ((6 : ℕ) : ℤ) ∣ a - ((a : ZMod 6).val : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp
  have hg6z : (g : ℤ) ∣ ((6 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hg6
  have hdvd : (g : ℤ) ∣ a - ((a : ZMod 6).val : ℤ) := dvd_trans hg6z h6
  have hsum := dvd_add hdvd hga
  rwa [sub_add_cancel] at hsum

private lemma SL_col_prim6 (A : SL(2, ℤ)) :
    isPrim6 ((A 0 0 : ZMod 6), (A 1 0 : ZMod 6)) = true := by
  dsimp [isPrim6]
  rw [beq_iff_eq]
  set g : ℕ := Nat.gcd ((A 0 0 : ZMod 6).val) (Nat.gcd ((A 1 0 : ZMod 6).val) 6)
  have hg_dvd_a : g ∣ (A 0 0 : ZMod 6).val := Nat.gcd_dvd_left _ _
  have hg_dvd_r : g ∣ Nat.gcd ((A 1 0 : ZMod 6).val) 6 := Nat.gcd_dvd_right _ _
  have hg_dvd_c : g ∣ (A 1 0 : ZMod 6).val := dvd_trans hg_dvd_r (Nat.gcd_dvd_left _ _)
  have hg_dvd_6 : g ∣ 6 := dvd_trans hg_dvd_r (Nat.gcd_dvd_right _ _)
  have hga : (g : ℤ) ∣ A 0 0 := dvd_of_zmod6_val_dvd hg_dvd_6 (Int.natCast_dvd_natCast.mpr hg_dvd_a)
  have hgc : (g : ℤ) ∣ A 1 0 := dvd_of_zmod6_val_dvd hg_dvd_6 (Int.natCast_dvd_natCast.mpr hg_dvd_c)
  have hdetA : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    have hp := A.prop
    rwa [Matrix.det_fin_two] at hp
  have hg1z : (g : ℤ) ∣ 1 := by
    rw [← hdetA]
    exact dvd_sub (dvd_mul_of_dvd_left hga _) (dvd_mul_of_dvd_right hgc _)
  exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp hg1z)

private lemma mem_SL_iff_exists (x : 𝒮ℒ_sub) :
    ∃ A : SL(2, ℤ), (A : GL (Fin 2) ℝ) = x.1 := by
  rcases x.2 with ⟨A, hA⟩
  exact ⟨A, hA⟩

private lemma SL_mul_entry (X Y : SL(2, ℤ)) (i j : Fin 2) :
    (X * Y) i j = X i 0 * Y 0 j + X i 1 * Y 1 j := by
  have h : ((X * Y : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) i j =
      ((X : Matrix (Fin 2) (Fin 2) ℤ) * (Y : Matrix (Fin 2) (Fin 2) ℤ)) i j := by
    rw [Matrix.SpecialLinearGroup.coe_mul]
  rw [Matrix.mul_apply, Fin.sum_univ_two] at h
  exact h

private lemma SL_inv_10 (X : SL(2, ℤ)) : (X⁻¹) 1 0 = -X 1 0 := by
  simp [Matrix.SpecialLinearGroup.SL2_inv_expl]

private lemma SL_inv_11 (X : SL(2, ℤ)) : (X⁻¹) 1 1 = X 0 0 := by
  simp [Matrix.SpecialLinearGroup.SL2_inv_expl]

private lemma SL_coset_eq_iff (x y : 𝒮ℒ_sub)
    (A B : SL(2, ℤ)) (hA : (A : GL (Fin 2) ℝ) = x.1) (hB : (B : GL (Fin 2) ℝ) = y.1) :
    (QuotientGroup.mk x :
        ↥𝒮ℒ_sub ⧸ (CongruenceSubgroup.Gamma0 6 : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ_sub) =
      QuotientGroup.mk y ↔
      (A 0 0 : ZMod 6) * (B 1 0 : ZMod 6) - (B 0 0 : ZMod 6) * (A 1 0 : ZMod 6) = 0 := by
  rw [QuotientGroup.eq]
  change (x.1⁻¹ * y.1) ∈ (CongruenceSubgroup.Gamma0 6 : Subgroup (GL (Fin 2) ℝ)) ↔ _
  rw [← hA, ← hB]
  have hAB : (A : GL (Fin 2) ℝ)⁻¹ * (B : GL (Fin 2) ℝ) = ((A⁻¹ * B : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
    simp
  rw [hAB]
  have hinv : (A⁻¹ * B : SL(2, ℤ)) 1 0 = A 0 0 * B 1 0 - B 0 0 * A 1 0 := by
    rw [SL_mul_entry, SL_inv_10, SL_inv_11]
    ring
  constructor
  · intro hmem
    rcases Subgroup.mem_map.mp hmem with ⟨C, hC0, hCeq⟩
    have hmat : ((C : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
        (((A⁻¹ * B : SL(2, ℤ)) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) :=
      congrArg (fun M : GL (Fin 2) ℝ => (M : Matrix (Fin 2) (Fin 2) ℝ)) hCeq
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) hmat
    have h10R : (C 1 0 : ℝ) = ((A⁻¹ * B : SL(2, ℤ)) 1 0 : ℝ) := h10
    have h10Z : C 1 0 = (A⁻¹ * B : SL(2, ℤ)) 1 0 := by exact_mod_cast h10R
    rw [CongruenceSubgroup.Gamma0_mem] at hC0
    rw [h10Z, hinv] at hC0
    push_cast at hC0
    exact hC0
  · intro hzero
    refine Subgroup.mem_map.mpr ⟨A⁻¹ * B, ?_, rfl⟩
    rw [CongruenceSubgroup.Gamma0_mem, hinv]
    push_cast
    exact hzero

private lemma index_gamma0_6_le_12 :
    Nat.card (↥𝒮ℒ_sub ⧸
      (CongruenceSubgroup.Gamma0 6 : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ_sub) ≤ 12 := by
  let Q := ↥𝒮ℒ_sub ⧸
    (CongruenceSubgroup.Gamma0 6 : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ_sub
  let repSL : ↥𝒮ℒ_sub → SL(2, ℤ) :=
    fun x => Classical.choose (mem_SL_iff_exists x)
  have hrepSL : ∀ x, (repSL x : GL (Fin 2) ℝ) = x.1 :=
    fun x => Classical.choose_spec (mem_SL_iff_exists x)
  let rawTag : ↥𝒮ℒ_sub → Fin 12 :=
    fun x => pairTag6 ((repSL x 0 0 : ZMod 6), (repSL x 1 0 : ZMod 6))
  have hraw : ∀ x y, (QuotientGroup.mk x : Q) = QuotientGroup.mk y ↔ rawTag x = rawTag y := by
    intro x y
    rw [SL_coset_eq_iff x y (repSL x) (repSL y) (hrepSL x) (hrepSL y)]
    exact (pairTag6_iff _ _ (SL_col_prim6 (repSL x)) (SL_col_prim6 (repSL y))).symm
  let f : Q → Fin 12 := Quotient.lift rawTag (fun x y h => (hraw x y).mp (Quotient.sound h))
  have hf_inj : Function.Injective f := by
    intro q1 q2 hq
    refine Quotient.inductionOn₂ q1 q2 (fun x y hxy => ?_) hq
    exact (hraw x y).mpr hxy
  exact (Nat.card_le_card_of_injective f hf_inj).trans_eq (Nat.card_fin 12)

private lemma Gamma_6_conj_mem_Gamma0_6 (α : ↥𝒮ℒ_sub)
    (γ : GL (Fin 2) ℝ)
    (hγ : γ ∈ (CongruenceSubgroup.Gamma 6 : Subgroup (GL (Fin 2) ℝ))) :
    α.1⁻¹ * γ * α.1 ∈ (CongruenceSubgroup.Gamma0 6 : Subgroup (GL (Fin 2) ℝ)) := by
  rcases mem_SL_iff_exists α with ⟨A, hA⟩
  rcases Subgroup.mem_map.mp hγ with ⟨G, hG6, rfl⟩
  rw [CongruenceSubgroup.Gamma_mem] at hG6
  rcases hG6 with ⟨h00, h01, h10, h11⟩
  have hconj : α.1⁻¹ * (𝒮ℒ_hom G) * α.1 =
      ((A⁻¹ * G * A : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
    rw [← hA]
    change (𝒮ℒ_hom A)⁻¹ * (𝒮ℒ_hom G) * (𝒮ℒ_hom A) = 𝒮ℒ_hom (A⁻¹ * G * A)
    simp only [map_mul, map_inv]
  rw [hconj]
  refine Subgroup.mem_map.mpr ⟨A⁻¹ * G * A, ?_, rfl⟩
  rw [CongruenceSubgroup.Gamma0_mem]
  have hentry : (A⁻¹ * G * A : SL(2, ℤ)) 1 0 =
      -A 1 0 * (G 0 0 * A 0 0 + G 0 1 * A 1 0) + A 0 0 * (G 1 0 * A 0 0 + G 1 1 * A 1 0) := by
    rw [SL_mul_entry, SL_mul_entry, SL_mul_entry, SL_inv_10, SL_inv_11]
    ring
  rw [hentry]
  push_cast
  rw [h00, h01, h10, h11]
  ring

private lemma Gamma_6_le_SL :
    (CongruenceSubgroup.Gamma 6 : Subgroup (GL (Fin 2) ℝ)) ≤ 𝒮ℒ_sub := by
  intro g hg
  rcases Subgroup.mem_map.mp hg with ⟨G, _, rfl⟩
  exact ⟨G, rfl⟩

private noncomputable def quotientForm {k : ℤ}
    (f : ModularForm (CongruenceSubgroup.Gamma0 6 : Subgroup (GL (Fin 2) ℝ)) k)
    (q : ↥𝒮ℒ_sub ⧸
      (CongruenceSubgroup.Gamma0 6 : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ_sub) :
    ModularForm (CongruenceSubgroup.Gamma 6 : Subgroup (GL (Fin 2) ℝ)) k where
  toFun := SlashInvariantForm.quotientFunc f q
  slash_action_eq' γ hγ := by
    refine Quotient.inductionOn q (fun α => ?_)
    change (SlashInvariantForm.quotientFunc f ⟦α⟧) ∣[k] γ = SlashInvariantForm.quotientFunc f ⟦α⟧
    rw [SlashInvariantForm.quotientFunc_mk]
    rw [← SlashAction.slash_mul]
    have hconj : α.1⁻¹ * γ = (α.1⁻¹ * γ * α.1) * α.1⁻¹ := by group
    rw [hconj, SlashAction.slash_mul]
    have hf_eq := f.slash_action_eq' _ (Gamma_6_conj_mem_Gamma0_6 α γ hγ)
    change (⇑f ∣[k] (α.1⁻¹ * γ * α.1)) = ⇑f at hf_eq
    rw [hf_eq]
  holo' := by
    refine Quotient.inductionOn q (fun α => ?_)
    simpa [SlashInvariantForm.quotientFunc_mk] using f.holo'.slash k α.1⁻¹
  bdd_at_cusps' {c} hc := by
    refine Quotient.inductionOn q (fun α => ?_)
    rw [SlashInvariantForm.quotientFunc_mk]
    have hcSL : IsCusp c 𝒮ℒ_sub :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hcSL]
    intro δ _
    rw [ModularForm.SL_slash, ← SlashAction.slash_mul]
    rcases mem_SL_iff_exists α with ⟨A, hA⟩
    have hmul : α.1⁻¹ * (δ : GL (Fin 2) ℝ) = ((A⁻¹ * δ : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
      rw [← hA]
      change (𝒮ℒ_hom A)⁻¹ * (𝒮ℒ_hom δ) = 𝒮ℒ_hom (A⁻¹ * δ)
      simp only [map_mul, map_inv]
    rw [hmul, ← ModularForm.SL_slash]
    exact ModularFormClass.bdd_at_infty_slash f (A⁻¹ * δ)

private noncomputable def restrictGamma6 {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (hΓ : (CongruenceSubgroup.Gamma 6 : Subgroup (GL (Fin 2) ℝ)) ≤ Γ)
    (f : ModularForm Γ k) :
    ModularForm (CongruenceSubgroup.Gamma 6 : Subgroup (GL (Fin 2) ℝ)) k where
  toFun := f
  slash_action_eq' γ hγ := f.slash_action_eq' γ (hΓ hγ)
  holo' := f.holo'
  bdd_at_cusps' {_} hc := f.bdd_at_cusps' (hc.mono hΓ)

private lemma strictPeriod_six_Gamma :
    (6 : ℝ) ∈ (CongruenceSubgroup.Gamma 6 : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [CongruenceSubgroup.strictPeriods_Gamma]
  exact AddSubgroup.mem_zmultiples (6 : ℝ)

private lemma strictPeriod_one_SL :
    (1 : ℝ) ∈ 𝒮ℒ_sub.strictPeriods := by
  have hSL : 𝒮ℒ_sub =
      Subgroup.map 𝒮ℒ_hom (CongruenceSubgroup.Gamma0 1) := by
    ext g
    simp only [𝒮ℒ_hom, Subgroup.mem_map, MonoidHom.mem_range]
    exact ⟨fun ⟨A, hA⟩ => ⟨A, CongruenceSubgroup.Gamma0_mem.mpr (Subsingleton.elim _ 0), hA⟩,
      fun ⟨A, _, hA⟩ => ⟨A, hA⟩⟩
  rw [hSL, CongruenceSubgroup.strictPeriods_Gamma0]
  exact AddSubgroup.mem_zmultiples 1

private lemma qExpansion_six_one_const :
    AnalyticAt ℂ (cuspFunction 6 (fun _ : ℍ => (1 : ℂ))) 0 ∧
      qExpansion 6 (fun _ : ℍ => (1 : ℂ)) = 1 := by
  let c1 : ModularForm (CongruenceSubgroup.Gamma 6 : Subgroup (GL (Fin 2) ℝ)) 0 :=
    ModularForm.const 1
  have hc1_eq : (c1 : ℍ → ℂ) = fun _ => (1 : ℂ) := rfl
  have han : AnalyticAt ℂ (cuspFunction 6 (fun _ : ℍ => (1 : ℂ))) 0 := by
    rw [← hc1_eq]
    exact ModularFormClass.analyticAt_cuspFunction_zero c1
      (by norm_num : (0 : ℝ) < 6) strictPeriod_six_Gamma
  refine ⟨han, ?_⟩
  ext m
  have hsum : ∀ τ : ℍ, HasSum
      (fun k : ℕ => (if k = 0 then (1 : ℂ) else 0) • Function.Periodic.qParam 6 (τ : ℂ) ^ k)
      (c1 τ) := by
    intro τ
    have h0 : HasSum (fun k : ℕ => if k = 0 then (1 : ℂ) else 0) 1 :=
      hasSum_single 0 fun k hk => if_neg hk
    refine h0.congr_fun fun k => ?_
    by_cases hk : k = 0 <;> simp [hk]
  have hcoeff := (ModularFormClass.qExpansion_coeff_unique (by norm_num : (0 : ℝ) < 6)
    strictPeriod_six_Gamma (f := c1) hsum m).symm
  rw [← hc1_eq, hcoeff]
  by_cases hm : m = 0 <;> simp [hm, PowerSeries.coeff_one]

private lemma qExpansion_six_prod {k : ℤ}
    (f : ModularForm (CongruenceSubgroup.Gamma0 6 : Subgroup (GL (Fin 2) ℝ)) k)
    (s : Finset (↥𝒮ℒ_sub ⧸
      (CongruenceSubgroup.Gamma0 6 : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ_sub)) :
    AnalyticAt ℂ (cuspFunction 6 (fun τ => ∏ q ∈ s, SlashInvariantForm.quotientFunc f q τ)) 0 ∧
      qExpansion 6 (fun τ => ∏ q ∈ s, SlashInvariantForm.quotientFunc f q τ) =
        ∏ q ∈ s, qExpansion 6 (SlashInvariantForm.quotientFunc f q) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using qExpansion_six_one_const
  | @insert a s ha ih =>
    have hfun : (fun τ => ∏ q ∈ insert a s, SlashInvariantForm.quotientFunc f q τ) =
        SlashInvariantForm.quotientFunc f a *
          (fun τ => ∏ q ∈ s, SlashInvariantForm.quotientFunc f q τ) := by
      ext τ
      exact Finset.prod_insert ha
    have ha_an : AnalyticAt ℂ (cuspFunction 6 (SlashInvariantForm.quotientFunc f a)) 0 :=
      ModularFormClass.analyticAt_cuspFunction_zero (quotientForm f a)
        (by norm_num : (0 : ℝ) < 6) strictPeriod_six_Gamma
    have hs_an : AnalyticAt ℂ
        (cuspFunction 6 (fun τ => ∏ q ∈ s, SlashInvariantForm.quotientFunc f q τ)) 0 := ih.1
    rw [hfun]
    refine ⟨?_, ?_⟩
    · rw [UpperHalfPlane.cuspFunction_mul ha_an.continuousAt hs_an.continuousAt]
      exact ha_an.mul hs_an
    · rw [UpperHalfPlane.qExpansion_mul ha_an hs_an, ih.2, Finset.prod_insert ha]

private lemma qExpansion_six_of_one {wk : ℤ}
    (F : ModularForm (CongruenceSubgroup.Gamma 6 : Subgroup (GL (Fin 2) ℝ)) wk)
    (hsum1 : ∀ τ : ℍ,
      HasSum (fun k : ℕ => (qExpansion 1 ⇑F).coeff k • Function.Periodic.qParam 1 (τ : ℂ) ^ k) (F τ))
    (m : ℕ) :
    (qExpansion 6 ⇑F).coeff m = if 6 ∣ m then (qExpansion 1 ⇑F).coeff (m / 6) else 0 := by
  have hsum6 : ∀ τ : ℍ, HasSum
      (fun m : ℕ => (if 6 ∣ m then (qExpansion 1 ⇑F).coeff (m / 6) else 0) •
        Function.Periodic.qParam 6 (τ : ℂ) ^ m) (F τ) := by
    intro τ
    have hqpow : Function.Periodic.qParam 1 (τ : ℂ) = Function.Periodic.qParam 6 (τ : ℂ) ^ 6 := by
      simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, ← Complex.exp_nat_mul]
      congr 1
      norm_num
      ring
    have h0 : HasSum (fun k : ℕ =>
        (qExpansion 1 ⇑F).coeff k • Function.Periodic.qParam 6 (τ : ℂ) ^ (6 * k)) (F τ) := by
      refine (hsum1 τ).congr_fun fun k => ?_
      rw [hqpow, pow_mul]
    refine (Function.Injective.hasSum_iff (mul_right_injective₀ (by norm_num : (6 : ℕ) ≠ 0)) ?_).mp ?_
    · intro n hn
      by_cases h6n : 6 ∣ n
      · exfalso; exact hn ⟨n / 6, Nat.mul_div_cancel' h6n⟩
      · simp [h6n]
    · refine h0.congr_fun fun k => ?_
      have hdvd : 6 ∣ 6 * k := dvd_mul_right 6 k
      dsimp only [Function.comp_def]
      rw [if_pos hdvd, Nat.mul_div_cancel_left k (by norm_num : 0 < 6)]
  exact (ModularFormClass.qExpansion_coeff_unique (by norm_num : (0 : ℝ) < 6)
    strictPeriod_six_Gamma (f := F) hsum6 m).symm

private lemma sturm_gamma0_6 (h : ℕ)
    (f : ModularForm (CongruenceSubgroup.Gamma0 6 : Subgroup (GL (Fin 2) ℝ)) ((12 * h + 2 : ℕ) : ℤ))
    (hf : ∀ n ≤ 12 * h + 2, (qExpansion 1 f).coeff n = 0) :
    f = 0 := by
  let Q := ↥𝒮ℒ_sub ⧸ (CongruenceSubgroup.Gamma0 6 : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ_sub
  let instF : Fintype Q := Fintype.ofFinite Q
  classical
  let N0 := ModularForm.norm 𝒮ℒ_sub f
  let q0 : Q := QuotientGroup.mk (1 : ↥𝒮ℒ_sub)
  have hq0_eq : SlashInvariantForm.quotientFunc f q0 = ⇑f := by
    change SlashInvariantForm.quotientFunc f (QuotientGroup.mk (1 : ↥𝒮ℒ_sub)) = ⇑f
    rw [SlashInvariantForm.quotientFunc_mk]
    simp [SlashAction.slash_one]
  let fq0 : ModularForm (CongruenceSubgroup.Gamma 6 : Subgroup (GL (Fin 2) ℝ)) ((12 * h + 2 : ℕ) : ℤ) :=
    quotientForm f q0
  have hfq0_coe : (fq0 : ℍ → ℂ) = ⇑f := hq0_eq
  have hf_sum1 : ∀ τ : ℍ,
      HasSum (fun k => (qExpansion 1 ⇑fq0).coeff k • Function.Periodic.qParam 1 (τ : ℂ) ^ k) (fq0 τ) := by
    intro τ
    rw [hfq0_coe]
    exact UpperHalfPlane.hasSum_qExpansion zero_lt_one
      (SlashInvariantFormClass.periodic_comp_ofComplex f strictPeriod_one_Gamma0)
      (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f) τ
  have hf6 : ∀ m < 6 * (12 * h + 3), (qExpansion 6 ⇑f).coeff m = 0 := by
    intro m hm
    rw [← hfq0_coe, qExpansion_six_of_one fq0 hf_sum1 m]
    split_ifs with h6m
    · rw [hfq0_coe]
      exact hf (m / 6) (by omega)
    · rfl
  have ⟨_, hprod2⟩ := qExpansion_six_prod f (Finset.univ : Finset Q)
  have hN0_fun : (N0 : ℍ → ℂ) = fun τ => ∏ q ∈ (Finset.univ : Finset Q), SlashInvariantForm.quotientFunc f q τ := by
    ext τ
    change (∏ q : Q, SlashInvariantForm.quotientFunc f q) τ = _
    simp only [Finset.prod_apply]
  have hN_q6 : qExpansion 6 ⇑N0 =
      qExpansion 6 ⇑f * ∏ q ∈ (Finset.univ : Finset Q).erase q0, qExpansion 6 (SlashInvariantForm.quotientFunc f q) := by
    rw [hN0_fun, hprod2]
    rw [← Finset.mul_prod_erase (Finset.univ : Finset Q) _ (Finset.mem_univ q0), hq0_eq]
  have hN6_lt : ∀ m < 6 * (12 * h + 3), (qExpansion 6 ⇑N0).coeff m = 0 := by
    intro m hm
    rw [hN_q6, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hx1 : x.1 < 6 * (12 * h + 3) := by omega
    simp [hf6 x.1 hx1]
  let N6 := restrictGamma6 Gamma_6_le_SL N0
  have hN6_coe : (N6 : ℍ → ℂ) = ⇑N0 := rfl
  have hN_sum1 : ∀ τ : ℍ,
      HasSum (fun k => (qExpansion 1 ⇑N6).coeff k • Function.Periodic.qParam 1 (τ : ℂ) ^ k) (N6 τ) := by
    intro τ
    rw [hN6_coe]
    exact UpperHalfPlane.hasSum_qExpansion zero_lt_one
      (SlashInvariantFormClass.periodic_comp_ofComplex N0 strictPeriod_one_SL)
      (ModularFormClass.holo N0) (ModularFormClass.bdd_at_infty N0) τ
  have hN1_le : ∀ k ≤ 12 * h + 2, (qExpansion 1 ⇑N0).coeff k = 0 := by
    intro k hk
    have h6k := hN6_lt (6 * k) (by omega)
    rw [← hN6_coe, qExpansion_six_of_one N6 hN_sum1 (6 * k)] at h6k
    have hdvd : 6 ∣ 6 * k := dvd_mul_right 6 k
    simpa [hdvd, hN6_coe] using h6k
  let wt : ℕ := (12 * h + 2) * Nat.card Q
  have hwt_eq : ((12 * h + 2 : ℕ) : ℤ) * ↑(Nat.card Q) = (wt : ℤ) :=
    (Int.natCast_mul (12 * h + 2) (Nat.card Q)).symm
  let N : ModularForm 𝒮ℒ_sub (wt : ℤ) := ModularForm.mcast hwt_eq N0 rfl
  have hN_q1 : qExpansion 1 ⇑N = qExpansion 1 ⇑N0 := ModularForm.qExpansion_mcast hwt_eq rfl N0
  have hord : (↑(12 * h + 3) : ℕ∞) ≤ (qExpansion 1 ⇑N).order := by
    refine PowerSeries.nat_le_order _ _ fun i hi => ?_
    rw [hN_q1]
    exact hN1_le i (by omega)
  have hcard : Nat.card Q ≤ 12 := index_gamma0_6_le_12
  have hdiv : wt / 12 ≤ 12 * h + 2 := by
    have hle : wt ≤ 12 * (12 * h + 2) := by
      dsimp [wt]
      nlinarith [hcard]
    exact Nat.div_le_of_le_mul hle
  have hsturm : (↑(wt / 12) : ℕ∞) < (qExpansion 1 ⇑N).order :=
    lt_of_lt_of_le (ENat.natCast_lt_natCast.mpr (by omega)) hord
  have hN_zero : N = 0 := ModularForm.sturm_bound_levelOne_nat hsturm
  have hN0_zero : N0 = 0 := by
    ext τ
    have h1 : (N : ℍ → ℂ) τ = (N0 : ℍ → ℂ) τ := rfl
    rw [← h1, hN_zero]
  exact DFunLike.coe_injective ((ModularForm.norm_eq_zero_iff 𝒮ℒ_sub f).mp hN0_zero)

end Part3

section Part4

private theorem H2_proof :
    ∀ (h : ℕ)
      (g : ModularForm (CongruenceSubgroup.Gamma0 6 : Subgroup (GL (Fin 2) ℝ)) ((12 * h + 2 : ℕ) : ℤ))
      (b : ℕ → ℤ),
      (∀ n, (UpperHalfPlane.qExpansion 1 g).coeff n = (b n : ℂ)) →
      (∀ n ≤ 12 * h + 2, (b n : ZMod 2) = 0) →
      ∀ n, (b n : ZMod 2) = 0 := by
  intro h g b hb hb_mod
  have hstep : ∀ k ≤ 12 * h + 3,
      ∃ (fk : ModularForm (CongruenceSubgroup.Gamma0 6 : Subgroup (GL (Fin 2) ℝ)) ((12 * h + 2 : ℕ) : ℤ))
        (ck : ℕ → ℤ),
        (∀ n, (UpperHalfPlane.qExpansion 1 fk).coeff n = (ck n : ℂ)) ∧
        (∀ i < k, ck i = 0) ∧
        (∀ n, (ck n : ZMod 2) = (b n : ZMod 2)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨g, b, hb, fun i hi => by omega, fun _ => rfl⟩
    | succ k ih =>
      intro hk_le
      rcases ih (by omega) with ⟨fk, ck, hfk, hlt, hmod⟩
      rcases monom_exists h k (by omega) with ⟨Mk, mk, hMk, hmk_lt, hmk_k⟩
      refine ⟨fk - (ck k : ℂ) • Mk, fun n => ck n - ck k * mk n, ?_, ?_, ?_⟩
      · intro n
        rw [FunLike.coe_sub, ModularForm.qExpansion_sub zero_lt_one strictPeriod_one_Gamma0,
          FunLike.coe_smul, ModularForm.qExpansion_smul zero_lt_one strictPeriod_one_Gamma0]
        simp only [map_sub, PowerSeries.coeff_smul, smul_eq_mul, hfk n, hMk n]
        push_cast
        ring
      · intro i hi
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hik | rfl
        · simp [hlt i hik, hmk_lt i hik]
        · simp [hmk_k]
      · intro n
        have hck : (ck k : ZMod 2) = 0 := by
          rw [hmod k]
          exact hb_mod k (by omega)
        push_cast
        rw [hmod n, hck, zero_mul, sub_zero]
  rcases hstep (12 * h + 3) le_rfl with ⟨f_end, c_end, hf_end, hc_lt, hc_mod⟩
  have hf_zero : f_end = 0 := sturm_gamma0_6 h f_end fun n hn => by
    rw [hf_end n, hc_lt n (by omega), Int.cast_zero]
  intro n
  have hcn : (c_end n : ℂ) = 0 := by
    have hz := ModularFormClass.qExpansion_coeff_unique zero_lt_one strictPeriod_one_Gamma0
      (f := f_end) (c := fun _ => (0 : ℂ))
      (fun τ => by rw [hf_zero]; simp) n
    rw [← hf_end n, ← hz]
  have hcnZ : c_end n = 0 := Int.cast_eq_zero.mp hcn
  rw [← hc_mod n, hcnZ, Int.cast_zero]

end Part4


theorem OMA.solution : OMA.R_PartitionParity_ono_swaminathan_odd_bound_R1_H2_R1.H2 := H2_proof
