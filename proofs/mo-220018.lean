import OMAStatements.S_mo_220018

/-!
# Proof for MathOverflow 220018

Let `M = productAB κ x G = G * D + (1 - G) * (1 - D)` where `D = blockD κ x`.
1. Disproof of `SpectralDetermination`: take `d = 2, c = 1, κ = 1`, `x = ![2, 0]`, so `D = diag(1, 0)`.
   Choosing `G = diag(1, 0)` and `H = diag(0, 1)` gives `G.charpoly = H.charpoly = X * (X - 1)`,
   yet `productAB 1 x G = 1` (`charpoly = (X - 1)^2`) and `productAB 1 x H = 0` (`charpoly = X^2`).
2. Spectral disk bound: observe `2 • M - 1 = (2 • G - 1) * (2 • D - 1)`.
   For `z ∈ spectrum ℂ M`, pick an eigenvector `v ≠ 0` with `M *ᵥ v = z • v`, so
   `(2 * z - 1) • v = (2 • G - 1) *ᵥ ((2 • D - 1) *ᵥ v)`.
   Using the spectral decomposition of `G`, each real eigenvalue `l` of `G` lies in
   `spectrum ℝ (G.map Complex.ofRealHom)`, giving `|2 * l - 1| ≤ R` and hence operator-norm
   bound `‖2 • G - 1‖₂ ≤ R`. On each block `j`, `2 • D_j - 1` is either `-I` or
   `(1 - 2κ/r) I + (2κ/r³) x_j x_jᵀ`, whose Euclidean norm squared is bounded by `1` via
   Cauchy–Schwarz and `(1 - 2c)² + 4c(1 - c) = 1`. Multiplying gives `‖2 * z - 1‖ ≤ R`.
-/

namespace OMA.S_mo_220018_Proof

open Matrix
open scoped BigOperators
open OMA.S_mo_220018 (blockNorm blockD productAB SpectralDetermination)

private lemma blockD_ex :
    blockD (1 : ℝ) (![fun _ : Fin 1 => (2 : ℝ), fun _ : Fin 1 => 0]) =
      Matrix.diagonal (fun p : Fin 2 × Fin 1 => if p.1 = 0 then (1 : ℝ) else 0) := by
  have hbn0 : blockNorm (![fun _ : Fin 1 => (2 : ℝ), fun _ : Fin 1 => 0]) 0 = 2 := by
    simp [blockNorm]
  have hbn1 : blockNorm (![fun _ : Fin 1 => (2 : ℝ), fun _ : Fin 1 => 0]) 1 = 0 := by
    simp [blockNorm]
  ext p q
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b
  · simp [blockD, hbn0]; norm_num
  · simp [blockD]
  · simp [blockD]
  · simp [blockD, hbn1]

private lemma not_spectralDetermination : ¬ SpectralDetermination := by
  intro hSD
  let x : Fin 2 → Fin 1 → ℝ := ![fun _ => 2, fun _ => 0]
  have hx : ∀ j : Fin 2, blockNorm x j ≠ 1 := by
    intro j
    fin_cases j
    · simp [blockNorm, x]
    · simp [blockNorm, x]
  let G : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
    Matrix.diagonal (fun p => if p.1 = 0 then 1 else 0)
  let H : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ :=
    Matrix.diagonal (fun p => if p.1 = 1 then 1 else 0)
  have hG : G.PosSemidef := Matrix.PosSemidef.diagonal fun p => by
    rcases p with ⟨i, _⟩; fin_cases i <;> norm_num
  have h1G : (1 - G).PosSemidef := by
    have hdiag : (1 - G) = Matrix.diagonal (fun p : Fin 2 × Fin 1 => if p.1 = 0 then (0 : ℝ) else 1) := by
      ext p q; rcases p with ⟨i, a⟩; rcases q with ⟨j, b⟩
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [G]
    rw [hdiag]
    exact Matrix.PosSemidef.diagonal fun p => by rcases p with ⟨i, _⟩; fin_cases i <;> norm_num
  have hH : H.PosSemidef := Matrix.PosSemidef.diagonal fun p => by
    rcases p with ⟨i, _⟩; fin_cases i <;> norm_num
  have h1H : (1 - H).PosSemidef := by
    have hdiag : (1 - H) = Matrix.diagonal (fun p : Fin 2 × Fin 1 => if p.1 = 1 then (0 : ℝ) else 1) := by
      ext p q; rcases p with ⟨i, a⟩; rcases q with ⟨j, b⟩
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [H]
    rw [hdiag]
    exact Matrix.PosSemidef.diagonal fun p => by rcases p with ⟨i, _⟩; fin_cases i <;> norm_num
  have hchar : G.charpoly = H.charpoly := by
    rw [Matrix.charpoly_diagonal, Matrix.charpoly_diagonal]
    rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
    simp [Fin.prod_univ_two, mul_comm]
  have hEq := hSD 2 1 (by norm_num) (by norm_num) 1 zero_lt_one x hx G H hG h1G hH h1H hchar
  have hpG : productAB 1 x G = 1 := by
    unfold productAB
    change G * blockD 1 (![fun _ : Fin 1 => (2 : ℝ), fun _ : Fin 1 => 0]) +
      (1 - G) * (1 - blockD 1 (![fun _ : Fin 1 => (2 : ℝ), fun _ : Fin 1 => 0])) = 1
    rw [blockD_ex]
    ext p q; rcases p with ⟨i, a⟩; rcases q with ⟨j, b⟩
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [G, Matrix.mul_apply, Fintype.sum_prod_type]
  have hpH : productAB 1 x H = 0 := by
    unfold productAB
    change H * blockD 1 (![fun _ : Fin 1 => (2 : ℝ), fun _ : Fin 1 => 0]) +
      (1 - H) * (1 - blockD 1 (![fun _ : Fin 1 => (2 : ℝ), fun _ : Fin 1 => 0])) = 0
    rw [blockD_ex]
    ext p q; rcases p with ⟨i, a⟩; rcases q with ⟨j, b⟩
    fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [H, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [hpG, hpH] at hEq
  have hEval := congrArg (fun P : Polynomial ℝ => P.eval 0) hEq
  have h1c : (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ).charpoly.eval 0 = 1 := by
    rw [← Matrix.diagonal_one, Matrix.charpoly_diagonal]
    simp
  have h0c : (0 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ).charpoly.eval 0 = 0 := by
    have hz : (0 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℝ) = Matrix.diagonal (fun _ => 0) := by
      ext; simp
    rw [hz, Matrix.charpoly_diagonal]
    simp
  rw [h1c, h0c] at hEval
  norm_num at hEval

private lemma two_productAB_sub_one {d c : ℕ} (κ : ℝ) (x : Fin d → Fin c → ℝ)
    (G : Matrix (Fin d × Fin c) (Fin d × Fin c) ℝ) :
    (2 : ℝ) • productAB κ x G - 1 = ((2 : ℝ) • G - 1) * ((2 : ℝ) • blockD κ x - 1) := by
  unfold productAB
  rw [two_smul, two_smul, two_smul]
  noncomm_ring

private noncomputable def N2 {n : Type*} [Fintype n] (w : n → ℂ) : ℝ :=
  ∑ i, Complex.normSq (w i)

private lemma N2_eq_dotProduct_re {n : Type*} [Fintype n] (w : n → ℂ) :
    N2 w = (star w ⬝ᵥ w).re := by
  simp only [N2, dotProduct, Complex.re_sum, Pi.star_apply, Complex.star_def,
    Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma N2_unitary_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℂ} (hQ : star Q * Q = 1) (w : n → ℂ) :
    N2 (Q *ᵥ w) = N2 w := by
  rw [N2_eq_dotProduct_re, N2_eq_dotProduct_re]
  congr 1
  calc star (Q *ᵥ w) ⬝ᵥ (Q *ᵥ w)
      = (star w ᵥ* star Q) ⬝ᵥ (Q *ᵥ w) := by rw [Matrix.star_mulVec, Matrix.star_eq_conjTranspose]
    _ = star w ⬝ᵥ (star Q *ᵥ (Q *ᵥ w)) := (Matrix.dotProduct_mulVec _ _ _).symm
    _ = star w ⬝ᵥ ((star Q * Q) *ᵥ w) := by rw [Matrix.mulVec_mulVec]
    _ = star w ⬝ᵥ w := by rw [hQ, Matrix.one_mulVec]

private lemma real_block_contract {c : ℕ} (w u : Fin c → ℝ) (κ r : ℝ)
    (hκ : 0 < κ) (hkr : κ < r) (hr2 : r ^ 2 = ∑ a, w a ^ 2) :
    ∑ a, ((1 - 2 * κ / r) * u a + (2 * κ / r ^ 3) * w a * (∑ b, w b * u b)) ^ 2 ≤
      ∑ a, u a ^ 2 := by
  set α : ℝ := 1 - 2 * κ / r
  set β : ℝ := 2 * κ / r ^ 3
  set t : ℝ := ∑ a, w a * u a
  have hr0 : r ≠ 0 := (lt_trans hκ hkr).ne'
  have hsum : ∑ a, (α * u a + β * w a * t) ^ 2 =
      α ^ 2 * (∑ a, u a ^ 2) + (2 * α * β + β ^ 2 * r ^ 2) * t ^ 2 := by
    have hexp : ∀ a : Fin c, (α * u a + β * w a * t) ^ 2 =
        α ^ 2 * u a ^ 2 + (2 * α * β * t) * (w a * u a) + (β ^ 2 * t ^ 2) * w a ^ 2 := fun a => by
      ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, ← hr2]
    change α ^ 2 * (∑ a, u a ^ 2) + 2 * α * β * t * t + β ^ 2 * t ^ 2 * r ^ 2 =
      α ^ 2 * (∑ a, u a ^ 2) + (2 * α * β + β ^ 2 * r ^ 2) * t ^ 2
    ring
  have hcoeff_nn : 0 ≤ 2 * α * β + β ^ 2 * r ^ 2 := by
    have hid : 2 * α * β + β ^ 2 * r ^ 2 = 4 * κ * (r - κ) / r ^ 4 := by
      dsimp [α, β]
      field_simp
      ring
    rw [hid]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (pow_nonneg (lt_trans hκ hkr).le 4)
  have hcs : t ^ 2 ≤ r ^ 2 * ∑ a, u a ^ 2 := by
    rw [hr2]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w u
  have hbound : α ^ 2 * (∑ a, u a ^ 2) + (2 * α * β + β ^ 2 * r ^ 2) * t ^ 2 ≤
      (α ^ 2 + (2 * α * β + β ^ 2 * r ^ 2) * r ^ 2) * (∑ a, u a ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hcs hcoeff_nn
    linarith
  have hone : α ^ 2 + (2 * α * β + β ^ 2 * r ^ 2) * r ^ 2 = 1 := by
    dsimp [α, β]
    field_simp
    ring
  rw [hsum]
  calc α ^ 2 * (∑ a, u a ^ 2) + (2 * α * β + β ^ 2 * r ^ 2) * t ^ 2
      ≤ (α ^ 2 + (2 * α * β + β ^ 2 * r ^ 2) * r ^ 2) * (∑ a, u a ^ 2) := hbound
    _ = ∑ a, u a ^ 2 := by rw [hone, one_mul]

private lemma N2_D_mulVec_le {d c : ℕ} (κ : ℝ) (hκ : 0 < κ) (x : Fin d → Fin c → ℝ)
    (v : Fin d × Fin c → ℂ) :
    N2 (((2 : ℝ) • blockD κ x - 1).map Complex.ofRealHom *ᵥ v) ≤ N2 v := by
  let D := blockD κ x
  let DC := ((2 : ℝ) • D - 1).map Complex.ofRealHom
  change N2 (DC *ᵥ v) ≤ N2 v
  unfold N2
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : κ < blockNorm x j
  · set r := blockNorm x j
    have hr0 : 0 < r := lt_trans hκ hj
    have hr2 : r ^ 2 = ∑ a : Fin c, (x j a) ^ 2 := by
      dsimp [r, blockNorm]
      exact Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)
    have hentry : ∀ a : Fin c, (DC *ᵥ v) (j, a) =
        ((1 - 2 * κ / r : ℝ) : ℂ) * v (j, a) +
          ((2 * κ / r ^ 3 : ℝ) : ℂ) * ((x j a : ℝ) : ℂ) *
            (∑ b : Fin c, ((x j b : ℝ) : ℂ) * v (j, b)) := by
      intro a
      change ∑ p : Fin d × Fin c, DC (j, a) p * v p = _
      rw [Fintype.sum_prod_type]
      have hother : ∀ j' : Fin d, j' ≠ j →
          (∑ b : Fin c, DC (j, a) (j', b) * v (j', b)) = 0 := fun j' hj' => by
        refine Finset.sum_eq_zero fun b _ => ?_
        have hD0 : D (j, a) (j', b) = 0 := by simp [D, blockD, hj'.symm]
        have h10 : (1 : Matrix (Fin d × Fin c) (Fin d × Fin c) ℝ) (j, a) (j', b) = 0 := by
          simp [hj'.symm]
        simp [DC, hD0, h10]
      rw [Finset.sum_eq_single j (fun j' _ hj' => hother j' hj') (fun h => (h (Finset.mem_univ j)).elim)]
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
      have hdiag_entry : ∀ b : Fin c, DC (j, a) (j, b) =
          ((1 - 2 * κ / r : ℝ) : ℂ) * (if a = b then 1 else 0) +
            ((2 * κ / r ^ 3 : ℝ) : ℂ) * ((x j a : ℝ) : ℂ) * ((x j b : ℝ) : ℂ) := by
        intro b
        have hD_val : D (j, a) (j, b) =
            (if a = b then 1 else 0) - κ / r * ((if a = b then 1 else 0) - x j a * x j b / r ^ 2) := by
          simp [D, blockD, hj, r]
        have h1_val : (1 : Matrix (Fin d × Fin c) (Fin d × Fin c) ℝ) (j, a) (j, b) =
            if a = b then 1 else 0 := by
          simp [Matrix.one_apply]
        have hDC_c : DC (j, a) (j, b) = (((2 : ℝ) • D - 1) (j, a) (j, b) : ℂ) := rfl
        rw [hDC_c]
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hD_val, h1_val]
        split_ifs
        · push_cast; field_simp; ring
        · push_cast; field_simp; ring
      simp_rw [hdiag_entry, add_mul, Finset.sum_add_distrib, mul_assoc]
      congr 1
      · simp [← Finset.mul_sum, ite_mul, one_mul, zero_mul]
      · simp [← Finset.mul_sum, mul_assoc]
    have hre_sum : ∑ a : Fin c, ((DC *ᵥ v) (j, a)).re ^ 2 ≤ ∑ a : Fin c, (v (j, a)).re ^ 2 := by
      have hcongr : ∀ a : Fin c, ((DC *ᵥ v) (j, a)).re =
          (1 - 2 * κ / r) * (v (j, a)).re +
            (2 * κ / r ^ 3) * x j a * (∑ b : Fin c, x j b * (v (j, b)).re) := by
        intro a
        rw [hentry a]
        simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, zero_add, Complex.re_sum]
      simp_rw [hcongr]
      exact real_block_contract (x j) (fun a => (v (j, a)).re) κ r hκ hj hr2
    have him_sum : ∑ a : Fin c, ((DC *ᵥ v) (j, a)).im ^ 2 ≤ ∑ a : Fin c, (v (j, a)).im ^ 2 := by
      have hcongr : ∀ a : Fin c, ((DC *ᵥ v) (j, a)).im =
          (1 - 2 * κ / r) * (v (j, a)).im +
            (2 * κ / r ^ 3) * x j a * (∑ b : Fin c, x j b * (v (j, b)).im) := by
        intro a
        rw [hentry a]
        simp only [Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, zero_add, Complex.im_sum]
      simp_rw [hcongr]
      exact real_block_contract (x j) (fun a => (v (j, a)).im) κ r hκ hj hr2
    have hns : ∀ z : ℂ, Complex.normSq z = z.re ^ 2 + z.im ^ 2 := fun z => by
      simp [Complex.normSq_apply, sq]
    simp_rw [hns, Finset.sum_add_distrib]
    linarith
  · have hneg : ∀ a : Fin c, (DC *ᵥ v) (j, a) = -v (j, a) := by
      intro a
      change ∑ p : Fin d × Fin c, DC (j, a) p * v p = -v (j, a)
      rw [Fintype.sum_prod_type]
      have hD0 : ∀ p : Fin d × Fin c, D (j, a) p = 0 := fun p => by
        simp [D, blockD, hj]
      have hDC_eq : ∀ p : Fin d × Fin c, DC (j, a) p =
          if (j, a) = p then (-1 : ℂ) else 0 := fun p => by
        have h0 := hD0 p
        change (Complex.ofRealHom (2 * D (j, a) p - (1 : Matrix _ _ ℝ) (j, a) p)) = _
        rw [h0, Matrix.one_apply]
        split_ifs <;> simp
      simp_rw [hDC_eq]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne : (j, a) ≠ (j', b) := fun h => hj' (congrArg Prod.fst h).symm
        simp [hne]
      · intro h; exact (h (Finset.mem_univ j)).elim
    refine le_of_eq (Finset.sum_congr rfl fun a _ => ?_)
    rw [hneg a, Complex.normSq_neg]

private lemma N2_G_mulVec_le {d c : ℕ} (G : Matrix (Fin d × Fin c) (Fin d × Fin c) ℝ)
    (hG : G.PosSemidef) (R : ℝ) (hR : 0 ≤ R)
    (hspec : ∀ l ∈ spectrum ℝ (G.map Complex.ofRealHom), |2 * l - 1| ≤ R)
    (w : Fin d × Fin c → ℂ) :
    N2 (((2 : ℝ) • G - 1).map Complex.ofRealHom *ᵥ w) ≤ R ^ 2 * N2 w := by
  let n := Fin d × Fin c
  have hGh : G.IsHermitian := hG.1
  let U : Matrix n n ℝ := (hGh.eigenvectorUnitary : Matrix n n ℝ)
  let ev : n → ℝ := hGh.eigenvalues
  have hU_mul : U * star U = 1 := congrArg Subtype.val (mul_inv_cancel hGh.eigenvectorUnitary)
  have hU_mul' : star U * U = 1 := congrArg Subtype.val (inv_mul_cancel hGh.eigenvectorUnitary)
  have hspec_eq : G = U * Matrix.diagonal ev * star U := by
    have hs := hGh.spectral_theorem
    simpa [U, ev, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using hs
  have hev_bound : ∀ i : n, |2 * ev i - 1| ≤ R := by
    intro i
    refine hspec (ev i) ?_
    let u : n → ℝ := U *ᵥ Pi.single i 1
    have hu0 : u ≠ 0 := by
      intro hu
      have h1 : (star U * U) *ᵥ Pi.single i (1 : ℝ) = Pi.single i 1 := by
        rw [hU_mul', Matrix.one_mulVec]
      rw [← Matrix.mulVec_mulVec] at h1
      change star U *ᵥ u = Pi.single i 1 at h1
      rw [hu, Matrix.mulVec_zero] at h1
      have h01 := congrFun h1 i
      simp at h01
    have hGu : G *ᵥ u = ev i • u := by
      calc G *ᵥ u = (U * Matrix.diagonal ev * star U) *ᵥ (U *ᵥ Pi.single i 1) := by rw [hspec_eq]
        _ = U *ᵥ (Matrix.diagonal ev *ᵥ ((star U * U) *ᵥ Pi.single i 1)) := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = U *ᵥ (Matrix.diagonal ev *ᵥ Pi.single i 1) := by rw [hU_mul', Matrix.one_mulVec]
        _ = U *ᵥ (ev i • Pi.single i 1) := by
              congr 1; ext j; simp [Matrix.mulVec_diagonal, Pi.single_apply, mul_comm]; split_ifs with h <;> simp [h]
        _ = ev i • u := by rw [Matrix.mulVec_smul]
    let uC : n → ℂ := fun j => (u j : ℂ)
    have huC0 : uC ≠ 0 := by
      intro h
      apply hu0
      ext j
      exact Complex.ofReal_injective (congrFun h j)
    have hGCu : (G.map Complex.ofRealHom) *ᵥ uC = (ev i : ℂ) • uC := by
      ext j
      have hj := congrFun hGu j
      have hjC := congrArg (fun r : ℝ => (r : ℂ)) hj
      simpa [uC, Matrix.mulVec, dotProduct] using hjC
    intro hunit
    rcases hunit with ⟨unit, hunit_eq⟩
    have hzero : (algebraMap ℝ (Matrix n n ℂ) (ev i) - G.map Complex.ofRealHom) *ᵥ uC = 0 := by
      ext k
      rw [Matrix.sub_mulVec, hGCu, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      simp [Complex.real_smul]
    have hinv : (unit : Matrix n n ℂ) *ᵥ uC = 0 := by
      rw [hunit_eq]
      exact hzero
    have hu_eq0 : uC = 0 := by
      calc uC = ((unit⁻¹ : Units (Matrix n n ℂ)) : Matrix n n ℂ) *ᵥ ((unit : Matrix n n ℂ) *ᵥ uC) := by
              rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
        _ = 0 := by rw [hinv, Matrix.mulVec_zero]
    exact huC0 hu_eq0
  have h2G_eq : (2 : ℝ) • G - 1 = U * Matrix.diagonal (fun i => 2 * ev i - 1) * star U := by
    calc (2 : ℝ) • G - 1
        = (2 : ℝ) • (U * Matrix.diagonal ev * star U) - U * (1 : Matrix n n ℝ) * star U := by
            rw [hspec_eq, Matrix.mul_one, hU_mul]
      _ = U * ((2 : ℝ) • Matrix.diagonal ev - 1) * star U := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun i => 2 * ev i - 1) * star U := by
            congr 1; congr 1
            ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]; split_ifs <;> ring
  let UC : Matrix n n ℂ := U.map Complex.ofRealHom
  let eigC : Matrix n n ℂ := Matrix.diagonal (fun i => ((2 * ev i - 1 : ℝ) : ℂ))
  have hUC_mul1 : star UC * UC = 1 := by
    ext i j
    have h := congrFun (congrFun hU_mul' i) j
    have hC := congrArg (fun r : ℝ => (r : ℂ)) h
    simp only [UC, Matrix.mul_apply, Matrix.star_apply, Complex.ofRealHom_eq_coe, Complex.star_def,
      Complex.conj_ofReal, Matrix.map_apply, Matrix.one_apply] at hC ⊢
    split_ifs at hC ⊢ <;> simpa using hC
  have hUC_mul2 : UC * star UC = 1 := by
    ext i j
    have h := congrFun (congrFun hU_mul i) j
    have hC := congrArg (fun r : ℝ => (r : ℂ)) h
    simp only [UC, Matrix.mul_apply, Matrix.star_apply, Complex.ofRealHom_eq_coe, Complex.star_def,
      Complex.conj_ofReal, Matrix.map_apply, Matrix.one_apply] at hC ⊢
    split_ifs at hC ⊢ <;> simpa using hC
  have hGC_eq : ((2 : ℝ) • G - 1).map Complex.ofRealHom = UC * eigC * star UC := by
    ext i j
    have h := congrFun (congrFun h2G_eq i) j
    have hC := congrArg (fun r : ℝ => (r : ℂ)) h
    simpa [UC, eigC, Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply] using hC
  rw [hGC_eq]
  simp only [← Matrix.mulVec_mulVec]
  rw [N2_unitary_mulVec hUC_mul1]
  have heig_le : N2 (eigC *ᵥ (star UC *ᵥ w)) ≤ R ^ 2 * N2 (star UC *ᵥ w) := by
    unfold N2
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [eigC, Matrix.mulVec_diagonal, Complex.normSq_mul, Complex.normSq_ofReal]
    have hsq : (2 * ev i - 1) ^ 2 ≤ R ^ 2 := by
      have habs := hev_bound i
      nlinarith [sq_abs (2 * ev i - 1), abs_nonneg (2 * ev i - 1)]
    have hmul : (2 * ev i - 1) * (2 * ev i - 1) ≤ R ^ 2 := by linarith [sq (2 * ev i - 1)]
    exact mul_le_mul_of_nonneg_right hmul (Complex.normSq_nonneg _)
  have hstar_mul : star (star UC) * star UC = 1 := by simpa using hUC_mul2
  rw [N2_unitary_mulVec hstar_mul] at heig_le
  exact heig_le

private lemma spectral_disk_bound (d c : ℕ) (hd : 0 < d) (hc : 0 < c)
    (κ : ℝ) (hκ : 0 < κ) (x : Fin d → Fin c → ℝ) (hx : ∀ j, blockNorm x j ≠ κ)
    (G : Matrix (Fin d × Fin c) (Fin d × Fin c) ℝ)
    (hG : G.PosSemidef) (h1G : (1 - G).PosSemidef)
    (R : ℝ) (hR : 0 ≤ R)
    (hspec : ∀ l ∈ spectrum ℝ (G.map Complex.ofRealHom), |2 * l - 1| ≤ R)
    (z : ℂ) (hz : z ∈ spectrum ℂ ((productAB κ x G).map Complex.ofRealHom)) :
    ‖2 * z - 1‖ ≤ R := by
  let n := Fin d × Fin c
  let M : Matrix n n ℝ := productAB κ x G
  let MC : Matrix n n ℂ := M.map Complex.ofRealHom
  change z ∈ spectrum ℂ MC at hz
  have hdet : (z • (1 : Matrix n n ℂ) - MC).det = 0 := by
    by_contra hne
    apply hz
    change IsUnit (algebraMap ℂ (Matrix n n ℂ) z - MC)
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
  obtain ⟨v, hv0, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hv_eig : MC *ᵥ v = z • v := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_mul
    exact hv_mul.symm
  have h2MC : (2 : ℂ) • MC - 1 =
      ((2 : ℝ) • G - 1).map Complex.ofRealHom * ((2 : ℝ) • blockD κ x - 1).map Complex.ofRealHom := by
    have h2 := two_productAB_sub_one κ x G
    ext i j
    have h := congrArg (fun A : Matrix n n ℝ => (A i j : ℂ)) h2
    simp only [M, MC, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
      Matrix.map_apply, Complex.ofRealHom_eq_coe, smul_eq_mul] at h ⊢
    push_cast at h ⊢
    split_ifs at h ⊢ <;> simpa using h
  have hv2 : (((2 : ℝ) • G - 1).map Complex.ofRealHom *ᵥ
      (((2 : ℝ) • blockD κ x - 1).map Complex.ofRealHom *ᵥ v)) = (2 * z - 1) • v := by
    rw [Matrix.mulVec_mulVec, ← h2MC]
    ext i
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv_eig, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hN2_pos : 0 < N2 v := by
    rcases Function.ne_iff.mp hv0 with ⟨i, hi⟩
    unfold N2
    refine Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  have hN2_lhs : N2 ((2 * z - 1) • v) = ‖2 * z - 1‖ ^ 2 * N2 v := by
    unfold N2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.normSq_eq_norm_sq]
    ring
  have hN2_rhs : N2 (((2 : ℝ) • G - 1).map Complex.ofRealHom *ᵥ
      (((2 : ℝ) • blockD κ x - 1).map Complex.ofRealHom *ᵥ v)) ≤ R ^ 2 * N2 v := by
    calc N2 (((2 : ℝ) • G - 1).map Complex.ofRealHom *ᵥ
            (((2 : ℝ) • blockD κ x - 1).map Complex.ofRealHom *ᵥ v))
        ≤ R ^ 2 * N2 (((2 : ℝ) • blockD κ x - 1).map Complex.ofRealHom *ᵥ v) :=
          N2_G_mulVec_le G hG R hR hspec _
      _ ≤ R ^ 2 * N2 v :=
          mul_le_mul_of_nonneg_left (N2_D_mulVec_le κ hκ x v) (sq_nonneg R)
  rw [hv2, hN2_lhs] at hN2_rhs
  have hsq_le : ‖2 * z - 1‖ ^ 2 ≤ R ^ 2 :=
    le_of_mul_le_mul_right hN2_rhs hN2_pos
  nlinarith [norm_nonneg (2 * z - 1)]

end OMA.S_mo_220018_Proof

theorem OMA.solution : type_of% @OMA.S_mo_220018.main :=
  ⟨OMA.S_mo_220018_Proof.not_spectralDetermination,
    OMA.S_mo_220018_Proof.spectral_disk_bound⟩
