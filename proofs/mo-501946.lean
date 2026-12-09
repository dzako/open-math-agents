import OMAStatements.S_mo_501946
import Mathlib

/-!
Put both expansions together: index set Fin m ⊕ Fin n, functions w = (u, u'), z = (v, v'),
Gram matrix G a b = ∫ z a * w b. With the selection matrices R1, R2 and D1 = R1ᵀ R1,
D2 = R2ᵀ R2, Sylvester gives kernelDet u v = det (1 + D1 G) and kernelDet u' v' = det (1 + D2 G).
The kernel identity gives G D1 G = G D2 G (linearity of the integral). Hence with
N = (D1 - D2) G we get (1 + D2 G)(1 + N) = 1 + D1 G and N² = 0, so det (1 + N) = 1
(the characteristic polynomial of a nilpotent real matrix is X^card).
-/

open MeasureTheory in
open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_501946.main := by
  classical
  intro X _ _ _ _ μ _ m n u v u' v' hK
  have hfin : IsFiniteMeasureOnCompacts μ :=
    isFiniteMeasure_iff_isFiniteMeasureOnCompacts_of_compactSpace.1 inferInstance
  have hint : ∀ f : X → ℝ, Continuous f → Integrable f μ := fun f hf =>
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hsum : ∀ (φ ψ : X → ℝ), Continuous φ → Continuous ψ → ∀ (p : ℕ) (a b : Fin p → C(X, ℝ)),
      ∑ i, (∫ y, φ y * a i y ∂μ) * (∫ x, b i x * ψ x ∂μ) =
        ∫ x, (∫ y, φ y * ∑ i, a i y * b i x ∂μ) * ψ x ∂μ := by
    intro φ ψ hφ hψ p a b
    have hin : ∀ x, ∫ y, φ y * ∑ i, a i y * b i x ∂μ = ∑ i, (∫ y, φ y * a i y ∂μ) * b i x := by
      intro x
      calc ∫ y, φ y * ∑ i, a i y * b i x ∂μ = ∫ y, ∑ i, φ y * a i y * b i x ∂μ := by
            congr 1
            funext y
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
        _ = ∑ i, ∫ y, φ y * a i y * b i x ∂μ :=
            integral_finsetSum _ fun i _ => hint _ (by fun_prop)
        _ = ∑ i, (∫ y, φ y * a i y ∂μ) * b i x :=
            Finset.sum_congr rfl fun i _ => integral_mul_const (b i x) (fun y => φ y * a i y)
    calc ∑ i, (∫ y, φ y * a i y ∂μ) * (∫ x, b i x * ψ x ∂μ)
        = ∑ i, ∫ x, (∫ y, φ y * a i y ∂μ) * (b i x * ψ x) ∂μ :=
          Finset.sum_congr rfl fun i _ => (integral_const_mul _ _).symm
      _ = ∫ x, ∑ i, (∫ y, φ y * a i y ∂μ) * (b i x * ψ x) ∂μ :=
          (integral_finsetSum _ fun i _ => hint _ (by fun_prop)).symm
      _ = ∫ x, (∫ y, φ y * ∑ i, a i y * b i x ∂μ) * ψ x ∂μ := by
          congr 1
          funext x
          rw [hin x, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  have KEY : ∀ φ ψ : X → ℝ, Continuous φ → Continuous ψ →
      ∑ i, (∫ y, φ y * u i y ∂μ) * (∫ x, v i x * ψ x ∂μ) =
        ∑ k, (∫ y, φ y * u' k y ∂μ) * (∫ x, v' k x * ψ x ∂μ) := by
    intro φ ψ hφ hψ
    rw [hsum φ ψ hφ hψ m u v, hsum φ ψ hφ hψ n u' v']
    simp_rw [hK]
  obtain ⟨G, hG⟩ : ∃ G : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ,
      G = Matrix.of fun a b => ∫ x, Sum.elim v v' a x * Sum.elim u u' b x ∂μ := ⟨_, rfl⟩
  obtain ⟨R1, hR1⟩ : ∃ R1 : Matrix (Fin m) (Fin m ⊕ Fin n) ℝ,
      R1 = Matrix.of fun i a => if Sum.inl i = a then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨R2, hR2⟩ : ∃ R2 : Matrix (Fin n) (Fin m ⊕ Fin n) ℝ,
      R2 = Matrix.of fun k a => if Sum.inr k = a then 1 else 0 := ⟨_, rfl⟩
  have hs1 : ∀ (f : Fin m ⊕ Fin n → ℝ) i, ∑ c, R1 i c * f c = f (Sum.inl i) := by
    intro f i
    simp [hR1]
  have hs1' : ∀ (f : Fin m ⊕ Fin n → ℝ) i, ∑ c, f c * R1 i c = f (Sum.inl i) := by
    intro f i
    simp [hR1]
  have hs2 : ∀ (f : Fin m ⊕ Fin n → ℝ) k, ∑ c, R2 k c * f c = f (Sum.inr k) := by
    intro f k
    simp [hR2]
  have hs2' : ∀ (f : Fin m ⊕ Fin n → ℝ) k, ∑ c, f c * R2 k c = f (Sum.inr k) := by
    intro f k
    simp [hR2]
  have hR1G : ∀ i c, (R1 * G) i c = G (Sum.inl i) c := fun i c => by
    rw [Matrix.mul_apply]
    exact hs1 (fun b => G b c) i
  have hR2G : ∀ k c, (R2 * G) k c = G (Sum.inr k) c := fun k c => by
    rw [Matrix.mul_apply]
    exact hs2 (fun b => G b c) k
  have hGR1 : ∀ a i, (G * R1ᵀ) a i = G a (Sum.inl i) := fun a i => by
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    exact hs1' (fun b => G a b) i
  have hGR2 : ∀ a k, (G * R2ᵀ) a k = G a (Sum.inr k) := fun a k => by
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    exact hs2' (fun b => G a b) k
  have hdet1 : OMA.S_mo_501946.kernelDet μ u v = (1 + R1ᵀ * R1 * G).det := by
    have hM : (Matrix.of fun i j => ∫ x, v i x * u j x ∂μ : Matrix (Fin m) (Fin m) ℝ) =
        R1 * G * R1ᵀ := by
      ext i j
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply, hR1G]
      refine Eq.trans ?_ (hs1' (fun c => G (Sum.inl i) c) j).symm
      rw [hG]
      rfl
    unfold OMA.S_mo_501946.kernelDet
    rw [hM, Matrix.det_one_add_mul_comm, ← Matrix.mul_assoc]
  have hdet2 : OMA.S_mo_501946.kernelDet μ u' v' = (1 + R2ᵀ * R2 * G).det := by
    have hM : (Matrix.of fun i j => ∫ x, v' i x * u' j x ∂μ : Matrix (Fin n) (Fin n) ℝ) =
        R2 * G * R2ᵀ := by
      ext i j
      rw [Matrix.mul_apply]
      simp only [Matrix.transpose_apply, hR2G]
      refine Eq.trans ?_ (hs2' (fun c => G (Sum.inr i) c) j).symm
      rw [hG]
      rfl
    unfold OMA.S_mo_501946.kernelDet
    rw [hM, Matrix.det_one_add_mul_comm, ← Matrix.mul_assoc]
  have hGEG : G * (R1ᵀ * R1) * G = G * (R2ᵀ * R2) * G := by
    have e1 : G * (R1ᵀ * R1) * G = G * R1ᵀ * (R1 * G) := by simp only [Matrix.mul_assoc]
    have e2 : G * (R2ᵀ * R2) * G = G * R2ᵀ * (R2 * G) := by simp only [Matrix.mul_assoc]
    rw [e1, e2]
    ext a c
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [hGR1, hR1G, hGR2, hR2G]
    rw [hG]
    exact KEY (⇑(Sum.elim v v' a : C(X, ℝ))) (⇑(Sum.elim u u' c : C(X, ℝ)))
      (Sum.elim v v' a).continuous
      (Sum.elim u u' c).continuous
  obtain ⟨D1, hD1⟩ : ∃ D1, D1 = R1ᵀ * R1 := ⟨_, rfl⟩
  obtain ⟨D2, hD2⟩ : ∃ D2, D2 = R2ᵀ * R2 := ⟨_, rfl⟩
  rw [← hD1] at hdet1 hGEG
  rw [← hD2] at hdet2 hGEG
  have hfac : (1 + D2 * G) * (1 + (D1 - D2) * G) = 1 + D1 * G := by
    have h0 : D2 * G * ((D1 - D2) * G) = 0 := by
      rw [show D2 * G * ((D1 - D2) * G) = D2 * (G * D1 * G - G * D2 * G) by noncomm_ring, hGEG,
        sub_self, mul_zero]
    calc (1 + D2 * G) * (1 + (D1 - D2) * G)
        = 1 + D1 * G + D2 * G * ((D1 - D2) * G) := by noncomm_ring
      _ = 1 + D1 * G := by rw [h0, add_zero]
  have hN : (D1 - D2) * G * ((D1 - D2) * G) = 0 := by
    rw [show (D1 - D2) * G * ((D1 - D2) * G) = (D1 - D2) * (G * D1 * G - G * D2 * G) by
      noncomm_ring, hGEG, sub_self, mul_zero]
  have hnil1 : ∀ N : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ, N * N = 0 → (1 + N).det = 1 := by
    intro N hN0
    have hnil : IsNilpotent N := ⟨2, by rw [pow_two]; exact hN0⟩
    have hcp : N.charpoly = Polynomial.X ^ Fintype.card (Fin m ⊕ Fin n) :=
      sub_eq_zero.1 (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hnil).eq_zero
    have h := Matrix.eval_charpoly N (-1)
    rw [hcp, Polynomial.eval_pow, Polynomial.eval_X, map_neg, map_one,
      show (-1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) - N = -(1 + N) by abel,
      Matrix.det_neg] at h
    have hne : ((-1 : ℝ) ^ Fintype.card (Fin m ⊕ Fin n)) ≠ 0 := pow_ne_zero _ (by norm_num)
    exact mul_left_cancel₀ hne (h.symm.trans (mul_one _).symm)
  rw [hdet1, hdet2, ← hfac, Matrix.det_mul, hnil1 _ hN, mul_one]
