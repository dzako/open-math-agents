import OMAStatements.S_mo_151040

namespace OMA.Aux_mo151040

open OMA.S_mo_151040

lemma sumrec {V : Type*} [AddCommGroup V] [Module ℝ V] (α : ℝ) (f : ℕ → V) (t : ℕ) :
    ∑ i ∈ Finset.Icc 1 (t + 1), (α * (1 - α) ^ (t + 1 - i)) • f i =
      (1 - α) • ∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) • f i + α • f (t + 1) := by
  rw [Finset.sum_Icc_succ_top (by omega), Finset.smul_sum]
  have : ∀ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t + 1 - i)) • f i =
      (1 - α) • ((α * (1 - α) ^ (t - i)) • f i) := by
    intro i hi
    have hi' := Finset.mem_Icc.mp hi
    have : t + 1 - i = (t - i) + 1 := by omega
    rw [this, smul_smul]; congr 1; ring
  rw [Finset.sum_congr rfl this]
  simp

lemma psd {N : ℕ} (α : ℝ) (x : ℕ → Fin N → ℝ) (m : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (h0 : 0 < α) (h1 : α ≤ 1) (hC : C.PosSemidef) (t : ℕ) :
    (state α x m C t).2.PosSemidef := by
  induction t with
  | zero => simpa [state] using hC
  | succ t ih =>
    simp only [state, step]
    refine Matrix.PosSemidef.smul (ih.add (Matrix.PosSemidef.smul ?_ h0.le)) (by linarith)
    simpa using Matrix.posSemidef_vecMulVec_self_star (x (t + 1) - (state α x m C t).1)

lemma core {N : ℕ} (α : ℝ) (x : ℕ → Fin N → ℝ) (m : Fin N → ℝ)
    (C : Matrix (Fin N) (Fin N) ℝ) (t : ℕ) :
    ((1 - α) ^ t + ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) = 1) ∧
    ((state α x m C t).1 = (1 - α) ^ t • m + ∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) • x i) ∧
    ((state α x m C t).2 = (1 - α) ^ t • (C + Matrix.vecMulVec m m) +
        ∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) • Matrix.vecMulVec (x i) (x i)
        - Matrix.vecMulVec (state α x m C t).1 (state α x m C t).1) := by
  induction t with
  | zero => simp [state]
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have e1 := sumrec α (fun _ => (1:ℝ)) t
    have e2 := sumrec α x t
    have e3 := sumrec α (fun i => Matrix.vecMulVec (x i) (x i)) t
    simp only [smul_eq_mul, mul_one] at e1
    refine ⟨?_, ?_, ?_⟩
    · rw [e1, pow_succ]
      have : (1 - α) ^ t * (1 - α) + ((1 - α) * ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) + α) = (1-α) * ((1 - α) ^ t + ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i)) + α := by ring
      rw [this, h1]; ring
    · rw [e2, pow_succ]
      simp only [state, step]
      rw [h2]
      ext j
      simp [Pi.add_apply, Finset.sum_apply]
      ring
    · rw [e3, pow_succ]
      have hμ : (state α x m C (t+1)).1 = (state α x m C t).1 + α • (x (t+1) - (state α x m C t).1) := rfl
      have hS : (state α x m C (t+1)).2 = (1 - α) • ((state α x m C t).2 + α • Matrix.vecMulVec (x (t+1) - (state α x m C t).1) (x (t+1) - (state α x m C t).1)) := rfl
      rw [hS, hμ, h3]
      generalize (state α x m C t).1 = μ
      generalize ∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) • Matrix.vecMulVec (x i) (x i) = B
      generalize (1 - α) ^ t = q
      generalize x (t + 1) = y
      ext j k
      simp [Matrix.vecMulVec_apply, Matrix.add_apply]
      ring

lemma alg (p W X1 X2 Y m1 m2 mu1 mu2 : ℝ) (hW : p + W = 1) (h1 : mu1 = p * m1 + X1)
    (h2 : mu2 = p * m2 + X2) :
    p * (m1 - mu1) * (m2 - mu2) + (Y - mu2 * X1 - mu1 * X2 + mu1 * mu2 * W) =
      p * (m1 * m2) + Y - mu1 * mu2 := by
  have : W = 1 - p := by linarith
  subst this h1 h2
  ring

end OMA.Aux_mo151040

theorem OMA.solution : type_of% @OMA.S_mo_151040.main := by
  intro N α x m C h0 h1 hC t
  obtain ⟨hw, hmu, hS⟩ := OMA.Aux_mo151040.core α x m C t
  refine ⟨hw, hmu, ?_, OMA.Aux_mo151040.psd α x m C h0 h1 hC t⟩
  show (OMA.S_mo_151040.state α x m C t).2 = _
  generalize hμ : (OMA.S_mo_151040.state α x m C t).1 = μ at hmu hS ⊢
  rw [hS]
  ext j k
  have hj := congrFun hmu j
  have hk := congrFun hmu k
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hj hk
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Matrix.sum_apply, smul_eq_mul, Pi.sub_apply]
  have e : ∀ i, (α * (1 - α) ^ (t - i)) * ((x i j - μ j) * (x i k - μ k)) =
      (α * (1 - α) ^ (t - i)) * (x i j * x i k) - μ k * ((α * (1 - α) ^ (t - i)) * x i j)
      - μ j * ((α * (1 - α) ^ (t - i)) * x i k) + μ j * μ k * (α * (1 - α) ^ (t - i)) := by
    intro i; ring
  rw [Finset.sum_congr rfl (fun i _ => e i)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have := OMA.Aux_mo151040.alg ((1 - α) ^ t) (∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i))
    (∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) * x i j)
    (∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) * x i k)
    (∑ i ∈ Finset.Icc 1 t, (α * (1 - α) ^ (t - i)) * (x i j * x i k)) (m j) (m k) (μ j) (μ k)
    hw hj hk
  have hs : ∑ i ∈ Finset.Icc 1 t, α * (1 - α) ^ (t - i) = α * ∑ i ∈ Finset.Icc 1 t, (1 - α) ^ (t - i) := by
    rw [Finset.mul_sum]
  linear_combination (-1 : ℝ) * this + (μ j * μ k) * hs
