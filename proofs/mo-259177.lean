import OMAStatements.S_mo_259177
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_259177.main := by
  intro n z hn hz S hS
  classical
  set K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {z} with hK
  have hzK : z ∈ K := IntermediateField.mem_adjoin_simple_self ℚ z
  have hzint : IsIntegral ℚ z := (hz.isIntegral hn).tower_top
  haveI : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hzint
  let zK : K := ⟨z, hzK⟩
  let α : K := ∑ i ∈ S, zK ^ i.val
  have hαval : (α : ℂ) = ∑ i ∈ S, z ^ i.val := by simp [α, zK]
  have hα0 : α ≠ 0 := by
    intro h; apply hS; rw [← hαval, h]; rfl
  have hzKn : zK ^ n = 1 := Subtype.ext (by simp [zK, hz.pow_eq_one])
  have hzKint : IsIntegral ℤ zK :=
    IsIntegral.of_pow hn (by rw [hzKn]; exact isIntegral_one)
  have hαint : IsIntegral ℤ α := IsIntegral.sum _ (fun i _ => hzKint.pow _)
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hαint)
  have hN0 : Algebra.norm ℚ α ≠ 0 := (Algebra.norm_ne_zero_iff).mpr hα0
  have hm0 : m ≠ 0 := by rintro rfl; apply hN0; rw [← hm]; simp
  have hN1 : (1 : ℝ) ≤ ‖(algebraMap ℚ ℂ (Algebra.norm ℚ α))‖ := by
    rw [← hm]
    have : ‖(algebraMap ℚ ℂ (algebraMap ℤ ℚ m))‖ = |(m : ℝ)| := by simp
    rw [this]
    exact_mod_cast Int.one_le_abs hm0
  rw [Algebra.norm_eq_prod_embeddings ℚ ℂ α] at hN1
  have hbound : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ α‖ ≤ S.card := by
    intro σ
    have hσz : ‖σ zK‖ = 1 := by
      have : (σ zK) ^ n = 1 := by rw [← map_pow, hzKn, map_one]
      exact Complex.norm_eq_one_of_pow_eq_one this hn.ne'
    calc ‖σ α‖ = ‖∑ i ∈ S, (σ zK) ^ i.val‖ := by simp [α, map_sum, map_pow]
      _ ≤ ∑ i ∈ S, ‖(σ zK) ^ i.val‖ := norm_sum_le _ _
      _ = S.card := by simp [norm_pow, hσz]
  let σ₀ : K →ₐ[ℚ] ℂ := K.val
  have hσ₀ : σ₀ α = ∑ i ∈ S, z ^ i.val := hαval
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ σ₀), norm_mul, hσ₀] at hN1
  have hcard : Fintype.card (K →ₐ[ℚ] ℂ) = n.totient := by
    rw [AlgHom.card, IntermediateField.adjoin.finrank hzint,
      ← Polynomial.cyclotomic_eq_minpoly_rat hz hn, Polynomial.natDegree_cyclotomic]
  have hprod : ‖∏ σ ∈ Finset.univ.erase σ₀, σ α‖ ≤ (S.card : ℝ) ^ (n.totient - 1) := by
    rw [norm_prod]
    calc ∏ σ ∈ Finset.univ.erase σ₀, ‖σ α‖ ≤ ∏ σ ∈ Finset.univ.erase σ₀, (S.card : ℝ) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun σ _ => hbound σ)
      _ = (S.card : ℝ) ^ (n.totient - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            hcard]
  calc (1 : ℝ) ≤ ‖∑ i ∈ S, z ^ i.val‖ * ‖∏ σ ∈ Finset.univ.erase σ₀, σ α‖ := hN1
    _ ≤ ‖∑ i ∈ S, z ^ i.val‖ * (S.card : ℝ) ^ (n.totient - 1) :=
        mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
