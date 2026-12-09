import OMAStatements.S_mo_395670
import Mathlib

open Polynomial IntermediateField

namespace Mo395670

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

lemma noroot3 (x : ℚ_[3]) : x ^ 3 ≠ 3 := by
  intro h
  have hx : x ≠ 0 := by
    rintro rfl
    norm_num at h
  have h1 := congrArg Padic.valuation h
  rw [Padic.valuation_pow] at h1
  have h3 : Padic.valuation (3 : ℚ_[3]) = 1 := by
    have := Padic.valuation_p (p := 3)
    simpa using this
  rw [h3] at h1
  omega

lemma noroot2 (x : ℚ_[3]) : x ^ 2 + 3 ≠ 0 := by
  intro h
  have h4 : x ^ 4 = (3 : ℚ_[3]) ^ 2 := by
    have : x ^ 2 = -3 := by linear_combination h
    calc x ^ 4 = (x ^ 2) ^ 2 := by ring
      _ = (3 : ℚ_[3]) ^ 2 := by rw [this]; ring
  have h1 := congrArg Padic.valuation h4
  rw [Padic.valuation_pow, Padic.valuation_pow] at h1
  have h3 : Padic.valuation (3 : ℚ_[3]) = 1 := by
    have := Padic.valuation_p (p := 3)
    simpa using this
  rw [h3] at h1
  omega

abbrev F := ℚ_[3]
abbrev K := AlgebraicClosure ℚ_[3]

lemma irr3 : Irreducible (X ^ 3 - C 3 : ℚ_[3][X]) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have : (X ^ 3 - C 3 : ℚ_[3][X]).natDegree = 3 := by
      rw [natDegree_sub_C]; simp
    rw [this]; simp
  · intro x hx
    simp [IsRoot] at hx
    exact noroot3 x (by linear_combination hx)

lemma irr2 : Irreducible (X ^ 2 + C 3 : ℚ_[3][X]) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have : (X ^ 2 + C 3 : ℚ_[3][X]).natDegree = 2 := by
      rw [natDegree_add_C]; simp
    rw [this]; simp
  · intro x hx
    simp [IsRoot] at hx
    exact noroot2 x hx

lemma int_of (x : K) (p : ℚ_[3][X]) (hm : p.Monic) (h : aeval x p = 0) : IsIntegral ℚ_[3] x :=
  ⟨p, hm, by rwa [← Polynomial.aeval_def]⟩

lemma rank_of (x : K) (p : ℚ_[3][X]) (hm : p.Monic) (hi : Irreducible p) (h : aeval x p = 0) :
    FiniteDimensional ℚ_[3] ℚ_[3]⟮x⟯ ∧ Module.finrank ℚ_[3] ℚ_[3]⟮x⟯ = p.natDegree := by
  have hint := int_of x p hm h
  refine ⟨adjoin.finiteDimensional hint, ?_⟩
  rw [adjoin.finrank hint, minpoly.eq_of_irreducible_of_monic hi h hm]

end Mo395670

open Mo395670 in
theorem OMA.solution : type_of% @OMA.S_mo_395670.main := by
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (3 : K) (by norm_num : 0 < 3)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : K) (by norm_num : 0 < 2)
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hα0 : α ≠ 0 := by
    rintro rfl
    norm_num at hα
  set γ : K := α * (β - 1) / 2 with hγ
  have hγ3 : γ ^ 3 = 3 := by
    have : γ ^ 3 = α ^ 3 * (β - 1) ^ 3 / 8 := by rw [hγ]; field_simp; ring
    rw [this, hα]
    have hb3 : β ^ 3 = -3 * β := by
      calc β ^ 3 = β ^ 2 * β := by ring
        _ = -3 * β := by rw [hβ]
    have : (β - 1) ^ 3 = 8 := by
      calc (β - 1) ^ 3 = β ^ 3 - 3 * β ^ 2 + 3 * β - 1 := by ring
        _ = 8 := by rw [hb3, hβ]; ring
    rw [this]; ring
  have hA : aeval α (X ^ 3 - C 3 : ℚ_[3][X]) = 0 := by simp [hα, map_ofNat]
  have hG : aeval γ (X ^ 3 - C 3 : ℚ_[3][X]) = 0 := by simp [hγ3, map_ofNat]
  have hB : aeval β (X ^ 2 + C 3 : ℚ_[3][X]) = 0 := by
    simp [map_ofNat]; linear_combination hβ
  have m3 : (X ^ 3 - C 3 : ℚ_[3][X]).Monic := by
    exact monic_X_pow_sub_C (3 : ℚ_[3]) (by norm_num)
  have m2 : (X ^ 2 + C 3 : ℚ_[3][X]).Monic := by
    exact monic_X_pow_add_C (3 : ℚ_[3]) (by norm_num)
  have d3 : (X ^ 3 - C 3 : ℚ_[3][X]).natDegree = 3 := by
    rw [natDegree_sub_C]; simp
  have d2 : (X ^ 2 + C 3 : ℚ_[3][X]).natDegree = 2 := by
    rw [natDegree_add_C]; simp
  obtain ⟨fA, rA⟩ := rank_of α _ m3 irr3 hA
  obtain ⟨fG, rG⟩ := rank_of γ _ m3 irr3 hG
  obtain ⟨fB, rB⟩ := rank_of β _ m2 irr2 hB
  rw [d3] at rA rG
  rw [d2] at rB
  have key : ∀ E₁ : IntermediateField ℚ_[3] K, Module.finrank ℚ_[3] E₁ = 3 →
      ∀ E : IntermediateField ℚ_[3] K, Module.finrank ℚ_[3] E = 2 → E₁ ⊓ E = ⊥ := by
    intro E₁ h1 E h2
    have a := IntermediateField.finrank_dvd_of_le_right (K := ℚ_[3]) (inf_le_left : E₁ ⊓ E ≤ E₁)
    have b := IntermediateField.finrank_dvd_of_le_right (K := ℚ_[3]) (inf_le_right : E₁ ⊓ E ≤ E)
    rw [h1] at a
    rw [h2] at b
    have : Module.finrank ℚ_[3] ↥(E₁ ⊓ E) = 1 := by
      have h3 : Module.finrank ℚ_[3] ↥(E₁ ⊓ E) ∣ Nat.gcd 3 2 := Nat.dvd_gcd a b
      have : Nat.gcd 3 2 = 1 := by norm_num
      rw [this] at h3
      exact Nat.dvd_one.mp h3
    exact IntermediateField.finrank_eq_one_iff.mp this
  refine ⟨ℚ_[3]⟮β⟯, ℚ_[3]⟮α⟯, ℚ_[3]⟮γ⟯, rB, fA, fG, key _ rA _ rB, key _ rG _ rB, ?_, by rw [rA]; norm_num, by rw [rG]; norm_num⟩
  have hαmem : α ∈ (ℚ_[3]⟮α⟯ ⊔ ℚ_[3]⟮γ⟯) :=
    le_sup_left (a := ℚ_[3]⟮α⟯) (b := ℚ_[3]⟮γ⟯) (mem_adjoin_simple_self _ α)
  have hγmem : γ ∈ (ℚ_[3]⟮α⟯ ⊔ ℚ_[3]⟮γ⟯) :=
    le_sup_right (a := ℚ_[3]⟮α⟯) (b := ℚ_[3]⟮γ⟯) (mem_adjoin_simple_self _ γ)
  have hβeq : β = 2 * γ / α + 1 := by
    rw [hγ]; field_simp; ring
  rw [adjoin_simple_le_iff, hβeq]
  exact add_mem (div_mem (mul_mem (IntermediateField.natCast_mem _ 2) hγmem) hαmem) (one_mem _)
