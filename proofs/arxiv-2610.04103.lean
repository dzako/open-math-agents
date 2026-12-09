import OMAStatements.S_arxiv_2610_04103
import Mathlib

namespace OMA.P_arxiv_2610_04103

open OMA.S_arxiv_2610_04103

lemma exp_ipi : Complex.exp ipi = -1 := by
  unfold ipi
  exact Complex.exp_pi_mul_I

lemma exp_facts (Z S : ℂ) (h : Complex.exp Z * (1 - Complex.exp (-S)) = 1) :
    Complex.exp Z ≠ 0 ∧ Complex.exp Z ≠ 1 ∧
      Complex.exp (ipi - Z + S) = 1 / (1 - Complex.exp Z) ∧
      Complex.exp (-S) = 1 - 1 / Complex.exp Z := by
  have hX : Complex.exp Z ≠ 0 := Complex.exp_ne_zero Z
  have hY : Complex.exp (-S) ≠ 0 := Complex.exp_ne_zero (-S)
  have hX1 : Complex.exp Z ≠ 1 := by
    intro h1
    rw [h1] at h
    apply hY
    linear_combination -h
  have hS' : Complex.exp S = (Complex.exp (-S))⁻¹ := by rw [Complex.exp_neg, inv_inv]
  have hinv : 1 - Complex.exp (-S) = (Complex.exp Z)⁻¹ := eq_inv_of_mul_eq_one_right h
  refine ⟨hX, hX1, ?_, ?_⟩
  · rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_add, exp_ipi, hS', Complex.exp_neg Z]
    have h' : 1 - Complex.exp Z = -(Complex.exp Z * Complex.exp (-S)) := by
      linear_combination -h
    rw [h']
    field_simp
  · rw [one_div, ← hinv]
    ring

lemma exp_back (X Y : ℂ) (hX : X ≠ 0) (hY : Y = 1 - 1 / X) : X * (1 - Y) = 1 := by
  rw [hY]; field_simp; ring

lemma lin_eq {n : ℕ} (G H J : Vec n →ₗ[ℂ] Vec n) (Z S : Vec n) :
    G Z + H ((fun _ => ipi) - Z + S) + J (-S) =
      (G - H) Z - (J - H) S + H (fun _ => ipi) := by
  simp only [map_add, map_sub, map_neg, LinearMap.sub_apply]
  abel

lemma lin_eq2 {n : ℕ} (G H J : Vec n →ₗ[ℂ] Vec n) (Z T : Vec n) :
    G Z + H ((fun _ => ipi) - Z - T) + J T =
      (G - H) Z + (J - H) T + H (fun _ => ipi) := by
  simp only [map_sub, LinearMap.sub_apply]
  abel

lemma const_ipi {n : ℕ} : (fun _ => ipi : Vec n) = ipi • (fun _ => (1 : ℂ)) := by
  funext i; simp

lemma hom_eq {n : ℕ} (G H J : Vec n →ₗ[ℂ] Vec n) (w : Vec n × Vec n) :
    w ∈ homogeneous G H J ↔ (G - H) w.1 = (J - H) w.2 := by
  rw [homogeneous, LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.neg_apply,
    ← sub_eq_add_neg, sub_eq_zero]

theorem solution_main : type_of% @OMA.S_arxiv_2610_04103.main := by
  intro n F _ _ G H J Φ κ u p₀ r₀ q r A B e η a b h1 h2
  have hab : A a - B b + H (fun _ => ipi) = ipi • (fun i => (κ i : ℂ)) + u • e := by
    have : A a - B b = ipi • (A (fun i => (p₀ i : ℂ)) - B (fun i => (r₀ i : ℂ)))
        + u • (A (fun i => (q i : ℂ)) - B (fun i => (r i : ℂ))) := by
      simp only [a, b, map_add, map_smul, smul_sub]
      abel
    rw [this, h1, h2, const_ipi, map_smul]
    simp only [η, smul_sub]
    abel
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hw : A (Φ x).val.1 = B (Φ x).val.2 := (hom_eq G H J _).mp (Φ x).prop
    have hAB : A (a + (Φ x).val.1) - B (b + (Φ x).val.2) = A a - B b := by
      rw [map_add A a, map_add B b, hw]; abel
    refine ⟨?_, ?_, ?_⟩
    · simp only [liftTriple]; abel
    · simp only [liftTriple]
      rw [lin_eq, ← hab]
      show A (a + (Φ x).val.1) - B (b + (Φ x).val.2) + _ = _
      rw [hAB]
    · intro i
      have := exp_facts _ _ (hx i)
      simp only [liftTriple, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
      simp only [Pi.add_apply] at this
      exact this
  · intro x _ y _ hxy
    simp only [liftTriple, Prod.mk.injEq] at hxy
    obtain ⟨hz, -, hs⟩ := hxy
    have e1 : (Φ x).val.1 = (Φ y).val.1 := add_left_cancel hz
    have e2 : (Φ x).val.2 = (Φ y).val.2 := add_left_cancel (neg_injective hs)
    apply Φ.injective
    apply Subtype.ext
    exact Prod.ext e1 e2
  · intro v hv
    obtain ⟨hsum, hlin, hexp⟩ := hv
    have h21 : v.2.1 = (fun _ => ipi) - v.1 - v.2.2 := by
      rw [← hsum]; abel
    have hmem : (v.1 - a, -v.2.2 - b) ∈ homogeneous G H J := by
      rw [hom_eq]
      have hl := hlin
      rw [h21, lin_eq2, ← hab] at hl
      have hl' : A v.1 + B v.2.2 = A a - B b := add_right_cancel hl
      show A (v.1 - a) = B (-v.2.2 - b)
      rw [map_sub, map_sub, map_neg]
      linear_combination hl'
    refine ⟨Φ.symm ⟨_, hmem⟩, ?_, ?_⟩
    · intro i
      simp only [LinearEquiv.apply_symm_apply, add_sub_cancel, Pi.neg_apply, neg_neg]
      exact exp_back _ _ (hexp i).1 (hexp i).2.2.2
    · simp only [LinearEquiv.apply_symm_apply, add_sub_cancel, liftTriple, neg_neg]
      ext1
      · rfl
      ext1
      · rw [h21]; abel
      · rfl

end OMA.P_arxiv_2610_04103

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_04103.main :=
  OMA.P_arxiv_2610_04103.solution_main
