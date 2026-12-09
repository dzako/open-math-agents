import OMAStatements.S_mo_291727
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_291727.main := by
  intro P Zp Z R h1 h2 hZ hR hprod hlim x c
  have hc : ∀ p, c p = (Zp p 2)⁻¹ := by
    intro p; simp only [c, x]; field_simp [h1 p]
  have hc' : c = fun p => (Zp p 2)⁻¹ := funext hc
  have hP : HasProd c (Z 2)⁻¹ := by rw [hc']; exact hprod.inv₀ hZ
  have ht : ∏' p, c p = (Z 2)⁻¹ := hP.tprod_eq
  refine ⟨hP, by rw [ht, div_eq_mul_inv], ?_, ?_⟩
  · rw [ht, ← div_eq_mul_inv]
    have := hlim.div_const (Z 2)
    refine this.congr (fun s => ?_)
    ring
  · intro p
    rw [hc]
    simp only [x]
    constructor
    · intro h
      have h' : (Zp p 2)⁻¹ * Zp p 2 = Zp p 1 / Zp p 2 * Zp p 2 := by rw [h]
      rw [inv_mul_cancel₀ (h2 p), div_mul_cancel₀ _ (h2 p)] at h'
      exact h'.symm
    · intro h; rw [h, one_div]
