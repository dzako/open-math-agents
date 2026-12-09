import OMAStatements.S_mo_337224
import Mathlib

namespace OMA.P337224

open OMA.S_mo_337224

theorem bar_mul (A B : M) : bar (A * B) = bar A * bar B := by
  unfold bar
  exact Matrix.map_mul

theorem bar_bar (A : M) : bar (bar A) = A := by
  ext i j
  simp [bar]

theorem bar_one : bar (1 : M) = 1 := by
  ext i j
  simp [bar, Matrix.one_apply]

theorem star_bar (A : M) : star (bar A) = bar (star A) := by
  ext i j
  simp [bar, Matrix.star_apply]

theorem det_bar (A : M) : (bar A).det = starRingEnd ℂ A.det :=
  (RingHom.map_det (starRingEnd ℂ) A).symm

theorem transpose_star_bar (A : M) : (star (bar A)).transpose = A := by
  ext i j
  simp [bar, Matrix.star_apply]

theorem transpose_bar (A : M) : (bar A).transpose = star A := by
  ext i j
  simp [bar, Matrix.star_apply]

theorem bar_mem (g : SU) : bar g.val ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  have hg := g.2
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff] at hg ⊢
  refine ⟨?_, ?_⟩
  · rw [star_bar, ← bar_mul, hg.1, bar_one]
  · rw [det_bar, hg.2, map_one]

def cj (g : SU) : SU := ⟨bar g.val, bar_mem g⟩

theorem cj_val (g : SU) : (cj g).val = bar g.val := rfl

def cjE : SU ≃* SU where
  toFun := cj
  invFun := cj
  left_inv g := Subtype.ext (bar_bar _)
  right_inv g := Subtype.ext (bar_bar _)
  map_mul' g h := Subtype.ext (bar_mul g.val h.val)

def a : H ≃* H := MulEquiv.prodCongr (MulEquiv.refl SU) (MulEquiv.prodCongr cjE cjE)

theorem a_apply (g1 g2 g3 : SU) : a (g1, g2, g3) = (g1, cj g2, cj g3) := rfl

theorem a_a (g : H) : a (a g) = g := by
  obtain ⟨g1, g2, g3⟩ := g
  rw [a_apply, a_apply]
  ext <;> simp [cj_val, bar_bar]

def trL : sl →ₗ[ℂ] sl where
  toFun X := ⟨X.val.transpose, by
    show (X.val.transpose).trace = 0
    rw [Matrix.trace_transpose]
    exact X.2⟩
  map_add' X Y := Subtype.ext (Matrix.transpose_add _ _)
  map_smul' c X := Subtype.ext (Matrix.transpose_smul _ _)

def Tr : sl ≃ₗ[ℂ] sl := LinearEquiv.ofInvolutive trL (fun X => Subtype.ext (Matrix.transpose_transpose _))

theorem Tr_val (X : sl) : (Tr X).val = X.val.transpose := rfl

def τ : W ≃ₗ[ℂ] W :=
  LinearEquiv.prodCongr (LinearEquiv.refl ℂ sl)
    (LinearEquiv.prodCongr Tr (LinearEquiv.prodCongr Tr (LinearEquiv.refl ℂ (T × T))))

theorem τ_apply (w1 w2 w3 : sl) (x y : T) : τ (w1, w2, w3, x, y) = (w1, Tr w2, Tr w3, x, y) := rfl

theorem adj_cj (g : SU) (X : sl) : Tr (adj (cj g) X) = adj g (Tr X) := by
  apply Subtype.ext
  show (bar g.val * X.val * star (bar g.val)).transpose = g.val * X.val.transpose * star g.val
  rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_star_bar, transpose_bar, mul_assoc]

theorem I1 (g : H) (w : W) : τ (branching false (a g) w) = branching true g (τ w) := by
  obtain ⟨g1, g2, g3⟩ := g
  obtain ⟨w1, w2, w3, x, y⟩ := w
  rw [a_apply, τ_apply]
  simp only [branching]
  rw [τ_apply, adj_cj, adj_cj]
  simp only [twist, cj_val, bar_bar, Bool.not_false, Bool.not_true, if_true, Bool.false_eq_true,
    if_false]

theorem I2 (g : H) (w : W) : τ (branching true (a g) w) = branching false g (τ w) := by
  obtain ⟨g1, g2, g3⟩ := g
  obtain ⟨w1, w2, w3, x, y⟩ := w
  rw [a_apply, τ_apply]
  simp only [branching]
  rw [τ_apply, adj_cj, adj_cj]
  simp only [twist, cj_val, bar_bar, Bool.not_false, Bool.not_true, if_true, Bool.false_eq_true,
    if_false]

end OMA.P337224

open OMA.P337224 OMA.S_mo_337224 in
theorem OMA.solution : type_of% @OMA.S_mo_337224.main := by
  refine ⟨a, fun g => ⟨rfl, rfl, rfl⟩, fun G _ i => ?_, fun G V _ _ _ i ρ => ?_⟩
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨a x, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨a x, by simp [a_a]⟩
  · constructor
    · rintro ⟨e, he⟩
      refine ⟨e.trans τ, fun g v => ?_⟩
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, he, I1]
    · rintro ⟨e, he⟩
      refine ⟨e.trans τ, fun g v => ?_⟩
      have h := he (a g) v
      rw [a_a] at h
      rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, h, I2]
