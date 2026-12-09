import OMAStatements.S_mo_338374
import Mathlib

namespace P10K3_338374

open OMA.S_mo_338374

noncomputable def splitEquiv {G S : Type} [Group G] [Group S] (p : G →* S) (s : S →* G)
    (hs : Function.RightInverse s p) :
    p.ker ⋊[(MulAut.conjNormal (H := p.ker)).comp s] S ≃* G := by
  refine MulEquiv.ofBijective (SemidirectProduct.lift p.ker.subtype s ?_) ⟨?_, ?_⟩
  · intro g
    ext n
    simp [MulAut.conjNormal_apply]
  · rw [injective_iff_map_eq_one]
    intro x hx
    have hx' : (x.left : G) * s x.right = 1 := hx
    have h1 : p ((x.left : G) * s x.right) = 1 := by rw [hx', map_one]
    rw [map_mul, x.left.2, one_mul, hs] at h1
    have h2 : (x.left : G) = 1 := by rw [h1, map_one, mul_one] at hx'; exact hx'
    ext
    · simp [h2]
    · simp [h1]
  · intro g
    have hm : g * s (p g)⁻¹ ∈ p.ker := by
      rw [MonoidHom.mem_ker, map_mul, hs, mul_inv_cancel]
    refine ⟨⟨⟨g * s (p g)⁻¹, hm⟩, p g⟩, ?_⟩
    show g * s (p g)⁻¹ * s (p g) = g
    rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

noncomputable def kerInlEquiv {H K : Type} [Group H] [Group K] (φ : K →* MulAut H) :
    H ≃* (SemidirectProduct.rightHom : H ⋊[φ] K →* K).ker :=
  (MonoidHom.ofInjective SemidirectProduct.inl_injective).trans
    (MulEquiv.subgroupCongr SemidirectProduct.range_inl_eq_ker_rightHom)

def kerCompEquiv {H K S : Type} [Group H] [Group K] [Group S] (φ : K →* MulAut H) (p : K →* S) :
    H ⋊[φ.comp p.ker.subtype] p.ker ≃* (p.comp (SemidirectProduct.rightHom : H ⋊[φ] K →* K)).ker where
  toFun x := ⟨⟨x.left, x.right.1⟩, by
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, SemidirectProduct.rightHom_eq_right]
    exact x.right.2⟩
  invFun y := ⟨y.1.left, ⟨y.1.right, by
    have := y.2
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, SemidirectProduct.rightHom_eq_right] at this
    exact this⟩⟩
  left_inv x := rfl
  right_inv y := rfl
  map_mul' x y := rfl

theorem key (K : GrpCat.{0}) (hK : HasSplitSeries K) :
    ∀ (H : GrpCat.{0}) (φ : K →* MulAut H), HasSplitSeries H →
      HasSplitSeries (GrpCat.of (H ⋊[φ] K)) := by
  induction hK with
  | simple K hf hs =>
    intro H φ hH
    exact HasSplitSeries.peel (G := GrpCat.of (H ⋊[φ] K)) (S := K)
      SemidirectProduct.rightHom SemidirectProduct.inr SemidirectProduct.rightHom_inr hf hs
      (HasSplitSeries.iso (kerInlEquiv φ) hH)
  | iso e hK ih =>
    intro H φ hH
    have := ih H (φ.comp e.toMonoidHom) hH
    exact HasSplitSeries.iso (SemidirectProduct.congr (MulEquiv.refl _) e (fun g => by ext; rfl)) this
  | peel p s hps hfin hsimp hker ih =>
    intro H φ hH
    refine HasSplitSeries.peel (G := GrpCat.of (H ⋊[φ] _))
      (p.comp SemidirectProduct.rightHom) (SemidirectProduct.inr.comp s) ?_ hfin hsimp ?_
    · intro x
      simp [hps x]
    · exact HasSplitSeries.iso (kerCompEquiv φ p) (ih H (φ.comp p.ker.subtype) hH)

end P10K3_338374

open P10K3_338374 OMA.S_mo_338374 in
theorem OMA.solution : type_of% @OMA.S_mo_338374.main := by
  intro G
  constructor
  · intro h
    induction h with
    | simple G hf hs => exact HasSplitSeries.simple G hf hs
    | iso e _ ih => exact HasSplitSeries.iso e ih
    | semidirect φ _ _ ihH ihK => exact key _ ihK _ φ ihH
  · intro h
    induction h with
    | simple G hf hs => exact Generated.simple G hf hs
    | iso e _ ih => exact Generated.iso e ih
    | peel p s hps hfin hsimp _ ih =>
      exact Generated.iso (splitEquiv p s hps)
        (Generated.semidirect (H := GrpCat.of p.ker) ((MulAut.conjNormal (H := p.ker)).comp s) ih
          (Generated.simple _ hfin hsimp))
