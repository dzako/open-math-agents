import OMAStatements.S_mo_374486
import Mathlib

namespace OMA.P374486
open OMA.S_mo_374486

theorem transport_conj {K V E : Type} [Field K] {s t : E → V} {B : Set E} (w : E → K)
    (G : V → K) (hG : ∀ v, G v ≠ 0) :
    ∀ {u v : V} (q : Walk s t B u v),
      transport (fun e => G (t e) * w e / G (s e)) q = G v / G u * transport w q := by
  intro u v q
  induction q with
  | nil => simp [transport, div_self (hG _)]
  | fwd e he q ih =>
    simp only [transport, ih]
    field_simp [hG]
  | rev e he q ih =>
    simp only [transport, ih]
    by_cases hw : w e = 0
    · simp [hw]
    · field_simp [hG, hw]

theorem pathWeight_conj {K V E : Type} [Field K] {s t : E → V} (w : E → K)
    (G : V → K) (hG : ∀ v, G v ≠ 0) :
    ∀ {u v : V} (q : Path s t u v),
      pathWeight (fun e => G (t e) * w e / G (s e)) q = G v / G u * pathWeight w q := by
  intro u v q
  induction q with
  | nil => simp [pathWeight, div_self (hG _)]
  | snoc e q ih =>
    simp only [pathWeight, ih]
    field_simp [hG]

theorem transport_ne_zero {K V E : Type} [Field K] {s t : E → V} {B : Set E} (w : E → K)
    (hw : ∀ e ∈ B, w e ≠ 0) :
    ∀ {u v : V} (q : Walk s t B u v), transport w q ≠ 0 := by
  intro u v q
  induction q with
  | nil => simp [transport]
  | fwd e he q ih => simp only [transport]; exact mul_ne_zero ih (hw e he)
  | rev e he q ih => simp only [transport]; exact mul_ne_zero ih (inv_ne_zero (hw e he))

theorem walk_const {V E : Type} {s t : E → V} {B : Set E} (f : V → Bool)
    (hf : ∀ e ∈ B, f (s e) = f (t e)) :
    ∀ {u v : V} (_ : Walk s t B u v), f u = f v := by
  intro u v q
  induction q with
  | nil => rfl
  | fwd e he q ih => rw [ih, hf e he]
  | rev e he q ih => rw [ih, hf e he]

end OMA.P374486

open OMA.S_mo_374486 OMA.P374486 in
theorem OMA.solution : type_of% @OMA.S_mo_374486.main := by
  intro K V E _ s t A B R w hV
  classical
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨⟨u0, hu0⟩, hind⟩
    refine ⟨⟨u0, hu0⟩, fun v => ?_⟩
    let f : V → Bool := fun x => decide (Nonempty (Walk s t B u0 x))
    have hf : ∀ e ∈ B, f (s e) = f (t e) := by
      intro e he
      simp only [f]
      apply Bool.decide_congr
      constructor
      · rintro ⟨q⟩; exact ⟨Walk.fwd e he q⟩
      · rintro ⟨q⟩; exact ⟨Walk.rev e he q⟩
    have h1 := hind f hf u0 hu0 v.1 v.2
    have h2 : f u0 = true := by simp only [f]; exact decide_eq_true ⟨Walk.nil u0⟩
    rw [h2] at h1
    exact of_decide_eq_true h1.symm
  · rintro ⟨r, hr⟩
    refine ⟨⟨r.1, r.2⟩, fun f hf u hu v hv => ?_⟩
    obtain ⟨q1⟩ := hr ⟨u, hu⟩
    obtain ⟨q2⟩ := hr ⟨v, hv⟩
    rw [← walk_const f hf q1, ← walk_const f hf q2]
  · intro r p hpr
    have hwB : ∀ e ∈ B, w e ≠ 0 := fun e he => (hV.1 e).2 he
    let G : V → K := fun v => if h : v ∈ A then (transport w (p ⟨v, h⟩))⁻¹ else 1
    have hG : ∀ v, G v ≠ 0 := by
      intro v
      simp only [G]
      split_ifs with h
      · exact inv_ne_zero (transport_ne_zero w hwB _)
      · exact one_ne_zero
    have hGr : G r = 1 := by
      simp only [G, dif_pos r.2]
      change (transport w (p r))⁻¹ = 1
      rw [hpr]
      simp [transport]
    let z : E → K := fun e => G (t e) * w e / G (s e)
    have hzB : ∀ e, z e ≠ 0 ↔ e ∈ B := by
      intro e
      rw [← hV.1 e]
      simp only [z]
      constructor
      · intro h hw; apply h; rw [hw]; simp
      · intro h; exact div_ne_zero (mul_ne_zero (hG _) h) (hG _)
    have hzV : Valid s t A B R z := by
      refine ⟨hzB, hV.2.1, ?_⟩
      intro u hu v rel hrel
      have := hV.2.2 u hu v rel hrel
      have e1 : rel.sum (fun q c => c * pathWeight z q)
          = G v / G u * rel.sum (fun q c => c * pathWeight w q) := by
        rw [Finsupp.mul_sum]
        apply Finsupp.sum_congr
        intro q _
        simp only [z]
        rw [pathWeight_conj w G hG q]
        ring
      rw [e1, this, mul_zero]
    have hzT : ∀ v : A, transport z (p v) = 1 := by
      intro v
      simp only [z]
      rw [transport_conj w G hG (p v), hGr]
      have hv : G v = (transport w (p v))⁻¹ := by
        simp only [G, dif_pos v.2]
      rw [hv, div_one]
      exact inv_mul_cancel₀ (transport_ne_zero w hwB _)
    refine ⟨z, ⟨hzV, ⟨G, hG, fun e => rfl⟩, hzT⟩, ?_⟩
    rintro y ⟨hyV, ⟨g, hg, hgy⟩, hyT⟩
    have hyz : y = fun e => g (t e) * w e / g (s e) := funext hgy
    have key : ∀ v : A, g v = g r * G v := by
      intro v
      have h1 := hyT v
      rw [hyz, transport_conj w g hg (p v)] at h1
      have hv : G v = (transport w (p v))⁻¹ := by
        simp only [G, dif_pos v.2]
      rw [hv]
      have hT := transport_ne_zero w hwB (p v)
      have hgr := hg r
      field_simp at h1 ⊢
      linear_combination h1
    funext e
    rw [hgy e]
    by_cases he : e ∈ B
    · obtain ⟨hs, ht⟩ := hV.2.1 e he
      have k1 := key ⟨s e, hs⟩
      have k2 := key ⟨t e, ht⟩
      simp only at k1 k2
      simp only [z]
      rw [k1, k2]
      have := hg r
      have := hG (s e)
      field_simp
    · have hw0 : w e = 0 := by
        by_contra h
        exact he ((hV.1 e).1 h)
      simp [z, hw0]
