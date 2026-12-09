import OMAStatements.S_mo_385925
import Mathlib

/-!
Take a linear section s of the quotient map L → L/D and split L as L/D × D via
x ↦ (x mod D, x - s(x mod D)). Brackets lie in D, so the first component of a
bracket is 0, and the second is the bracket itself. Two-step nilpotency makes
D central, so ⁅x, y⁆ only depends on x and y modulo D.
-/

theorem OMA.solution : type_of% @OMA.S_mo_385925.main := by
  intro k L _ _ _ h D
  obtain ⟨s, hs⟩ := D.mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ D)
  have hs' : ∀ q, D.mkQ (s q) = q := fun q => LinearMap.congr_fun hs q
  have hmem : ∀ x : L, x - s (D.mkQ x) ∈ D := fun x =>
    (Submodule.Quotient.eq D).1 (hs' _).symm
  have hc : ∀ d ∈ D, ∀ z : L, ⁅z, d⁆ = 0 := by
    intro d hd z
    have hd' : d ∈ Submodule.span k (Set.range fun p : L × L => ⁅p.1, p.2⁆) := hd
    clear hd
    induction hd' using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨p, rfl⟩ := hw
      exact h z p.1 p.2
    | zero => exact lie_zero z
    | add a b _ _ ha hb => rw [lie_add, ha, hb, add_zero]
    | smul c a _ ha => rw [lie_smul, ha, smul_zero]
  have hc' : ∀ d ∈ D, ∀ z : L, ⁅d, z⁆ = 0 := fun d hd z => by
    rw [← lie_skew, hc d hd z, neg_zero]
  have hbr : ∀ x y : L, ⁅x, y⁆ ∈ D := fun x y => Submodule.subset_span ⟨(x, y), rfl⟩
  have key : ∀ x y : L, ⁅x, y⁆ = ⁅s (D.mkQ x), s (D.mkQ y)⁆ := by
    intro x y
    have h1 : ⁅x - s (D.mkQ x), y⁆ = 0 := hc' _ (hmem x) y
    have h2 : ⁅s (D.mkQ x), y - s (D.mkQ y)⁆ = 0 := hc _ (hmem y) _
    rw [sub_lie, sub_eq_zero] at h1
    rw [lie_sub, sub_eq_zero] at h2
    exact h1.trans h2
  let f : L →ₗ[k] (L ⧸ D) × D :=
    LinearMap.prod D.mkQ (LinearMap.codRestrict D (LinearMap.id - s ∘ₗ D.mkQ) hmem)
  let g : (L ⧸ D) × D →ₗ[k] L := LinearMap.coprod s D.subtype
  have h1 : f ∘ₗ g = LinearMap.id := by
    refine LinearMap.ext fun p => ?_
    obtain ⟨q, d⟩ := p
    have hd0 : D.mkQ (d : L) = 0 := (Submodule.Quotient.mk_eq_zero D).2 d.2
    have hq : D.mkQ (s q + d) = q := by rw [map_add, hs', hd0, add_zero]
    refine Prod.ext hq (Subtype.ext ?_)
    show s q + (d : L) - s (D.mkQ (s q + d)) = d
    rw [hq]
    abel
  have h2 : g ∘ₗ f = LinearMap.id := by
    refine LinearMap.ext fun x => ?_
    show s (D.mkQ x) + (x - s (D.mkQ x)) = x
    abel
  let e : L ≃ₗ[k] ((L ⧸ D) × D) := LinearEquiv.ofLinearMap f g h1 h2
  refine ⟨s, e, hs', fun x => rfl, fun x y => ⟨?_, ?_⟩⟩
  · exact (Submodule.Quotient.mk_eq_zero D).2 (hbr x y)
  · have hz : D.mkQ ⁅x, y⁆ = 0 := (Submodule.Quotient.mk_eq_zero D).2 (hbr x y)
    show ⁅x, y⁆ - s (D.mkQ ⁅x, y⁆) = ⁅s (D.mkQ x), s (D.mkQ y)⁆
    rw [hz, map_zero, sub_zero]
    exact key x y
