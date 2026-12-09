import OMAStatements.S_mo_90563
import Mathlib

-- Problem: mo-90563
-- Upstream: https://mathoverflow.net/questions/90563
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux90563
open OMA.S_mo_90563

theorem fixed_iff {K : Type*} [Field K] (ζ : K) (h1 : ζ ^ 100 = 1) (h2 : ζ ≠ 1)
    (v : Fin 3 → K) (_hv : v ≠ 0) (hc : OnCurve v) : Fixed ζ v ↔ v 1 = 0 := by
  have hζ0 : ζ ≠ 0 := by
    intro h
    rw [h] at h1
    simp at h1
  constructor
  · rintro ⟨c, hc0, e0, e1, e2⟩
    by_contra hv1
    have hc1 : c = 1 := by
      have : (c - 1) * v 1 = 0 := by rw [sub_mul, one_mul, ← e1, sub_self]
      rcases mul_eq_zero.mp this with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hv1
    subst hc1
    have hne : ζ - 1 ≠ 0 := sub_ne_zero.mpr h2
    have h0 : v 0 = 0 := by
      have : (ζ - 1) * v 0 = 0 := by rw [sub_mul, e0, sub_self]
      exact (mul_eq_zero.mp this).resolve_left hne
    have h2' : v 2 = 0 := by
      have : (ζ - 1) * v 2 = 0 := by rw [sub_mul, e2, sub_self]
      exact (mul_eq_zero.mp this).resolve_left hne
    unfold OnCurve at hc
    rw [h0, h2'] at hc
    simp at hc
    exact hv1 hc
  · intro h
    exact ⟨ζ, hζ0, rfl, by rw [h, mul_zero], rfl⟩

theorem card_roots {K : Type*} [Field K] [IsAlgClosed K] (h100 : (100 : K) ≠ 0) :
    {x : K | x ^ 100 = 1}.ncard = 100 := by
  have : NeZero ((100 : ℕ) : K) := ⟨by exact_mod_cast h100⟩
  obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K 100
  have : {x : K | x ^ 100 = 1} = ↑(Polynomial.nthRootsFinset 100 (1 : K)) := by
    ext x
    simp
  rw [this, Set.ncard_coe_finset, hξ.card_nthRootsFinset]

end OMA.Aux90563

theorem OMA.solution : type_of% @OMA.S_mo_90563.main := by
  intro K _ _ h100 ζ h1 h2
  refine ⟨fun v hv hc => OMA.Aux90563.fixed_iff ζ h1 h2 v hv hc, ?_, ?_⟩
  · intro v hv hc hf h2'
    have h1' := (OMA.Aux90563.fixed_iff ζ h1 h2 v hv hc).mp hf
    have hc' := hc
    unfold OMA.S_mo_90563.OnCurve at hc'
    rw [h1', h2'] at hc'
    simp at hc'
    apply hv
    funext i
    fin_cases i
    · exact hc'
    · exact h1'
    · exact h2'
  · have : {v : Fin 3 → K | v 2 = 1 ∧ OMA.S_mo_90563.OnCurve v ∧ OMA.S_mo_90563.Fixed ζ v}
        = (fun x : K => ![x, 0, 1]) '' {x : K | x ^ 100 = 1} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      constructor
      · rintro ⟨e2, hc, hf⟩
        have hv : v ≠ 0 := by
          intro h
          rw [h] at e2
          simp at e2
        have h1' := (OMA.Aux90563.fixed_iff ζ h1 h2 v hv hc).mp hf
        have hc' := hc
        unfold OMA.S_mo_90563.OnCurve at hc'
        rw [h1', e2] at hc'
        simp at hc'
        refine ⟨v 0, hc', ?_⟩
        funext i
        fin_cases i
        · rfl
        · exact h1'.symm
        · exact e2.symm
      · rintro ⟨x, hx, rfl⟩
        have hc : OMA.S_mo_90563.OnCurve ![x, 0, 1] := by
          unfold OMA.S_mo_90563.OnCurve
          simp [hx]
        have hv : (![x, 0, 1] : Fin 3 → K) ≠ 0 := by
          intro h
          have := congrFun h 2
          simp at this
        exact ⟨by simp, hc, (OMA.Aux90563.fixed_iff ζ h1 h2 _ hv hc).mpr (by simp)⟩
    rw [this, Set.ncard_image_of_injective _ (by
      intro a b hab
      have := congrFun hab 0
      simpa using this)]
    exact OMA.Aux90563.card_roots h100
