import OMAStatements.S_arxiv_2501_03025
import Mathlib

namespace OMA.P_arxiv_2501_03025

open scoped InnerProductSpace

lemma factor_through {M V W : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (f : M →ₗ[ℝ] V) (f' : M →ₗ[ℝ] W)
    (hf : LinearMap.range f = ⊤) (hk : LinearMap.ker f ≤ LinearMap.ker f') :
    ∃ φ : V →ₗ[ℝ] W, ∀ m, φ (f m) = f' m := by
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective hf
  refine ⟨f'.comp s, fun m => ?_⟩
  have h1 : f (s (f m)) = f m := by
    have := congrArg (fun T => T (f m)) hs
    simpa using this
  have h2 : s (f m) - m ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_sub, h1, sub_self]
  have h3 := hk h2
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h3
  simpa using h3

lemma range_top_of_ker_le {M E W : Type*} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (L : M →ₗ[ℝ] E) (L' : M →ₗ[ℝ] W) (hL : LinearMap.range L = ⊤)
    (hk : LinearMap.ker L' ≤ LinearMap.ker L) (hdim : Module.finrank ℝ W = Module.finrank ℝ E) :
    LinearMap.range L' = ⊤ := by
  obtain ⟨φ, hφ⟩ := factor_through L'.rangeRestrict L (LinearMap.range_rangeRestrict L')
    (by rw [LinearMap.ker_rangeRestrict]; exact hk)
  have hφs : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ LinearMap.range L := by rw [hL]; exact Submodule.mem_top
    obtain ⟨m, rfl⟩ := hx
    exact ⟨_, hφ m⟩
  have h1 := LinearMap.finrank_range_le φ
  rw [hφs, finrank_top] at h1
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm (Submodule.finrank_le _) (hdim ▸ h1)

lemma pairing_lin {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u u' : X → E) (v v' : Y → E) (h : ∀ x y, ⟪u x, v y⟫_ℝ = ⟪u' x, v' y⟫_ℝ)
    (c : X →₀ ℝ) (d : Y →₀ ℝ) :
    ⟪Finsupp.linearCombination ℝ u c, Finsupp.linearCombination ℝ v d⟫_ℝ =
      ⟪Finsupp.linearCombination ℝ u' c, Finsupp.linearCombination ℝ v' d⟫_ℝ := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, h]

lemma ker_le_of_pairing {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u u' : X → E) (v v' : Y → E) (h : ∀ x y, ⟪u x, v y⟫_ℝ = ⟪u' x, v' y⟫_ℝ)
    (hv' : LinearMap.range (Finsupp.linearCombination ℝ v') = ⊤) :
    LinearMap.ker (Finsupp.linearCombination ℝ u) ≤ LinearMap.ker (Finsupp.linearCombination ℝ u') := by
  intro c hc
  rw [LinearMap.mem_ker] at hc ⊢
  have hm : Finsupp.linearCombination ℝ u' c ∈ LinearMap.range (Finsupp.linearCombination ℝ v') := by
    rw [hv']; exact Submodule.mem_top
  obtain ⟨d, hd⟩ := hm
  have := pairing_lin u u' v v' h c d
  rw [hc, inner_zero_left, hd] at this
  exact inner_self_eq_zero.mp this.symm

lemma range_top_of_pairing {E X Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (u u' : X → E) (v v' : Y → E) (h : ∀ x y, ⟪u x, v y⟫_ℝ = ⟪u' x, v' y⟫_ℝ)
    (hu : LinearMap.range (Finsupp.linearCombination ℝ u) = ⊤)
    (hv : LinearMap.range (Finsupp.linearCombination ℝ v) = ⊤) :
    LinearMap.range (Finsupp.linearCombination ℝ v') = ⊤ := by
  apply range_top_of_ker_le _ _ hv _ rfl
  intro d hd
  rw [LinearMap.mem_ker] at hd ⊢
  have hm : Finsupp.linearCombination ℝ v d ∈ LinearMap.range (Finsupp.linearCombination ℝ u) := by
    rw [hu]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := hm
  have := pairing_lin u u' v v' h c d
  rw [hd, inner_zero_right, hc] at this
  exact inner_self_eq_zero.mp this

theorem solution_main : type_of% @OMA.S_arxiv_2501_03025.main := by
  intro E _ _ _ C _ _ A B A' B' _ _ _ _ hA hB g q h
  let u : A → E := fun a => (a : E)
  let u' : A → E := fun a => (g a : E)
  let v : B → E := fun b => (b : E)
  let v' : B → E := fun b => (q b : E)
  have huv : ∀ x y, ⟪u x, v y⟫_ℝ = ⟪u' x, v' y⟫_ℝ := h
  have hvu : ∀ y x, ⟪v y, u x⟫_ℝ = ⟪v' y, u' x⟫_ℝ := by
    intro y x
    rw [real_inner_comm, huv, real_inner_comm]
  have hu : LinearMap.range (Finsupp.linearCombination ℝ u) = ⊤ := by
    rw [Finsupp.range_linearCombination]
    have : Set.range u = A := Subtype.range_coe
    rw [this, hA]
  have hv : LinearMap.range (Finsupp.linearCombination ℝ v) = ⊤ := by
    rw [Finsupp.range_linearCombination]
    have : Set.range v = B := Subtype.range_coe
    rw [this, hB]
  have hv' := range_top_of_pairing u u' v v' huv hu hv
  have hu' := range_top_of_pairing v v' u u' hvu hv hu
  obtain ⟨G0, hG0⟩ := factor_through _ _ hu (ker_le_of_pairing u u' v v' huv hv')
  obtain ⟨Q0, hQ0⟩ := factor_through _ _ hv (ker_le_of_pairing v v' u u' hvu hu')
  have key : ∀ x y, ⟪G0 x, Q0 y⟫_ℝ = ⟪x, y⟫_ℝ := by
    intro x y
    have hx : x ∈ LinearMap.range (Finsupp.linearCombination ℝ u) := by
      rw [hu]; exact Submodule.mem_top
    have hy : y ∈ LinearMap.range (Finsupp.linearCombination ℝ v) := by
      rw [hv]; exact Submodule.mem_top
    obtain ⟨c, rfl⟩ := hx
    obtain ⟨d, rfl⟩ := hy
    rw [hG0, hQ0, pairing_lin u u' v v' huv]
  have hGi : Function.Injective G0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have := key x x
    rw [hx, inner_zero_left] at this
    exact inner_self_eq_zero.mp this.symm
  have hQi : Function.Injective Q0 := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have := key x x
    rw [hx, inner_zero_right] at this
    exact inner_self_eq_zero.mp this.symm
  refine ⟨LinearEquiv.ofInjectiveEndo G0 hGi, LinearEquiv.ofInjectiveEndo Q0 hQi, ?_, ?_, ?_⟩
  · intro a
    have := hG0 (Finsupp.single a 1)
    simpa [Finsupp.linearCombination_single, u, u'] using this
  · intro b
    have := hQ0 (Finsupp.single b 1)
    simpa [Finsupp.linearCombination_single, v, v'] using this
  · rw [LinearMap.eq_adjoint_iff]
    intro x y
    set G := LinearEquiv.ofInjectiveEndo G0 hGi
    obtain ⟨z, rfl⟩ := G.surjective y
    have hz : G z = G0 z := rfl
    simp only [LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    exact (real_inner_comm _ _).trans ((key z x).trans (real_inner_comm _ _))

end OMA.P_arxiv_2501_03025

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_03025.main :=
  OMA.P_arxiv_2501_03025.solution_main
