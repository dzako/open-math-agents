import OMAStatements.S_mo_146824
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_146824.main := by
  intro E F _ _ _ _ _ _ P hdim N hbar hdesc
  constructor
  · intro hnn
    have hle : ∀ p : P, ‖(p : E × F).2‖ ≤ ‖(p : E × F).1‖ := by
      intro p
      have := hnn (N.mkQ p)
      rw [hdesc] at this
      have h2 : ‖(p : E × F).2‖ ^ 2 ≤ ‖(p : E × F).1‖ ^ 2 := by linarith
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2
    let π : P →ₗ[ℂ] E := (LinearMap.fst ℂ E F).comp P.subtype
    have hinj : Function.Injective π := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro p hp
      have h1 : (p : E × F).1 = 0 := hp
      have h2 : (p : E × F).2 = 0 := by
        have := hle p
        rw [h1, norm_zero] at this
        exact norm_le_zero_iff.mp this
      exact Subtype.ext (Prod.ext h1 h2)
    have hbij : Function.Bijective π :=
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩
    let πe : P ≃ₗ[ℂ] E := LinearEquiv.ofBijective π hbij
    have hπe : ∀ x, ((πe.symm x : P) : E × F).1 = x := by
      intro x
      have := πe.apply_symm_apply x
      exact this
    let A : E →ₗ[ℂ] F := ((LinearMap.snd ℂ E F).comp P.subtype).comp πe.symm.toLinearMap
    refine ⟨A, ?_, ?_⟩
    · intro x
      have := hle (πe.symm x)
      rw [hπe] at this
      exact this
    · intro x y
      constructor
      · intro hxy
        have hp : πe.symm x = ⟨(x, y), hxy⟩ := by
          apply πe.injective
          rw [πe.apply_symm_apply]
          rfl
        show y = ((πe.symm x : P) : E × F).2
        rw [hp]
      · intro hy
        have : (x, y) = ((πe.symm x : P) : E × F) := by
          rw [hy]
          exact Prod.ext (hπe x).symm rfl
        rw [this]
        exact (πe.symm x).2
  · rintro ⟨A, hA, hgraph⟩ z
    obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective N z
    have := hdesc p
    rw [Submodule.mkQ_apply] at this
    rw [this]
    have hp2 : (p : E × F).2 = A (p : E × F).1 := (hgraph _ _).mp (by simp)
    have h := hA (p : E × F).1
    rw [← hp2] at h
    nlinarith [norm_nonneg (p : E × F).2, norm_nonneg (p : E × F).1]
