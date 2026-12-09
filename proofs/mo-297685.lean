import OMAStatements.S_mo_297685
import Mathlib

theorem OMA.memK {N P : Type*} [AddCommGroup N] [Module ℝ N] [AddCommGroup P] [Module ℝ P]
    (F : Submodule ℝ (N × P)) (φ : Module.Dual ℝ N) :
    φ ∈ LinearMap.ker (OMA.S_mo_297685.dualPeriod F) ↔ ∀ f ∈ F, φ f.1 = 0 := by
  simp [LinearMap.mem_ker, Submodule.Quotient.mk_eq_zero, Submodule.mem_dualAnnihilator]

theorem OMA.solution : type_of% @OMA.S_mo_297685.main := by
  intro N P _ _ _ _ _ _ F hF
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨f, p⟩ := x
    obtain ⟨g, q⟩ := y
    simp only [LinearMap.coprod_apply, Submodule.subtype_apply, LinearMap.inr_apply] at hxy
    have hmem : ((0 : N), q - p) ∈ F := by
      have : ((0 : N), q - p) = (f : N × P) - (g : N × P) := by
        ext
        · have := congrArg Prod.fst hxy; simp at this ⊢; rw [this]; simp
        · have := congrArg Prod.snd hxy; simp at this ⊢
          rw [sub_eq_sub_iff_add_eq_add, add_comm q, this, add_comm]
      rw [this]; exact F.sub_mem f.2 g.2
    have hmem2 : ((0 : N), q - p) ∈ F.map OMA.S_mo_297685.sign :=
      ⟨((0 : N), q - p), hmem, by simp⟩
    have h0 := hF.le_bot ⟨hmem, hmem2⟩
    simp only [Submodule.mem_bot, Prod.mk_eq_zero, true_and, sub_eq_zero] at h0
    subst h0
    have hfg : (f : N × P) = g := by
      have := hxy; simpa using this
    simp [Subtype.ext hfg]
  · ext ⟨n, p⟩
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨f, q⟩, hfq⟩
      ext ⟨φ, hφ⟩
      have h := (OMA.memK F φ).1 hφ f f.2
      have hfq1 := congrArg Prod.fst hfq
      simp at hfq1
      simp
      rw [← hfq1]; exact h
    · intro h
      have hn : n ∈ F.map (LinearMap.fst ℝ N P) := by
        rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
        intro φ hφ
        have hk : φ ∈ LinearMap.ker (OMA.S_mo_297685.dualPeriod F) := by
          rw [OMA.memK]
          intro f hf
          rw [Submodule.mem_dualAnnihilator] at hφ
          exact hφ _ ⟨f, hf, rfl⟩
        have := LinearMap.congr_fun h ⟨φ, hk⟩
        simpa using this
      obtain ⟨f, hf, rfl⟩ := hn
      refine ⟨(⟨f, hf⟩, p - f.2), ?_⟩
      ext <;> simp
  · have h1 : Function.Surjective (Module.Dual.eval ℝ N) := (Module.bijective_dual_eval ℝ N).2
    have h2 : Function.Surjective
        (LinearMap.ker (OMA.S_mo_297685.dualPeriod F)).subtype.dualMap := by
      intro φ
      obtain ⟨g, hg⟩ := LinearMap.exists_extend φ
      exact ⟨g, hg⟩
    have h3 : Function.Surjective (LinearMap.fst ℝ N P) := LinearMap.fst_surjective
    exact (h2.comp h1).comp h3
