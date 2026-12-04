import OMAStatements.S_mo_272754

-- Original Lean proof by @marcusbuffett.

open scoped Manifold ContDiff

theorem OMA.solution : type_of% @OMA.S_mo_272754.main := by
  intro n U
  rw [eq_bot_iff]
  intro f hf
  rw [Ideal.mem_bot]
  ext x
  let ev : C^∞⟮𝓡 n, U; 𝓘(ℝ), ℝ⟯ →+* ℝ := ContMDiffMap.evalRingHom x
  have hmax : (RingHom.ker ev).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective ev (fun r => ⟨ContMDiffMap.const r, rfl⟩)
  have hle : Ideal.jacobson (⊥ : Ideal C^∞⟮𝓡 n, U; 𝓘(ℝ), ℝ⟯) ≤ RingHom.ker ev :=
    sInf_le ⟨bot_le, hmax⟩
  exact (RingHom.mem_ker (f := ev)).mp (hle hf)
