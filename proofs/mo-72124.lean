import OMAStatements.S_mo_72124
import Mathlib

namespace OMA.P72124

open OMA.S_mo_72124

def wa : List Lattice := [(1, 0), (2, 0), (3, 0), (3, 1), (3, 2), (4, 2), (4, 3), (3, 3), (2, 3),
  (1, 3), (1, 2), (2, 2), (2, 1), (1, 1), (0, 1), (0, 0)]

def wb : List Lattice := [(1, 0), (2, 0), (3, 0), (3, 1), (4, 1), (4, 2), (3, 2), (3, 3), (2, 3),
  (2, 2), (2, 1), (1, 1), (1, 2), (1, 3), (0, 3), (0, 4)]

theorem ham_a : Hamiltonian 4 wa := by decide

theorem ham_b : Hamiltonian 4 wb := by decide

theorem end_a : endpoint 0 wa = (0, 0) := by decide

theorem end_b : endpoint 0 wb = (0, 4) := by decide

theorem plane_htpy {Y : Type*} [TopologicalSpace Y] (γ σ : C(unitInterval, Plane))
    (h0 : γ 0 = σ 0) (h1 : γ 1 = σ 1) (g : C(Plane, Y)) :
    (g.comp γ).HomotopicRel (g.comp σ) {0, 1} := by
  let F : γ.HomotopyRel σ {0, 1} :=
    { toHomotopy := ContinuousMap.Homotopy.affine γ σ
      prop' := by
        intro t x hx
        rcases hx with rfl | rfl
        · simp [h0]
        · simp [h1] }
  exact ⟨F.compContinuousMap g⟩

end OMA.P72124

open OMA.P72124 OMA.S_mo_72124 in
theorem OMA.solution : type_of% @OMA.S_mo_72124.main := by
  refine ⟨4, by norm_num, wa, wb, ham_a, ham_b, ?_, ?_, ?_⟩
  · have h := plane_htpy (trace 0 wa).toContinuousMap
      (ContinuousMap.const unitInterval ((0 : ℝ), (0 : ℝ)))
      (by show (trace 0 wa) 0 = _; rw [Path.source]; simp [point]) (by
        show (trace 0 wa) 1 = _
        rw [Path.target, end_a]
        simp [point]) (project 4)
    have hc : (project 4).comp (ContinuousMap.const unitInterval ((0 : ℝ), (0 : ℝ))) =
        ContinuousMap.const _ 0 := by
      ext t <;> simp [project] <;> rfl
    rw [hc] at h
    exact h
  · exact plane_htpy (trace 0 wb).toContinuousMap
      (Path.segment (0 : Plane) (0, ((4 : ℕ) : ℝ))).toContinuousMap
      (by
        show (trace 0 wb) 0 = (Path.segment (0 : Plane) (0, ((4 : ℕ) : ℝ))) 0
        rw [Path.source, Path.source]; simp [point]) (by
        show (trace 0 wb) 1 = (Path.segment (0 : Plane) (0, ((4 : ℕ) : ℝ))) 1
        rw [Path.target, Path.target, end_b]
        simp [point]) (project 4)
  · rintro ⟨F⟩
    have G := F.compContinuousMap (ContinuousMap.snd : C(Torus 4, AddCircle ((4 : ℕ) : ℝ)))
    have cov := AddCircle.isCoveringMap_coe (𝕜 := ℝ) ((4 : ℕ) : ℝ)
    let f₀ : C(unitInterval, ℝ) :=
      ⟨fun s => ((Path.segment (0 : Plane) (0, ((4 : ℕ) : ℝ))) s).2, continuous_snd.comp (Path.segment (0 : Plane) (0, ((4 : ℕ) : ℝ))).continuous⟩
    let f₁ : C(unitInterval, ℝ) := ContinuousMap.const _ 0
    have e0 : ContinuousMap.comp ⟨((↑) : ℝ → AddCircle ((4 : ℕ) : ℝ)), cov.continuous⟩ f₀ =
        (ContinuousMap.snd : C(Torus 4, AddCircle ((4 : ℕ) : ℝ))).comp (meridian 4) := by
      ext s; rfl
    have e1 : ContinuousMap.comp ⟨((↑) : ℝ → AddCircle ((4 : ℕ) : ℝ)), cov.continuous⟩ f₁ =
        (ContinuousMap.snd : C(Torus 4, AddCircle ((4 : ℕ) : ℝ))).comp
          (ContinuousMap.const _ 0) := by
      ext s; simp [f₁]
    have hf : f₀.HomotopicRel f₁ {0, 1} := by
      refine (cov.homotopicRel_iff_comp (f₀ := f₀) (f₁ := f₁) (S := {0, 1})
        ⟨0, Or.inl rfl, ?_⟩).2 ?_
      · simp [f₀, f₁]
      · rw [e0, e1]; exact ⟨G⟩
    obtain ⟨H⟩ := hf
    have h1 := H.eq_fst 0 (Or.inr rfl : (1 : unitInterval) ∈ ({0, 1} : Set unitInterval))
    have h2 := H.eq_snd 0 (Or.inr rfl : (1 : unitInterval) ∈ ({0, 1} : Set unitInterval))
    rw [h1] at h2
    simp [f₀, f₁] at h2
