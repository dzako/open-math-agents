import OMAStatements.S_arxiv_2406_03982
import Mathlib

namespace OMA.P_arxiv_2406_03982

open ContinuousLinearMap OMA.S_arxiv_2406_03982
open scoped NNReal

theorem mem_pb {Y Z W : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (Q : Y →L[ℝ] Z) (T : W →L[ℝ] Z)
    (v : Y × W) : v ∈ pullback Q T ↔ Q v.1 = T v.2 := by
  unfold pullback
  rw [LinearMap.mem_ker]
  simp [sub_eq_zero]

theorem solution_main : type_of% @OMA.S_arxiv_2406_03982.main := by
  intro X Y Z W _ _ _ _ _ _ _ _ _ _ _ _ d Q T hd hQ hex
  have hcl : IsClosed (pullback Q T : Set (Y × W)) :=
    ContinuousLinearMap.isClosed_ker _
  refine ⟨hcl.completeSpace_coe, ?_⟩
  have hs : ∀ x, ((d.prod (0 : X →L[ℝ] W)) x) ∈ pullback Q T := by
    intro x
    rw [mem_pb]
    have : d x ∈ Q.ker := by rw [hex]; exact ⟨x, rfl⟩
    rw [LinearMap.mem_ker] at this
    have h0 : Q (d x) = 0 := this
    simp [h0]
  let s : X →L[ℝ] pullback Q T := (d.prod (0 : X →L[ℝ] W)).codRestrict _ hs
  let p : pullback Q T →L[ℝ] W := (snd ℝ Y W).comp (pullback Q T).subtypeL
  have hp : ∀ z, p z = z.val.2 := fun z => rfl
  refine ⟨s, p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b h
    apply hd
    have := congrArg (fun z : pullback Q T => z.val.1) h
    simpa [s] using this
  · intro w
    obtain ⟨y, hy⟩ := hQ (T w)
    exact ⟨⟨(y, w), (mem_pb Q T _).2 hy⟩, rfl⟩
  · ext z
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    show p z = 0 ↔ ∃ y, s y = z
    rw [hp]
    constructor
    · intro h2
      have h1 : z.val.1 ∈ Q.ker := by
        rw [LinearMap.mem_ker]
        show Q z.val.1 = 0
        have := (mem_pb Q T z.val).1 z.2
        rw [this, h2, map_zero]
      rw [hex] at h1
      obtain ⟨x, hx⟩ := h1
      refine ⟨x, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · simpa [s] using hx
      · simpa [s] using h2.symm
    · rintro ⟨x, rfl⟩
      simp [s]
  · intro x
    simp [s]
  · intro z
    exact ⟨rfl, (mem_pb Q T z.val).1 z.2⟩
  · rintro ⟨K, f, hf, hfr⟩
    have hmem : ∀ w, (f (T w), w) ∈ pullback Q T := by
      intro w
      rw [mem_pb]
      exact hfr (T w)
    refine ⟨max (K * ‖T‖₊) 1, fun w => ⟨(f (T w), w), hmem w⟩, ?_, ?_⟩
    · exact LipschitzWith.subtype_mk ((hf.comp T.lipschitz).prodMk LipschitzWith.id) hmem
    · intro w
      rfl
  · rintro ⟨f, hfr⟩
    have hmem : ∀ w, ((f.comp T).prod (ContinuousLinearMap.id ℝ W)) w ∈ pullback Q T := by
      intro w
      rw [mem_pb]
      exact hfr (T w)
    refine ⟨((f.comp T).prod (ContinuousLinearMap.id ℝ W)).codRestrict _ hmem, ?_⟩
    intro w
    rfl

end OMA.P_arxiv_2406_03982

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_03982.main :=
  OMA.P_arxiv_2406_03982.solution_main
