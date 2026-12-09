import OMAStatements.S_arxiv_1807_02627
import Mathlib

namespace OMA.P_arxiv_1807_02627
open OMA.S_arxiv_1807_02627

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

def comp0 (G : Globular A) : Composition G :=
  fun i p => p.1.1 + p.1.2 - G.boundary true i p.1.1

theorem composes_comp0 (G : Globular A) (i : ℕ) (x y z : A) :
    Composes G (comp0 G) i x y z ↔ Matching G i x y ∧ z = x + y - G.boundary true i x := by
  constructor
  · rintro ⟨h, rfl⟩
    exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h, rfl⟩

theorem idem (G : Globular A) (ε δ : Bool) (i : ℕ) (x : A) :
    G.boundary ε i (G.boundary δ i x) = G.boundary δ i x := G.above ε δ le_rfl x

theorem bl (G : Globular A) {i j : ℕ} (h : i < j) (ε δ : Bool) (x : A) :
    G.boundary ε i (G.boundary δ j x) = G.boundary ε i x := G.below ε δ h x

theorem ab (G : Globular A) {i j : ℕ} (h : j ≤ i) (ε δ : Bool) (x : A) :
    G.boundary ε i (G.boundary δ j x) = G.boundary δ j x := G.above ε δ h x

theorem composes_unique {G : Globular A} {c : Composition G} {i : ℕ} {x y z z' : A}
    (h1 : Composes G c i x y z) (h2 : Composes G c i x y z') : z = z' := by
  obtain ⟨_, rfl⟩ := h1
  obtain ⟨_, rfl⟩ := h2
  rfl

theorem strict_comp0 (G : Globular A) : Strict G (comp0 G) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i x
    rw [composes_comp0]
    refine ⟨?_, ?_⟩
    · unfold Matching
      rw [idem]
    · rw [idem]
      abel
  · intro i x
    rw [composes_comp0]
    refine ⟨?_, ?_⟩
    · unfold Matching
      rw [idem]
    · abel
  · intro i x y z hc
    rw [composes_comp0] at hc
    obtain ⟨h, rfl⟩ := hc
    unfold Matching at h
    rw [map_sub, map_add, idem, ← h]
    abel
  · intro i x y z hc
    rw [composes_comp0] at hc
    obtain ⟨h, rfl⟩ := hc
    rw [map_sub, map_add, idem]
    abel
  · intro ε i j x y z hij hc
    rw [composes_comp0] at hc
    obtain ⟨h, rfl⟩ := hc
    unfold Matching at h
    rw [composes_comp0]
    refine ⟨?_, ?_⟩
    · unfold Matching
      rw [bl G hij, bl G hij]
      exact h
    · rw [map_sub, map_add, bl G hij, ab G hij.le]
  · intro i x y z u v h1 h2
    rw [composes_comp0] at h1 h2
    obtain ⟨m1, rfl⟩ := h1
    obtain ⟨m2, rfl⟩ := h2
    unfold Matching at m1 m2
    have hxy : G.boundary true i x = G.boundary false i y := by
      rw [m2, map_sub, map_add, idem, ← m1]
      abel
    refine ⟨x + y - G.boundary true i x, ?_, ?_⟩
    · rw [composes_comp0]
      exact ⟨hxy, rfl⟩
    · rw [composes_comp0]
      refine ⟨?_, ?_⟩
      · unfold Matching
        rw [map_sub, map_add, idem, ← m1]
        abel
      · rw [map_sub, map_add, idem]
        abel
  · intro i j x y z w a b d hij h1 h2 h3
    rw [composes_comp0] at h1 h2 h3
    obtain ⟨m1, rfl⟩ := h1
    obtain ⟨m2, rfl⟩ := h2
    obtain ⟨m3, rfl⟩ := h3
    unfold Matching at m1 m2 m3
    have hxy : G.boundary true i x = G.boundary true i y := by
      have := congrArg (G.boundary true i) m1
      rwa [bl G hij, bl G hij] at this
    have hzw : G.boundary false i z = G.boundary false i w := by
      have := congrArg (G.boundary false i) m2
      rwa [bl G hij, bl G hij] at this
    have hxz : G.boundary true i x = G.boundary false i z := by
      have h4 := m3
      simp only [map_add, map_sub, bl G hij] at h4
      rw [← hxy, ← hzw] at h4
      calc G.boundary true i x
          = G.boundary true i x + G.boundary true i x - G.boundary true i x := by abel
        _ = G.boundary false i z + G.boundary false i z - G.boundary false i z := h4
        _ = G.boundary false i z := by abel
    refine ⟨x + z - G.boundary true i x, y + w - G.boundary true i y, ?_, ?_, ?_⟩
    · rw [composes_comp0]
      exact ⟨hxz, rfl⟩
    · rw [composes_comp0]
      refine ⟨?_, rfl⟩
      unfold Matching
      rw [← hxy, hxz, hzw]
    · rw [composes_comp0]
      refine ⟨?_, ?_⟩
      · unfold Matching
        simp only [map_add, map_sub, ab G hij.le]
        rw [m1, m2, hxy]
      · simp only [map_add, map_sub, bl G hij, ab G hij.le]
        rw [hxy]
        abel
  · intro i x y z x' y' z' h1 h2
    rw [composes_comp0] at h1 h2
    obtain ⟨m1, rfl⟩ := h1
    obtain ⟨m2, rfl⟩ := h2
    unfold Matching at m1 m2
    rw [composes_comp0]
    refine ⟨?_, ?_⟩
    · unfold Matching
      rw [map_add, map_add, m1, m2]
    · rw [map_add]
      abel

theorem formula (G : Globular A) (c : Composition G) (hc : Strict G c) :
    ∀ i p, c i p = p.1.1 + p.1.2 - G.boundary true i p.1.1 := by
  intro i p
  obtain ⟨⟨x, y⟩, h⟩ := p
  have hm := h
  unfold Matching at hm
  dsimp only
  have h0 : Composes G c i x y (c i ⟨(x, y), h⟩) := ⟨h, rfl⟩
  have h3 := hc.add _ _ _ _ _ _ _ (hc.rightUnit i x) (hc.leftUnit i y)
  have h4 := hc.add _ _ _ _ _ _ _ h0 (hc.leftUnit i (G.boundary true i x))
  rw [← hm] at h3
  rw [idem, add_comm y] at h4
  have := composes_unique h4 h3
  exact eq_sub_of_add_eq this

theorem solution_main : type_of% @OMA.S_arxiv_1807_02627.main := by
  intro A B _ _ G H
  refine ⟨⟨comp0 G, strict_comp0 G, ?_⟩, fun c hc => formula G c hc, ?_⟩
  · intro c hc
    funext i p
    rw [formula G c hc]
    rfl
  · intro c d hc hd f hf i x y z hcomp
    obtain ⟨h, rfl⟩ := hcomp
    have hm : Matching H i (f x) (f y) := by
      unfold Matching at h ⊢
      rw [← hf, ← hf, h]
    rw [formula G c hc]
    refine ⟨hm, ?_⟩
    rw [formula H d hd]
    dsimp only
    rw [map_sub, map_add, hf]

end OMA.P_arxiv_1807_02627

theorem OMA.solution : type_of% @OMA.S_arxiv_1807_02627.main :=
  OMA.P_arxiv_1807_02627.solution_main
