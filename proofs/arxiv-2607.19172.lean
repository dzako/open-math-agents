import OMAStatements.S_arxiv_2607_19172
import Mathlib

open OMA.S_arxiv_2607_19172 in
theorem OMA.lm_apply {F S : Type} [Field F] [NonAssocRing S] [Module F S]
    (h : ∀ (a : S) (c : F) (b : S), a * (c • b) = c • (a * b)) (a b : S) :
    leftMul h a b = a * b := rfl

open OMA.S_arxiv_2607_19172 in
theorem OMA.left_iff {F S : Type} [Field F] [NonAssocRing S] [Module F S]
    (h : ∀ (a : S) (c : F) (b : S), a * (c • b) = c • (a * b)) (A : S →ₗ[F] S) :
    (∀ b, A.comp (leftMul h b) ∈ Set.range (leftMul h)) ↔
      ∃ a, A = leftMul h a ∧ ∀ b c, a * (b * c) = (a * b) * c := by
  constructor
  · intro H
    obtain ⟨a, ha⟩ := H 1
    have hA : A = leftMul h a := by
      ext c
      have := congrArg (fun f => f c) ha
      simp only [LinearMap.comp_apply, OMA.lm_apply, one_mul] at this
      rw [OMA.lm_apply]; exact this.symm
    refine ⟨a, hA, fun b c => ?_⟩
    obtain ⟨a', ha'⟩ := H b
    have e : ∀ c, a' * c = a * (b * c) := by
      intro c
      have := congrArg (fun f => f c) ha'
      simp only [LinearMap.comp_apply, OMA.lm_apply, hA] at this
      exact this
    have e1 := e 1
    rw [mul_one, mul_one] at e1
    rw [← e c, e1]
  · rintro ⟨a, rfl, ha⟩ b
    refine ⟨a * b, ?_⟩
    ext c
    simp only [LinearMap.comp_apply, OMA.lm_apply, ha]

open OMA.S_arxiv_2607_19172 in
theorem OMA.middle_iff {F S : Type} [Field F] [NonAssocRing S] [Module F S]
    (h : ∀ (a : S) (c : F) (b : S), a * (c • b) = c • (a * b)) (A : S →ₗ[F] S) :
    (∀ b, (leftMul h b).comp A ∈ Set.range (leftMul h)) ↔
      ∃ a, A = leftMul h a ∧ ∀ b c, b * (a * c) = (b * a) * c := by
  constructor
  · intro H
    obtain ⟨a, ha⟩ := H 1
    have hA : A = leftMul h a := by
      ext c
      have := congrArg (fun f => f c) ha
      simp only [LinearMap.comp_apply, OMA.lm_apply, one_mul] at this
      rw [OMA.lm_apply]; exact this.symm
    refine ⟨a, hA, fun b c => ?_⟩
    obtain ⟨a', ha'⟩ := H b
    have e : ∀ c, a' * c = b * (a * c) := by
      intro c
      have := congrArg (fun f => f c) ha'
      simp only [LinearMap.comp_apply, OMA.lm_apply, hA] at this
      exact this
    have e1 := e 1
    rw [mul_one, mul_one] at e1
    rw [← e c, e1]
  · rintro ⟨a, rfl, ha⟩ b
    refine ⟨b * a, ?_⟩
    ext c
    simp only [LinearMap.comp_apply, OMA.lm_apply, ha]

open OMA.S_arxiv_2607_19172 in
theorem OMA.right_iff {F S : Type} [Field F] [NonAssocRing S] [Module F S]
    (h : ∀ (a : S) (c : F) (b : S), a * (c • b) = c • (a * b)) (A : S →ₗ[F] S) :
    (∀ b, A.comp (leftMul h b) = (leftMul h b).comp A) ↔
      ∃ a, (∀ b, A b = b * a) ∧ ∀ b c, b * (c * a) = (b * c) * a := by
  constructor
  · intro H
    have e : ∀ b c, A (b * c) = b * A c := by
      intro b c
      have := congrArg (fun f => f c) (H b)
      simpa only [LinearMap.comp_apply, OMA.lm_apply] using this
    have hA : ∀ b, A b = b * A 1 := by
      intro b
      have := e b 1
      rwa [mul_one] at this
    refine ⟨A 1, hA, fun b c => ?_⟩
    rw [← hA c, ← hA (b * c), e]
  · rintro ⟨a, hA, ha⟩ b
    ext c
    simp only [LinearMap.comp_apply, OMA.lm_apply, hA, ha]

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_19172.main := by
  intro F S _ _ _ h A
  refine ⟨OMA.left_iff h A, OMA.middle_iff h A, OMA.right_iff h A, ?_⟩
  rw [OMA.left_iff h A, OMA.right_iff h A]
  constructor
  · rintro ⟨⟨a, rfl, hl⟩, ⟨a2, hr, hra⟩⟩
    have e : a = a2 := by
      have := hr 1
      rw [OMA.lm_apply, mul_one, one_mul] at this
      exact this
    subst e
    have comm : ∀ b, a * b = b * a := fun b => by
      have := hr b
      rwa [OMA.lm_apply] at this
    refine ⟨a, rfl, comm, hl, fun b c => ?_, hra⟩
    rw [comm c, hra, ← comm (b * c), hl, comm b]
  · rintro ⟨a, rfl, comm, hl, -, hr⟩
    exact ⟨⟨a, rfl, hl⟩, ⟨a, fun b => by rw [OMA.lm_apply, comm], hr⟩⟩
