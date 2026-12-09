import OMAStatements.S_mo_462749
import Mathlib

/-!
McShane extension. For every `x` the family `a ↦ dist x a + f a` is bounded below by
`f a₀ - dist x a₀` (because `f` is 1-Lipschitz on `A`), so its infimum `F x` behaves well.
* `F a = f a`: the term `a` itself gives `≤`, and `f a ≤ dist a b + f b` gives `≥`.
* `F x - dist x y ≤ F y`, by the triangle inequality termwise; hence `F` is 1-Lipschitz.
* If `G` is a 1-Lipschitz extension, then `G x ≤ G a + dist x a = f a + dist x a` for every `a`,
  so `G x ≤ F x`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_462749.main := by
  intro X _ A hA f hf
  obtain ⟨a0, ha0⟩ := hA
  have hne : Nonempty A := ⟨⟨a0, ha0⟩⟩
  have hf' : ∀ a b : A, f a - f b ≤ dist (a : X) (b : X) := fun a b =>
    (le_abs_self _).trans (hf a b)
  have hbdd : ∀ x : X, BddBelow (Set.range fun a : A => dist x (a : X) - (-f a)) := by
    intro x
    refine ⟨f ⟨a0, ha0⟩ - dist x a0, ?_⟩
    rintro _ ⟨a, rfl⟩
    have h1 : f ⟨a0, ha0⟩ - f a ≤ dist a0 (a : X) := hf' ⟨a0, ha0⟩ a
    have h2 := dist_triangle a0 x (a : X)
    have h3 := dist_comm a0 x
    show f ⟨a0, ha0⟩ - dist x a0 ≤ dist x (a : X) - (-f a)
    linarith
  have key : ∀ x y : X, (⨅ a : A, dist x (a : X) - (-f a)) - dist x y
      ≤ ⨅ a : A, dist y (a : X) - (-f a) := by
    intro x y
    apply le_ciInf
    intro a
    have h1 : (⨅ a : A, dist x (a : X) - (-f a)) ≤ dist x (a : X) - (-f a) :=
      ciInf_le (hbdd x) a
    have h2 := dist_triangle x y (a : X)
    show (⨅ a : A, dist x (a : X) - (-f a)) - dist x y ≤ dist y (a : X) - (-f a)
    linarith
  refine ⟨fun x => ⨅ a : A, dist x (a : X) - (-f a), fun x => rfl, ?_, ?_, ?_⟩
  · intro a
    show (⨅ b : A, dist (a : X) (b : X) - (-f b)) = f a
    apply le_antisymm
    · have h1 : (⨅ b : A, dist (a : X) (b : X) - (-f b)) ≤ dist (a : X) (a : X) - (-f a) :=
        ciInf_le (hbdd (a : X)) a
      have h0 := dist_self (a : X)
      linarith
    · apply le_ciInf
      intro b
      have h1 := hf' a b
      show f a ≤ dist (a : X) (b : X) - (-f b)
      linarith
  · intro x y
    show |(⨅ a : A, dist x (a : X) - (-f a)) - ⨅ a : A, dist y (a : X) - (-f a)| ≤ dist x y
    rw [abs_sub_le_iff]
    have h1 := key x y
    have h2 := key y x
    have h3 := dist_comm x y
    constructor <;> linarith
  · intro G hG hGl x
    show G x ≤ ⨅ a : A, dist x (a : X) - (-f a)
    apply le_ciInf
    intro a
    have h1 : G x - G (a : X) ≤ dist x (a : X) := (le_abs_self _).trans (hGl x (a : X))
    have h2 := hG a
    show G x ≤ dist x (a : X) - (-f a)
    linarith
