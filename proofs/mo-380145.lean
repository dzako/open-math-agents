import OMAStatements.S_mo_380145
import Mathlib

theorem Y380145_zip {α : Type} (U V : List α) (x y : α) (i : ℕ) :
    List.zipWithAll (Prod.mk : Option α → Option α → Option α × Option α)
        (List.replicate i x ++ U) (List.replicate i y ++ V) =
      List.replicate i (some x, some y) ++ List.zipWithAll Prod.mk U V := by
  induction i with
  | zero => simp
  | succ i ih => simp [List.replicate_succ, ih]

open OMA.S_mo_380145 in
theorem Y380145_ppos (p q : Letter) (i : ℕ) : power p q (i : ℤ) = List.replicate i p := by
  unfold OMA.S_mo_380145.power
  simp

open OMA.S_mo_380145 in
theorem Y380145_pneg (p q : Letter) (i : ℕ) : power p q (-(i : ℤ)) = List.replicate i q := by
  unfold OMA.S_mo_380145.power
  rcases i with _ | i
  · simp
  · rw [if_neg (by omega)]
    simp
    omega

open OMA.S_mo_380145 in
theorem Y380145_u (i j : ℕ) : normalForm (i : ℤ) (j : ℤ) =
    Letter.one :: (List.replicate i Letter.a ++ (List.replicate j Letter.b ++ [Letter.one])) := by
  simp [OMA.S_mo_380145.normalForm, Y380145_ppos]

open OMA.S_mo_380145 in
theorem Y380145_v (i j : ℕ) : inverseWord (normalForm (-((j + 1 : ℕ) : ℤ)) (-(i : ℤ))) =
    Letter.one :: (List.replicate i Letter.b ++
      (List.replicate j Letter.a ++ [Letter.a, Letter.one])) := by
  unfold OMA.S_mo_380145.normalForm
  rw [Y380145_pneg, Y380145_pneg]
  simp [OMA.S_mo_380145.inverseWord,
    OMA.S_mo_380145.Letter.inv]
  rw [List.replicate_succ', List.append_assoc]
  rfl

open OMA.S_mo_380145 in
def Y380145W (i j : ℕ) : List (Option Letter × Option Letter) :=
  (some Letter.one, some Letter.one) :: (List.replicate i (some Letter.a, some Letter.b) ++
    (List.replicate j (some Letter.b, some Letter.a) ++
      [(some Letter.one, some Letter.a), (none, some Letter.one)]))

open OMA.S_mo_380145 in
theorem Y380145_conv (i j : ℕ) :
    convolution (normalForm (i : ℤ) (j : ℤ)) (inverseWord (normalForm (-((j + 1 : ℕ) : ℤ)) (-(i : ℤ))))
      = Y380145W i j := by
  rw [Y380145_u, Y380145_v]
  unfold OMA.S_mo_380145.convolution Y380145W
  simp only [List.zipWithAll_cons_cons]
  rw [Y380145_zip, Y380145_zip]
  rfl

open OMA.S_mo_380145 in
theorem Y380145_val (i j : ℕ) :
    wordValue (normalForm (i : ℤ) (j : ℤ)) + Letter.a.value =
      wordValue (inverseWord (normalForm (-((j + 1 : ℕ) : ℤ)) (-(i : ℤ)))) ↔ i = j := by
  rw [Y380145_u, Y380145_v]
  simp [OMA.S_mo_380145.wordValue, OMA.S_mo_380145.Letter.value, List.sum_replicate, Prod.ext_iff]
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_380145.main) := by
  rintro ⟨L, _, h1, h2, h3⟩
  obtain ⟨σ, _, M, hM⟩ := h3 OMA.S_mo_380145.Letter.a
  have key : ∀ i j : ℕ, Y380145W i j ∈ M.accepts ↔ i = j := by
    intro i j
    rw [← Y380145_conv, hM]
    constructor
    · rintro ⟨_, _, h⟩
      exact (Y380145_val i j).1 h
    · intro h
      exact ⟨h1 _ _, h2 _ (h1 _ _), (Y380145_val i j).2 h⟩
  let f : ℕ → σ := fun i => M.eval ((some OMA.S_mo_380145.Letter.one,
    some OMA.S_mo_380145.Letter.one) :: List.replicate i
      (some OMA.S_mo_380145.Letter.a, some OMA.S_mo_380145.Letter.b))
  obtain ⟨i1, i2, hne, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hW : ∀ i j, Y380145W i j = ((some OMA.S_mo_380145.Letter.one,
      some OMA.S_mo_380145.Letter.one) :: List.replicate i
        (some OMA.S_mo_380145.Letter.a, some OMA.S_mo_380145.Letter.b)) ++
      (List.replicate j (some OMA.S_mo_380145.Letter.b, some OMA.S_mo_380145.Letter.a) ++
        [(some OMA.S_mo_380145.Letter.one, some OMA.S_mo_380145.Letter.a),
          (none, some OMA.S_mo_380145.Letter.one)]) := by
    intro i j
    simp [Y380145W]
  have h11 := (key i1 i1).2 rfl
  have h21 : Y380145W i2 i1 ∈ M.accepts := by
    rw [DFA.mem_accepts, hW] at h11 ⊢
    unfold DFA.eval at h11 ⊢
    rw [DFA.evalFrom_of_append] at h11 ⊢
    have e1 : M.evalFrom M.start ((some OMA.S_mo_380145.Letter.one,
      some OMA.S_mo_380145.Letter.one) :: List.replicate i2
        (some OMA.S_mo_380145.Letter.a, some OMA.S_mo_380145.Letter.b)) = f i2 := rfl
    have e2 : M.evalFrom M.start ((some OMA.S_mo_380145.Letter.one,
      some OMA.S_mo_380145.Letter.one) :: List.replicate i1
        (some OMA.S_mo_380145.Letter.a, some OMA.S_mo_380145.Letter.b)) = f i1 := rfl
    rw [e1, ← heq]
    rw [e2] at h11
    exact h11
  exact hne ((key i2 i1).1 h21).symm
