import OMAStatements.S_oeis_a282482

open OMA.S_oeis_a282482

def ev (r : List (List Bool)) (t : ℕ) (x y : ℤ) : Bool :=
  if -↑t ≤ x ∧ x ≤ ↑t ∧ -↑t ≤ y ∧ y ≤ ↑t then (r.getD (y + t).toNat []).getD (x + t).toNat false
  else false

def cfg : ℕ → List (List Bool)
  | 0 => [[true]]
  | t + 1 => (List.range (2 * t + 3)).map fun j : ℕ => (List.range (2 * t + 3)).map fun i : ℕ =>
      step (ev (cfg t) t) ((i : ℤ) - (t + 1)) ((j : ℤ) - (t + 1))

lemma state_eq (t : ℕ) : state t = ev (cfg t) t := by
  induction t with
  | zero =>
    funext x y
    simp only [state, ev]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 0 := by omega
      rfl
    · simp; omega
  | succ t ih =>
    funext x y
    simp only [state, ih, ev]
    split_ifs with h
    · simp [cfg, List.getD_eq_getElem?_getD, show (y + (t + 1)).toNat < 2 * t + 3 by omega,
        show (x + (t + 1)).toNat < 2 * t + 3 by omega]
      congr 1 <;> omega
    · simp (disch := omega) only [step, ev, if_neg]
      rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a282482.main) := by
  rintro ⟨h, _⟩
  have h10 := h 10 (by decide)
  simp only [a, state_eq] at h10
  revert h10
  decide +kernel
