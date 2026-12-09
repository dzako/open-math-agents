import OMAStatements.S_mo_226377
import Mathlib

open OMA.S_mo_226377

theorem OMA.mass_nonneg {n : ℕ} (rank : Order n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (out : Order n) (A : OMA.S_mo_226377.Tree n) : 0 ≤ A.mass rank p out := by
  induction A with
  | leaf r => simp only [OMA.S_mo_226377.Tree.mass]; split_ifs <;> norm_num
  | ask i j h y no ihy ihn =>
    simp only [OMA.S_mo_226377.Tree.mass]
    have h1 : 0 ≤ 1 - p := by linarith
    split_ifs <;> positivity

theorem OMA.mass_mul_sum {n : ℕ} (rank : Order n) (p : ℝ) (f : Order n → ℝ)
    (A : OMA.S_mo_226377.Tree n) : ∑ out, A.mass rank p out * f out = A.traverse rank p f := by
  induction A with
  | leaf r => simp [OMA.S_mo_226377.Tree.mass, OMA.S_mo_226377.Tree.traverse]
  | ask i j h y no ihy ihn =>
    simp only [OMA.S_mo_226377.Tree.mass, OMA.S_mo_226377.Tree.traverse]
    split_ifs
    · simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, ihy, ihn]
    · simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, ihy, ihn]

theorem OMA.trav_one {n : ℕ} (rank : Order n) (p : ℝ) (A : OMA.S_mo_226377.Tree n) :
    A.traverse rank p (fun _ => 1) = 1 := by
  induction A with
  | leaf r => simp [OMA.S_mo_226377.Tree.traverse]
  | ask i j h y no ihy ihn =>
    simp only [OMA.S_mo_226377.Tree.traverse, ihy, ihn]; split_ifs <;> ring

theorem OMA.univ2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  decide

def OMA.treeA : OMA.S_mo_226377.Tree 2 :=
  .ask 0 1 (by decide) (.leaf 1) (.leaf (Equiv.swap 0 1))

def OMA.treeB : OMA.S_mo_226377.Tree 2 :=
  .ask 0 1 (by decide)
    (.ask 0 1 (by decide) (.leaf 1) (.ask 0 1 (by decide) (.leaf 1) (.leaf (Equiv.swap 0 1))))
    (.ask 0 1 (by decide) (.ask 0 1 (by decide) (.leaf 1) (.leaf (Equiv.swap 0 1)))
      (.leaf (Equiv.swap 0 1)))

theorem OMA.corrA : Correct OMA.treeA := by unfold Correct; decide
theorem OMA.corrB : Correct OMA.treeB := by unfold Correct; decide

theorem OMA.solution : type_of% @OMA.S_mo_226377.main := by
  have key : ∀ (n m : ℕ), m ≤ n → ∀ (A : OMA.S_mo_226377.Tree n), Correct A → ∀ (p : ℝ), 0 ≤ p → p ≤ 1 →
      (∀ rank, (∀ out, 0 ≤ A.mass rank p out) ∧ (∑ out, A.mass rank p out) = 1) ∧
      expected A m p = (∑ rank : Order n, A.traverse rank p (fun out => overlap m rank out)) /
        (Fintype.card (Order n) : ℝ) := by
    intro n m _ A _ p hp0 hp1
    refine ⟨fun rank => ⟨fun out => OMA.mass_nonneg rank p hp0 hp1 out A, ?_⟩, ?_⟩
    · have := OMA.mass_mul_sum rank p (fun _ => 1) A
      simp only [mul_one] at this
      rw [this, OMA.trav_one]
    · unfold expected
      congr 1
      exact Finset.sum_congr rfl (fun rank _ => OMA.mass_mul_sum rank p _ A)
  refine ⟨key, ?_⟩
  have card2 : (Fintype.card (Order 2) : ℝ) = 2 := by
    rw [Fintype.card_perm]; simp
  have o11 : overlap 1 (1 : Order 2) 1 = 1 := by decide
  have o1s : overlap 1 (1 : Order 2) (Equiv.swap 0 1) = 0 := by decide
  have os1 : overlap 1 (Equiv.swap 0 1 : Order 2) 1 = 0 := by decide
  have oss : overlap 1 (Equiv.swap 0 1 : Order 2) (Equiv.swap 0 1) = 1 := by decide
  have c1 : ((1 : Order 2) 0 < (1 : Order 2) 1) := by decide
  have cs : ¬ ((Equiv.swap 0 1 : Order 2) 0 < (Equiv.swap 0 1 : Order 2) 1) := by decide
  have hs1 : (1 : Order 2) ≠ Equiv.swap 0 1 := by decide
  refine ⟨OMA.treeA, OMA.treeB, OMA.corrA, OMA.corrB, fun p hp hp2 => ?_⟩
  have eA : expected OMA.treeA 1 p = 1 - p := by
    rw [(key 2 1 (by norm_num) _ OMA.corrA p hp.le (by linarith)).2, card2, OMA.univ2,
      Finset.sum_pair hs1]
    simp only [OMA.treeA, OMA.S_mo_226377.Tree.traverse, if_pos c1, if_neg cs, o11, o1s, os1, oss]
    push_cast; ring
  have eB : expected OMA.treeB 1 p = 1-3*p^2+2*p^3 := by
    rw [(key 2 1 (by norm_num) _ OMA.corrB p hp.le (by linarith)).2, card2, OMA.univ2,
      Finset.sum_pair hs1]
    simp only [OMA.treeB, OMA.S_mo_226377.Tree.traverse, if_pos c1, if_neg cs, o11, o1s, os1, oss]
    push_cast; ring
  refine ⟨eA, eB, ?_⟩
  rw [eA, eB]
  nlinarith [mul_pos (mul_pos hp (by linarith : (0:ℝ) < 1-p)) (by linarith : (0:ℝ) < 1-2*p)]
