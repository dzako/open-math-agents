import OMAStatements.S_mo_198082
import Mathlib

theorem OMA.sumBound {X : Type} [DecidableEq X] (f : Finset X → ℝ) (mf : Monotone f)
    (dr : ∀ A B : Finset X, A ⊆ B → ∀ x ∉ B, f (insert x B) - f B ≤ f (insert x A) - f A)
    (S T : Finset X) :
    f (T ∪ S) - f S ≤ ∑ o ∈ T, (f (insert o S) - f S) := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert o T hoT ih =>
    rw [Finset.sum_insert hoT, Finset.insert_union]
    have hpos : 0 ≤ f (insert o S) - f S := by
      have := mf (Finset.subset_insert o S); linarith
    by_cases h : o ∈ T ∪ S
    · rw [Finset.insert_eq_of_mem h]; linarith
    · have := dr S (T ∪ S) Finset.subset_union_right o h
      linarith

theorem OMA.solution : type_of% @OMA.S_mo_198082.main := by
  intro X _ f mf dr S pick step best O k hk hc
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hcR : (O.card : ℝ) ≤ k := by exact_mod_cast hc
  have key : ∀ i, f O - f (S (i+1)) ≤ (1 - 1/(k : ℝ)) * (f O - f (S i)) := by
    intro i
    have h1 : f O ≤ f (O ∪ S i) := mf Finset.subset_union_left
    have h2 := OMA.sumBound f mf dr (S i) O
    have h3 : ∑ o ∈ O, (f (insert o (S i)) - f (S i)) ≤ O.card • (f (S (i+1)) - f (S i)) :=
      Finset.sum_le_card_nsmul _ _ _ (fun x _ => best i x)
    rw [nsmul_eq_mul] at h3
    have hg : 0 ≤ f (S (i+1)) - f (S i) := by
      have := mf (show S i ⊆ S (i+1) by rw [step i]; exact Finset.subset_insert _ _)
      linarith
    have h4 : (O.card : ℝ) * (f (S (i+1)) - f (S i)) ≤ k * (f (S (i+1)) - f (S i)) :=
      mul_le_mul_of_nonneg_right hcR hg
    have h5 : f O - f (S i) ≤ k * (f (S (i+1)) - f (S i)) := by linarith
    have h6 : (1/(k:ℝ)) * (f O - f (S i)) ≤ f (S (i+1)) - f (S i) := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hkpos]; linarith
    nlinarith
  have hq : 0 ≤ 1 - 1/(k : ℝ) := by
    rw [sub_nonneg, div_le_one hkpos]; exact hk1
  have part1 : ∀ i, f O - f (S i) ≤ (1 - 1/(k : ℝ))^i * (f O - f (S 0)) := by
    intro i
    induction i with
    | zero => simp
    | succ n ih =>
      calc f O - f (S (n+1)) ≤ (1 - 1/(k : ℝ)) * (f O - f (S n)) := key n
        _ ≤ (1 - 1/(k : ℝ)) * ((1 - 1/(k : ℝ))^n * (f O - f (S 0))) :=
            mul_le_mul_of_nonneg_left ih hq
        _ = (1 - 1/(k : ℝ))^(n+1) * (f O - f (S 0)) := by ring
  refine ⟨part1, fun h0 => ?_⟩
  have := part1 k
  rw [h0] at this
  linarith
