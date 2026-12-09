import OMAStatements.S_arxiv_1904_08346
import Mathlib

namespace OMA.P_arxiv_1904_08346

open OMA.S_arxiv_1904_08346 MvPolynomial

variable {n : ℕ}

theorem rel (i : Fin n) : generator i * generator i =
    -(2 * generator i * ∑ j ∈ Finset.univ.filter (· < i), generator j) := by
  have h : Ideal.Quotient.mk (relations n)
      (X i ^ 2 + 2 * X i * ∑ j ∈ Finset.univ.filter (· < i), X j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)
  simp only [map_add, map_mul, map_pow, map_sum, map_ofNat] at h
  unfold generator
  linear_combination h

theorem mul_gen_mem : ∀ (m : ℕ) (i : Fin n), i.val = m → ∀ s : Finset (Fin n),
    generator i * squarefree s ∈ Submodule.span ℂ (Set.range (squarefree (n := n))) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i hi s
  by_cases his : i ∈ s
  · have hs : squarefree s = generator i * squarefree (s.erase i) :=
      (Finset.mul_prod_erase s _ his).symm
    have key : generator i * squarefree s =
        -(2 * ∑ j ∈ Finset.univ.filter (· < i), generator j * squarefree s) := by
      calc generator i * squarefree s
          = generator i * (generator i * squarefree (s.erase i)) := by rw [← hs]
        _ = (generator i * generator i) * squarefree (s.erase i) := by ring
        _ = -(2 * generator i * ∑ j ∈ Finset.univ.filter (· < i), generator j) *
              squarefree (s.erase i) := by rw [rel]
        _ = -(2 * ((∑ j ∈ Finset.univ.filter (· < i), generator j) *
              (generator i * squarefree (s.erase i)))) := by ring
        _ = -(2 * ∑ j ∈ Finset.univ.filter (· < i), generator j * squarefree s) := by
              rw [Finset.sum_mul, ← hs]
    rw [key]
    apply neg_mem
    have hsum : ∑ j ∈ Finset.univ.filter (· < i), generator j * squarefree s ∈
        Submodule.span ℂ (Set.range (squarefree (n := n))) := by
      refine Submodule.sum_mem _ fun j hj => ?_
      rw [Finset.mem_filter] at hj
      exact ih j.val (by rw [← hi]; exact hj.2) j rfl s
    rw [two_mul]
    exact add_mem hsum hsum
  · apply Submodule.subset_span
    refine ⟨insert i s, ?_⟩
    unfold squarefree
    rw [Finset.prod_insert his]

theorem mul_gen_mem' (i : Fin n) (v : DotLine n)
    (hv : v ∈ Submodule.span ℂ (Set.range (squarefree (n := n)))) :
    v * generator i ∈ Submodule.span ℂ (Set.range (squarefree (n := n))) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    rw [mul_comm]
    exact mul_gen_mem _ i rfl s
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hx

theorem span_top : Submodule.span ℂ (Set.range (squarefree (n := n))) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective v
  refine MvPolynomial.induction_on (motive := fun p => Ideal.Quotient.mk (relations n) p ∈
    Submodule.span ℂ (Set.range (squarefree (n := n)))) p ?_ ?_ ?_
  · intro a
    have h1 : (1 : DotLine n) ∈ Submodule.span ℂ (Set.range (squarefree (n := n))) :=
      Submodule.subset_span ⟨∅, by simp [squarefree]⟩
    have : Ideal.Quotient.mk (relations n) (C a) = a • (1 : DotLine n) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      rfl
    rw [this]
    exact Submodule.smul_mem _ a h1
  · intro p q hp hq
    rw [map_add]
    exact add_mem hp hq
  · intro p i hp
    rw [map_mul]
    exact mul_gen_mem' i _ hp

end OMA.P_arxiv_1904_08346

open OMA.S_arxiv_1904_08346 OMA.P_arxiv_1904_08346 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_08346.main := by
  intro n _
  refine ⟨span_top, ?_⟩
  have h1 := finrank_range_le_card (R := ℂ) (squarefree (n := n))
  rw [Set.finrank, span_top, finrank_top] at h1
  simpa [Fintype.card_finset] using h1
