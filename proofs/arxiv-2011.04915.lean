import OMAStatements.S_arxiv_2011_04915
import Mathlib

namespace OMA.P_arxiv_2011_04915

open OMA.S_arxiv_2011_04915

theorem partition_disjointUnion {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E]
    [Fintype F] {K : ℕ} (G : Decoration V E K) (H : Decoration W F K) :
    (G.disjointUnion H).partition = G.partition * H.partition := by
  classical
  unfold Decoration.partition
  rw [Finset.sum_mul_sum]
  have h := Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow V W (Fin K))
    (fun φ : V ⊕ W → Fin K => (∏ v, (G.disjointUnion H).vertex v (φ v)) *
      ∏ e, (G.disjointUnion H).edge e (φ ((G.disjointUnion H).ends e).1)
        (φ ((G.disjointUnion H).ends e).2))
    (fun p => (∏ v, G.vertex v (p.1 v)) * (∏ e, G.edge e (p.1 (G.ends e).1) (p.1 (G.ends e).2)) *
      ((∏ w, H.vertex w (p.2 w)) * ∏ f, H.edge f (p.2 (H.ends f).1) (p.2 (H.ends f).2)))
    (fun φ => by simp [Decoration.disjointUnion, Fintype.prod_sum_type]; ring)
  rw [Fintype.sum_prod_type] at h
  dsimp only at h
  convert h

theorem solution_main : type_of% @OMA.S_arxiv_2011_04915.main := by
  intro V W E F _ _ _ _ K _ G H _ _ hG hH k
  have hG0 : G.partition ≠ 0 := fun h => hG (by rw [h, Polynomial.coeff_zero])
  have hH0 : H.partition ≠ 0 := fun h => hH (by rw [h, Polynomial.coeff_zero])
  unfold inverseRootSum
  rw [partition_disjointUnion, Polynomial.roots_mul (mul_ne_zero hG0 hH0), Multiset.map_add,
    Multiset.sum_add]

end OMA.P_arxiv_2011_04915

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_04915.main :=
  OMA.P_arxiv_2011_04915.solution_main
