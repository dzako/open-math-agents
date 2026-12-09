import OMAStatements.S_arxiv_2604_00124
import Mathlib

namespace OMA.P_arxiv_2604_00124

open OMA.S_arxiv_2604_00124

theorem leibniz {L R K : Type*} [Fintype L] [Fintype R] [Field K]
    (P : Finset (Equiv.Perm (L ⊕ R))) (weight : (L ⊕ R → K) → K)
    (f : (L → K) → K) (g : (R → K) → K) (z : L ⊕ R → K) :
    multiplyBySum (shuffle P weight f g) z =
      shuffle P weight (multiplyBySum f) g z + shuffle P weight f (multiplyBySum g) z := by
  unfold multiplyBySum shuffle
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  have h : (∑ i, z i) = (∑ i : L, z (σ (Sum.inl i))) + ∑ j : R, z (σ (Sum.inr j)) := by
    rw [← Fintype.sum_sum_type (fun x => z (σ x))]
    exact (Equiv.sum_comp σ z).symm
  rw [h]
  ring

theorem sumX_deg {ι R : Type*} [Fintype ι] [CommRing R] [Nontrivial R] {k : ℕ} (p : ι → Fin k) :
    (translate (R := R) p (∑ i, MvPolynomial.X i)).totalDegree ≤ 1 := by
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le (fun i _ => ?_)
  simp only [OMA.S_arxiv_2604_00124.translate, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · rw [MvPolynomial.totalDegree_C]; exact Nat.zero_le _
  · exact (MvPolynomial.totalDegree_X _).le

theorem filt {ι R : Type*} [Fintype ι] [CommRing R] [Nontrivial R] (pairing : ι → ι → ℤ)
    (d : ℤ) (f : MvPolynomial ι R) (hf : inFiltration pairing d f) :
    inFiltration pairing (d + 2) (f * ∑ i, MvPolynomial.X i) := by
  intro k p hk hp hne
  rw [map_mul] at hne ⊢
  have hne' : translate p f ≠ 0 := by
    intro h; apply hne; rw [h, zero_mul]
  have h1 := hf k p hk hp hne'
  have h2 := MvPolynomial.totalDegree_mul (translate p f) (translate p (∑ i, MvPolynomial.X i))
  have h3 := sumX_deg (R := R) p
  have h4 : ((translate p f * translate p (∑ i, MvPolynomial.X i)).totalDegree : ℤ) ≤
      ((translate p f).totalDegree : ℤ) + 1 := by exact_mod_cast h2.trans (by omega)
  linarith

theorem solution_main : type_of% @OMA.S_arxiv_2604_00124.main :=
  ⟨fun P weight f g z => leibniz P weight f g z,
   fun pairing d f _ hf => filt pairing d f hf⟩

end OMA.P_arxiv_2604_00124

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_00124.main :=
  OMA.P_arxiv_2604_00124.solution_main
