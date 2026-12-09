import OMAStatements.S_mo_368182
import Mathlib

/-!
Write 1 + ∑_k x_ik y_jk as a sum over an optional color o (none gives 1, some k gives x_ik y_jk),
merge the double product into a product over pairs and expand it into a sum over colorings
c : pairs → Option colors. For a coloring c, the product of the chosen weights is
(∏ x_ik ^ deg) * (∏ y_jk ^ deg) with the degree tables of c. Grouping the colorings by their
degree tables (Finset.sum_comp) gives the stated coefficients.
-/

theorem OMA.solution : type_of% @OMA.S_mo_368182.main := by
  intro R _ m n d x y
  have hstep1 : ∀ i j, (1 + ∑ k, x i k * y j k) =
      ∑ o : Option (Fin d), o.elim 1 (fun k => x i k * y j k) :=
    fun i j => (Fintype.sum_option (fun o : Option (Fin d) => o.elim 1 (fun k => x i k * y j k))).symm
  have hc : ∀ c : Fin m × Fin n → Option (Fin d),
      ∏ p, (c p).elim 1 (fun k => x p.1 k * y p.2 k) =
      (∏ ik : Fin m × Fin d,
        x ik.1 ik.2 ^ (Finset.univ.filter fun j => c (ik.1, j) = some ik.2).card) *
      (∏ jk : Fin n × Fin d,
        y jk.1 jk.2 ^ (Finset.univ.filter fun i => c (i, jk.1) = some jk.2).card) := by
    intro c
    have hsplit : ∀ p : Fin m × Fin n, (c p).elim 1 (fun k => x p.1 k * y p.2 k) =
        (∏ k, if c p = some k then x p.1 k else 1) * (∏ k, if c p = some k then y p.2 k else 1) := by
      intro p
      generalize c p = o
      cases o <;> simp
    have hx : ∀ i k, ∏ j, (if c (i, j) = some k then x i k else 1) =
        x i k ^ (Finset.univ.filter fun j => c (i, j) = some k).card := fun i k => by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hy : ∀ j k, ∏ i, (if c (i, j) = some k then y j k else 1) =
        y j k ^ (Finset.univ.filter fun i => c (i, j) = some k).card := fun j k => by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [Finset.prod_congr rfl (fun p _ => hsplit p), Finset.prod_mul_distrib]
    congr 1
    · rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun k _ => hx i k
    · rw [Fintype.prod_prod_type, Fintype.prod_prod_type, Finset.prod_comm]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun k _ => hy j k
  calc ∏ i, ∏ j, (1 + ∑ k, x i k * y j k)
      = ∏ p : Fin m × Fin n, ∑ o : Option (Fin d), o.elim 1 (fun k => x p.1 k * y p.2 k) := by
        rw [Fintype.prod_prod_type]
        exact Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => hstep1 i j
    _ = ∑ c : Fin m × Fin n → Option (Fin d), ∏ p, (c p).elim 1 (fun k => x p.1 k * y p.2 k) :=
        Fintype.prod_sum _
    _ = ∑ c : Fin m × Fin n → Option (Fin d),
          (∏ ik : Fin m × Fin d, x ik.1 ik.2 ^ (OMA.S_mo_368182.degrees c).1 ik) *
          (∏ jk : Fin n × Fin d, y jk.1 jk.2 ^ (OMA.S_mo_368182.degrees c).2 jk) :=
        Finset.sum_congr rfl fun c _ => hc c
    _ = _ := by
        rw [Finset.sum_comp (fun e : (Fin m × Fin d → ℕ) × (Fin n × Fin d → ℕ) =>
          (∏ ik : Fin m × Fin d, x ik.1 ik.2 ^ e.1 ik) * (∏ jk : Fin n × Fin d, y jk.1 jk.2 ^ e.2 jk))
          OMA.S_mo_368182.degrees]
        exact Finset.sum_congr rfl fun e _ => by simp only [nsmul_eq_mul, mul_assoc]
