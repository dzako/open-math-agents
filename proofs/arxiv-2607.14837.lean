import OMAStatements.S_arxiv_2607_14837

namespace OMA.P_arxiv_2607_14837

open Finset MvPolynomial Finsupp
open OMA.S_arxiv_2607_14837

/-!
# Graph polynomial criterion for list coloring (Lemma 2.2 of arXiv:2607.14837, Alon)

The graph polynomial `∏ e ∈ orderedEdges G, (X e.1 - X e.2)` is homogeneous: every support
monomial has total degree exactly `F.card` (`totalDegree_prod`), so a nonzero coefficient
`t` forces `totalDegree = Finsupp.degree t`.  The Combinatorial Nullstellensatz, applied to
the lists encoded inside `ℚ`, then yields an evaluation point where the polynomial is
nonzero; every edge factor is nonzero there, which decodes to a proper list coloring.
-/

/-- Every monomial of the edge product over `F` has total degree exactly `F.card`. -/
private theorem totalDegree_prod {n : ℕ} (F : Finset (Fin n × Fin n))
    (hne : ∀ e ∈ F, e.1 ≠ e.2) :
    ∀ u ∈ (∏ e ∈ F, (X e.1 - X e.2 : MvPolynomial (Fin n) ℚ)).support,
      Finsupp.degree u = F.card := by
  classical
  induction' F using Finset.induction_on with a F ha ih
  · intro u hu
    rw [Finset.prod_empty, support_one, Finset.mem_singleton] at hu
    subst hu
    rw [map_zero, card_empty]
  · obtain ⟨a₁, a₂⟩ := a
    rw [Finset.prod_insert ha, sub_mul]
    rw [Finset.card_insert_of_notMem ha]
    intro u hu
    have hu2 := subset_iff.mp support_sub hu
    rw [Finset.mem_union] at hu2
    cases hu2 with
    | inl h =>
      obtain ⟨v, hv, w, hw, rfl⟩ := (Finset.mem_add (x := u)).mp (subset_iff.mp (support_mul _ _) h)
      obtain rfl : v = single a₁ 1 := Finset.mem_singleton.mp (by rwa [support_X] at hv)
      rw [map_add, degree_single, ih (fun e he => hne e (Finset.mem_insert_of_mem he)) w hw]
      omega
    | inr h =>
      obtain ⟨v, hv, w, hw, rfl⟩ := (Finset.mem_add (x := u)).mp (subset_iff.mp (support_mul _ _) h)
      obtain rfl : v = single a₂ 1 := Finset.mem_singleton.mp (by rwa [support_X] at hv)
      rw [map_add, degree_single, ih (fun e he => hne e (Finset.mem_insert_of_mem he)) w hw]
      omega

/-- For a monomial `t` in the support of the graph polynomial, the total degree equals
`Finsupp.degree t`. -/
private theorem totalDegree_eq_degree {n : ℕ} (G : SimpleGraph (Fin n)) (t : Fin n →₀ ℕ)
    (ht : t ∈ (graphPolynomial G).support) :
    (graphPolynomial G).totalDegree = Finsupp.degree t := by
  classical
  have hne : ∀ e ∈ orderedEdges G, e.1 ≠ e.2 := by
    intro e he
    simp only [orderedEdges, mem_filter, Finset.mem_univ, true_and] at he
    exact ne_of_lt he.1
  show (graphPolynomial G).support.sup Finsupp.degree = Finsupp.degree t
  refine le_antisymm (Finset.sup_le fun u hu => ?_) (Finset.le_sup ht)
  rw [totalDegree_prod (orderedEdges G) hne t ht,
    totalDegree_prod (orderedEdges G) hne u hu]

private theorem criterion
    (n : ℕ) (G : SimpleGraph (Fin n)) (t : Fin n →₀ ℕ)
    (hcoeff : (graphPolynomial G).coeff t ≠ 0)
    (C : Type) (L : Fin n → Finset C) (hL : ∀ i, t i + 1 ≤ (L i).card) :
    ∃ c : G.Coloring C, ∀ i, c i ∈ L i := by
  classical
  -- A map to ℚ that is injective on the union of the lists.
  let U : Finset C := Finset.biUnion Finset.univ L
  let e := Finset.equivFin U
  let f : C → ℚ := fun x => if h : x ∈ U then (e ⟨x, h⟩ : ℚ) else 0
  have fvals : ∀ x (hx : x ∈ (U : Set C)), f x = (e ⟨x, hx⟩ : ℚ) := by
    intro x hx
    show (if h : x ∈ U then (e ⟨x, h⟩ : ℚ) else 0) = _
    exact dif_pos hx
  have fU : Set.InjOn f (↑U) := by
    intro x hx y hy hxy
    rw [fvals x hx, fvals y hy] at hxy
    obtain h2 : (e ⟨x, hx⟩ : ℕ) = (e ⟨y, hy⟩ : ℕ) := Nat.cast_inj.mp hxy
    exact congrArg Subtype.val (e.injective (Fin.val_injective h2))
  have UL : ∀ i, (L i : Set C) ⊆ U := by
    intro i x hx
    simpa [U] using mem_biUnion.mpr ⟨i, mem_univ i, hx⟩
  -- Nullstellensatz data.
  let S : Fin n → Finset ℚ := fun i => (L i).image f
  have Scard : ∀ i, (S i).card = (L i).card :=
    fun i => card_image_of_injOn fun _ hx _ hy h =>
      fU (UL _ hx) (UL _ hy) h
  have htS : ∀ i, t i < (S i).card := fun i => by
    rw [Scard]
    exact Nat.lt_of_add_one_le (hL i)
  have htmem : t ∈ (graphPolynomial G).support := Finsupp.mem_support_iff.mpr hcoeff
  have htd : (graphPolynomial G).totalDegree = Finsupp.degree t :=
    totalDegree_eq_degree G t htmem
  obtain ⟨s, hs, hneval⟩ :=
    combinatorial_nullstellensatz_exists_eval_nonzero (graphPolynomial G) t hcoeff htd S htS
  -- Decode the point into colors.
  have hex : ∀ i, ∃ x ∈ L i, f x = s i := fun i => by
    simpa [S] using hs i
  let c₀ : Fin n → C := fun i => Classical.choose (hex i)
  have c₀L : ∀ i, c₀ i ∈ L i := fun i => (Classical.choose_spec (hex i)).1
  have c₀f : ∀ i, f (c₀ i) = s i := fun i => (Classical.choose_spec (hex i)).2
  refine ⟨⟨c₀, ?_⟩, c₀L⟩
  intro i j hAdj hcol
  -- The edge factor belonging to `i ~ j` vanishes at `s`.
  have hzero_factor : ∃ e ∈ orderedEdges G, s e.1 - s e.2 = 0 := by
    by_cases hij : i < j
    · refine ⟨(i, j), ?_, ?_⟩
      · simp only [orderedEdges, mem_filter, Finset.mem_univ, true_and]
        exact ⟨hij, hAdj⟩
      · rw [← c₀f, ← c₀f, hcol, sub_self]
    · refine ⟨(j, i), ?_, ?_⟩
      · simp only [orderedEdges, mem_filter, Finset.mem_univ, true_and]
        have hij' : ¬((i : ℕ) < (j : ℕ)) := hij
        have hjval : (j : ℕ) < (i : ℕ) :=
          Nat.lt_of_le_of_ne (Nat.le_of_not_lt hij') (Ne.symm (Fin.val_injective.ne hAdj.ne))
        exact ⟨Fin.lt_def.mpr hjval, hAdj.symm⟩
      · have : s i = s j := by rw [← c₀f, ← c₀f, hcol]
        rw [sub_eq_zero]; exact this.symm
  obtain ⟨ed, hed, hez⟩ := hzero_factor
  have : (eval s) (graphPolynomial G) = 0 := by
    rw [graphPolynomial, eval_prod]
    refine Finset.prod_eq_zero hed ?_
    rw [eval_sub, eval_X, eval_X]
    exact hez
  exact hneval this

end OMA.P_arxiv_2607_14837

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_14837.main :=
  OMA.P_arxiv_2607_14837.criterion
