import OMAStatements.S_mo_409036
import Mathlib

open Polynomial

theorem OMA.m409_prod {G : Type*} [AddCommGroup G] (s : Finset G) :
    ∏ x ∈ s, (monomial 1 (AddMonoidAlgebra.single x 1) : Polynomial (AddMonoidAlgebra ℕ G)) =
      monomial s.card (AddMonoidAlgebra.single (∑ x ∈ s, x) 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, Finset.sum_empty, Polynomial.monomial_zero_left,
      ← AddMonoidAlgebra.one_def, map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Polynomial.monomial_mul_monomial,
      AddMonoidAlgebra.single_mul_single, Finset.card_insert_of_notMem ha, Finset.sum_insert ha,
      mul_one, add_comm 1]

theorem OMA.m409_coeff {G : Type} [AddCommGroup G] [Fintype G] (k : ℕ) :
    (OMA.S_mo_409036.generating (G := G)).coeff k =
      ∑ S ∈ (Finset.univ : Finset G).powersetCard k, AddMonoidAlgebra.single (∑ x ∈ S, x) 1 := by
  classical
  have h : (OMA.S_mo_409036.generating (G := G)) =
      ∑ t ∈ (Finset.univ : Finset G).powerset,
        monomial t.card (AddMonoidAlgebra.single (∑ x ∈ t, x) 1) := by
    unfold OMA.S_mo_409036.generating
    rw [show (∏ x : G, (1 + monomial 1 (AddMonoidAlgebra.single x (1 : ℕ)))) =
        ∏ x : G, (monomial 1 (AddMonoidAlgebra.single x (1 : ℕ)) + 1) from
        Finset.prod_congr rfl (fun _ _ => add_comm _ _)]
    rw [Finset.prod_add (fun x : G => (monomial 1 (AddMonoidAlgebra.single x (1 : ℕ)) :
      Polynomial (AddMonoidAlgebra ℕ G))) (fun _ => 1) Finset.univ]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [OMA.m409_prod, Finset.prod_const_one, mul_one]
  rw [h, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.powersetCard_eq_filter, Finset.sum_filter]

theorem OMA.m409_part1 (G : Type) [AddCommGroup G] [Fintype G] (k : ℕ) :
    Nat.card (OMA.S_mo_409036.Triples G k) =
      (((OMA.S_mo_409036.generating (G := G)).coeff k) ^ 3).coeff 0 := by
  classical
  rw [OMA.m409_coeff]
  set P := (Finset.univ : Finset G).powersetCard k with hP
  have hcube : (∑ S ∈ P, AddMonoidAlgebra.single (∑ x ∈ S, x) (1 : ℕ)) ^ 3 =
      ∑ p ∈ P ×ˢ P ×ˢ P, AddMonoidAlgebra.single
        ((∑ x ∈ p.1, x) + (∑ x ∈ p.2.1, x) + (∑ x ∈ p.2.2, x)) (1 : ℕ) := by
    rw [pow_three, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun U _ => ?_)
    simp only [AddMonoidAlgebra.single_mul_single, mul_one, add_assoc]
  rw [hcube, AddMonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [Finset.sum_boole, Nat.cast_id, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine congrArg Finset.card ?_
  ext p
  rw [Finset.mem_filter]
  simp [hP, Finset.mem_powersetCard, OMA.S_mo_409036.total, and_assoc]

theorem OMA.m409_pair {G : Type} [AddCommGroup G] [Infinite G] (k : ℕ) (hk : 1 ≤ k) (t : G) :
    ∃ B C : Finset G, B.card = k ∧ C.card = k ∧ (∑ x ∈ B, x) + (∑ x ∈ C, x) = t := by
  classical
  obtain ⟨F, hF⟩ := Infinite.exists_subset_card_eq G (k - 1)
  set c := (∑ x ∈ F, x) + (∑ x ∈ F, x)
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset (F ∪ F.image (fun z => t - c - z))
  rw [Finset.mem_union, not_or, Finset.mem_image] at hx
  obtain ⟨hxF, hxI⟩ := hx
  have hyF : t - c - x ∉ F := by
    intro hy; exact hxI ⟨t - c - x, hy, by abel⟩
  refine ⟨insert x F, insert (t - c - x) F, ?_, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hxF, hF]; omega
  · rw [Finset.card_insert_of_notMem hyF, hF]; omega
  · rw [Finset.sum_insert hxF, Finset.sum_insert hyF]
    simp only [c]; abel

theorem OMA.m409_part2 (G : Type) [AddCommGroup G] [Infinite G] (k : ℕ) :
    Cardinal.mk (OMA.S_mo_409036.Triples G k) = if k = 0 then 1 else Cardinal.mk G := by
  classical
  split_ifs with hk
  · subst hk
    rw [Cardinal.eq_one_iff_unique]
    refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨(∅, ∅, ∅), by simp [OMA.S_mo_409036.total]⟩⟩⟩
    obtain ⟨h1, h2, h3, -⟩ := a.2
    obtain ⟨g1, g2, g3, -⟩ := b.2
    rw [Finset.card_eq_zero] at h1 h2 h3 g1 g2 g3
    exact Prod.ext (h1.trans g1.symm) (Prod.ext (h2.trans g2.symm) (h3.trans g3.symm))
  · apply le_antisymm
    · calc Cardinal.mk (OMA.S_mo_409036.Triples G k)
          ≤ Cardinal.mk (Finset G × Finset G × Finset G) := Cardinal.mk_subtype_le _
        _ = Cardinal.mk G := by
          simp only [Cardinal.mk_prod, Cardinal.lift_id]
          rw [Cardinal.mk_finset_of_infinite,
            Cardinal.mul_eq_self (Cardinal.aleph0_le_mk G),
            Cardinal.mul_eq_self (Cardinal.aleph0_le_mk G)]
    · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
      obtain ⟨F, hF⟩ := Infinite.exists_subset_card_eq G (k - 1)
      have hlt : Cardinal.mk (F : Set G) < Cardinal.mk G :=
        lt_of_lt_of_le (Cardinal.lt_aleph0_of_finite _) (Cardinal.aleph0_le_mk G)
      rw [← Cardinal.mk_compl_of_infinite (F : Set G) hlt]
      choose B C hB hC hBC using fun t : G => OMA.m409_pair k hk1 t
      let f : ((F : Set G)ᶜ : Set G) → OMA.S_mo_409036.Triples G k := fun g =>
        ⟨(insert g.1 F, B (-(∑ x ∈ insert g.1 F, x)), C (-(∑ x ∈ insert g.1 F, x))), by
          refine ⟨?_, hB _, hC _, ?_⟩
          · rw [Finset.card_insert_of_notMem (fun hh => g.2 (Finset.mem_coe.mpr hh)), hF]; omega
          · simp only [OMA.S_mo_409036.total]
            rw [add_assoc, hBC]; abel⟩
      apply Cardinal.mk_le_of_injective (f := f)
      intro g h hgh
      have h1 := congrArg (fun p => p.1.1) hgh
      simp only [f] at h1
      have hg : g.1 ∈ insert h.1 F := by rw [← h1]; exact Finset.mem_insert_self _ _
      rcases Finset.mem_insert.mp hg with e | e
      · exact Subtype.ext e
      · exact absurd (Finset.mem_coe.mpr e) g.2

theorem OMA.solution : type_of% @OMA.S_mo_409036.main :=
  ⟨fun G _ _ k => OMA.m409_part1 G k, fun G _ _ k => OMA.m409_part2 G k⟩
