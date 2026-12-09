import OMAStatements.S_arxiv_2408_09654
import Mathlib

open OMA.S_arxiv_2408_09654

namespace OMA.Disproof_arxiv_2408_09654

/-- The uniform matroid `U_{1,2}`: two parallel non-loops. -/
noncomputable def U : Matroid (Fin 2) :=
  (Matroid.freeOn (Set.univ : Set Unit)).comap (fun _ => ())

theorem U_E : U.E = Set.univ := by
  simp [U]

theorem U_indep (I : Set (Fin 2)) : U.Indep I ↔ I.Subsingleton := by
  simp only [U, Matroid.comap_indep_iff, Matroid.freeOn_indep_iff, Set.subset_univ, true_and]
  constructor
  · intro h a ha b hb
    exact h ha hb rfl
  · intro h a ha b hb _
    exact h ha hb

theorem U_eRk_le (X : Set (Fin 2)) : U.eRk X ≤ 1 := by
  obtain ⟨I, hI⟩ := U.exists_isBasis' X
  rw [← hI.encard_eq_eRk, Set.encard_le_one_iff]
  intro a b ha hb
  exact (U_indep I).1 hI.indep ha hb

theorem U_eRk (X : Set (Fin 2)) (hX : X.Nonempty) : U.eRk X = 1 := by
  obtain ⟨x, hx⟩ := hX
  refine le_antisymm (U_eRk_le X) ?_
  have hi : U.Indep {x} := (U_indep _).2 Set.subsingleton_singleton
  have := hi.encard_le_eRk_of_subset (Set.singleton_subset_iff.2 hx)
  simpa using this

theorem U_eRank : U.eRank = 1 := by
  rw [Matroid.eRank_def, U_E]
  exact U_eRk _ ⟨0, Set.mem_univ 0⟩

theorem U_loopless : U.Loopless := by
  rw [Matroid.loopless_iff_forall_isNonloop]
  intro e _
  exact Matroid.indep_singleton.1 ((U_indep _).2 Set.subsingleton_singleton)

theorem U_isBase (e : Fin 2) : U.IsBase {e} := by
  have hi : U.Indep {e} := (U_indep _).2 Set.subsingleton_singleton
  refine hi.isBase_of_eRk_ge (Set.finite_singleton e) ?_
  rw [U_eRank, U_eRk _ (Set.singleton_nonempty e)]

theorem U_noColoop (e : Fin 2) : ¬ U.IsColoop e := by
  intro h
  have h1 := h.mem_of_isBase (U_isBase (e + 1))
  have : e = e + 1 := h1
  fin_cases e <;> simp at this

theorem U_isFlat (F : Set (Fin 2)) : U.IsFlat F ↔ F = ∅ ∨ F = Set.univ := by
  have := U_loopless
  constructor
  · intro hF
    by_contra hne
    push Not at hne
    obtain ⟨hne1, hne2⟩ := hne
    obtain ⟨y, hy⟩ : ∃ y, y ∉ F := by
      by_contra hall
      push Not at hall
      exact hne2 (Set.eq_univ_of_forall hall)
    have hcl : U.closure F = F := Matroid.isFlat_iff_closure_eq.1 hF
    have hmem : y ∈ U.E \ U.closure F := by
      rw [hcl, U_E]
      exact ⟨trivial, hy⟩
    have h2 := Matroid.eRk_insert_eq_add_one hmem
    rw [U_eRk _ hne1,
      U_eRk _ (Set.insert_nonempty y F)] at h2
    exact absurd h2 (by decide)
  · rintro (rfl | rfl)
    · rw [Matroid.isFlat_iff_closure_eq, Matroid.closure_empty, Matroid.loops_eq_empty]
    · rw [← U_E]
      exact U.ground_isFlat

theorem ground_U : ground U = Finset.univ := by
  ext a
  simp [ground, U_E]

theorem flats_U : flats U = {∅, Finset.univ} := by
  ext F
  simp only [flats, ground_U, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
    true_and, U_isFlat, Finset.coe_eq_empty, Finset.coe_eq_univ, Finset.mem_insert,
    Finset.mem_singleton]

theorem rank_U : rank U = 1 := by
  simp [rank, U_eRank]

theorem eRk_toNat (S : Finset (Fin 2)) :
    (U.eRk (S : Set (Fin 2))).toNat = if S = ∅ then 0 else 1 := by
  split_ifs with h
  · subst h
    simp
  · rw [U_eRk _ (Finset.coe_nonempty.2 (Finset.nonempty_iff_ne_empty.2 h))]
    rfl

theorem char_U : characteristic U =
    ∑ S ∈ (Finset.univ : Finset (Fin 2)).powerset,
      Polynomial.monomial (1 - if S = ∅ then 0 else 1) ((-1 : ℤ) ^ S.card) := by
  unfold characteristic
  rw [ground_U, rank_U]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [eRk_toNat]

theorem powerset_fin2 : (Finset.univ : Finset (Fin 2)).powerset =
    {∅, {0}, {1}, Finset.univ} := by decide

theorem char_U_coeff : (characteristic U).coeff 1 = 1 := by
  rw [char_U, Polynomial.finsetSum_coeff, powerset_fin2]
  simp [Polynomial.coeff_monomial]
  decide

theorem char_U_eval :
    (characteristic U).eval₂ (Int.castRingHom ℚ) (1 / 2) = -1 / 2 := by
  rw [char_U, Polynomial.eval₂_finsetSum, powerset_fin2]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  have hu : (Finset.univ : Finset (Fin 2)) ≠ ∅ := by decide
  simp [Polynomial.eval₂_monomial, hu]
  norm_num

theorem char_restrict_empty : characteristic (U.restrict (∅ : Set (Fin 2))) = 1 := by
  have hg : ground (U.restrict (∅ : Set (Fin 2))) = ∅ := by
    ext a
    simp [ground]
  unfold characteristic
  rw [hg]
  simp [rank]

theorem rank_contract_univ : rank (U.contract (Set.univ : Set (Fin 2))) = 0 := by
  unfold rank
  rw [Matroid.eRank_def]
  have : (U.contract (Set.univ : Set (Fin 2))).E = ∅ := by
    simp [U_E]
  rw [this, Matroid.eRk_empty]
  rfl

theorem KL_contract_univ : kazhdanLusztig (U.contract (Set.univ : Set (Fin 2))) = 1 := by
  unfold kazhdanLusztig
  rw [rank_contract_univ]
  rfl

theorem restrict_univ : U.restrict (Set.univ : Set (Fin 2)) = U := by
  rw [← U_E]
  exact U.restrict_ground_eq_self

theorem KL_U : kazhdanLusztig U = 1 := by
  unfold kazhdanLusztig
  rw [rank_U]
  rw [kazhdanLusztigAux]
  simp only [rank_U, one_ne_zero, if_false]
  have hf : (flats U).filter Finset.Nonempty = {Finset.univ} := by
    rw [flats_U]
    decide
  rw [hf, Finset.sum_singleton, Finset.coe_univ, restrict_univ]
  simp [kazhdanLusztigAux, char_U_coeff]

theorem mult_U : microlocalMultiplicity U = 0 := by
  unfold microlocalMultiplicity
  rw [flats_U, Finset.sum_pair (by decide)]
  simp only [Finset.coe_empty, Finset.coe_univ, Matroid.contract_empty, KL_U,
    char_restrict_empty, restrict_univ, char_U_eval, KL_contract_univ, rank_U,
    Matroid.eRk_empty]
  rw [U_eRk _ ⟨0, Set.mem_univ 0⟩]
  simp
  norm_num

end OMA.Disproof_arxiv_2408_09654

open OMA.Disproof_arxiv_2408_09654 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2408_09654.main) := by
  intro h
  have h2 := (h 2 U U_loopless).2
  rw [mult_U] at h2
  obtain ⟨e, he⟩ := h2.1 rfl
  exact U_noColoop e he
