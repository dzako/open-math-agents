import OMAStatements.S_mo_515072
import Mathlib

open OMA.S_mo_515072

private lemma mem_usum {U V : Ultrafilter ℕ} {A : Set ℕ} :
    A ∈ usum U V ↔ {n : ℕ | {m : ℕ | n + m ∈ A} ∈ V} ∈ U :=
  Iff.rfl

private lemma eq_pure_of_singleton_mem {U : Ultrafilter ℕ} {k : ℕ} (hk : {k} ∈ U) :
    U = pure k := by
  ext A
  simp only [Ultrafilter.mem_coe, Ultrafilter.mem_pure]
  constructor
  · intro hA
    by_contra hnk
    have hdisj : ({k} ∩ A) = ∅ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      rintro rfl
      exact hnk
    have hempty : (∅ : Set ℕ) ∈ U := hdisj ▸ Filter.inter_mem hk hA
    exact U.empty_notMem hempty
  · intro hkA
    exact Filter.mem_of_superset hk (Set.singleton_subset_iff.mpr hkA)

private lemma usum_pure_zero (V : Ultrafilter ℕ) : usum (pure 0) V = V := by
  ext A
  simp [mem_usum]

private lemma usum_pure_one_ne_pure_zero (R : Ultrafilter ℕ) : usum R (pure 1) ≠ pure 0 := by
  intro h
  have hmem : ({0} : Set ℕ) ∈ usum R (pure 1) := by
    rw [h]
    simp
  rw [mem_usum] at hmem
  have hempty : {n : ℕ | {m : ℕ | n + m ∈ ({0} : Set ℕ)} ∈ (pure 1 : Ultrafilter ℕ)} = ∅ := by
    ext n
    simp
  rw [hempty] at hmem
  exact R.empty_notMem hmem

private lemma exists_usum_pure_one {W : Ultrafilter ℕ} (hW : W ≠ pure 0) :
    ∃ Q : Ultrafilter ℕ, usum Q (pure 1) = W := by
  have h0 : ({0} : Set ℕ) ∉ W := fun h => hW (eq_pure_of_singleton_mem h)
  have hc : ({0} : Set ℕ)ᶜ ∈ W := Ultrafilter.compl_mem_iff_notMem.mpr h0
  refine ⟨W.map (fun n => n - 1), ?_⟩
  ext A
  rw [mem_usum]
  change {n : ℕ | n + 1 ∈ A} ∈ W.map (fun n => n - 1) ↔ A ∈ W
  rw [Ultrafilter.mem_map]
  constructor
  · intro hpre
    have hinter : (fun n => n - 1) ⁻¹' {n : ℕ | n + 1 ∈ A} ∩ ({0} : Set ℕ)ᶜ ⊆ A := by
      intro k ⟨hk1, hk0⟩
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_compl_iff,
        Set.mem_singleton_iff] at hk1 hk0
      have hpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
      rwa [Nat.sub_add_cancel hpos] at hk1
    exact Filter.mem_of_superset (Filter.inter_mem hpre hc) hinter
  · intro hA
    have hinter : A ∩ ({0} : Set ℕ)ᶜ ⊆ (fun n => n - 1) ⁻¹' {n : ℕ | n + 1 ∈ A} := by
      intro k ⟨hkA, hk0⟩
      simp only [Set.mem_preimage, Set.mem_setOf_eq]
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hk0
      have hpos : 1 ≤ k := Nat.pos_of_ne_zero hk0
      rwa [Nat.sub_add_cancel hpos]
    exact Filter.mem_of_superset (Filter.inter_mem hA hc) hinter

private lemma eq_pure_zero_or_right_of_usum_eq_pure_one {U V : Ultrafilter ℕ}
    (h : usum U V = pure 1) : U = pure 0 ∨ V = pure 0 := by
  have hmem : ({1} : Set ℕ) ∈ usum U V := by
    rw [h]
    simp
  rw [mem_usum] at hmem
  set S : Set ℕ := {n : ℕ | {m : ℕ | n + m ∈ ({1} : Set ℕ)} ∈ V}
  have hsub : S ⊆ ({0} : Set ℕ) ∪ {1} := by
    intro n hn
    have hne : ({m : ℕ | n + m ∈ ({1} : Set ℕ)}).Nonempty :=
      Filter.nonempty_of_mem hn
    rcases hne with ⟨m, hm⟩
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff] at hm
    simp only [Set.mem_union, Set.mem_singleton_iff]
    omega
  have hunion : ({0} : Set ℕ) ∪ {1} ∈ U := Filter.mem_of_superset hmem hsub
  rcases (Ultrafilter.union_mem_iff.mp hunion) with h0 | h1
  · exact Or.inl (eq_pure_of_singleton_mem h0)
  · right
    have h1S : 1 ∈ S := by
      have hne : (S ∩ {1}).Nonempty := Filter.nonempty_of_mem (Filter.inter_mem hmem h1)
      rcases hne with ⟨k, hkS, hk1⟩
      simp only [Set.mem_singleton_iff] at hk1
      rwa [← hk1]
    have hV0 : ({0} : Set ℕ) ∈ V := by
      have heq : {m : ℕ | 1 + m ∈ ({1} : Set ℕ)} = ({0} : Set ℕ) := by
        ext m
        simp
      rw [← heq]
      exact h1S
    exact eq_pure_of_singleton_mem hV0

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_515072.main) := by
  rintro ⟨M₀, M₁, _, _, e, hM₀, hM₁, he⟩
  have he0 : e (pure 0) = (1, 1) := by
    have h1 := he (pure 0) (e.symm (1, 1))
    rw [usum_pure_zero, Equiv.apply_symm_apply] at h1
    calc
      e (pure 0) = e (pure 0) * (1, 1) := (mul_one _).symm
      _ = (1, 1) := h1.symm
  set p1 := e (pure 1)
  have hUV : usum (e.symm (p1.1, 1)) (e.symm (1, p1.2)) = pure 1 := by
    apply e.injective
    rw [he, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    ext <;> simp [p1]
  rcases eq_pure_zero_or_right_of_usum_eq_pure_one hUV with hU | hV
  · have ha0 : p1.1 = 1 := by
      have := congrArg e hU
      rw [Equiv.apply_symm_apply, he0] at this
      exact congrArg Prod.fst this
    obtain ⟨x, hx⟩ := exists_ne (1 : M₀)
    have hW : e.symm (x, 1) ≠ pure 0 := by
      intro h
      have := congrArg e h
      rw [Equiv.apply_symm_apply, he0] at this
      exact hx (congrArg Prod.fst this)
    obtain ⟨Q, hQ⟩ := exists_usum_pure_one hW
    have hQ2 : (e Q).2 * p1.2 = 1 := by
      have := congrArg e hQ
      rw [he, Equiv.apply_symm_apply] at this
      exact congrArg Prod.snd this
    have hR : usum (e.symm (1, (e Q).2)) (pure 1) = pure 0 := by
      apply e.injective
      rw [he, Equiv.apply_symm_apply, he0]
      ext
      · simp [p1, ha0]
      · simp [p1, hQ2]
    exact usum_pure_one_ne_pure_zero _ hR
  · have ha1 : p1.2 = 1 := by
      have := congrArg e hV
      rw [Equiv.apply_symm_apply, he0] at this
      exact congrArg Prod.snd this
    obtain ⟨x, hx⟩ := exists_ne (1 : M₁)
    have hW : e.symm (1, x) ≠ pure 0 := by
      intro h
      have := congrArg e h
      rw [Equiv.apply_symm_apply, he0] at this
      exact hx (congrArg Prod.snd this)
    obtain ⟨Q, hQ⟩ := exists_usum_pure_one hW
    have hQ1 : (e Q).1 * p1.1 = 1 := by
      have := congrArg e hQ
      rw [he, Equiv.apply_symm_apply] at this
      exact congrArg Prod.fst this
    have hR : usum (e.symm ((e Q).1, 1)) (pure 1) = pure 0 := by
      apply e.injective
      rw [he, Equiv.apply_symm_apply, he0]
      ext
      · simp [p1, hQ1]
      · simp [p1, ha1]
    exact usum_pure_one_ne_pure_zero _ hR
