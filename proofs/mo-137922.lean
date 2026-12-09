import OMAStatements.S_mo_137922
import Mathlib

open OMA.S_mo_137922

theorem OMA.mo137922_rot2 (k : ℕ) (hk : 3 ≤ k + 1) (i : Fin (k + 1)) :
    finRotate (k + 1) (finRotate (k + 1) i) ≠ i := by
  rw [finRotate_apply, finRotate_apply]
  intro h
  have h2 : (1 + 1 : Fin (k + 1)) = 0 := by
    have := congrArg (fun x => x - i) h
    simp only [sub_self] at this
    rw [← this]
    abel
  have := congrArg Fin.val h2
  rw [Fin.val_add, Fin.val_one', Fin.val_zero] at this
  rw [Nat.one_mod_eq_one.mpr (by omega)] at this
  rw [Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem OMA.mo137922_card (n : ℕ) (hn : 3 ≤ n) (p : Equiv.Perm (Fin n)) :
    (cycleEdges n p).card = n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  unfold cycleEdges
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j hij
  simp only at hij
  rw [Sym2.eq_iff] at hij
  rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact p.injective h1
  · have e1 := p.injective h1
    have e2 := p.injective h2
    exfalso
    apply OMA.mo137922_rot2 k hn i
    rw [← e2] at e1
    exact e1.symm

theorem OMA.mo137922_count (m : ℕ) (hm : 1 ≤ m) :
    let earlier := Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) =>
      π (Fin.last m) < Fin.last m)
    0 < earlier.card ∧ (m + 1) * earlier.card = m * Fintype.card (Equiv.Perm (Fin (m + 1))) := by
  intro earlier
  classical
  let F := Finset.univ.filter (fun π : Equiv.Perm (Fin (m + 1)) => π (Fin.last m) = Fin.last m)
  have hsplit : earlier.card + F.card = Fintype.card (Equiv.Perm (Fin (m + 1))) := by
    have : earlier = Finset.univ.filter
        (fun π : Equiv.Perm (Fin (m + 1)) => ¬ (π (Fin.last m) = Fin.last m)) := by
      ext π
      simp [earlier, Fin.lt_last_iff_ne_last]
    rw [this, add_comm, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have hF : F.card * (m + 1) = Fintype.card (Equiv.Perm (Fin (m + 1))) := by
    have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group
      (Equiv.Perm (Fin (m + 1))) (Fin.last m)
    have ho : Fintype.card (MulAction.orbit (Equiv.Perm (Fin (m + 1))) (Fin.last m)) = m + 1 := by
      rw [Fintype.card_congr (Equiv.setCongr (MulAction.orbit_eq_univ _ _)),
        Fintype.card_setUniv, Fintype.card_fin]
    have hs : Fintype.card (MulAction.stabilizer (Equiv.Perm (Fin (m + 1))) (Fin.last m)) =
        F.card := by
      rw [← Fintype.card_subtype]
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun π => by simp [MulAction.mem_stabilizer_iff])
    rw [ho, hs] at h
    rw [← h, mul_comm]
  have hpos : 0 < Fintype.card (Equiv.Perm (Fin (m + 1))) := Fintype.card_pos
  have key : (m + 1) * earlier.card = m * Fintype.card (Equiv.Perm (Fin (m + 1))) := by
    zify at hsplit hF ⊢
    linear_combination (↑m + 1 : ℤ) * hsplit - hF
  refine ⟨?_, key⟩
  by_contra h0
  push Not at h0
  have : earlier.card = 0 := by omega
  rw [this, mul_zero] at key
  have : m * Fintype.card (Equiv.Perm (Fin (m + 1))) > 0 := Nat.mul_pos (by omega) hpos
  omega

theorem OMA.solution : type_of% @OMA.S_mo_137922.main := by
  intro n m hn hm e
  classical
  let T := (e (Fin.last m)).val
  have hcardT : T.card = n := by
    obtain ⟨p, hp⟩ := (e (Fin.last m)).property
    show (e (Fin.last m)).val.card = n
    rw [← hp]
    exact OMA.mo137922_card n (by omega) p
  refine ⟨fun a => if a ∈ T then 1 else 2, fun a => by by_cases h : a ∈ T <;> simp [h], fun i hi => ?_,
    OMA.mo137922_count m hm⟩
  let t := (e i).val
  have hcardt : t.card = n := by
    obtain ⟨p, hp⟩ := (e i).property
    show (e i).val.card = n
    rw [← hp]
    exact OMA.mo137922_card n (by omega) p
  have hne : t ≠ T := by
    intro h
    apply hi
    apply e.injective
    exact Subtype.ext h
  have hcT : cost (fun a => if a ∈ T then 1 else 2) (e (Fin.last m)) = n := by
    unfold cost
    refine Eq.trans ?_ hcardT
    rw [Finset.card_eq_sum_ones]
    apply Finset.sum_congr rfl
    intro a ha
    simp [T, ha]
  have hct : cost (fun a => if a ∈ T then 1 else 2) (e i) = n + (t.filter (· ∉ T)).card := by
    unfold cost
    have : ∀ a ∈ t, (if a ∈ T then 1 else 2) = 1 + (if a ∉ T then 1 else 0) := by
      intro a _
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.card_eq_sum_ones, hcardt,
      ← Finset.card_filter]
  rw [hcT, hct]
  have : (t.filter (· ∉ T)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
    apply hne
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      by_contra hn
      exact hemp ha hn
    · rw [hcardt, hcardT]
  have := this.card_pos
  omega
