import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R2

/-!
Proof of the abstract rank-three signotope Erdős–Szekeres cup–cap theorem
(`Erdos107.erdos_107.R1.H1.R1.H2.R2.H1`): every rank-three signotope on
`(r + s).choose r + 1` elements contains either a `true`-homogeneous `(r + 2)`-cup
or a `false`-homogeneous `(s + 2)`-cap.
-/

namespace Erdos107CupCap

open Finset

private def IsHomo {α : Type*} [LinearOrder α] (h : α → α → α → Bool) (b : Bool)
    (C : Finset α) : Prop :=
  ∀ a ∈ C, ∀ x ∈ C, ∀ c ∈ C, a < x → x < c → h a x c = b

private lemma signotope_mid {u v w z b : Bool}
    (hp : (u = v ∧ v = w) ∨ (u = v ∧ w = z) ∨ (v = w ∧ w = z))
    (hu : u = b) (hz : z = b) : v = b ∧ w = b := by
  revert hp hu hz
  cases u <;> cases v <;> cases w <;> cases z <;> cases b <;> decide

private lemma isHomo_of_card_eq_two {α : Type*} [LinearOrder α]
    (h : α → α → α → Bool) (b : Bool) {C : Finset α} (hcard : C.card = 2) :
    IsHomo h b C := by
  intro a ha x hx c hc hax hxc
  exfalso
  have hsub : ({a, x, c} : Finset α) ⊆ C := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have h3 : ({a, x, c} : Finset α).card = 3 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [ne_of_lt hxc]
    · simp [ne_of_lt hax, ne_of_lt (hax.trans hxc)]
  have hle := card_le_card hsub
  omega

private lemma cup_extend_right {α : Type*} [LinearOrder α]
    (h : α → α → α → Bool)
    (hpack : ∀ a b c d : α, a < b → b < c → c < d →
      (h a b c = h a b d ∧ h a b d = h a c d) ∨
      (h a b c = h a b d ∧ h a c d = h b c d) ∨
      (h a b d = h a c d ∧ h a c d = h b c d))
    {C : Finset α} {w x y : α}
    (hC : IsHomo h true C) (hx : x ∈ C) (hmax : ∀ a ∈ C, a ≤ x)
    (hw : w ∈ C) (hwx : w < x) (hmax2 : ∀ a ∈ C, a < x → a ≤ w)
    (hxy : x < y) (hwxy : h w x y = true) :
    IsHomo h true (insert y C) := by
  have h_axy : ∀ a ∈ C, a < x → h a x y = true := by
    intro a ha hax
    rcases eq_or_lt_of_le (hmax2 a ha hax) with rfl | haw
    · exact hwxy
    · exact (signotope_mid (hpack a w x y haw hwx hxy) (hC a ha w hw x hx haw hwx) hwxy).2
  intro a ha b hb c hc hab hbc
  have hlt_y : ∀ z ∈ C, z < y := fun z hz => lt_of_le_of_lt (hmax z hz) hxy
  have haC : a ∈ C := by
    rcases mem_insert.mp ha with rfl | hmem
    · exfalso
      rcases mem_insert.mp hb with rfl | hbC
      · exact lt_irrefl _ hab
      · exact not_lt_of_gt (hlt_y b hbC) hab
    · exact hmem
  have hbC : b ∈ C := by
    rcases mem_insert.mp hb with rfl | hmem
    · exfalso
      rcases mem_insert.mp hc with rfl | hcC
      · exact lt_irrefl _ hbc
      · exact not_lt_of_gt (hlt_y c hcC) hbc
    · exact hmem
  rcases mem_insert.mp hc with rfl | hcC
  · rcases eq_or_lt_of_le (hmax b hbC) with rfl | hbx
    · exact h_axy a haC hab
    · exact (signotope_mid (hpack a b x c hab hbx hxy)
        (hC a haC b hbC x hx hab hbx) (h_axy b hbC hbx)).1
  · exact hC a haC b hbC c hcC hab hbc

private lemma cap_extend_left {α : Type*} [LinearOrder α]
    (h : α → α → α → Bool)
    (hpack : ∀ a b c d : α, a < b → b < c → c < d →
      (h a b c = h a b d ∧ h a b d = h a c d) ∨
      (h a b c = h a b d ∧ h a c d = h b c d) ∨
      (h a b d = h a c d ∧ h a c d = h b c d))
    {D : Finset α} {w x y : α}
    (hD : IsHomo h false D) (hx : x ∈ D) (hmin : ∀ d ∈ D, x ≤ d)
    (hy : y ∈ D) (hxy : x < y) (hmin2 : ∀ d ∈ D, x < d → y ≤ d)
    (hwx : w < x) (hwxy : h w x y = false) :
    IsHomo h false (insert w D) := by
  have h_wxd : ∀ d ∈ D, x < d → h w x d = false := by
    intro d hd hxd
    rcases eq_or_lt_of_le (hmin2 d hd hxd) with rfl | hyd
    · exact hwxy
    · exact (signotope_mid (hpack w x y d hwx hxy hyd) hwxy (hD x hx y hy d hd hxy hyd)).1
  intro a ha b hb c hc hab hbc
  have hw_lt : ∀ z ∈ D, w < z := fun z hz => lt_of_lt_of_le hwx (hmin z hz)
  have hcD : c ∈ D := by
    rcases mem_insert.mp hc with rfl | hmem
    · exfalso
      rcases mem_insert.mp hb with rfl | hbD
      · exact lt_irrefl _ hbc
      · exact not_lt_of_gt (hw_lt b hbD) hbc
    · exact hmem
  have hbD : b ∈ D := by
    rcases mem_insert.mp hb with rfl | hmem
    · exfalso
      rcases mem_insert.mp ha with rfl | haD
      · exact lt_irrefl _ hab
      · exact not_lt_of_gt (hw_lt a haD) hab
    · exact hmem
  rcases mem_insert.mp ha with rfl | haD
  · rcases eq_or_lt_of_le (hmin b hbD) with rfl | hxb
    · exact h_wxd c hcD hbc
    · exact (signotope_mid (hpack a x b c hwx hxb hbc)
        (h_wxd b hbD hxb) (hD x hx b hbD c hcD hxb hbc)).2
  · exact hD a haD b hbD c hcD hab hbc

private lemma erdos_szekeres_finset {α : Type*} [LinearOrder α]
    (h : α → α → α → Bool)
    (hpack : ∀ a b c d : α, a < b → b < c → c < d →
      (h a b c = h a b d ∧ h a b d = h a c d) ∨
      (h a b c = h a b d ∧ h a c d = h b c d) ∨
      (h a b d = h a c d ∧ h a c d = h b c d)) :
    ∀ (k r s : ℕ), r + s = k →
      ∀ S : Finset α, (r + s).choose r + 1 ≤ S.card →
        (∃ C ⊆ S, C.card = r + 2 ∧ IsHomo h true C) ∨
        (∃ D ⊆ S, D.card = s + 2 ∧ IsHomo h false D) := by
  classical
  intro k
  induction k with
  | zero =>
    intro r s hrs S hS
    have hr0 : r = 0 := by omega
    subst hr0
    have h2 : 2 ≤ S.card := by simpa using hS
    obtain ⟨C, hCS, hCcard⟩ := exists_subset_card_eq h2
    exact Or.inl ⟨C, hCS, hCcard, isHomo_of_card_eq_two h true hCcard⟩
  | succ k ih =>
    intro r s hrs S hS
    rcases r with _ | r
    · have h2 : 2 ≤ S.card := by simpa using hS
      obtain ⟨C, hCS, hCcard⟩ := exists_subset_card_eq h2
      exact Or.inl ⟨C, hCS, hCcard, isHomo_of_card_eq_two h true hCcard⟩
    rcases s with _ | s
    · have h2 : 2 ≤ S.card := by simpa using hS
      obtain ⟨D, hDS, hDcard⟩ := exists_subset_card_eq h2
      exact Or.inr ⟨D, hDS, hDcard, isHomo_of_card_eq_two h false hDcard⟩
    -- Inductive step: `(r + 1, s + 1)` via Pascal's identity!
    let A : Finset α := S.filter fun x =>
      ∃ C ⊆ S, C.card = r + 2 ∧ x ∈ C ∧ (∀ a ∈ C, a ≤ x) ∧ IsHomo h true C
    have hAS : A ⊆ S := filter_subset _ S
    have hsum_card : (S \ A).card + A.card = S.card := card_sdiff_add_card_eq_card hAS
    have hpascal : (r + 1 + (s + 1)).choose (r + 1) =
        (r + (s + 1)).choose r + (r + 1 + s).choose (r + 1) := by
      have h1 : r + 1 + (s + 1) = (r + s + 1) + 1 := by omega
      have h2 : r + (s + 1) = r + s + 1 := by omega
      have h3 : r + 1 + s = r + s + 1 := by omega
      rw [h1, h2, h3, Nat.choose_succ_succ]
    by_cases hSA : (r + (s + 1)).choose r + 1 ≤ (S \ A).card
    · rcases ih r (s + 1) (by omega) (S \ A) hSA with ⟨C, hCS, hCcard, hChomo⟩ | ⟨D, hDS, hDcard, hDhomo⟩
      · exfalso
        have hCne : C.Nonempty := card_pos.mp (by omega)
        let x := C.max' hCne
        have hxC : x ∈ C := max'_mem C hCne
        have hxSA : x ∈ S \ A := hCS hxC
        have hxA : x ∈ A := by
          rw [mem_filter]
          exact ⟨(mem_sdiff.mp hxSA).1, C, hCS.trans sdiff_subset, hCcard, hxC,
            fun a ha => le_max' C a ha, hChomo⟩
        exact (mem_sdiff.mp hxSA).2 hxA
      · exact Or.inr ⟨D, hDS.trans sdiff_subset, hDcard, hDhomo⟩
    · have hA_ge : (r + 1 + s).choose (r + 1) + 1 ≤ A.card := by omega
      rcases ih (r + 1) s (by omega) A hA_ge with ⟨C, hCA, hCcard, hChomo⟩ | ⟨D, hDA, hDcard, hDhomo⟩
      · exact Or.inl ⟨C, hCA.trans hAS, hCcard, hChomo⟩
      · have hDne : D.Nonempty := card_pos.mp (by omega)
        let x := D.min' hDne
        have hxD : x ∈ D := min'_mem D hDne
        have hDmin : ∀ d ∈ D, x ≤ d := fun d hd => min'_le D d hd
        have hDer_ne : (D.erase x).Nonempty := by
          rw [← card_pos, card_erase_of_mem hxD]; omega
        let y := (D.erase x).min' hDer_ne
        have hyDer : y ∈ D.erase x := min'_mem (D.erase x) hDer_ne
        have hyD : y ∈ D := (mem_erase.mp hyDer).2
        have hxy : x < y := lt_of_le_of_ne (hDmin y hyD) (Ne.symm (mem_erase.mp hyDer).1)
        have hDmin2 : ∀ d ∈ D, x < d → y ≤ d := fun d hd hxd =>
          min'_le (D.erase x) d (mem_erase.mpr ⟨ne_of_gt hxd, hd⟩)
        have hxA : x ∈ A := hDA hxD
        obtain ⟨_, C, hCS, hCcard, hxC, hCmax, hChomo⟩ := mem_filter.mp hxA
        have hCer_ne : (C.erase x).Nonempty := by
          rw [← card_pos, card_erase_of_mem hxC]; omega
        let w := (C.erase x).max' hCer_ne
        have hwCer : w ∈ C.erase x := max'_mem (C.erase x) hCer_ne
        have hwC : w ∈ C := (mem_erase.mp hwCer).2
        have hwx : w < x := lt_of_le_of_ne (hCmax w hwC) (mem_erase.mp hwCer).1
        have hCmax2 : ∀ a ∈ C, a < x → a ≤ w := fun a ha hax =>
          le_max' (C.erase x) a (mem_erase.mpr ⟨ne_of_lt hax, ha⟩)
        cases hwxy : h w x y with
        | true =>
          have hy_notC : y ∉ C := fun hyC => not_lt_of_ge (hCmax y hyC) hxy
          refine Or.inl ⟨insert y C, insert_subset (hAS (hDA hyD)) hCS, ?_,
            cup_extend_right h hpack hChomo hxC hCmax hwC hwx hCmax2 hxy hwxy⟩
          rw [card_insert_of_notMem hy_notC, hCcard]
        | false =>
          have hw_notD : w ∉ D := fun hwD => not_lt_of_ge (hDmin w hwD) hwx
          refine Or.inr ⟨insert w D, insert_subset (hCS hwC) (hDA.trans hAS), ?_,
            cap_extend_left h hpack hDhomo hxD hDmin hyD hxy hDmin2 hwx hwxy⟩
          rw [card_insert_of_notMem hw_notD, hDcard]

end Erdos107CupCap

/-- Solution to `Erdos107.erdos_107.R1.H1.R1.H2.R2.H1`. -/
theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R2.H1 := by
  intro r s N h hpack
  have hcard : (r + s).choose r + 1 ≤ (Finset.univ : Finset (Fin N)).card := by
    simp [N]
  rcases Erdos107CupCap.erdos_szekeres_finset h hpack (r + s) r s rfl Finset.univ hcard with
    ⟨C, _, hCcard, hChomo⟩ | ⟨D, _, hDcard, hDhomo⟩
  · exact Or.inl ⟨C, hCcard, hChomo⟩
  · exact Or.inr ⟨D, hDcard, hDhomo⟩
