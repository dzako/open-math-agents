import OMAStatements.S_arxiv_2211_01586
import Mathlib

open OMA.S_arxiv_2211_01586

namespace DG

def cc {n : ℕ} (la : Nat.Partition n) (x : ℕ) : ℕ :=
  Multiset.card (la.parts.filter (fun k => x < k))

lemma cc_anti {n : ℕ} (la : Nat.Partition n) {x y : ℕ} (h : x ≤ y) : cc la y ≤ cc la x := by
  unfold cc
  apply Multiset.card_le_card
  apply Multiset.monotone_filter_right
  intro k hk
  exact lt_of_le_of_lt h hk

lemma cc_lt_iff {n : ℕ} (la : Nat.Partition n) (x : ℕ) :
    cc la (x + 1) < cc la x ↔ (x + 1) ∈ la.parts := by
  constructor
  · intro h
    by_contra hn
    have : la.parts.filter (fun k => x + 1 < k) = la.parts.filter (fun k => x < k) := by
      apply Multiset.filter_congr
      intro k hk
      constructor
      · intro h1; omega
      · intro h1
        have : k ≠ x + 1 := fun e => hn (e ▸ hk)
        omega
    unfold cc at h
    rw [this] at h
    exact lt_irrefl _ h
  · intro h
    unfold cc
    apply Multiset.card_lt_card
    refine lt_of_le_of_ne ?_ ?_
    · apply Multiset.monotone_filter_right
      intro k hk; omega
    · intro e
      have h1 : Multiset.count (x + 1) (la.parts.filter (fun k => x + 1 < k)) = 0 := by
        apply Multiset.count_eq_zero_of_notMem
        simp
      have h2 : 0 < Multiset.count (x + 1) (la.parts.filter (fun k => x < k)) := by
        rw [Multiset.count_filter_of_pos (by omega)]
        exact Multiset.count_pos.mpr h
      rw [e] at h1
      omega

lemma mem_diag {n : ℕ} (la : Nat.Partition n) (s : ℕ × ℕ) :
    s ∈ diagram la ↔ s.2 < cc la s.1 := Iff.rfl

lemma diag_lower {n : ℕ} (la : Nat.Partition n) : IsLowerSet (diagram la) := by
  intro u t htu hu
  rw [mem_diag] at hu ⊢
  exact lt_of_le_of_lt htu.2 (lt_of_lt_of_le hu (cc_anti la htu.1))

lemma addable_iff {n : ℕ} (la : Nat.Partition n) (x y : ℕ) :
    (x, y) ∈ addable la ↔ y = cc la x ∧ (x = 0 ∨ (0 < x ∧ cc la x < cc la (x - 1))) := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [mem_diag] at h1
    simp only at h1
    have hy : y = cc la x := by
      by_contra hne
      have hy : cc la x < y := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hne)
      have hle : ((x, y - 1) : ℕ × ℕ) ≤ (x, y) := ⟨le_rfl, Nat.sub_le _ _⟩
      have hm := h2 hle (Set.mem_insert _ _)
      rcases hm with e | hm
      · have := congrArg Prod.snd e
        simp at this; omega
      · rw [mem_diag] at hm
        simp only at hm
        omega
    refine ⟨hy, ?_⟩
    rcases Nat.eq_zero_or_pos x with h0 | hpos
    · exact Or.inl h0
    · right
      refine ⟨hpos, ?_⟩
      have hle : ((x - 1, y) : ℕ × ℕ) ≤ (x, y) := ⟨Nat.sub_le _ _, le_rfl⟩
      have hm := h2 hle (Set.mem_insert _ _)
      rcases hm with e | hm
      · have := congrArg Prod.fst e
        simp at this; omega
      · rw [mem_diag] at hm
        simp only at hm
        omega
  · rintro ⟨hy, hx⟩
    subst hy
    refine ⟨by rw [mem_diag]; simp, ?_⟩
    intro u t htu hu
    rcases hu with rfl | hu
    · obtain ⟨a, b⟩ := t
      by_cases e : ((a, b) : ℕ × ℕ) = (x, cc la x)
      · rw [e]; exact Set.mem_insert _ _
      · right
        rw [mem_diag]
        simp only
        have ha : a ≤ x := htu.1
        have hb : b ≤ cc la x := htu.2
        rcases Nat.lt_or_ge b (cc la x) with hlt | hge
        · exact lt_of_lt_of_le hlt (cc_anti la ha)
        · have hbe : b = cc la x := le_antisymm hb hge
          have hax : a ≠ x := by
            intro h; apply e; rw [h, hbe]
          have hax' : a < x := lt_of_le_of_ne ha hax
          rcases hx with h0 | ⟨hpos, hlt⟩
          · omega
          · have := cc_anti la (show a ≤ x - 1 by omega)
            omega
    · exact Set.mem_insert_of_mem _ (diag_lower la htu hu)

lemma removable_iff {n : ℕ} (la : Nat.Partition n) (x y : ℕ) :
    (x, y) ∈ removable la ↔ y + 1 = cc la x ∧ cc la (x + 1) < cc la x := by
  constructor
  · rintro ⟨h1, h2⟩
    rw [mem_diag] at h1
    simp only at h1
    have hy : y + 1 = cc la x := by
      by_contra hne
      have hlt : y + 1 < cc la x := by omega
      have hm : ((x, y + 1) : ℕ × ℕ) ∈ diagram la \ {(x, y)} := by
        refine ⟨?_, ?_⟩
        · rw [mem_diag]; simpa using hlt
        · simp
      have hle : ((x, y) : ℕ × ℕ) ≤ (x, y + 1) := ⟨le_rfl, Nat.le_succ _⟩
      have := h2 hle hm
      exact this.2 rfl
    refine ⟨hy, ?_⟩
    by_contra hge
    have hge' : cc la x ≤ cc la (x + 1) := not_lt.mp hge
    have hm : ((x + 1, y) : ℕ × ℕ) ∈ diagram la \ {(x, y)} := by
      refine ⟨?_, ?_⟩
      · rw [mem_diag]; simp only; omega
      · simp
    have hle : ((x, y) : ℕ × ℕ) ≤ (x + 1, y) := ⟨Nat.le_succ _, le_rfl⟩
    have := h2 hle hm
    exact this.2 rfl
  · rintro ⟨hy, hx⟩
    refine ⟨by rw [mem_diag]; simp only; omega, ?_⟩
    intro u t htu hu
    obtain ⟨hu1, hu2⟩ := hu
    refine ⟨diag_lower la htu hu1, ?_⟩
    intro ht
    have ht' : t = (x, y) := ht
    subst ht'
    obtain ⟨a, b⟩ := u
    rw [mem_diag] at hu1
    simp only at hu1
    have ha : x ≤ a := htu.1
    have hb : y ≤ b := htu.2
    rcases Nat.lt_or_ge x a with hlt | hge
    · have := cc_anti la (show x + 1 ≤ a by omega)
      omega
    · have hax : a = x := le_antisymm hge ha
      subst hax
      apply hu2
      have : b = y := by omega
      subst this
      rfl

lemma cc_pred_lt_iff {n : ℕ} (la : Nat.Partition n) {x : ℕ} (hx : 0 < x) :
    cc la x < cc la (x - 1) ↔ x ∈ la.parts := by
  have := cc_lt_iff la (x - 1)
  rwa [Nat.sub_add_cancel hx] at this

lemma addable_eq {n : ℕ} (la : Nat.Partition n) :
    addable la = (fun x => (x, cc la x)) '' ((insert 0 la.parts.toFinset : Finset ℕ) : Set ℕ) := by
  ext ⟨x, y⟩
  rw [addable_iff]
  simp only [Set.mem_image, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
    Multiset.mem_toFinset, Prod.mk.injEq]
  constructor
  · rintro ⟨hy, hx⟩
    refine ⟨x, ?_, rfl, hy.symm⟩
    rcases hx with h0 | ⟨hpos, hlt⟩
    · exact Or.inl h0
    · exact Or.inr ((cc_pred_lt_iff la hpos).mp hlt)
  · rintro ⟨x', hx', rfl, rfl⟩
    refine ⟨rfl, ?_⟩
    rcases hx' with h0 | hm
    · exact Or.inl h0
    · right
      have hpos : 0 < x' := la.parts_pos hm
      exact ⟨hpos, (cc_pred_lt_iff la hpos).mpr hm⟩

lemma ncard_addable {n : ℕ} (la : Nat.Partition n) :
    (addable la).ncard = la.parts.toFinset.card + 1 := by
  have h0 : (0 : ℕ) ∉ la.parts.toFinset := by
    simp only [Multiset.mem_toFinset]
    intro h
    exact absurd (la.parts_pos h) (lt_irrefl 0)
  rw [addable_eq, Set.ncard_image_of_injective _ (fun a b h => congrArg Prod.fst h),
    Set.ncard_coe_finset, Finset.card_insert_of_notMem h0]

lemma removable_eq {n : ℕ} (la : Nat.Partition n) :
    removable la = (fun v => (v - 1, cc la (v - 1) - 1)) '' (la.parts.toFinset : Set ℕ) := by
  ext ⟨x, y⟩
  rw [removable_iff]
  simp only [Set.mem_image, Finset.mem_coe, Multiset.mem_toFinset, Prod.mk.injEq]
  constructor
  · rintro ⟨hy, hx⟩
    refine ⟨x + 1, (cc_lt_iff la x).mp hx, by simp, by simp; omega⟩
  · rintro ⟨v, hv, rfl, rfl⟩
    have hpos : 0 < v := la.parts_pos hv
    have h : cc la v < cc la (v - 1) := (cc_pred_lt_iff la hpos).mpr hv
    have h2 : v - 1 + 1 = v := Nat.sub_add_cancel hpos
    refine ⟨by omega, by rw [h2]; exact h⟩

lemma ncard_removable {n : ℕ} (la : Nat.Partition n) :
    (removable la).ncard = la.parts.toFinset.card := by
  rw [removable_eq, Set.ncard_image_of_injOn ?_, Set.ncard_coe_finset]
  intro a ha b hb h
  have h1 := la.parts_pos (Multiset.mem_toFinset.mp ha)
  have h2 := la.parts_pos (Multiset.mem_toFinset.mp hb)
  have := congrArg Prod.fst h
  simp only at this
  omega


lemma part_le {m : ℕ} (la : Nat.Partition m) {k : ℕ} (hk : k ∈ la.parts) : k ≤ m := by
  have := Multiset.le_sum_of_mem hk
  rwa [la.parts_sum] at this

lemma card_with_part (m k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ m) :
    (Finset.univ.filter (fun la : Nat.Partition m => k ∈ la.parts)).card =
      Fintype.card (Nat.Partition (m - k)) := by
  rw [← Finset.card_univ (α := Nat.Partition (m - k))]
  refine Finset.card_bij'
    (fun la h => (⟨la.parts.erase k, fun {i} hi => la.parts_pos (Multiset.mem_of_mem_erase hi), by
      have h1 := Multiset.sum_erase (Finset.mem_filter.mp h).2
      have h2 := la.parts_sum
      omega⟩ : Nat.Partition (m - k)))
    (fun nu _ => (⟨k ::ₘ nu.parts, by
      intro i hi
      rcases Multiset.mem_cons.mp hi with rfl | hi
      · omega
      · exact nu.parts_pos hi, by
      rw [Multiset.sum_cons, nu.parts_sum]; omega⟩ : Nat.Partition m))
    ?_ ?_ ?_ ?_
  · intro la h; exact Finset.mem_univ _
  · intro nu _
    simp
  · intro la h
    apply Nat.Partition.ext
    simp only
    exact Multiset.cons_erase (Finset.mem_filter.mp h).2
  · intro nu _
    apply Nat.Partition.ext
    simp only
    exact Multiset.erase_cons_head _ _

lemma stanley (m : ℕ) :
    ∑ la : Nat.Partition m, la.parts.toFinset.card =
      ∑ l ∈ Finset.range m, Fintype.card (Nat.Partition l) := by
  have h1 : ∀ la : Nat.Partition m, la.parts.toFinset.card =
      ∑ k ∈ Finset.Icc 1 m, if k ∈ la.parts then 1 else 0 := by
    intro la
    rw [← Finset.card_filter]
    congr 1
    ext k
    simp only [Multiset.mem_toFinset, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro hk
      exact ⟨⟨la.parts_pos hk, part_le la hk⟩, hk⟩
    · intro h; exact h.2
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ k ∈ Finset.Icc 1 m,
      ∑ la : Nat.Partition m, (if k ∈ la.parts then 1 else 0) =
        Fintype.card (Nat.Partition (m - k)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [← card_with_part m k hk.1 hk.2, Finset.card_filter]
  rw [Finset.sum_congr rfl h2]
  refine Finset.sum_nbij' (fun k => m - k) (fun l => m - l) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
  · intro l hl; simp only [Finset.mem_Icc, Finset.mem_range] at hl ⊢; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk; omega
  · intro l hl; simp only [Finset.mem_range] at hl; omega
  · intro k _; rfl

theorem final : ∀ n : ℕ,
    (∑ l ∈ Finset.range (n + 1), Fintype.card (Nat.Partition l)) =
        ∑ la : Nat.Partition n, (addable la).ncard ∧
      ∑ la : Nat.Partition n, (addable la).ncard =
        ∑ nu : Nat.Partition (n + 1), (removable nu).ncard := by
  intro n
  have hA : ∑ la : Nat.Partition n, (addable la).ncard =
      ∑ l ∈ Finset.range (n + 1), Fintype.card (Nat.Partition l) := by
    simp_rw [ncard_addable]
    rw [Finset.sum_add_distrib, stanley, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_one, Finset.sum_range_succ]
  have hR : ∑ nu : Nat.Partition (n + 1), (removable nu).ncard =
      ∑ l ∈ Finset.range (n + 1), Fintype.card (Nat.Partition l) := by
    simp_rw [ncard_removable]
    exact stanley (n + 1)
  exact ⟨hA.symm, hA.trans hR.symm⟩

end DG

theorem OMA.solution : type_of% @OMA.S_arxiv_2211_01586.main := DG.final
