import OMAStatements.S_mo_369240
import Mathlib

/-! Part 1 is inclusion-exclusion over the edge triples: a `k`-set avoids `T` exactly when it
contains no edge, and `exactCount` counts such `k`-sets. Part 2: the six ratios
`3,4,5,7,8,9` are the orbit of `3` under reordering a collinear triple, mod 11. -/

namespace OMA.X369240

open Finset
open scoped Classical

theorem supcount {α : Type} [Fintype α] (A : Finset α) (k N : ℕ) (hN : Fintype.card α = N)
    [DecidablePred (fun S : Finset α => A ⊆ S)] :
    ((univ.powersetCard k).filter (fun S => A ⊆ S)).card =
      if A.card ≤ k then (N - A.card).choose (k - A.card) else 0 := by
  split_ifs with h
  · have hc : ((univ \ A).powersetCard (k - A.card)).card = (N - A.card).choose (k - A.card) := by
      rw [card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ, hN]
    rw [← hc]
    refine card_bij' (fun S _ => S \ A) (fun B _ => B ∪ A) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powersetCard] at hS
      simp only [mem_powersetCard]
      refine ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩
      rw [card_sdiff_of_subset hS.2, hS.1.2]
    · intro B hB
      simp only [mem_powersetCard] at hB
      simp only [mem_filter, mem_powersetCard]
      have hd : Disjoint B A := by
        rw [disjoint_left]; intro a ha haA
        have := hB.1 ha; simp [haA] at this
      refine ⟨⟨subset_univ _, ?_⟩, subset_union_right⟩
      rw [card_union_of_disjoint hd, hB.2]; omega
    · intro S hS
      simp only [mem_filter, mem_powersetCard] at hS
      exact sdiff_union_of_subset hS.2
    · intro B hB
      simp only [mem_powersetCard] at hB
      have hd : Disjoint B A := by
        rw [disjoint_left]; intro a ha haA
        have := hB.1 ha; simp [haA] at this
      exact union_sdiff_cancel_right hd
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro S hS hAS
    rw [mem_powersetCard] at hS
    have := card_le_card hAS
    omega

theorem avoids_iff {F : Type} [Field F] [Fintype F] (n : ℕ) (T : Finset F)
    (S : Finset (OMA.S_mo_369240.Point F n)) :
    OMA.S_mo_369240.avoids T S ↔ ∀ e ∈ OMA.S_mo_369240.edges n T, ¬ e ⊆ S := by
  constructor
  · intro h e he hsub
    simp only [OMA.S_mo_369240.edges, mem_biUnion, mem_univ, true_and, mem_image,
      mem_erase] at he
    obtain ⟨t, ht, x, y, ⟨hyx, -⟩, rfl⟩ := he
    have hx : x ∈ S := hsub (by simp)
    have hy : y ∈ S := hsub (by simp)
    have hz : OMA.S_mo_369240.third t x y ∈ S := hsub (by simp)
    exact h t ht x hx y hy (Ne.symm hyx) hz
  · intro h t ht x hx y hy hxy hz
    apply h {x, y, OMA.S_mo_369240.third t x y}
    · simp only [OMA.S_mo_369240.edges, mem_biUnion, mem_univ, true_and, mem_image,
        mem_erase]
      exact ⟨t, ht, x, y, ⟨Ne.symm hxy, trivial⟩, rfl⟩
    · intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption

theorem count_eq {F : Type} [Field F] [Fintype F] (n k : ℕ) (T : Finset F) :
    OMA.S_mo_369240.exactCount n k T =
      (((univ.powersetCard k).filter
        (fun S : Finset (OMA.S_mo_369240.Point F n) => OMA.S_mo_369240.avoids T S)).card : ℤ) := by
  have hN : Fintype.card (OMA.S_mo_369240.Point F n) = Fintype.card F ^ n := by
    simp [OMA.S_mo_369240.Point]
  unfold OMA.S_mo_369240.exactCount
  have step1 : ∀ U ∈ (OMA.S_mo_369240.edges n T).powerset,
      (-1 : ℤ) ^ U.card *
        (let used := (U.biUnion id).card
         if used ≤ k then (((Fintype.card F ^ n - used).choose (k - used) : ℕ) : ℤ) else 0) =
      ∑ S ∈ univ.powersetCard k, if U.biUnion id ⊆ S then (-1 : ℤ) ^ U.card else 0 := by
    intro U _
    have := supcount (U.biUnion id) k _ hN
    simp only
    rw [← sum_filter]
    rw [sum_const, nsmul_eq_mul, this]
    push_cast
    split_ifs <;> ring
  rw [sum_congr rfl step1, sum_comm]
  rw [card_filter]
  push_cast
  refine sum_congr rfl (fun S _ => ?_)
  rw [← sum_filter]
  have hset : ((OMA.S_mo_369240.edges n T).powerset.filter (fun U => U.biUnion id ⊆ S)) =
      ((OMA.S_mo_369240.edges n T).filter (fun e => e ⊆ S)).powerset := by
    ext U
    simp only [mem_filter, mem_powerset, biUnion_subset, id]
    constructor
    · rintro ⟨h1, h2⟩ e he
      exact mem_filter.mpr ⟨h1 he, h2 e he⟩
    · intro h
      exact ⟨fun e he => (mem_filter.mp (h he)).1, fun e he => (mem_filter.mp (h he)).2⟩
  rw [hset, sum_powerset_neg_one_pow_card]
  have hiff : ((OMA.S_mo_369240.edges n T).filter (fun e => e ⊆ S)) = ∅ ↔
      OMA.S_mo_369240.avoids T S := by
    rw [filter_eq_empty_iff, avoids_iff]
  by_cases h : OMA.S_mo_369240.avoids T S
  · rw [if_pos (hiff.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]

theorem part1 : ∀ (F : Type) [Field F] [Fintype F] (n k : ℕ) (T : Finset F),
    0 ∉ T → 1 ∉ T →
    ((∃ S : Finset (OMA.S_mo_369240.Point F n), S.card = k ∧ OMA.S_mo_369240.avoids T S) ↔
      0 < OMA.S_mo_369240.exactCount n k T) := by
  intro F _ _ n k T _ _
  rw [count_eq]
  constructor
  · rintro ⟨S, hS, hav⟩
    have : S ∈ (univ.powersetCard k).filter
        (fun S : Finset (OMA.S_mo_369240.Point F n) => OMA.S_mo_369240.avoids T S) := by
      simp [mem_powersetCard, hS, hav]
    exact_mod_cast card_pos.mpr ⟨S, this⟩
  · intro h
    have h' : 0 < ((univ.powersetCard k).filter
        (fun S : Finset (OMA.S_mo_369240.Point F n) => OMA.S_mo_369240.avoids T S)).card := by
      exact_mod_cast h
    obtain ⟨S, hS⟩ := card_pos.mp h'
    rw [mem_filter, mem_powersetCard] at hS
    exact ⟨S, hS.1.2, hS.2⟩

instance fact11 : Fact (Nat.Prime 11) := ⟨by decide⟩

theorem part2 (n : ℕ) (S : Finset (OMA.S_mo_369240.Point (ZMod 11) n)) :
    OMA.S_mo_369240.avoids ({3,4,5,7,8,9} : Finset (ZMod 11)) S ↔
      OMA.S_mo_369240.avoids {3} S := by
  constructor
  · intro h t ht
    exact h t (by simp at ht; simp [ht])
  · intro h t ht x hx y hy hxy hz
    set z := OMA.S_mo_369240.third t x y with hzdef
    have h3 := h 3 (by simp)
    -- coordinates
    have hsub : ∀ (u v : OMA.S_mo_369240.Point (ZMod 11) n), u ∈ S → v ∈ S → u ≠ v →
        OMA.S_mo_369240.third 3 u v ∉ S := fun u v hu hv huv => h3 u hu v hv huv
    have hx_ne : ∀ s : ZMod 11, s ≠ 0 → x ≠ OMA.S_mo_369240.third s x y := by
      intro s hs he
      apply hxy
      funext i
      have := congrFun he i
      simp only [OMA.S_mo_369240.third] at this
      have : s * (y i - x i) = 0 := by linear_combination -this
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd h0 hs
      · linear_combination -h0
    have hy_ne : ∀ s : ZMod 11, s ≠ 1 → y ≠ OMA.S_mo_369240.third s x y := by
      intro s hs he
      apply hxy
      funext i
      have := congrFun he i
      simp only [OMA.S_mo_369240.third] at this
      have : (1 - s) * (x i - y i) = 0 := by linear_combination -this
      rcases mul_eq_zero.mp this with h0 | h0
      · exact absurd (by linear_combination -h0) hs
      · linear_combination h0
    have h11 : (11 : ZMod 11) = 0 := by decide
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsub x y hx hy hxy hz
    · -- t = 4 : order x z y
      apply hsub x z hx hz (hx_ne 4 (by decide)) _
      convert hy using 1
      funext i; simp only [hzdef, OMA.S_mo_369240.third]; linear_combination (-x i + y i) * h11
    · -- t = 5 : order z x y
      apply hsub z x hz hx (hx_ne 5 (by decide)).symm _
      convert hy using 1
      funext i; simp only [hzdef, OMA.S_mo_369240.third]; linear_combination (x i - y i) * h11
    · -- t = 7 : order z y x
      apply hsub z y hz hy (hy_ne 7 (by decide)).symm _
      convert hx using 1
      funext i; simp only [hzdef, OMA.S_mo_369240.third]; linear_combination (x i - y i) * h11
    · -- t = 8 : order y z x
      apply hsub y z hy hz (hy_ne 8 (by decide)) _
      convert hx using 1
      funext i; simp only [hzdef, OMA.S_mo_369240.third]; linear_combination (-2 * x i + 2 * y i) * h11
    · -- t = 9 : order y x z
      apply hsub y x hy hx (Ne.symm hxy) _
      convert hz using 1
      funext i; simp only [hzdef, OMA.S_mo_369240.third]; linear_combination (x i - y i) * h11

end OMA.X369240

theorem OMA.solution : type_of% @OMA.S_mo_369240.main :=
  ⟨OMA.X369240.part1, OMA.X369240.part2⟩
