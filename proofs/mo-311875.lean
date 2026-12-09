import OMAStatements.S_mo_311875
import Mathlib

open OMA.S_mo_311875

namespace MO311875
section Cover

variable {T C : Type*} [DecidableEq C]
variable {cells : T → Finset C} {paint : Finset T → Bool}
variable {U S used : Finset T} {R : Finset C} {a : T} {c : C}

lemma choice_mem :
    a ∈ choices cells U R c ↔ a ∈ U ∧ c ∈ cells a ∧ cells a ⊆ R := by
  simp [choices]

lemma part_inside (h : partitions cells R S) (ha : a ∈ S) : cells a ⊆ R := by
  intro d hd
  by_contra hn
  have he := h d
  rw [if_neg hn] at he
  have hm : a ∈ S.filter (fun b => d ∈ cells b) := Finset.mem_filter.mpr ⟨ha, hd⟩
  have hp := Finset.card_pos.mpr ⟨a, hm⟩
  omega

lemma part_pivot (h : partitions cells R S) (hc : c ∈ R) :
    ∃ a ∈ S, c ∈ cells a ∧ ∀ b ∈ S, c ∈ cells b → b = a := by
  have he := h c
  rw [if_pos hc, Finset.card_eq_one] at he
  obtain ⟨a, ha⟩ := he
  have hm : a ∈ S.filter (fun b => c ∈ cells b) := by simp [ha]
  refine ⟨a, (Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2, ?_⟩
  intro b hb hbc
  have : b ∈ S.filter (fun b => c ∈ cells b) := Finset.mem_filter.mpr ⟨hb, hbc⟩
  simpa [ha] using this

lemma part_empty (hne : ∀ a ∈ U, (cells a).Nonempty) (hS : S ⊆ U) :
    partitions cells ∅ S ↔ S = ∅ := by
  constructor
  · intro hp
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨c, hc⟩ := hne a (hS ha)
    simpa using part_inside hp ha hc
  · rintro rfl
    intro c
    simp

variable [DecidableEq T]

lemma part_insert (ha : a ∉ S) (hsub : cells a ⊆ R) :
    partitions cells R (insert a S) ↔ partitions cells (R \ cells a) S := by
  unfold partitions
  refine forall_congr' fun d => ?_
  by_cases hd : d ∈ cells a
  · have hn : a ∉ S.filter (fun b => d ∈ cells b) :=
      fun h => ha (Finset.mem_filter.mp h).1
    rw [Finset.filter_insert, if_pos hd, Finset.card_insert_of_notMem hn, if_pos (hsub hd)]
    simp [hd]
  · rw [Finset.filter_insert, if_neg hd]
    simp [hd]

variable [Fintype C]

lemma comp_mem :
    S ∈ completions cells paint U R used ↔
      S ⊆ U ∧ partitions cells R S ∧ paint (used ∪ S) = true := by
  simp [completions]

lemma comp_insert_iff (ha : a ∈ U) (hsub : cells a ⊆ R) (hn : a ∉ S) :
    insert a S ∈ completions cells paint U R used ↔
      S ∈ completions cells paint (U.erase a) (R \ cells a) (insert a used) := by
  have he : used ∪ insert a S = insert a used ∪ S := by
    ext b
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto
  rw [comp_mem, comp_mem, part_insert hn hsub, he]
  have hs : insert a S ⊆ U ↔ S ⊆ U.erase a := by
    constructor
    · intro h b hb
      exact Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hb), h (Finset.mem_insert_of_mem hb)⟩
    · intro h b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ha
      · exact (Finset.mem_erase.mp (h hb)).2
  rw [hs]

lemma erase_insert_inj (ha : a ∉ S) {S' : Finset T} (ha' : a ∉ S')
    (h : insert a S = insert a S') : S = S' := by
  simpa [Finset.erase_insert, ha, ha'] using congrArg (fun s : Finset T => s.erase a) h

lemma comp_split (hc : c ∈ R) :
    (completions cells paint U R used).card =
      ∑ a ∈ choices cells U R c,
        (completions cells paint (U.erase a) (R \ cells a) (insert a used)).card := by
  let branch (a : T) : Finset (Finset T) :=
    (completions cells paint (U.erase a) (R \ cells a) (insert a used)).image (insert a)
  have hn (a : T) (s : Finset T)
      (hs : s ∈ completions cells paint (U.erase a) (R \ cells a) (insert a used)) :
      a ∉ s := fun h => (Finset.mem_erase.mp ((comp_mem.mp hs).1 h)).1 rfl
  have hm (a : T) (ha : a ∈ choices cells U R c) (s : Finset T) (hs : s ∈ branch a) :
      s ∈ completions cells paint U R used ∧ a ∈ s := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    have ha' := choice_mem.mp ha
    exact ⟨(comp_insert_iff ha'.1 ha'.2.2 (hn a t ht)).mpr ht, by simp⟩
  have he : completions cells paint U R used = (choices cells U R c).biUnion branch := by
    ext s
    rw [Finset.mem_biUnion]
    constructor
    · intro hs
      obtain ⟨a, ha, hb, _⟩ := part_pivot (comp_mem.mp hs).2.1 hc
      have hau := (comp_mem.mp hs).1 ha
      have hsub := part_inside (comp_mem.mp hs).2.1 ha
      refine ⟨a, choice_mem.mpr ⟨hau, hb, hsub⟩, Finset.mem_image.mpr
        ⟨s.erase a, ?_, Finset.insert_erase ha⟩⟩
      apply (comp_insert_iff hau hsub (Finset.notMem_erase a s)).mp
      rwa [Finset.insert_erase ha]
    · rintro ⟨a, ha, hs⟩
      exact (hm a ha s hs).1
  rw [he, Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro a ha
    apply Finset.card_image_of_injOn
    intro s hs t ht heq
    exact erase_insert_inj (hn a s hs) (hn a t ht) heq
  · intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨hcomp, hsa⟩ := hm a ha s hs
    have hsb := (hm b hb s ht).2
    obtain ⟨d, _, _, hd⟩ := part_pivot (comp_mem.mp hcomp).2.1 hc
    exact hab ((hd a hsa (choice_mem.mp ha).2.1).trans (hd b hsb (choice_mem.mp hb).2.1).symm)

lemma count_empty (hne : ∀ a ∈ U, (cells a).Nonempty) :
    (completions cells paint U (∅ : Finset C) used).card =
      if paint used then 1 else 0 := by
  have he : completions cells paint U (∅ : Finset C) used =
      if paint used then {∅} else ∅ := by
    ext s
    rw [comp_mem]
    by_cases hp : paint used = true <;> by_cases h : s ⊆ U
    · rw [part_empty hne h, if_pos hp]
      simp only [h, true_and, Finset.mem_singleton]
      exact ⟨And.left, by rintro rfl; simpa using hp⟩
    · have hs : s ≠ ∅ := fun he => h (he ▸ Finset.empty_subset U)
      simp [if_pos hp, h, hs]
    · rw [part_empty hne h, if_neg hp]
      simp only [h, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hs⟩
      exact hp (by simpa using hs)
    · simp [if_neg hp, h]
  rw [he]
  split <;> simp_all

lemma count_correct (pick : Finset C → C) (hpick : ∀ r, r ≠ ∅ → pick r ∈ r)
    (n : ℕ) (U : Finset T) (R : Finset C) (used : Finset T)
    (hne : ∀ a ∈ U, (cells a).Nonempty) (hle : R.card ≤ n) :
    pivotCount cells paint pick n U R used = (completions cells paint U R used).card := by
  induction n generalizing U R used with
  | zero =>
    have hr : R = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    subst R
    simp [pivotCount, count_empty hne]
  | succ n ih =>
    by_cases hr : R = ∅
    · subst R
      simp [pivotCount, count_empty hne]
    · rw [pivotCount, if_neg hr, comp_split (hpick R hr)]
      apply Finset.sum_congr rfl
      intro a ha
      obtain ⟨hau, hac, has⟩ := choice_mem.mp ha
      apply ih
      · intro b hb
        exact hne b (Finset.mem_of_mem_erase hb)
      · have hss : R \ cells a ⊂ R := by
          apply Finset.ssubset_iff_subset_ne.mpr
          refine ⟨Finset.sdiff_subset, ?_⟩
          intro he
          have hm : pick R ∈ R \ cells a := he.symm ▸ hpick R hr
          exact (Finset.mem_sdiff.mp hm).2 hac
        have hlt := Finset.card_lt_card hss
        omega

end Cover

abbrev Grid := Fin 6 × Fin 3 × Fin 2

def gridPlacement (k : Grid) : Placement :=
  (![k.1, ⟨2 * k.2.1.val, by have := k.2.1.isLt; omega⟩,
    ⟨3 * k.2.2.val, by have := k.2.2.isLt; omega⟩], id)

def gridIndex (c : Cell) : Grid :=
  (c 0, ⟨(c 1).val / 2, by have := (c 1).isLt; omega⟩,
    ⟨(c 2).val / 3, by have := (c 2).isLt; omega⟩)

lemma original_mem {p : Placement} :
    p ∈ original ↔ fits p ∧ p.2 = id ∧ ∀ i, (p.1 i).val % extent p i = 0 := by
  simp only [original, Finset.mem_filter, Finset.mem_univ, true_and]

lemma occupied_mem {p : Placement} {c : Cell} :
    c ∈ occupied p ↔ ∀ i, (p.1 i).val ≤ (c i).val ∧
      (c i).val < (p.1 i).val + extent p i := by
  simp only [occupied, Finset.mem_filter, Finset.mem_univ, true_and]

lemma grid_mem (k : Grid) : gridPlacement k ∈ original := by
  rw [original_mem]
  refine ⟨⟨fun _ _ h => h, ?_⟩, rfl, ?_⟩
  · intro i
    have h0 := k.1.isLt
    have h1 := k.2.1.isLt
    have h2 := k.2.2.isLt
    fin_cases i <;> change _ + _ ≤ 6 <;>
      simp [gridPlacement, extent] <;> omega
  · intro i
    fin_cases i <;> simp [gridPlacement, extent, Nat.mod_one]

lemma index_placement (k : Grid) : gridIndex (gridPlacement k).1 = k := by
  rcases k with ⟨x, y, z⟩
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> apply Fin.ext <;> simp [gridIndex, gridPlacement]

set_option maxRecDepth 4096 in
lemma grid_recover {p : Placement} (hp : p ∈ original) :
    gridPlacement (gridIndex p.1) = p := by
  have hp' := (original_mem (p := p)).mp hp
  have hid := hp'.2.1
  have hdiv := hp'.2.2
  apply Prod.ext
  · funext i
    apply Fin.ext
    have h := hdiv i
    unfold extent at h
    rw [hid] at h
    fin_cases i <;> simp [gridPlacement, gridIndex] at h ⊢ <;> omega
  · exact hid.symm

def gridEmbedding : Grid ↪ Placement :=
  ⟨gridPlacement, fun x y h => by
    have he := congrArg (fun p : Placement => gridIndex p.1) h
    change gridIndex (gridPlacement x).1 = gridIndex (gridPlacement y).1 at he
    simpa only [index_placement] using he⟩

set_option maxRecDepth 4096 in
lemma original_card : original.card = 36 := by
  have he : original = (Finset.univ : Finset Grid).map gridEmbedding := by
    apply Finset.ext
    intro p
    rw [Finset.mem_map]
    constructor
    · intro hp
      refine ⟨gridIndex p.1, Finset.mem_univ _, ?_⟩
      change gridPlacement (gridIndex p.1) = p
      exact grid_recover (p := p) hp
    · rintro ⟨k, _, hk⟩
      change gridPlacement k = p at hk
      rw [← hk]
      exact grid_mem k
  rw [he, Finset.card_map]
  simp [Grid]

lemma grid_covers (c : Cell) : c ∈ occupied (gridPlacement (gridIndex c)) := by
  simp only [occupied, Finset.mem_filter, Finset.mem_univ, true_and]
  intro i
  fin_cases i <;> simp [gridPlacement, gridIndex, extent] <;> omega

lemma grid_unique (c : Cell) (k : Grid) (hc : c ∈ occupied (gridPlacement k)) :
    k = gridIndex c := by
  have h := occupied_mem.mp hc
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rcases k with ⟨x, y, z⟩
  simp [gridPlacement, extent] at h0 h1 h2
  apply Prod.ext
  · apply Fin.ext
    change x.val = (c 0).val
    omega
  · apply Prod.ext
    · apply Fin.ext
      change y.val = (c 1).val / 2
      omega
    · apply Fin.ext
      change z.val = (c 2).val / 3
      omega

set_option maxRecDepth 4096 in
lemma original_partitions : partitions occupied Finset.univ original := by
  intro c
  rw [if_pos (Finset.mem_univ _), Finset.card_eq_one]
  refine ⟨gridPlacement (gridIndex c), ?_⟩
  apply Finset.ext
  intro p
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hp, hc⟩
    have hr := grid_recover (p := p) hp
    rw [← hr] at hc
    exact hr.symm.trans (congrArg gridPlacement (grid_unique c _ hc))
  · rintro rfl
    exact ⟨grid_mem (gridIndex c), grid_covers c⟩

set_option maxRecDepth 4096 in
lemma original_paint {p : Placement} (hp : p ∈ original) : paintMatches p p := by
  have hid := ((original_mem (p := p)).mp hp).2.1
  refine ⟨fun _ => false, ?_, ?_⟩
  · rw [hid]
    decide
  · intro i b
    rw [hid]
    cases b <;> rfl

set_option maxRecDepth 4096 in
lemma original_pattern : original ∈ crackPatterns := by
  simp only [crackPatterns, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, original_partitions, ?_⟩
  · intro p hp
    simp only [candidates, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨((original_mem (p := p)).mp hp).1, p, hp, original_paint (p := p) hp⟩
  · exact ⟨id, Function.bijective_id, fun p => original_paint (p := p.val) p.property⟩

lemma allCells_complete (c : Cell) : c ∈ allCells := by
  have he : (![c 0, c 1, c 2] : Cell) = c := by
    funext i
    fin_cases i <;> rfl
  rw [← he]
  exact List.mem_flatMap.mpr ⟨c 0, by simp, List.mem_flatMap.mpr
    ⟨c 1, by simp, List.mem_map.mpr ⟨c 2, by simp, by rw [he]⟩⟩⟩

lemma firstFree_mem (r : Finset Cell) (hr : r ≠ ∅) : firstFree r ∈ r := by
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr hr
  unfold firstFree
  cases h : allCells.find? (fun c => decide (c ∈ r)) with
  | none =>
    have hn := List.find?_eq_none.mp h c (allCells_complete c)
    simp [hc] at hn
  | some d =>
    have hd := List.find?_some h
    simpa using hd

lemma occupied_nonempty (p : Placement) : (occupied p).Nonempty := by
  refine ⟨p.1, occupied_mem.mpr ?_⟩
  intro i
  simp [extent]

end MO311875

set_option maxRecDepth 4096 in
theorem OMA.solution : type_of% @OMA.S_mo_311875.main := by
  refine ⟨MO311875.original_card, MO311875.original_pattern, ?_, ?_⟩
  · rw [MO311875.count_correct (cells := occupied) (paint := allowedPaint)
      firstFree MO311875.firstFree_mem 216 candidates Finset.univ ∅]
    · have he : completions occupied allowedPaint candidates Finset.univ ∅ = crackPatterns := by
        ext s
        simp [completions, crackPatterns, allowedPaint]
      rw [he]
    · exact fun a _ => MO311875.occupied_nonempty a
    · simp [Cell, Axis]
  · intro U R used c hc
    exact MO311875.comp_split hc
