import OMAStatements.S_mo_163235
import Mathlib



namespace OMA.Aux163235
open OMA.S_mo_163235

theorem stat_some (f : ℕ) (rows : List ℕ) (w i : ℕ)
    (h : rows.zipIdx.argmax (fun p : ℕ × ℕ => p.1 + p.2) = some (w, i)) :
    partitionStatistic (f + 1) rows = (i + 1 + w).choose (i + 1) *
      partitionStatistic f (rows.drop (i + 1)) *
      partitionStatistic f ((rows.map (· - w)).filter (· ≠ 0)) := by
  rw [partitionStatistic]
  have h' : rows.zipIdx.argmax (fun (width, index) => width + index) = some (w, i) := h
  rw [h']

theorem stat_nil (f : ℕ) : partitionStatistic f [] = 1 := by
  cases f with
  | zero => rfl
  | succ f => rfl

theorem zipIdx_mem (l : List ℕ) (x i : ℕ) : (x, i) ∈ l.zipIdx ↔ ∃ h : i < l.length, l[i] = x := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨j, hj, he⟩
    rw [List.getElem_zipIdx] at he
    simp only [List.length_zipIdx] at hj
    simp only [Prod.mk.injEq, zero_add] at he
    obtain ⟨h1, h2⟩ := he
    subst h2
    exact ⟨hj, h1⟩
  · rintro ⟨h, he⟩
    refine ⟨i, by simpa using h, ?_⟩
    rw [List.getElem_zipIdx]; simp [he]

theorem zipIdx_idxOf (l : List ℕ) (i : ℕ) (h : i < l.length) :
    @List.idxOf (ℕ × ℕ) instBEqOfDecidableEq (l[i], i) l.zipIdx = i := by
  have hn : l.zipIdx.Nodup := (List.nodup_zipIdx_map_snd l).of_map _
  have := @List.Nodup.idxOf_getElem (ℕ × ℕ) instBEqOfDecidableEq _ _ hn i (by simpa using h)
  rw [List.getElem_zipIdx] at this
  simpa using this


abbrev key : ℕ × ℕ → ℕ := fun p => p.1 + p.2

theorem argmax_iff (l : List ℕ) (w i : ℕ) :
    l.zipIdx.argmax key = some (w, i) ↔
      ∃ h : i < l.length, l[i] = w ∧ (∀ j (hj : j < l.length), l[j] + j ≤ w + i) ∧
        (∀ j (hj : j < l.length), w + i ≤ l[j] + j → i ≤ j) := by
  rw [List.argmax_eq_some_iff]
  constructor
  · rintro ⟨hm, hmax, hfirst⟩
    obtain ⟨hi, hw⟩ := (zipIdx_mem l w i).1 hm
    refine ⟨hi, hw, ?_, ?_⟩
    · intro j hj
      have := hmax (l[j], j) ((zipIdx_mem l _ _).2 ⟨hj, rfl⟩)
      simpa [key] using this
    · intro j hj hle
      have := hfirst (l[j], j) ((zipIdx_mem l _ _).2 ⟨hj, rfl⟩) (by simpa [key] using hle)
      rw [← hw, zipIdx_idxOf l i hi, zipIdx_idxOf l j hj] at this
      exact this
  · rintro ⟨hi, hw, hmax, hfirst⟩
    refine ⟨(zipIdx_mem l w i).2 ⟨hi, hw⟩, ?_, ?_⟩
    · rintro ⟨x, j⟩ ha
      obtain ⟨hj, rfl⟩ := (zipIdx_mem l x j).1 ha
      simpa [key] using hmax j hj
    · rintro ⟨x, j⟩ ha hle
      obtain ⟨hj, rfl⟩ := (zipIdx_mem l x j).1 ha
      have := hfirst j hj (by simpa [key] using hle)
      rw [← hw, zipIdx_idxOf l i hi, zipIdx_idxOf l j hj]
      exact this

def fitsB : ℕ → List ℕ → Bool
  | _, [] => true
  | M, a :: t => decide (a < M) && fitsB (M - 1) t

theorem fitsB_iff (M : ℕ) (l : List ℕ) :
    fitsB M l = true ↔ ∀ j (hj : j < l.length), l[j] + j < M := by
  induction l generalizing M with
  | nil => simp [fitsB]
  | cons a t ih =>
    simp only [fitsB, Bool.and_eq_true, decide_eq_true_eq, ih, List.length_cons]
    constructor
    · rintro ⟨ha, ht⟩ j hj
      cases j with
      | zero => simpa using ha
      | succ j =>
        have := ht j (by omega)
        simp only [List.getElem_cons_succ]
        omega
    · intro h
      refine ⟨by simpa using h 0 (by omega), fun j hj => ?_⟩
      have := h (j + 1) (by omega)
      simp only [List.getElem_cons_succ] at this
      omega

theorem sum_map_sub_le (w : ℕ) : ∀ l : List ℕ, (l.map (· - w)).sum ≤ l.sum
  | [] => by simp
  | a :: t => by
    simp only [List.map_cons, List.sum_cons]
    have := sum_map_sub_le w t
    omega

theorem sum_map_sub_add (w : ℕ) : ∀ l : List ℕ, w ∈ l → (l.map (· - w)).sum + w ≤ l.sum
  | [] => by simp
  | a :: t => by
    intro h
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with h | h
    · subst h
      have := sum_map_sub_le w t
      omega
    · have := sum_map_sub_add w t h
      omega

theorem sum_filter_ne_zero : ∀ l : List ℕ, (l.filter (· ≠ 0)).sum = l.sum
  | [] => by simp
  | a :: t => by
    have ih := sum_filter_ne_zero t
    by_cases ha : a = 0
    · subst ha; simpa [List.filter_cons] using ih
    · simpa [List.filter_cons, ha] using ih

theorem fuel (f : ℕ) : ∀ (f' : ℕ) (l : List ℕ), (∀ x ∈ l, 0 < x) → l.sum ≤ f → l.sum ≤ f' →
    partitionStatistic f l = partitionStatistic f' l := by
  induction f with
  | zero =>
    intro f' l hpos h1 h2
    have : l = [] := by
      cases l with
      | nil => rfl
      | cons a t =>
        have := hpos a (by simp)
        simp at h1; omega
    subst this
    rw [stat_nil, stat_nil]
  | succ f ih =>
    intro f' l hpos h1 h2
    cases l with
    | nil => rw [stat_nil, stat_nil]
    | cons a t =>
      have ha := hpos a (by simp)
      have hs : (a :: t).sum = a + t.sum := List.sum_cons
      obtain ⟨f'', rfl⟩ : ∃ f'', f' = f'' + 1 := ⟨f' - 1, by omega⟩
      obtain ⟨⟨w, i⟩, hm⟩ : ∃ m, (a :: t).zipIdx.argmax key = some m := by
        cases hh : (a :: t).zipIdx.argmax key with
        | none => simp [List.argmax_eq_none] at hh
        | some m => exact ⟨m, rfl⟩
      rw [stat_some f (a :: t) w i hm, stat_some f'' (a :: t) w i hm]
      obtain ⟨hi, hw, -, -⟩ := (argmax_iff _ w i).1 hm
      have hwmem : w ∈ a :: t := by rw [← hw]; exact List.getElem_mem hi
      have hwpos : 0 < w := hpos w hwmem
      have hd : ((a :: t).drop (i + 1)).sum ≤ t.sum := by
        simp only [List.drop_succ_cons]
        have := List.sum_take_add_sum_drop t i
        omega
      have hf : (((a :: t).map (· - w)).filter (· ≠ 0)).sum + 1 ≤ (a :: t).sum := by
        rw [sum_filter_ne_zero]
        have := sum_map_sub_add w (a :: t) hwmem
        omega
      congr 1
      · congr 1
        apply ih
        · intro x hx; exact hpos x (List.mem_of_mem_drop hx)
        · omega
        · omega
      · apply ih
        · intro x hx
          simp only [List.mem_filter] at hx
          have := hx.2; simp at this; omega
        · omega
        · omega


def build (k w : ℕ) (μ ν : List ℕ) : List ℕ :=
  (ν ++ List.replicate (k - ν.length) 0).map (· + w) ++ μ

theorem len_of_fits (M : ℕ) (l : List ℕ) (h : fitsB M l = true) : l.length ≤ M := by
  rw [fitsB_iff] at h
  rcases Nat.eq_zero_or_pos l.length with h0 | h0
  · omega
  · have := h (l.length - 1) (by omega)
    omega

theorem lt_of_fits (M : ℕ) (l : List ℕ) (h : fitsB M l = true) : ∀ x ∈ l, x < M := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
  have := (fitsB_iff M l).1 h j hj
  omega

theorem build_length (k w : ℕ) (μ ν : List ℕ) (hlen : ν.length ≤ k) :
    (build k w μ ν).length = k + μ.length := by
  simp [build]; omega

theorem build_getElem (k w : ℕ) (μ ν : List ℕ) (hlen : ν.length ≤ k) (j : ℕ)
    (hj : j < (build k w μ ν).length) :
    (build k w μ ν)[j] = if j < k then ν.getD j 0 + w else μ.getD (j - k) 0 := by
  have hl := build_length k w μ ν hlen
  unfold build at hj ⊢
  split_ifs with h
  · rw [List.getElem_append_left (by simp; omega), List.getElem_map]
    by_cases h2 : j < ν.length
    · rw [List.getElem_append_left h2, List.getD_eq_getElem _ _ h2]
    · rw [List.getElem_append_right (by omega), List.getElem_replicate,
        List.getD_eq_default _ _ (by omega)]
  · rw [List.getElem_append_right (by simp; omega)]
    have h3 : j - ((ν ++ List.replicate (k - ν.length) 0).map (· + w)).length = j - k := by
      simp; omega
    simp only [h3]
    rw [List.getD_eq_getElem]

theorem argmax_build (k w : ℕ) (μ ν : List ℕ) (hk : 1 ≤ k) (hν : fitsB (k - 1) ν = true)
    (hμ : fitsB w μ = true) :
    (build k w μ ν).zipIdx.argmax key = some (w, k - 1) := by
  have hlen : ν.length ≤ k - 1 := len_of_fits _ _ hν
  have hl := build_length k w μ ν (by omega)
  rw [fitsB_iff] at hν hμ
  rw [argmax_iff]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [build_getElem k w μ ν (by omega), if_pos (by omega), List.getD_eq_default _ _ (by omega)]
    simp
  · intro j hj
    rw [build_getElem k w μ ν (by omega)]
    split_ifs with h
    · by_cases h2 : j < ν.length
      · rw [List.getD_eq_getElem _ _ h2]
        have := hν j h2
        omega
      · rw [List.getD_eq_default _ _ (by omega)]
        omega
    · rw [List.getD_eq_getElem _ _ (by omega)]
      have := hμ (j - k) (by omega)
      omega
  · intro j hj hle
    rw [build_getElem k w μ ν (by omega)] at hle
    split_ifs at hle with h
    · by_cases h2 : j < ν.length
      · rw [List.getD_eq_getElem _ _ h2] at hle
        have := hν j h2
        omega
      · rw [List.getD_eq_default _ _ (by omega)] at hle
        omega
    · omega

theorem build_drop (k w : ℕ) (μ ν : List ℕ) (hlen : ν.length ≤ k) :
    (build k w μ ν).drop k = μ := by
  unfold build
  rw [List.drop_append_of_le_length (by simp; omega)]
  rw [List.drop_of_length_le (by simp; omega), List.nil_append]

theorem build_filter (k w : ℕ) (μ ν : List ℕ) (hμ : ∀ x ∈ μ, x < w) (hν : ∀ x ∈ ν, 0 < x) :
    ((build k w μ ν).map (· - w)).filter (· ≠ 0) = ν := by
  unfold build
  rw [List.map_append, List.map_map, List.filter_append]
  have h1 : (List.filter (· ≠ 0) (List.map (· - w) μ)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have := hμ y hy
    simp; omega
  rw [h1, List.append_nil]
  have h2 : ((· - w) ∘ (· + w)) = (id : ℕ → ℕ) := by
    funext x; simp
  rw [h2, List.map_id, List.filter_append]
  have h3 : List.filter (· ≠ 0) (List.replicate (k - ν.length) 0) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    rw [List.eq_of_mem_replicate hx]; simp
  rw [h3, List.append_nil, List.filter_eq_self]
  intro x hx
  have := hν x hx
  simp; omega

theorem sum_map_add_const (w : ℕ) : ∀ l : List ℕ, (l.map (· + w)).sum = l.sum + l.length * w
  | [] => by simp
  | a :: t => by
    simp only [List.map_cons, List.sum_cons, List.length_cons, sum_map_add_const w t]
    ring

theorem build_sum (k w : ℕ) (μ ν : List ℕ) (hlen : ν.length ≤ k) :
    (build k w μ ν).sum = ν.sum + k * w + μ.sum := by
  unfold build
  rw [List.sum_append, sum_map_add_const]
  simp only [List.sum_append, List.sum_replicate, List.length_append,
    List.length_replicate, smul_eq_mul, mul_zero, add_zero]
  have : ν.length + (k - ν.length) = k := by omega
  rw [this]


theorem stat_build (k w : ℕ) (μ ν : List ℕ) (hk : 1 ≤ k) (hw : 1 ≤ w)
    (hν : fitsB (k - 1) ν = true) (hμ : fitsB w μ = true)
    (hνpos : ∀ x ∈ ν, 0 < x) (hμpos : ∀ x ∈ μ, 0 < x) :
    partitionStatistic (build k w μ ν).sum (build k w μ ν) =
      (k + w).choose k * partitionStatistic μ.sum μ * partitionStatistic ν.sum ν := by
  have hlen : ν.length ≤ k - 1 := len_of_fits _ _ hν
  rw [build_sum k w μ ν (by omega)]
  have hkw : 1 ≤ k * w := Nat.one_le_iff_ne_zero.2 (by positivity)
  obtain ⟨s, hs⟩ : ∃ s, ν.sum + k * w + μ.sum = s + 1 := ⟨ν.sum + k * w + μ.sum - 1, by omega⟩
  rw [hs, stat_some s _ w (k - 1) (argmax_build k w μ ν hk hν hμ)]
  have e : k - 1 + 1 = k := by omega
  rw [e, build_drop k w μ ν (by omega), build_filter k w μ ν (lt_of_fits _ _ hμ) hνpos]
  rw [fuel s μ.sum μ hμpos (by omega) le_rfl, fuel s ν.sum ν hνpos (by omega) le_rfl]

theorem dec_split : ∀ L : List ℕ, L.Pairwise (· ≥ ·) →
    L = L.filter (· ≠ 0) ++ List.replicate (L.length - (L.filter (· ≠ 0)).length) 0
  | [] => by simp
  | a :: t => by
    intro hp
    rw [List.pairwise_cons] at hp
    obtain ⟨ha, ht⟩ := hp
    by_cases h0 : a = 0
    · subst h0
      have hz : ∀ b ∈ t, b = 0 := fun b hb => by have := ha b hb; omega
      have hf : (List.filter (· ≠ 0) (0 :: t)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        rcases List.mem_cons.1 hx with h | h
        · subst h; simp
        · rw [hz x h]; simp
      rw [hf]
      simp only [List.length_nil, Nat.sub_zero, List.nil_append, List.length_cons]
      rw [List.replicate_succ]
      congr 1
      exact List.eq_replicate_iff.2 ⟨rfl, hz⟩
    · have hf : List.filter (· ≠ 0) (a :: t) = a :: List.filter (· ≠ 0) t := by
        simp [List.filter_cons, h0]
      rw [hf]
      have ih := dec_split t ht
      simp only [List.length_cons, List.cons_append]
      have e : t.length + 1 - ((List.filter (· ≠ 0) t).length + 1) =
          t.length - (List.filter (· ≠ 0) t).length := by omega
      rw [e, ← ih]

theorem decompose (M : ℕ) (l : List ℕ) (hgood : l.Pairwise (· ≥ ·)) (hpos : ∀ x ∈ l, 0 < x)
    (h1 : fitsB (M + 1) l = true) (h2 : fitsB M l = false) :
    ∃ r < M, ∃ μ ν : List ℕ,
      (μ.Pairwise (· ≥ ·) ∧ (∀ x ∈ μ, 0 < x) ∧ fitsB (M - r) μ = true) ∧
      (ν.Pairwise (· ≥ ·) ∧ (∀ x ∈ ν, 0 < x) ∧ fitsB r ν = true) ∧
      build (r + 1) (M - r) μ ν = l := by
  have hne : l ≠ [] := by rintro rfl; simp [fitsB] at h2
  obtain ⟨⟨w, i⟩, hm⟩ : ∃ m, l.zipIdx.argmax key = some m := by
    cases hh : l.zipIdx.argmax key with
    | none => simp [List.argmax_eq_none] at hh; exact absurd hh hne
    | some m => exact ⟨m, rfl⟩
  obtain ⟨hi, hw, hmax, hfirst⟩ := (argmax_iff l w i).1 hm
  have hwpos : 0 < w := by rw [← hw]; exact hpos _ (List.getElem_mem hi)
  rw [fitsB_iff] at h1
  have hwi1 : w + i ≤ M := by have := h1 i hi; omega
  have hwi2 : M ≤ w + i := by
    by_contra hc
    have : fitsB M l = true := by
      rw [fitsB_iff]; intro j hj; have := hmax j hj; omega
    rw [this] at h2; exact absurd h2 (by simp)
  have hdec : ∀ a b (ha : a < l.length) (hb : b < l.length), a ≤ b → l[b] ≤ l[a] := by
    intro a b ha hb hab
    rcases Nat.eq_or_lt_of_le hab with h | h
    · subst h; exact le_rfl
    · exact List.pairwise_iff_getElem.1 hgood a b ha hb h
  refine ⟨i, by omega, l.drop (i + 1), ((l.take (i + 1)).map (· - w)).filter (· ≠ 0), ?_, ?_, ?_⟩
  · refine ⟨hgood.sublist (List.drop_sublist _ _), fun x hx => hpos x (List.mem_of_mem_drop hx), ?_⟩
    rw [fitsB_iff]
    intro j hj
    rw [List.getElem_drop]
    simp only [List.length_drop] at hj
    have := hmax (i + 1 + j) (by omega)
    omega
  · set L := (l.take (i + 1)).map (· - w) with hL
    have hLp : L.Pairwise (· ≥ ·) := by
      rw [hL, List.pairwise_map]
      exact (hgood.sublist (List.take_sublist _ _)).imp (fun h => Nat.sub_le_sub_right h w)
    refine ⟨hLp.filter _, ?_, ?_⟩
    · intro x hx
      simp only [List.mem_filter] at hx
      have := hx.2; simp at this; omega
    · have hsplit := dec_split L hLp
      set ν := L.filter (· ≠ 0) with hν
      have hLlen : L.length = i + 1 := by simp [hL]; omega
      have hνpos : ∀ x ∈ ν, x ≠ 0 := by
        intro x hx; simp only [hν, List.mem_filter] at hx; simpa using hx.2
      have hget : ∀ j (hj : j < ν.length), ν[j] = l[j]'(by
          have : ν.length ≤ L.length := by rw [hsplit]; simp
          omega) - w := by
        intro j hj
        have h3 : ν[j] = L[j]'(by
            have : ν.length ≤ L.length := by rw [hsplit]; simp
            omega) := by
          conv_rhs => arg 1; rw [hsplit]
          rw [List.getElem_append_left]
        rw [h3]; simp [hL]
      have hνlen : ν.length ≤ i := by
        by_contra hc
        have := hget i (by omega)
        have h4 := hνpos (ν[i]'(by omega)) (List.getElem_mem _)
        rw [this, hw] at h4
        exact h4 (Nat.sub_self w)
      rw [fitsB_iff]
      intro j hj
      rw [hget j hj]
      have h5 : ¬ (w + i ≤ l[j]'(by omega) + j) := by
        intro h6; have := hfirst j (by omega) h6; omega
      omega
  · set L := (l.take (i + 1)).map (· - w) with hL
    have hLp : L.Pairwise (· ≥ ·) := by
      rw [hL, List.pairwise_map]
      exact (hgood.sublist (List.take_sublist _ _)).imp (fun h => Nat.sub_le_sub_right h w)
    have hsplit := dec_split L hLp
    have hLlen : L.length = i + 1 := by simp [hL]; omega
    have e : M - i = w := by omega
    rw [e]
    unfold build
    have e2 : i + 1 - (L.filter (· ≠ 0)).length = L.length - (L.filter (· ≠ 0)).length := by
      rw [hLlen]
    rw [e2, ← hsplit, hL, List.map_map]
    have e3 : List.map ((· + w) ∘ (· - w)) (List.take (i + 1) l) = List.take (i + 1) l := by
      rw [List.map_congr_left (g := id), List.map_id]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      simp only [List.getElem_take, Function.comp_apply, id]
      simp only [List.length_take] at hj
      have := hdec j i (by omega) hi (by omega)
      rw [hw] at this
      omega
    rw [e3, List.take_append_drop]


def BL : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | L + 1, B => insert [] (((Finset.range (B + 1)) ×ˢ BL L B).image (fun p => p.1 :: p.2))

theorem mem_BL (L B : ℕ) (l : List ℕ) : l ∈ BL L B ↔ l.length ≤ L ∧ ∀ x ∈ l, x ≤ B := by
  induction L generalizing l with
  | zero =>
    simp only [BL, Finset.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp
    · exact fun h => h.1
  | succ L ih =>
    simp only [BL, Finset.mem_insert, Finset.mem_image, Finset.mem_product, Finset.mem_range]
    constructor
    · rintro (rfl | ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩)
      · simp
      · rw [ih] at ht
        simp only at ht ha
        refine ⟨by simp; omega, ?_⟩
        intro x hx
        rcases List.mem_cons.1 hx with h | h
        · subst h; omega
        · exact ht.2 x h
    · rintro ⟨h1, h2⟩
      cases l with
      | nil => left; rfl
      | cons a t =>
        right
        refine ⟨⟨a, t⟩, ⟨by have := h2 a (by simp); omega, ?_⟩, rfl⟩
        rw [ih]
        exact ⟨by simp at h1; omega, fun x hx => h2 x (by simp [hx])⟩

def GLs (M : ℕ) : Finset (List ℕ) :=
  (BL M M).filter (fun l => l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x) ∧ fitsB M l = true)

theorem mem_GL (M : ℕ) (l : List ℕ) :
    l ∈ GLs M ↔ l.Pairwise (· ≥ ·) ∧ (∀ x ∈ l, 0 < x) ∧ fitsB M l = true := by
  unfold GLs
  rw [Finset.mem_filter, mem_BL]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨⟨len_of_fits _ _ h.2.2, fun x hx => (lt_of_fits _ _ h.2.2 x hx).le⟩, h⟩

theorem fits_mono (M : ℕ) (l : List ℕ) (h : fitsB M l = true) : fitsB (M + 1) l = true := by
  rw [fitsB_iff] at h ⊢
  intro j hj; have := h j hj; omega

theorem GL_mono (M : ℕ) : GLs M ⊆ GLs (M + 1) := by
  intro l hl
  rw [mem_GL] at hl ⊢
  exact ⟨hl.1, hl.2.1, fits_mono _ _ hl.2.2⟩

def stat' (l : List ℕ) : ℕ := partitionStatistic l.sum l

noncomputable def R (M : ℕ) : Polynomial ℚ :=
  ∑ l ∈ GLs M, Polynomial.C ((stat' l : ℕ) : ℚ) * Polynomial.X ^ l.sum

theorem build_good (r M : ℕ) (hr : r < M) (μ ν : List ℕ) (hμ : μ ∈ GLs (M - r)) (hν : ν ∈ GLs r) :
    build (r + 1) (M - r) μ ν ∈ GLs (M + 1) \ GLs M := by
  rw [mem_GL] at hμ hν
  obtain ⟨hμp, hμpos, hμf⟩ := hμ
  obtain ⟨hνp, hνpos, hνf⟩ := hν
  have hνf' : fitsB (r + 1 - 1) ν = true := by simpa using hνf
  have ham := argmax_build (r + 1) (M - r) μ ν (by omega) hνf' hμf
  obtain ⟨hi, hw, hmax, -⟩ := (argmax_iff _ _ _).1 ham
  have hlen : ν.length ≤ r := len_of_fits _ _ hνf
  have hμlt := lt_of_fits _ _ hμf
  rw [Finset.mem_sdiff, mem_GL, mem_GL]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · unfold build
    rw [List.pairwise_append, List.pairwise_map, List.pairwise_append]
    refine ⟨⟨hνp.imp (fun h => by omega), ?_, ?_⟩, hμp, ?_⟩
    · rw [List.pairwise_replicate]; right; simp
    · intro a _ b hb; rw [List.eq_of_mem_replicate hb]; omega
    · intro a ha b hb
      obtain ⟨c, -, rfl⟩ := List.mem_map.1 ha
      have := hμlt b hb
      omega
  · unfold build
    intro x hx
    rcases List.mem_append.1 hx with h | h
    · obtain ⟨c, -, rfl⟩ := List.mem_map.1 h; omega
    · exact hμpos x h
  · rw [fitsB_iff]; intro j hj; have := hmax j hj; omega
  · rintro ⟨-, -, h⟩
    rw [fitsB_iff] at h
    have := h (r + 1 - 1) hi
    rw [hw] at this; omega

theorem R_succ (M : ℕ) : R (M + 1) = R M + ∑ r ∈ Finset.range M,
    Polynomial.C (((M + 1).choose (r + 1) : ℕ) : ℚ) * Polynomial.X ^ ((r + 1) * (M - r)) *
      (R (M - r) * R r) := by
  unfold R
  rw [← Finset.sum_sdiff (GL_mono M), add_comm]
  congr 1
  symm
  simp_rw [Finset.sum_mul_sum, Finset.mul_sum]
  have hsig : ∀ F : ℕ → List ℕ → List ℕ → Polynomial ℚ,
      ∑ r ∈ Finset.range M, ∑ μ ∈ GLs (M - r), ∑ ν ∈ GLs r, F r μ ν =
        ∑ x ∈ (Finset.range M).sigma (fun r => GLs (M - r) ×ˢ GLs r), F x.1 x.2.1 x.2.2 := by
    intro F
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_product]
  rw [hsig (fun r μ ν => Polynomial.C (((M + 1).choose (r + 1) : ℕ) : ℚ) *
      Polynomial.X ^ ((r + 1) * (M - r)) *
      (Polynomial.C ((stat' μ : ℕ) : ℚ) * Polynomial.X ^ μ.sum *
        (Polynomial.C ((stat' ν : ℕ) : ℚ) * Polynomial.X ^ ν.sum)))]
  apply Finset.sum_bij (fun x _ => build (x.1 + 1) (M - x.1) x.2.1 x.2.2)
  · rintro ⟨r, μ, ν⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product] at hx
    exact build_good r M hx.1 μ ν hx.2.1 hx.2.2
  · rintro ⟨r1, μ1, ν1⟩ h1 ⟨r2, μ2, ν2⟩ h2 he
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_GL] at h1 h2
    simp only at he
    have a1 := argmax_build (r1 + 1) (M - r1) μ1 ν1 (by omega) (by simpa using h1.2.2.2.2) h1.2.1.2.2
    have a2 := argmax_build (r2 + 1) (M - r2) μ2 ν2 (by omega) (by simpa using h2.2.2.2.2) h2.2.1.2.2
    rw [he, a2] at a1
    simp only [Option.some.injEq, Prod.mk.injEq] at a1
    obtain ⟨-, hr⟩ := a1
    have hr' : r1 = r2 := by omega
    subst hr'
    have l1 := len_of_fits _ _ h1.2.2.2.2
    have l2 := len_of_fits _ _ h2.2.2.2.2
    have hμ : μ1 = μ2 := by
      rw [← build_drop (r1 + 1) (M - r1) μ1 ν1 (by omega), he,
        build_drop (r1 + 1) (M - r1) μ2 ν2 (by omega)]
    have hν : ν1 = ν2 := by
      rw [← build_filter (r1 + 1) (M - r1) μ1 ν1 (lt_of_fits _ _ h1.2.1.2.2) h1.2.2.2.1, he,
        build_filter (r1 + 1) (M - r1) μ2 ν2 (lt_of_fits _ _ h2.2.1.2.2) h2.2.2.2.1]
    rw [hμ, hν]
  · intro l hl
    rw [Finset.mem_sdiff, mem_GL, mem_GL] at hl
    obtain ⟨⟨hp, hpos, hf⟩, hn⟩ := hl
    have hf2 : fitsB M l = false := by
      cases h : fitsB M l with
      | false => rfl
      | true => exact absurd ⟨hp, hpos, h⟩ hn
    obtain ⟨r, hr, μ, ν, ⟨hμp, hμpos, hμf⟩, ⟨hνp, hνpos, hνf⟩, hb⟩ := decompose M l hp hpos hf hf2
    refine ⟨⟨r, μ, ν⟩, ?_, hb⟩
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_GL]
    exact ⟨hr, ⟨hμp, hμpos, hμf⟩, ⟨hνp, hνpos, hνf⟩⟩
  · rintro ⟨r, μ, ν⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, mem_GL] at hx
    obtain ⟨hr, ⟨hμp, hμpos, hμf⟩, ⟨hνp, hνpos, hνf⟩⟩ := hx
    have hlen := len_of_fits _ _ hνf
    simp only [stat']
    rw [stat_build (r + 1) (M - r) μ ν (by omega) (by omega) (by simpa using hνf) hμf hνpos hμpos,
      build_sum _ _ _ _ (by omega)]
    have e : r + 1 + (M - r) = M + 1 := by omega
    rw [e]
    push_cast
    simp only [map_mul, pow_add]
    ring




section ODE
open PowerSeries

noncomputable def II (g : PowerSeries (Polynomial ℚ)) : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun n => if n = 0 then 0 else
    Polynomial.C ((n : ℚ)⁻¹) * PowerSeries.coeff (n - 1) (PowerSeries.rescale Polynomial.X g)

theorem dII (g : PowerSeries (Polynomial ℚ)) :
    PowerSeries.derivative (Polynomial ℚ) (II g) = PowerSeries.rescale Polynomial.X g := by
  ext n
  rw [coeff_derivative, II, coeff_mk]
  simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
  rw [mul_comm, ← mul_assoc]
  have : ((n : Polynomial ℚ) + 1) * Polynomial.C ((((n + 1 : ℕ)) : ℚ)⁻¹) = 1 := by
    rw [show ((n : Polynomial ℚ) + 1) = Polynomial.C (((n + 1 : ℕ)) : ℚ) by simp, ← Polynomial.C_mul]
    rw [mul_inv_cancel₀ (by positivity), Polynomial.C_1]
  rw [this, one_mul]

theorem ode_key (g : PowerSeries (Polynomial ℚ)) (h0 : PowerSeries.constantCoeff g = 1)
    (hd : PowerSeries.derivative (Polynomial ℚ) g = g ^ 2 * PowerSeries.rescale Polynomial.X g) :
    g * (1 - II g) = 1 := by
  have hu : IsUnit g := by
    rw [PowerSeries.isUnit_iff_constantCoeff, h0]; exact isUnit_one
  obtain ⟨U, hU⟩ := hu
  have hinv : ((U⁻¹ : (PowerSeries (Polynomial ℚ))ˣ) : PowerSeries (Polynomial ℚ)) = 1 - II g := by
    apply PowerSeries.derivative.ext
    · rw [derivative_inv, hU, hd, map_sub, derivative_one, dII, zero_sub]
      have : ((U⁻¹ : (PowerSeries (Polynomial ℚ))ˣ) : PowerSeries (Polynomial ℚ)) * g = 1 := by
        rw [← hU]; simp
      calc -((U⁻¹ : (PowerSeries (Polynomial ℚ))ˣ) : PowerSeries (Polynomial ℚ)) ^ 2 * (g ^ 2 * (rescale Polynomial.X) g)
          = -((((U⁻¹ : (PowerSeries (Polynomial ℚ))ˣ) : PowerSeries (Polynomial ℚ)) * g) ^ 2 * (rescale Polynomial.X) g) := by ring
        _ = _ := by rw [this]; ring
    · have h1 : PowerSeries.constantCoeff ((U⁻¹ : (PowerSeries (Polynomial ℚ))ˣ) : PowerSeries (Polynomial ℚ)) * PowerSeries.constantCoeff g = 1 := by
        rw [← map_mul, ← hU]; simp
      rw [h0, mul_one] at h1
      rw [h1, map_sub, map_one]
      have : PowerSeries.constantCoeff (II g) = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, II, coeff_mk]; simp
      rw [this, sub_zero]
  rw [← hinv, ← hU]; simp

theorem crec (g : PowerSeries (Polynomial ℚ)) (h0 : PowerSeries.constantCoeff g = 1)
    (hd : PowerSeries.derivative (Polynomial ℚ) g = g ^ 2 * PowerSeries.rescale Polynomial.X g)
    (M : ℕ) (hM : 1 ≤ M) :
    PowerSeries.coeff M g = ∑ i ∈ Finset.range M,
      Polynomial.C ((i + 1 : ℚ)⁻¹) * Polynomial.X ^ i * PowerSeries.coeff i g *
        PowerSeries.coeff (M - 1 - i) g := by
  have h := congrArg (PowerSeries.coeff M) (ode_key g h0 hd)
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one, if_neg (by omega), sub_eq_zero] at h
  rw [h, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i g * PowerSeries.coeff j (II g))]
  rw [Finset.sum_range_succ]
  have hz : PowerSeries.coeff (M - M) (II g) = 0 := by
    rw [Nat.sub_self, II, coeff_mk]; simp
  rw [hz, mul_zero, add_zero]
  conv_lhs => rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have e1 : M - (M - 1 - i) = i + 1 := by omega
  rw [e1, II, coeff_mk, if_neg (Nat.add_one_ne_zero i), Nat.add_sub_cancel, coeff_rescale]
  push_cast
  ring

end ODE

def Dn : ℕ → ℕ
  | 0 => 0
  | m + 1 => Dn m + m

theorem Dn_add (a : ℕ) : ∀ b, Dn (a + b) = Dn a + Dn b + a * b
  | 0 => by simp [Dn]
  | b + 1 => by
    rw [← add_assoc, Dn, Dn, Dn_add a b]; ring

theorem Dn_two (m : ℕ) : 2 * Dn m = m * (m - 1) := by
  induction m with
  | zero => simp [Dn]
  | succ m ih =>
    rw [Dn, mul_add, ih]
    cases m with
    | zero => simp
    | succ m => simp only [Nat.add_sub_cancel]; ring

theorem sum_le_Dn : ∀ (M : ℕ) (l : List ℕ), fitsB M l = true → l.sum ≤ Dn M
  | _, [] => by simp
  | 0, a :: t => by simp [fitsB]
  | M + 1, a :: t => by
    intro h
    simp only [fitsB, Bool.and_eq_true, decide_eq_true_eq, Nat.add_sub_cancel] at h
    have := sum_le_Dn M t h.2
    simp only [List.sum_cons, Dn]
    omega

theorem R_natDegree (M : ℕ) : (R M).natDegree ≤ Dn M := by
  unfold R
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro l hl
  rw [mem_GL] at hl
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (sum_le_Dn M l hl.2.2)

theorem R_zero : R 0 = 1 := by
  have h : GLs 0 = {[]} := by
    ext l
    rw [mem_GL, Finset.mem_singleton]
    constructor
    · rintro ⟨-, -, h⟩
      have := len_of_fits _ _ h
      exact List.eq_nil_of_length_eq_zero (by omega)
    · rintro rfl; simp [fitsB]
  unfold R
  rw [h, Finset.sum_singleton]
  simp [stat', stat_nil]

noncomputable def P (M : ℕ) : Polynomial ℚ := Polynomial.reflect (Dn M) (R M)

theorem reflect_sum (N : ℕ) (s : Finset ℕ) (f : ℕ → Polynomial ℚ) :
    Polynomial.reflect N (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.reflect N (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.reflect_add, ih]

theorem P_succ (M : ℕ) : P (M + 1) = Polynomial.X ^ M * P M + ∑ r ∈ Finset.range M,
    Polynomial.C (((M + 1).choose (r + 1) : ℕ) : ℚ) * Polynomial.X ^ r * (P (M - r) * P r) := by
  unfold P
  rw [R_succ, Polynomial.reflect_add, reflect_sum]
  congr 1
  · have e : Dn (M + 1) = Dn M + M := rfl
    rw [e, ← mul_one (R M), Polynomial.reflect_mul _ _ (R_natDegree M) (by simp : (1 : Polynomial ℚ).natDegree ≤ M)]
    rw [show (1 : Polynomial ℚ) = Polynomial.X ^ 0 by simp, Polynomial.reflect_monomial,
      Polynomial.revAt_le (by omega), Nat.sub_zero]
    ring
  · apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mem_range] at hr
    have e : Dn (M + 1) = ((r + 1) * (M - r) + r) + (Dn (M - r) + Dn r) := by
      have := Dn_add (r + 1) (M - r)
      rw [show r + 1 + (M - r) = M + 1 by omega] at this
      rw [this, Dn]; ring
    rw [e, Polynomial.reflect_mul _ _ ?_ ?_]
    · rw [Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le (by omega),
        Polynomial.reflect_mul _ _ (R_natDegree _) (R_natDegree _)]
      have e2 : (r + 1) * (M - r) + r - (r + 1) * (M - r) = r := by omega
      rw [e2]
    · exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · exact Polynomial.natDegree_mul_le.trans (add_le_add (R_natDegree _) (R_natDegree _))

theorem P_zero : P 0 = 1 := by
  simp [P, R_zero, Dn]


theorem c_eq (g : PowerSeries (Polynomial ℚ)) (h0 : PowerSeries.constantCoeff g = 1)
    (hd : PowerSeries.derivative (Polynomial ℚ) g = g ^ 2 * PowerSeries.rescale Polynomial.X g) :
    ∀ M, PowerSeries.coeff M g = Polynomial.C (((M.factorial : ℕ) : ℚ)⁻¹) * P M := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
    cases M with
    | zero =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, P_zero]; simp
    | succ M =>
      rw [crec g h0 hd (M + 1) (by omega), P_succ, Finset.sum_range_succ]
      have e0 : M + 1 - 1 - M = 0 := by omega
      rw [e0, ih M (by omega), ih 0 (by omega), P_zero, mul_add, Finset.mul_sum]
      conv_lhs => rw [add_comm]
      congr 1
      · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, mul_one]
        rw [Nat.factorial_succ]
        push_cast
        rw [mul_inv, map_mul]
        ring
      · apply Finset.sum_congr rfl
        intro r hr
        rw [Finset.mem_range] at hr
        have e1 : M + 1 - 1 - r = M - r := by omega
        rw [e1, ih r (by omega), ih (M - r) (by omega)]
        have hc : ((((r + 1 : ℕ) : ℚ))⁻¹ * ((r.factorial : ℕ) : ℚ)⁻¹ * (((M - r).factorial : ℕ) : ℚ)⁻¹) =
            ((((M + 1).factorial : ℕ) : ℚ))⁻¹ * (((M + 1).choose (r + 1) : ℕ) : ℚ) := by
          have h := Nat.choose_mul_factorial_mul_factorial (show r + 1 ≤ M + 1 by omega)
          rw [show M + 1 - (r + 1) = M - r by omega, Nat.factorial_succ r] at h
          rw [← h]
          push_cast
          have h1 : ((r.factorial : ℕ) : ℚ) ≠ 0 := by positivity
          have h2 : (((M - r).factorial : ℕ) : ℚ) ≠ 0 := by positivity
          have h3 : (((M + 1).choose (r + 1) : ℕ) : ℚ) ≠ 0 := by
            have := Nat.choose_pos (show r + 1 ≤ M + 1 by omega)
            positivity
          field_simp
        calc Polynomial.C (((r : ℚ) + 1))⁻¹ * Polynomial.X ^ r *
              (Polynomial.C (((r.factorial : ℕ) : ℚ))⁻¹ * P r) *
              (Polynomial.C ((((M - r).factorial : ℕ) : ℚ))⁻¹ * P (M - r))
            = Polynomial.C ((((r + 1 : ℕ) : ℚ))⁻¹ * ((r.factorial : ℕ) : ℚ)⁻¹ *
                (((M - r).factorial : ℕ) : ℚ)⁻¹) * (Polynomial.X ^ r * (P (M - r) * P r)) := by
              simp only [map_mul]; push_cast; ring
          _ = _ := by
              rw [hc, map_mul]; ring

theorem stat_le_sum : ∀ l : List ℕ, (∀ x ∈ l, 0 < x) → ∀ j (hj : j < l.length), l[j] + j ≤ l.sum
  | [], _ => by simp
  | a :: t, h => by
    intro j hj
    cases j with
    | zero => simp
    | succ j =>
      have ha := h a (by simp)
      have := stat_le_sum t (fun x hx => h x (by simp [hx])) j (by simpa using hj)
      simp only [List.getElem_cons_succ, List.sum_cons]
      omega

theorem coeff_R (M n : ℕ) : (R M).coeff n =
    ∑ l ∈ (GLs M).filter (fun l => l.sum = n), ((stat' l : ℕ) : ℚ) := by
  unfold R
  rw [Polynomial.finsetSum_coeff, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro l _
  rw [Polynomial.coeff_C_mul_X_pow]
  by_cases h : l.sum = n
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

theorem final : ∀ g : PowerSeries (Polynomial ℚ),
    PowerSeries.constantCoeff g = 1 →
    PowerSeries.derivative (Polynomial ℚ) g = g ^ 2 * PowerSeries.rescale Polynomial.X g →
    ∀ n : ℕ, 0 < n →
    (PowerSeries.coeff (n + 1) g).coeff ((n - 1) * n / 2) * (Nat.factorial (n + 1) : ℚ) =
      ∑ p : Nat.Partition n, (partitionStatistic n (p.parts.sort (· ≥ ·)) : ℚ) := by
  intro g h0 hd n hn
  rw [c_eq g h0 hd (n + 1), Polynomial.coeff_C_mul, P, Polynomial.coeff_reflect]
  have hD : (n - 1) * n / 2 = Dn n := by
    have := Dn_two n
    rw [mul_comm (n - 1) n, ← this]; omega
  have hD1 : Dn (n + 1) = Dn n + n := rfl
  rw [hD, Polynomial.revAt_le (by omega), hD1, Nat.add_sub_cancel_left]
  have hf : ((((n + 1).factorial : ℕ) : ℚ)) ≠ 0 := by positivity
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hf, one_mul, coeff_R]
  symm
  apply Finset.sum_bij (fun p _ => p.parts.sort (· ≥ ·))
  · intro p _
    rw [Finset.mem_filter, mem_GL]
    have hsum : (p.parts.sort (· ≥ ·)).sum = n := by
      rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
    have hpos : ∀ x ∈ p.parts.sort (· ≥ ·), 0 < x := by
      intro x hx; rw [Multiset.mem_sort] at hx; exact p.parts_pos hx
    refine ⟨⟨Multiset.pairwise_sort _ _, hpos, ?_⟩, hsum⟩
    rw [fitsB_iff]
    intro j hj
    have := stat_le_sum _ hpos j hj
    omega
  · intro p _ q _ he
    apply Nat.Partition.ext
    rw [← Multiset.sort_eq p.parts (· ≥ ·), ← Multiset.sort_eq q.parts (· ≥ ·)]
    exact congrArg _ he
  · intro l hl
    rw [Finset.mem_filter, mem_GL] at hl
    obtain ⟨⟨hp, hpos, -⟩, hs⟩ := hl
    refine ⟨⟨(l : Multiset ℕ), fun {i} hi => hpos i hi, by rw [Multiset.sum_coe, hs]⟩,
      Finset.mem_univ _, ?_⟩
    simp only [Multiset.coe_sort]
    exact List.mergeSort_eq_self _ hp
  · intro p _
    have hsum : (p.parts.sort (· ≥ ·)).sum = n := by
      rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
    simp only [stat', hsum]

end OMA.Aux163235

theorem OMA.solution : type_of% @OMA.S_mo_163235.main := OMA.Aux163235.final
