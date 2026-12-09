import OMAStatements.S_mo_106542

-- Problem: Popular elements in cross-intersecting families
-- Upstream: formal-conjectures statements/mo-106542.lean:0 (declaration OMA.S_mo_106542.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Refutation: rows and columns of an r-by-r grid, each padded by one of 2^r extra points.

open Finset OMA.S_mo_106542

namespace Mo106542Disproof

/-- Ground set: an `r × r` grid together with `2 ^ r` padding points. -/
abbrev GX (r : ℕ) : Type := (Fin r × Fin r) ⊕ Fin (2 ^ r)

/-- Index set: a grid line together with a padding point. -/
abbrev GI (r : ℕ) : Type := Fin r × Fin (2 ^ r)

/-- Row `ip.1` of the grid plus the padding point `ip.2`. -/
def rowSet (r : ℕ) (ip : GI r) : Finset (GX r) :=
  (({ip.1} : Finset (Fin r)) ×ˢ (univ : Finset (Fin r))).disjSum {ip.2}

/-- Column `ip.1` of the grid plus the padding point `ip.2`. -/
def colSet (r : ℕ) (ip : GI r) : Finset (GX r) :=
  ((univ : Finset (Fin r)) ×ˢ ({ip.1} : Finset (Fin r))).disjSum {ip.2}

lemma inl_mem_rowSet {r : ℕ} (ip : GI r) (a b : Fin r) :
    (Sum.inl (a, b) : GX r) ∈ rowSet r ip ↔ a = ip.1 := by
  simp [rowSet]
  exact eq_comm

lemma inr_mem_rowSet {r : ℕ} (ip : GI r) (q : Fin (2 ^ r)) :
    (Sum.inr q : GX r) ∈ rowSet r ip ↔ q = ip.2 := by
  simp [rowSet]

lemma inl_mem_colSet {r : ℕ} (ip : GI r) (a b : Fin r) :
    (Sum.inl (a, b) : GX r) ∈ colSet r ip ↔ b = ip.1 := by
  simp [colSet]
  exact eq_comm

lemma inr_mem_colSet {r : ℕ} (ip : GI r) (q : Fin (2 ^ r)) :
    (Sum.inr q : GX r) ∈ colSet r ip ↔ q = ip.2 := by
  simp [colSet]

lemma card_rowSet {r : ℕ} (ip : GI r) : (rowSet r ip).card = r + 1 := by
  simp [rowSet]

lemma card_colSet {r : ℕ} (ip : GI r) : (colSet r ip).card = r + 1 := by
  simp [colSet]

/-- A padding point, available because `2 ^ r` is positive. -/
def pad0 (r : ℕ) : Fin (2 ^ r) := ⟨0, Nat.two_pow_pos r⟩

/-- The padded grid as a cross instance of width `r + 2` on side length `r + 1`. -/
def grid (r : ℕ) : CrossInstance (GX (r + 1)) (GI (r + 1)) (GI (r + 1)) (r + 2) where
  rows := rowSet (r + 1)
  cols := colSet (r + 1)
  rowAntichain := by
    rintro ⟨i, p⟩ ⟨i', p'⟩ h
    have h1 := h ((inl_mem_rowSet (r := r + 1) (i, p) i 0).2 rfl)
    have h2 := h ((inr_mem_rowSet (r := r + 1) (i, p) p).2 rfl)
    rw [inl_mem_rowSet] at h1
    rw [inr_mem_rowSet] at h2
    exact Prod.ext h1 h2
  colAntichain := by
    rintro ⟨i, p⟩ ⟨i', p'⟩ h
    have h1 := h ((inl_mem_colSet (r := r + 1) (i, p) 0 i).2 rfl)
    have h2 := h ((inr_mem_colSet (r := r + 1) (i, p) p).2 rfl)
    rw [inl_mem_colSet] at h1
    rw [inr_mem_colSet] at h2
    exact Prod.ext h1 h2
  rowWidth := fun ip => by rw [card_rowSet]
  colWidth := fun ip => by rw [card_colSet]
  rowCover := by
    rintro (⟨a, b⟩ | q)
    · exact ⟨(a, pad0 (r + 1)), (inl_mem_rowSet _ a b).2 rfl⟩
    · exact ⟨(0, q), (inr_mem_rowSet _ q).2 rfl⟩
  colCover := by
    rintro (⟨a, b⟩ | q)
    · exact ⟨(b, pad0 (r + 1)), (inl_mem_colSet _ a b).2 rfl⟩
    · exact ⟨(0, q), (inr_mem_colSet _ q).2 rfl⟩
  cross := by
    rintro ⟨i, p⟩ ⟨j, q⟩
    exact ⟨Sum.inl (i, j), (inl_mem_rowSet _ i j).2 rfl, (inl_mem_colSet _ i j).2 rfl⟩

lemma count_rows_inl {r : ℕ} (a b : Fin r) :
    count (rowSet r) (Sum.inl (a, b) : GX r) ≤ 2 ^ r := by
  unfold count
  have hsub : (univ.filter fun ip : GI r => (Sum.inl (a, b) : GX r) ∈ rowSet r ip) ⊆
      ({a} : Finset (Fin r)) ×ˢ (univ : Finset (Fin (2 ^ r))) := by
    intro ip hip
    rw [mem_filter, inl_mem_rowSet] at hip
    simp [hip.2]
  calc _ ≤ (({a} : Finset (Fin r)) ×ˢ (univ : Finset (Fin (2 ^ r)))).card := card_le_card hsub
    _ = 2 ^ r := by simp

lemma count_cols_inl {r : ℕ} (a b : Fin r) :
    count (colSet r) (Sum.inl (a, b) : GX r) ≤ 2 ^ r := by
  unfold count
  have hsub : (univ.filter fun ip : GI r => (Sum.inl (a, b) : GX r) ∈ colSet r ip) ⊆
      ({b} : Finset (Fin r)) ×ˢ (univ : Finset (Fin (2 ^ r))) := by
    intro ip hip
    rw [mem_filter, inl_mem_colSet] at hip
    simp [hip.2]
  calc _ ≤ (({b} : Finset (Fin r)) ×ˢ (univ : Finset (Fin (2 ^ r)))).card := card_le_card hsub
    _ = 2 ^ r := by simp

lemma count_rows_inr {r : ℕ} (q : Fin (2 ^ r)) :
    count (rowSet r) (Sum.inr q : GX r) ≤ r := by
  unfold count
  have hsub : (univ.filter fun ip : GI r => (Sum.inr q : GX r) ∈ rowSet r ip) ⊆
      (univ : Finset (Fin r)) ×ˢ ({q} : Finset (Fin (2 ^ r))) := by
    intro ip hip
    rw [mem_filter, inr_mem_rowSet] at hip
    simp [hip.2]
  calc _ ≤ ((univ : Finset (Fin r)) ×ˢ ({q} : Finset (Fin (2 ^ r)))).card := card_le_card hsub
    _ = r := by simp

lemma count_cols_inr {r : ℕ} (q : Fin (2 ^ r)) :
    count (colSet r) (Sum.inr q : GX r) ≤ r := by
  unfold count
  have hsub : (univ.filter fun ip : GI r => (Sum.inr q : GX r) ∈ colSet r ip) ⊆
      (univ : Finset (Fin r)) ×ˢ ({q} : Finset (Fin (2 ^ r))) := by
    intro ip hip
    rw [mem_filter, inr_mem_colSet] at hip
    simp [hip.2]
  calc _ ≤ ((univ : Finset (Fin r)) ×ˢ ({q} : Finset (Fin (2 ^ r)))).card := card_le_card hsub
    _ = r := by simp

lemma card_GX (r : ℕ) : Fintype.card (GX r) = r * r + 2 ^ r := by
  simp [GX]

lemma card_GI (r : ℕ) : Fintype.card (GI r) = r * 2 ^ r := by
  simp [GI]

/-- Numeric core: no grid point is popular enough. -/
lemma grid_bound (r m c : ℕ) (hr : 1 ≤ r) (hc : c ≤ m) :
    ¬ 2 * (r * m) < (r + 1) * c := by
  have h1 : (r + 1) * c ≤ (r + 1) * m := Nat.mul_le_mul_left _ hc
  have h2 : (r + 1) * m ≤ 2 * r * m := Nat.mul_le_mul_right _ (by omega)
  have h3 : 2 * r * m = 2 * (r * m) := Nat.mul_assoc 2 r m
  omega

/-- Numeric core: no padding point is popular enough. -/
lemma pad_bound (r m c : ℕ) (hm : r + 1 ≤ m) (hc : c ≤ r) :
    ¬ 2 * (r * m) < (r + 1) * c := by
  have h1 : (r + 1) * c ≤ (r + 1) * r := Nat.mul_le_mul_left _ hc
  have h2 : (r + 1) * r ≤ m * r := Nat.mul_le_mul_right _ hm
  have h3 : m * r = r * m := Nat.mul_comm m r
  omega

end Mo106542Disproof

open Mo106542Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_106542.main) := by
  intro h
  obtain ⟨T, hT⟩ := h 2 2 2
  have hm : T + 1 + 1 ≤ 2 ^ (T + 1) := Nat.lt_two_pow_self
  have hm2 : 2 ≤ 2 ^ (T + 1) := by omega
  have hK : 2 ^ (T + 2) ≤ Fintype.card (GX (T + 1)) ^ 2 := by
    rw [card_GX, pow_succ]
    nlinarith [Nat.zero_le ((T + 1) * (T + 1))]
  have hD : Fintype.card (GI (T + 1)) + Fintype.card (GI (T + 1)) ≤
      Fintype.card (GX (T + 1)) ^ 2 := by
    rw [card_GX, card_GI]
    have h1 : 1 ≤ T + 1 := by omega
    nlinarith [Nat.zero_le ((T + 1) * (T + 1)), Nat.zero_le (2 ^ (T + 1)),
      Nat.mul_le_mul_right (2 ^ (T + 1)) (Nat.mul_le_mul_left (T + 1) h1)]
  obtain ⟨x, hx⟩ := hT (T + 2) (by omega) (GX (T + 1)) (GI (T + 1)) (GI (T + 1)) hK hD (grid T)
  rw [card_GI] at hx
  have hrows : (grid T).rows = rowSet (T + 1) := rfl
  have hcols : (grid T).cols = colSet (T + 1) := rfl
  rw [hrows, hcols] at hx
  rcases x with ⟨a, b⟩ | q
  · rcases hx with hx | hx
    · exact grid_bound (T + 1) _ _ (by omega) (count_rows_inl a b) hx
    · exact grid_bound (T + 1) _ _ (by omega) (count_cols_inl a b) hx
  · rcases hx with hx | hx
    · exact pad_bound (T + 1) _ _ hm (count_rows_inr q) hx
    · exact pad_bound (T + 1) _ _ hm (count_cols_inr q) hx
