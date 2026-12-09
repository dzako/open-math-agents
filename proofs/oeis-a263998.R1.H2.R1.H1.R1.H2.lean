import OMAReductions.R_oeis_a263998_R1_H2_R1_H1_R1

/-! Sign-orbit bijection and coordinate-axis counts for `x^2 + 2y^2 = r`. -/

open Finset

private lemma nat_sq_eq {k m : ℕ} (h : k ^ 2 = m) : m.sqrt ^ 2 = m ∧ k = m.sqrt := by
  have h1 : m.sqrt ^ 2 ≤ k ^ 2 := by rw [h, sq]; exact Nat.sqrt_le m
  have h2 : k ^ 2 < (m.sqrt + 1) ^ 2 := by
    rw [h, sq, ← Nat.succ_eq_add_one]
    exact Nat.lt_succ_sqrt m
  have hkm : k = m.sqrt := by
    rcases lt_trichotomy k m.sqrt with hlt | heq | hgt
    · have := Nat.pow_le_pow_left (Nat.succ_le_of_lt hlt) 2
      nlinarith
    · exact heq
    · have := Nat.pow_le_pow_left (Nat.succ_le_of_lt hgt) 2
      rw [Nat.succ_eq_add_one] at this
      omega
  exact ⟨hkm ▸ h, hkm⟩

private lemma sol_bounds {n r : ℕ} (hrn : r ≤ n) {x y : ℤ}
    (heq : x ^ 2 + 2 * y ^ 2 = (r : ℤ)) :
    x ∈ Icc (-(r : ℤ)) (r : ℤ) ∧ y ∈ Icc (-(r : ℤ)) (r : ℤ) ∧
    x.natAbs < n.sqrt + 1 ∧ y.natAbs < n.sqrt + 1 := by
  have hx2 : x.natAbs ^ 2 ≤ r := by
    exact_mod_cast (by rw [Int.natAbs_sq]; nlinarith [sq_nonneg y] : (x.natAbs : ℤ) ^ 2 ≤ r)
  have hy2 : y.natAbs ^ 2 ≤ r := by
    exact_mod_cast (by rw [Int.natAbs_sq]; nlinarith [sq_nonneg x] : (y.natAbs : ℤ) ^ 2 ≤ r)
  have hx_le : x.natAbs ≤ r := (Nat.le_self_pow (by decide) x.natAbs).trans hx2
  have hy_le : y.natAbs ≤ r := (Nat.le_self_pow (by decide) y.natAbs).trans hy2
  have hns : n < (n.sqrt + 1) ^ 2 := by
    rw [sq, ← Nat.succ_eq_add_one]
    exact Nat.lt_succ_sqrt n
  have hxn : x.natAbs < n.sqrt + 1 := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    omega
  have hyn : y.natAbs < n.sqrt + 1 := by
    by_contra! hle
    have := Nat.pow_le_pow_left hle 2
    omega
  have hxI : -(r : ℤ) ≤ x ∧ x ≤ (r : ℤ) := by
    have hxr : (x.natAbs : ℤ) ≤ r := by exact_mod_cast hx_le
    rcases Int.natAbs_eq x with h | h <;> omega
  have hyI : -(r : ℤ) ≤ y ∧ y ≤ (r : ℤ) := by
    have hyr : (y.natAbs : ℤ) ≤ r := by exact_mod_cast hy_le
    rcases Int.natAbs_eq y with h | h <;> omega
  exact ⟨mem_Icc.mpr hxI, mem_Icc.mpr hyI, hxn, hyn⟩

private lemma quad_card {n r : ℕ} (hrn : r ≤ n) (sx sy : ℤ)
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) :
    let A : Finset (ℤ × ℤ) := (Icc (-(r : ℤ)) (r : ℤ) ×ˢ Icc (-(r : ℤ)) (r : ℤ)).filter
      (fun xy => xy.1 ^ 2 + 2 * xy.2 ^ 2 = (r : ℤ))
    let B0 : Finset (ℕ × ℕ) := ((range (n.sqrt + 1) ×ˢ range (n.sqrt + 1)).filter
      (fun xy => (xy.1 : ℤ) ^ 2 + 2 * (xy.2 : ℤ) ^ 2 = (r : ℤ))).filter
      (fun xy => 0 < xy.1 ∧ 0 < xy.2)
    B0.card = (A.filter (fun xy => 0 < sx * xy.1 ∧ 0 < sy * xy.2)).card := by
  intro A B0
  have hsx2 : sx ^ 2 = 1 := by rcases hsx with rfl | rfl <;> norm_num
  have hsy2 : sy ^ 2 = 1 := by rcases hsy with rfl | rfl <;> norm_num
  refine card_bij (fun ab _ => (sx * ab.1, sy * ab.2)) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hab
    simp only [B0, mem_filter, mem_product, mem_range] at hab
    rcases hab with ⟨⟨_, heq⟩, ha0, hb0⟩
    have heq' : (sx * a) ^ 2 + 2 * (sy * b) ^ 2 = (r : ℤ) := by
      calc (sx * a) ^ 2 + 2 * (sy * b) ^ 2 = sx ^ 2 * a ^ 2 + 2 * sy ^ 2 * b ^ 2 := by ring
        _ = (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 := by rw [hsx2, hsy2]; ring
        _ = (r : ℤ) := heq
    obtain ⟨hxI, hyI, _, _⟩ := sol_bounds hrn heq'
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hxI, hyI⟩, heq'⟩,
      by rcases hsx with rfl | rfl <;> omega, by rcases hsy with rfl | rfl <;> omega⟩
  · rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
    simp only [Prod.mk.injEq] at h
    rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;> exact Prod.ext (by omega) (by omega)
  · rintro ⟨x, y⟩ hxy
    simp only [A, mem_filter, mem_product, mem_Icc] at hxy
    rcases hxy with ⟨⟨_, heq⟩, hxs, hys⟩
    obtain ⟨_, _, hxn, hyn⟩ := sol_bounds hrn heq
    have hax : (x.natAbs : ℤ) = sx * x := by
      rcases hsx with rfl | rfl <;> rcases Int.natAbs_eq x with h | h <;> omega
    have hay : (y.natAbs : ℤ) = sy * y := by
      rcases hsy with rfl | rfl <;> rcases Int.natAbs_eq y with h | h <;> omega
    have heq' : (x.natAbs : ℤ) ^ 2 + 2 * (y.natAbs : ℤ) ^ 2 = (r : ℤ) := by
      rw [Int.natAbs_sq, Int.natAbs_sq]; exact heq
    refine ⟨(x.natAbs, y.natAbs), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hxn, mem_range.mpr hyn⟩,
      heq'⟩, by omega, by omega⟩,
      Prod.ext (by rcases hsx with rfl | rfl <;> omega) (by rcases hsy with rfl | rfl <;> omega)⟩

theorem OMA.solution : OMA.R_oeis_a263998_R1_H2_R1_H1_R1.H2 := by
  intro n r hrn hr0
  let A : Finset (ℤ × ℤ) := (Icc (-(r : ℤ)) (r : ℤ) ×ˢ Icc (-(r : ℤ)) (r : ℤ)).filter
    (fun xy => xy.1 ^ 2 + 2 * xy.2 ^ 2 = (r : ℤ))
  let B : Finset (ℕ × ℕ) := (range (n.sqrt + 1) ×ˢ range (n.sqrt + 1)).filter
    (fun xy => (xy.1 : ℤ) ^ 2 + 2 * (xy.2 : ℤ) ^ 2 = (r : ℤ))
  let B0 := B.filter (fun xy => 0 < xy.1 ∧ 0 < xy.2)
  let Bx := B.filter (fun xy => xy.2 = 0)
  let By := B.filter (fun xy => xy.1 = 0)
  let A0 := A.filter (fun xy => xy.1 ≠ 0 ∧ xy.2 ≠ 0)
  let Ax := A.filter (fun xy => xy.2 = 0)
  let Ay := A.filter (fun xy => xy.1 = 0)
  have hB_split : B.card = B0.card + Bx.card + By.card := by
    have s1 := card_filter_add_card_filter_not (s := B) (fun xy => xy.1 = 0)
    have s2 := card_filter_add_card_filter_not (s := B.filter (fun xy => xy.1 ≠ 0)) (fun xy => xy.2 = 0)
    have hBx : (B.filter (fun xy => xy.1 ≠ 0)).filter (fun xy => xy.2 = 0) = Bx := by
      ext ⟨a, b⟩
      simp only [Bx, B, mem_filter]
      refine ⟨fun ⟨⟨h, _⟩, hb⟩ => ⟨h, hb⟩, fun ⟨h, hb⟩ => ⟨⟨h, fun ha => ?_⟩, hb⟩⟩
      have heq := h.2
      rw [ha, hb] at heq
      norm_num at heq
      omega
    have hB0 : (B.filter (fun xy => xy.1 ≠ 0)).filter (fun xy => xy.2 ≠ 0) = B0 := by
      ext ⟨a, b⟩
      simp only [B0, mem_filter, and_assoc]
      exact and_congr_right fun _ => by omega
    rw [← s1, ← s2, hBx, hB0]; ring
  have hA_split : A.card = A0.card + Ax.card + Ay.card := by
    have s1 := card_filter_add_card_filter_not (s := A) (fun xy => xy.1 = 0)
    have s2 := card_filter_add_card_filter_not (s := A.filter (fun xy => xy.1 ≠ 0)) (fun xy => xy.2 = 0)
    have hAx : (A.filter (fun xy => xy.1 ≠ 0)).filter (fun xy => xy.2 = 0) = Ax := by
      ext ⟨x, y⟩
      simp only [Ax, A, mem_filter]
      refine ⟨fun ⟨⟨h, _⟩, hy⟩ => ⟨h, hy⟩, fun ⟨h, hy⟩ => ⟨⟨h, fun hx => ?_⟩, hy⟩⟩
      have heq := h.2
      rw [hx, hy] at heq
      norm_num at heq
      omega
    have hA0 : (A.filter (fun xy => xy.1 ≠ 0)).filter (fun xy => xy.2 ≠ 0) = A0 := by
      ext ⟨x, y⟩
      simp only [A0, mem_filter, and_assoc]
    rw [← s1, ← s2, hAx, hA0]; ring
  have hA0_quad : A0.card = 4 * B0.card := by
    have sx := card_filter_add_card_filter_not (s := A0) (fun xy => 0 < xy.1)
    have sy1 := card_filter_add_card_filter_not (s := A0.filter (fun xy => 0 < xy.1)) (fun xy => 0 < xy.2)
    have sy2 := card_filter_add_card_filter_not (s := A0.filter (fun xy => ¬ 0 < xy.1)) (fun xy => 0 < xy.2)
    have hq1 : (A0.filter (fun xy => 0 < xy.1)).filter (fun xy => 0 < xy.2) =
        A.filter (fun xy => 0 < (1 : ℤ) * xy.1 ∧ 0 < (1 : ℤ) * xy.2) := by
      ext ⟨x, y⟩; simp only [A0, mem_filter, and_assoc]; exact and_congr_right fun _ => by omega
    have hq2 : (A0.filter (fun xy => 0 < xy.1)).filter (fun xy => ¬ 0 < xy.2) =
        A.filter (fun xy => 0 < (1 : ℤ) * xy.1 ∧ 0 < (-1 : ℤ) * xy.2) := by
      ext ⟨x, y⟩; simp only [A0, mem_filter, and_assoc]; exact and_congr_right fun _ => by omega
    have hq3 : (A0.filter (fun xy => ¬ 0 < xy.1)).filter (fun xy => 0 < xy.2) =
        A.filter (fun xy => 0 < (-1 : ℤ) * xy.1 ∧ 0 < (1 : ℤ) * xy.2) := by
      ext ⟨x, y⟩; simp only [A0, mem_filter, and_assoc]; exact and_congr_right fun _ => by omega
    have hq4 : (A0.filter (fun xy => ¬ 0 < xy.1)).filter (fun xy => ¬ 0 < xy.2) =
        A.filter (fun xy => 0 < (-1 : ℤ) * xy.1 ∧ 0 < (-1 : ℤ) * xy.2) := by
      ext ⟨x, y⟩; simp only [A0, mem_filter, and_assoc]; exact and_congr_right fun _ => by omega
    have c1 := quad_card hrn 1 1 (Or.inl rfl) (Or.inl rfl)
    have c2 := quad_card hrn 1 (-1) (Or.inl rfl) (Or.inr rfl)
    have c3 := quad_card hrn (-1) 1 (Or.inr rfl) (Or.inl rfl)
    have c4 := quad_card hrn (-1) (-1) (Or.inr rfl) (Or.inr rfl)
    dsimp only at c1 c2 c3 c4
    rw [← sx, ← sy1, ← sy2, hq1, hq2, hq3, hq4, ← c1, ← c2, ← c3, ← c4]; ring
  have hBx_card : Bx.card = if r.sqrt ^ 2 = r then 1 else 0 := by
    by_cases hsq : r.sqrt ^ 2 = r
    · rw [if_pos hsq]
      have hset : Bx = {(r.sqrt, 0)} := by
        ext ⟨a, b⟩
        simp only [Bx, B, mem_filter, mem_product, mem_range, mem_singleton, Prod.mk.injEq]
        refine ⟨fun ⟨⟨_, heq⟩, hb⟩ => ?_, ?_⟩
        · rw [hb] at heq
          have ha : a ^ 2 = r := by exact_mod_cast (by simpa using heq : (a : ℤ) ^ 2 = (r : ℤ))
          exact ⟨(nat_sq_eq ha).2, hb⟩
        · rintro ⟨rfl, rfl⟩
          have hsq' : (r.sqrt : ℤ) ^ 2 + 2 * ((0 : ℕ) : ℤ) ^ 2 = (r : ℤ) := by
            exact_mod_cast (by simpa using hsq)
          have hlt := (sol_bounds hrn hsq').2.2.1
          rw [Int.natAbs_natCast] at hlt
          exact ⟨⟨⟨hlt, Nat.succ_pos _⟩, hsq'⟩, rfl⟩
      rw [hset, card_singleton]
    · rw [if_neg hsq, card_eq_zero, eq_empty_iff_forall_notMem]
      rintro ⟨a, b⟩ hab
      simp only [Bx, B, mem_filter] at hab
      have heq := hab.1.2
      rw [hab.2] at heq
      have ha : a ^ 2 = r := by exact_mod_cast (by simpa using heq : (a : ℤ) ^ 2 = (r : ℤ))
      exact hsq (nat_sq_eq ha).1
  have hAx_card : Ax.card = 2 * (if r.sqrt ^ 2 = r then 1 else 0) := by
    by_cases hsq : r.sqrt ^ 2 = r
    · rw [if_pos hsq]
      have hne : (r.sqrt : ℤ) ≠ -(r.sqrt : ℤ) := by
        intro h
        have hz : r.sqrt = 0 := by omega
        rw [hz] at hsq
        norm_num at hsq
        omega
      have hset : Ax = {((r.sqrt : ℤ), 0), (-(r.sqrt : ℤ), 0)} := by
        ext ⟨x, y⟩
        simp only [Ax, A, mem_filter, mem_product, mem_Icc, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, heq⟩, rfl⟩
          have ha : x.natAbs ^ 2 = r := by
            have : (x.natAbs : ℤ) ^ 2 = (r : ℤ) := by rw [Int.natAbs_sq]; simpa using heq
            exact_mod_cast this
          have hxa := (nat_sq_eq ha).2
          rcases Int.natAbs_eq x with hx | hx <;> [left; right] <;> exact ⟨by omega, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · have heq' : (r.sqrt : ℤ) ^ 2 + 2 * 0 ^ 2 = (r : ℤ) := by exact_mod_cast (by simpa using hsq)
            obtain ⟨hxI, hyI, _, _⟩ := sol_bounds hrn heq'
            exact ⟨⟨⟨mem_Icc.mp hxI, mem_Icc.mp hyI⟩, heq'⟩, rfl⟩
          · have heq' : (-(r.sqrt : ℤ)) ^ 2 + 2 * 0 ^ 2 = (r : ℤ) := by
              rw [neg_sq]
              exact_mod_cast (by simpa using hsq)
            obtain ⟨hxI, hyI, _, _⟩ := sol_bounds hrn heq'
            exact ⟨⟨⟨mem_Icc.mp hxI, mem_Icc.mp hyI⟩, heq'⟩, rfl⟩
      rw [hset, card_pair (fun h => hne (Prod.mk.inj h).1)]
    · rw [if_neg hsq, mul_zero, card_eq_zero, eq_empty_iff_forall_notMem]
      rintro ⟨x, y⟩ hxy
      simp only [Ax, A, mem_filter] at hxy
      have heq := hxy.1.2
      rw [hxy.2] at heq
      have ha : x.natAbs ^ 2 = r := by
        have : (x.natAbs : ℤ) ^ 2 = (r : ℤ) := by rw [Int.natAbs_sq]; simpa using heq
        exact_mod_cast this
      exact hsq (nat_sq_eq ha).1
  have hBy_card : By.card = if 2 * (r / 2).sqrt ^ 2 = r then 1 else 0 := by
    by_cases hsq : 2 * (r / 2).sqrt ^ 2 = r
    · rw [if_pos hsq]
      have hset : By = {(0, (r / 2).sqrt)} := by
        ext ⟨a, b⟩
        simp only [By, B, mem_filter, mem_product, mem_range, mem_singleton, Prod.mk.injEq]
        refine ⟨fun ⟨⟨_, heq⟩, ha⟩ => ?_, ?_⟩
        · rw [ha] at heq
          have hb : 2 * b ^ 2 = r := by
            exact_mod_cast (by simpa using heq : 2 * (b : ℤ) ^ 2 = (r : ℤ))
          exact ⟨ha, (nat_sq_eq (by omega : b ^ 2 = r / 2)).2⟩
        · rintro ⟨rfl, rfl⟩
          have heq' : ((0 : ℕ) : ℤ) ^ 2 + 2 * ((r / 2).sqrt : ℤ) ^ 2 = (r : ℤ) := by
            exact_mod_cast (by simpa using hsq)
          have hlt := (sol_bounds hrn heq').2.2.2
          rw [Int.natAbs_natCast] at hlt
          exact ⟨⟨⟨Nat.succ_pos _, hlt⟩, heq'⟩, rfl⟩
      rw [hset, card_singleton]
    · rw [if_neg hsq, card_eq_zero, eq_empty_iff_forall_notMem]
      rintro ⟨a, b⟩ hab
      simp only [By, B, mem_filter] at hab
      have heq := hab.1.2
      rw [hab.2] at heq
      have hb : 2 * b ^ 2 = r := by
        exact_mod_cast (by simpa using heq : 2 * (b : ℤ) ^ 2 = (r : ℤ))
      have := (nat_sq_eq (by omega : b ^ 2 = r / 2)).1
      omega
  have hAy_card : Ay.card = 2 * (if 2 * (r / 2).sqrt ^ 2 = r then 1 else 0) := by
    by_cases hsq : 2 * (r / 2).sqrt ^ 2 = r
    · rw [if_pos hsq]
      have hne : ((r / 2).sqrt : ℤ) ≠ -((r / 2).sqrt : ℤ) := by
        intro h
        have hz : (r / 2).sqrt = 0 := by omega
        rw [hz] at hsq
        norm_num at hsq
        omega
      have hset : Ay = {(0, ((r / 2).sqrt : ℤ)), (0, -((r / 2).sqrt : ℤ))} := by
        ext ⟨x, y⟩
        simp only [Ay, A, mem_filter, mem_product, mem_Icc, mem_insert, mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨_, heq⟩, rfl⟩
          have hb : 2 * y.natAbs ^ 2 = r := by
            have : 2 * (y.natAbs : ℤ) ^ 2 = (r : ℤ) := by rw [Int.natAbs_sq]; simpa using heq
            exact_mod_cast this
          have hyb := (nat_sq_eq (by omega : y.natAbs ^ 2 = r / 2)).2
          rcases Int.natAbs_eq y with hy | hy <;> [left; right] <;> exact ⟨rfl, by omega⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · have heq' : (0 : ℤ) ^ 2 + 2 * ((r / 2).sqrt : ℤ) ^ 2 = (r : ℤ) := by
              exact_mod_cast (by simpa using hsq)
            obtain ⟨hxI, hyI, _, _⟩ := sol_bounds hrn heq'
            exact ⟨⟨⟨mem_Icc.mp hxI, mem_Icc.mp hyI⟩, heq'⟩, rfl⟩
          · have heq' : (0 : ℤ) ^ 2 + 2 * (-((r / 2).sqrt : ℤ)) ^ 2 = (r : ℤ) := by
              rw [neg_sq]
              exact_mod_cast (by simpa using hsq)
            obtain ⟨hxI, hyI, _, _⟩ := sol_bounds hrn heq'
            exact ⟨⟨⟨mem_Icc.mp hxI, mem_Icc.mp hyI⟩, heq'⟩, rfl⟩
      rw [hset, card_pair (fun h => hne (Prod.mk.inj h).2)]
    · rw [if_neg hsq, mul_zero, card_eq_zero, eq_empty_iff_forall_notMem]
      rintro ⟨x, y⟩ hxy
      simp only [Ay, A, mem_filter] at hxy
      have heq := hxy.1.2
      rw [hxy.2] at heq
      have hb : 2 * y.natAbs ^ 2 = r := by
        have : 2 * (y.natAbs : ℤ) ^ 2 = (r : ℤ) := by rw [Int.natAbs_sq]; simpa using heq
        exact_mod_cast this
      have := (nat_sq_eq (by omega : y.natAbs ^ 2 = r / 2)).1
      omega
  dsimp only [A, B] at hA_split hB_split hA0_quad hAx_card hAy_card hBx_card hBy_card
  split_ifs at hAx_card hBx_card hAy_card hBy_card ⊢ <;> omega
