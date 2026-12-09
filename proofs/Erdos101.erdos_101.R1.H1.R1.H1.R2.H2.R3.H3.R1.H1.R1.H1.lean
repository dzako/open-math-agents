import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3_H3_R1_H1_R1
-- Credit: @Oceanswave

/-!
# Cherry lower bound from dense lines hitting a small heavy vertex set

Proves `Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R3.H3.R1.H1.R1.H1` by pure natural-number double
counting and Cauchy–Schwarz:

1. Take `N = 5 * s`. Let `E` be the set of ordered pairs `(x, y) ∈ Vhi ×ˢ V` with `x ≠ y` and
   `line[ℝ, x, y] ∈ Ghi`. Each line `L ∈ Ghi` contains a point `x ∈ Vhi` and at least two other
   points `y ∈ V`, so `2 * Ghi.card ≤ E.card`, giving `4 * n ^ 2 ≤ 3 * s * E.card`.
2. Double-counting cherries `(x₁, x₂, y)` across `Vhi.offDiag` and across `y ∈ V` gives
   `∑ p ∈ Vhi.offDiag, (Y p.1 p.2).card = ∑ y ∈ V, deg y * (deg y - 1)` where
   `∑ y ∈ V, deg y = E.card`.
3. By `Finset.sq_sum_le_card_mul_sum_sq`, `E.card ^ 2 ≤ n * (C + E.card)`, and since
   `5 * s ≤ n`, `68 * n ^ 3 ≤ 45 * s ^ 2 * C`. Since `4 * Vhi.offDiag.card ≤ n ^ 2`, averaging
   yields distinct `x₁, x₂ ∈ Vhi` with `6 * n ≤ s ^ 2 * (Y x₁ x₂).card`.
-/

open EuclideanGeometry
open scoped BigOperators

private lemma line_eq_of_mem_pair_b10 {p₁ p₂ x y : ℝ²} (hxy : x ≠ y)
    (hx : x ∈ line[ℝ, p₁, p₂]) (hy : y ∈ line[ℝ, p₁, p₂]) :
    line[ℝ, x, y] = line[ℝ, p₁, p₂] := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hx hy
  rcases hx with ⟨tx, rfl⟩
  rcases hy with ⟨ty, rfl⟩
  have htxy : tx ≠ ty := fun h => hxy (by rw [h])
  have hsub : ty - tx ≠ 0 := sub_ne_zero.mpr (Ne.symm htxy)
  apply le_antisymm
  · rw [affineSpan_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨tx, rfl⟩
    · rw [Set.mem_singleton_iff.mp hz]
      exact mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨ty, rfl⟩
  · rw [affineSpan_le]
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨-tx / (ty - tx), ?_⟩
      ext i
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hsub]
      ring
    · rw [Set.mem_singleton_iff.mp hz, SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(1 - tx) / (ty - tx), ?_⟩
      ext i
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hsub]
      ring

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R3_H3_R1_H1_R1.H1 := by
  classical
  intro s hs
  refine ⟨5 * s, fun n hn V Vhi hVn hVhiV h2Vhi Ghi hGhi hhit h3 hline => ?_⟩
  let E : Finset (ℝ² × ℝ²) := (Vhi ×ˢ V).filter (fun p => p.1 ≠ p.2 ∧ line[ℝ, p.1, p.2] ∈ Ghi)
  have hE_ge : 2 * Ghi.card ≤ E.card := by
    have hfib : E.card = ∑ L ∈ Ghi, (E.filter (fun p => line[ℝ, p.1, p.2] = L)).card :=
      Finset.card_eq_sum_card_fiberwise fun p hp => (Finset.mem_filter.mp hp).2.2
    rw [hfib]
    have heach : ∀ L ∈ Ghi, 2 ≤ (E.filter (fun p => line[ℝ, p.1, p.2] = L)).card := by
      intro L hL
      obtain ⟨x, hxVhi, hxL⟩ := hhit L hL
      obtain ⟨p₁, p₂, hLeq⟩ := hline L hL
      let S := (V.filter (fun p => p ∈ L)).erase x
      have hScard : 2 ≤ S.card := by
        have h3L := h3 L hL
        have hxS : x ∈ V.filter (fun p => p ∈ L) := Finset.mem_filter.mpr ⟨hVhiV hxVhi, hxL⟩
        have her := Finset.card_erase_of_mem hxS
        dsimp only [S]
        omega
      have hinj : (S.image (fun y => (x, y))).card = S.card :=
        Finset.card_image_of_injective S fun y₁ y₂ h => (Prod.mk.inj h).2
      have hsub : S.image (fun y => (x, y)) ⊆ E.filter (fun p => line[ℝ, p.1, p.2] = L) := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨y, hyS, rfl⟩
        have hyne : y ≠ x := (Finset.mem_erase.mp hyS).1
        have hyf := Finset.mem_filter.mp (Finset.mem_erase.mp hyS).2
        have hline_xy : line[ℝ, x, y] = L := by
          rw [hLeq] at hxL hyf ⊢
          exact line_eq_of_mem_pair_b10 (Ne.symm hyne) hxL hyf.2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxVhi, hyf.1⟩,
          Ne.symm hyne, hline_xy.symm ▸ hL⟩, hline_xy⟩
      calc 2 ≤ S.card := hScard
        _ = (S.image (fun y => (x, y))).card := hinj.symm
        _ ≤ (E.filter (fun p => line[ℝ, p.1, p.2] = L)).card := Finset.card_le_card hsub
    calc 2 * Ghi.card = ∑ _L ∈ Ghi, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ L ∈ Ghi, (E.filter (fun p => line[ℝ, p.1, p.2] = L)).card := Finset.sum_le_sum heach
  let deg : ℝ² → ℕ := fun y => (Vhi.filter (fun x => x ≠ y ∧ line[ℝ, x, y] ∈ Ghi)).card
  have hsum_deg : ∑ y ∈ V, deg y = E.card := by
    have hfib : E.card = ∑ y ∈ V, (E.filter (fun p => p.2 = y)).card :=
      Finset.card_eq_sum_card_fiberwise fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
    rw [hfib]
    refine Finset.sum_congr rfl fun y hyV => ?_
    have himg : E.filter (fun p => p.2 = y) =
        (Vhi.filter (fun x => x ≠ y ∧ line[ℝ, x, y] ∈ Ghi)).image (fun x => (x, y)) := by
      ext ⟨a, b⟩
      simp only [E, Finset.mem_filter, Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨ha, _⟩, hne, hL⟩, rfl⟩
        exact ⟨a, ⟨ha, hne, hL⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hne, hL⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨⟨⟨hx, hyV⟩, hne, hL⟩, rfl⟩
    rw [himg, Finset.card_image_of_injective _ fun x₁ x₂ h => (Prod.mk.inj h).1]
  let Y : ℝ² → ℝ² → Finset ℝ² := fun x₁ x₂ =>
    V.filter (fun y => y ≠ x₁ ∧ y ≠ x₂ ∧ line[ℝ, x₁, y] ∈ Ghi ∧ line[ℝ, x₂, y] ∈ Ghi)
  let C : ℕ := ∑ p ∈ Vhi.offDiag, (Y p.1 p.2).card
  have hC_eq : C = ∑ y ∈ V, deg y * (deg y - 1) := by
    let T : Finset ((ℝ² × ℝ²) × ℝ²) :=
      (Vhi.offDiag ×ˢ V).filter (fun t =>
        t.2 ≠ t.1.1 ∧ t.2 ≠ t.1.2 ∧ line[ℝ, t.1.1, t.2] ∈ Ghi ∧ line[ℝ, t.1.2, t.2] ∈ Ghi)
    have h1 : T.card = C := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Vhi.offDiag)
        (fun t ht => (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1)]
      refine Finset.sum_congr rfl fun p hp => ?_
      have himg : T.filter (fun t => t.1 = p) = (Y p.1 p.2).image (fun y => (p, y)) := by
        ext ⟨q, y⟩
        simp only [T, Y, Finset.mem_filter, Finset.mem_image, Finset.mem_product]
        constructor
        · rintro ⟨⟨⟨_, hy⟩, h1, h2, h3, h4⟩, rfl⟩
          exact ⟨y, ⟨hy, h1, h2, h3, h4⟩, rfl⟩
        · rintro ⟨z, ⟨hz, h1, h2, h3, h4⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨⟨⟨hp, hz⟩, h1, h2, h3, h4⟩, rfl⟩
      rw [himg, Finset.card_image_of_injective _ fun y₁ y₂ h => (Prod.mk.inj h).2]
    have h2 : T.card = ∑ y ∈ V, deg y * (deg y - 1) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := V)
        (fun t ht => (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2)]
      refine Finset.sum_congr rfl fun y hy => ?_
      let Ny := Vhi.filter (fun x => x ≠ y ∧ line[ℝ, x, y] ∈ Ghi)
      have himg : T.filter (fun t => t.2 = y) = Ny.offDiag.image (fun p => (p, y)) := by
        ext ⟨p, z⟩
        simp only [T, Ny, Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_offDiag]
        constructor
        · rintro ⟨⟨⟨⟨hp1, hp2, hne⟩, _⟩, hy1, hy2, hL1, hL2⟩, rfl⟩
          exact ⟨p, ⟨⟨hp1, Ne.symm hy1, hL1⟩, ⟨hp2, Ne.symm hy2, hL2⟩, hne⟩, rfl⟩
        · rintro ⟨q, ⟨⟨hq1, hne1, hL1⟩, ⟨hq2, hne2, hL2⟩, hne⟩, heq⟩
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          exact ⟨⟨⟨⟨hq1, hq2, hne⟩, hy⟩, Ne.symm hne1, Ne.symm hne2, hL1, hL2⟩, rfl⟩
      rw [himg, Finset.card_image_of_injective _ fun p₁ p₂ h => (Prod.mk.inj h).1,
        Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
    exact h1.symm.trans h2
  have hsum_sq : ∑ y ∈ V, deg y ^ 2 = C + E.card := by
    rw [hC_eq, ← hsum_deg, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    generalize deg y = d
    cases d with
    | zero => simp
    | succ d => simp [sq]; ring
  have hcs : E.card ^ 2 ≤ n * (C + E.card) := by
    have h1z : (∑ y ∈ V, (deg y : ℤ)) ^ 2 ≤ (V.card : ℤ) * ∑ y ∈ V, (deg y : ℤ) ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have h1 : (∑ y ∈ V, deg y) ^ 2 ≤ V.card * ∑ y ∈ V, deg y ^ 2 := by exact_mod_cast h1z
    rw [hsum_deg, hsum_sq] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hVn)
  have h4n2 : 4 * n ^ 2 ≤ 3 * s * E.card := by
    calc 4 * n ^ 2 = 2 * (2 * n ^ 2) := by ring
      _ ≤ 2 * (3 * s * Ghi.card) := Nat.mul_le_mul_left 2 hGhi
      _ = 3 * s * (2 * Ghi.card) := by ring
      _ ≤ 3 * s * E.card := Nat.mul_le_mul_left (3 * s) hE_ge
  have h68 : 68 * n ^ 3 ≤ 45 * s ^ 2 * C := by
    have hE_ge_n : n ≤ E.card := by
      have h3sn : 3 * s * n ≤ n ^ 2 := by nlinarith
      have hmul : (3 * s) * n ≤ (3 * s) * E.card := by
        calc (3 * s) * n = 3 * s * n := by ring
          _ ≤ 4 * n ^ 2 := by nlinarith
          _ ≤ 3 * s * E.card := h4n2
          _ = (3 * s) * E.card := by ring
      exact Nat.le_of_mul_le_mul_left hmul (by omega)
    have hprod1 : E.card * (E.card - n) ≤ n * C := by
      have hsub : E.card * (E.card - n) + n * E.card = E.card ^ 2 := by
        zify [hE_ge_n]
        ring
      have hcs' : E.card ^ 2 ≤ n * C + n * E.card := by
        simpa only [mul_add] using hcs
      omega
    have hprod2 : (3 * s * E.card) * (15 * s * (E.card - n)) ≤ 45 * s ^ 2 * n * C := by
      calc (3 * s * E.card) * (15 * s * (E.card - n))
          = 45 * s ^ 2 * (E.card * (E.card - n)) := by ring
        _ ≤ 45 * s ^ 2 * (n * C) := Nat.mul_le_mul_left (45 * s ^ 2) hprod1
        _ = 45 * s ^ 2 * n * C := by ring
    have h17 : 17 * n ^ 2 ≤ 15 * s * (E.card - n) := by
      have h1 : 15 * s * (E.card - n) + 15 * s * n = 15 * s * E.card := by
        zify [hE_ge_n]
        ring
      have h2 : 15 * s * n ≤ 3 * n ^ 2 := by nlinarith
      have h3 : 20 * n ^ 2 ≤ 15 * s * E.card := by nlinarith
      omega
    have h68n : 68 * n ^ 4 ≤ 45 * s ^ 2 * n * C := by
      calc 68 * n ^ 4 = (4 * n ^ 2) * (17 * n ^ 2) := by ring
        _ ≤ (3 * s * E.card) * (15 * s * (E.card - n)) := Nat.mul_le_mul h4n2 h17
        _ ≤ 45 * s ^ 2 * n * C := hprod2
    have hn_pos : 0 < n := by omega
    have h68' : n * (68 * n ^ 3) ≤ n * (45 * s ^ 2 * C) := by
      calc n * (68 * n ^ 3) = 68 * n ^ 4 := by ring
        _ ≤ 45 * s ^ 2 * n * C := h68n
        _ = n * (45 * s ^ 2 * C) := by ring
    exact Nat.le_of_mul_le_mul_left h68' hn_pos
  have hex : ∃ p ∈ Vhi.offDiag, 6 * n ≤ s ^ 2 * (Y p.1 p.2).card := by
    by_contra hnone
    have hall : ∀ p ∈ Vhi.offDiag, s ^ 2 * (Y p.1 p.2).card ≤ 6 * n := fun p hp => by
      have hlt : ¬ (6 * n ≤ s ^ 2 * (Y p.1 p.2).card) := fun h => hnone ⟨p, hp, h⟩
      omega
    have hsum_ub : s ^ 2 * C ≤ Vhi.offDiag.card * (6 * n) := by
      calc s ^ 2 * C = ∑ p ∈ Vhi.offDiag, s ^ 2 * (Y p.1 p.2).card := Finset.mul_sum _ _ _
        _ ≤ ∑ _p ∈ Vhi.offDiag, (6 * n) := Finset.sum_le_sum hall
        _ = Vhi.offDiag.card * (6 * n) := by rw [Finset.sum_const, smul_eq_mul]
    have hoff_le : 4 * Vhi.offDiag.card ≤ n ^ 2 := by
      have h1 : Vhi.offDiag.card ≤ Vhi.card * Vhi.card := by
        rw [Finset.offDiag_card]
        exact Nat.sub_le _ _
      have h2 : 2 * Vhi.card ≤ n := h2Vhi.trans hVn
      nlinarith
    have h4ub : 4 * (s ^ 2 * C) ≤ 6 * n ^ 3 := by
      calc 4 * (s ^ 2 * C) ≤ 4 * (Vhi.offDiag.card * (6 * n)) := Nat.mul_le_mul_left 4 hsum_ub
        _ = (4 * Vhi.offDiag.card) * (6 * n) := by ring
        _ ≤ n ^ 2 * (6 * n) := Nat.mul_le_mul_right (6 * n) hoff_le
        _ = 6 * n ^ 3 := by ring
    have hn_pos : 0 < n := by omega
    have hn3_pos : 0 < n ^ 3 := by positivity
    nlinarith
  obtain ⟨⟨x₁, x₂⟩, hp, hYcard⟩ := hex
  obtain ⟨hx₁, hx₂, hne⟩ := Finset.mem_offDiag.mp hp
  exact ⟨x₁, hx₁, x₂, hx₂, hne, Y x₁ x₂, Finset.filter_subset _ _, hYcard, fun y hy =>
    (Finset.mem_filter.mp hy).2⟩
