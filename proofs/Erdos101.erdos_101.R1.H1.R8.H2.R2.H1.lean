import OMAReductions.R_Erdos101_erdos_101_R1_H1_R8_H2_R2
-- Credit: @Oceanswave

/-!
# Localizing a quadratic family of marked four-point lines in four ordered vertical strips

Proves `Erdos101.erdos_101.R1.H1.R8.H2.R2.H1` by rank-based vertical block partitioning and
pigeonhole:

1. Given `δ > 0`, set `K = ⌈5 / δ⌉₊ + 4`, `ε = δ / (8 * K ^ 4)`, and `N = 8 * K`.
2. Rank every point `p ∈ S` by `r p = (S.filter (fun q => q 0 < p 0)).card` and assign block
   `blk p = r p / s < K` where `s = S.card / K + 1`. Strictly increasing block indices force
   strictly increasing `x`-coordinates, and `NonCollinearFor 5 S` caps each vertical fiber at
   size `4`, so every block `Block k` has size at most `s + 3`.
3. Every line of `A` having two points of `S` in a common block is determined by that pair, so
   at most `∑ k < K, (Block k).card ^ 2 ≤ K * (s + 3) ^ 2 ≤ (δ / 2) * S.card ^ 2` lines of `A`
   are discarded.
4. Each surviving line `L ∈ A_good` meets four strictly ordered blocks `idx : Fin 4 → Fin K`,
   with its marked point in `T` lying in block `idx j`. Pigeonholing over `(Fin 4 → Fin K) × Fin 4`
   yields a subfamily `A_star` of size at least `ε * S.card ^ 2`. Setting `B j = Block (idx j) ∩ T`
   and `B i = Block (idx i)` (`i ≠ j`), each `L ∈ A_star` is nonvertical and uniquely determined
   by its slope-intercept pair `(m, b)`, giving `E` with `E.card = A_star.card`.
-/

open EuclideanGeometry
open OMA.R_Erdos101_erdos_101_R1 (four_points line_through)
open scoped BigOperators

private lemma vertical_fiber_le_four {S : Finset ℝ²} (h5 : NonCollinearFor 5 (S : Set ℝ²))
    (x₀ : ℝ) : (S.filter (fun p => p 0 = x₀)).card ≤ 4 := by
  classical
  by_contra hgt
  have h5le : 5 ≤ (S.filter (fun p => p 0 = x₀)).card := by omega
  obtain ⟨F, hFsub, hFcard⟩ := Finset.exists_subset_card_eq h5le
  have hFS : (F : Set ℝ²) ⊆ (S : Set ℝ²) := fun p hp =>
    Finset.mem_coe.mpr (Finset.mem_filter.mp (hFsub (Finset.mem_coe.mp hp))).1
  have hFncard : (F : Set ℝ²).ncard = 5 := by
    rw [Set.ncard_coe_finset]
    exact hFcard
  have hcol : Collinear ℝ (F : Set ℝ²) := by
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    let p₀ : ℝ² := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then x₀ else 0)
    let v : ℝ² := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (0 : ℝ) else 1)
    refine ⟨p₀, v, fun p hp => ⟨p 1, ?_⟩⟩
    have hp0 : p 0 = x₀ := (Finset.mem_filter.mp (hFsub (Finset.mem_coe.mp hp))).2
    ext i
    fin_cases i
    · simp [p₀, v, hp0]
    · simp [p₀, v]
  exact h5 (F : Set ℝ²) hFS F.finite_toSet hFncard hcol

private lemma line_iff_slope_intercept {p₀ p₁ : ℝ²} (hdx : p₁ 0 - p₀ 0 ≠ 0) :
    let m : ℝ := (p₁ 1 - p₀ 1) / (p₁ 0 - p₀ 0)
    let b : ℝ := p₀ 1 - m * p₀ 0
    ∀ q : ℝ², q ∈ line[ℝ, p₀, p₁] ↔ q 1 = m * q 0 + b := by
  intro m b q
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, m, b]
    field_simp [hdx]
    ring
  · intro hq1
    refine ⟨(q 0 - p₀ 0) / (p₁ 0 - p₀ 0), ?_⟩
    ext i
    fin_cases i
    · change (AffineMap.lineMap p₀ p₁ ((q 0 - p₀ 0) / (p₁ 0 - p₀ 0))) 0 = q 0
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hdx]
      ring
    · change (AffineMap.lineMap p₀ p₁ ((q 0 - p₀ 0) / (p₁ 0 - p₀ 0))) 1 = q 1
      simp only [AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [hq1]
      dsimp only [m, b]
      field_simp [hdx]
      ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R8_H2_R2.H1 := by
  classical
  intro δ hδ
  let K : ℕ := Nat.ceil (5 / δ) + 4
  have hKpos_nat : 0 < K := Nat.lt_of_lt_of_le (by decide : 0 < 4) (Nat.le_add_left 4 _)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos_nat
  have hKδ : 5 ≤ δ * (K : ℝ) := by
    have h1 : 5 / δ ≤ (K : ℝ) :=
      (Nat.le_ceil (5 / δ)).trans (by exact_mod_cast Nat.le_add_right (Nat.ceil (5 / δ)) 4)
    have h2 : 5 ≤ (K : ℝ) * δ := (div_le_iff₀ hδ).mp h1
    rwa [mul_comm] at h2
  let ε : ℝ := δ / (8 * (K : ℝ) ^ 4)
  have hε : 0 < ε := div_pos hδ (mul_pos (by norm_num) (pow_pos hKpos 4))
  refine ⟨ε, hε, 8 * K, ?_⟩
  intro S T A hSN hTS h5 hAdense hA
  have hSpos_nat : 0 < S.card := by omega
  have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hSpos_nat
  let s : ℕ := S.card / K + 1
  have hspos : 0 < s := Nat.succ_pos _
  let r : ℝ² → ℕ := fun p => (S.filter (fun q => q 0 < p 0)).card
  let blk : ℝ² → ℕ := fun p => r p / s
  have hr_lt : ∀ p ∈ S, r p < S.card := by
    intro p hp
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ S)).mpr ?_)
    exact ⟨p, hp, by simp⟩
  have hblk_lt : ∀ p ∈ S, blk p < K := by
    intro p hp
    dsimp only [blk]
    rw [Nat.div_lt_iff_lt_mul hspos]
    have hS_lt : S.card < s * K :=
      (Nat.div_lt_iff_lt_mul hKpos_nat).mp (Nat.lt_succ_self (S.card / K))
    rw [mul_comm K s]
    exact lt_trans (hr_lt p hp) hS_lt
  have hx_of_blk_lt : ∀ p ∈ S, ∀ q ∈ S, blk p < blk q → p 0 < q 0 := by
    intro p _ q _ hlt
    by_contra hnot
    have hle : q 0 ≤ p 0 := le_of_not_gt hnot
    have hr_le : r q ≤ r p := by
      refine Finset.card_le_card fun z hz => ?_
      obtain ⟨hzS, hzq⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨hzS, lt_of_lt_of_le hzq hle⟩
    have hb_le : blk q ≤ blk p := Nat.div_le_div_right hr_le
    omega
  let Block : ℕ → Finset ℝ² := fun k => S.filter (fun p => blk p = k)
  have hBlock_card : ∀ k : ℕ, (Block k).card ≤ s + 3 := by
    intro k
    by_cases hne : (Block k).Nonempty
    · obtain ⟨pmax, hpmax_mem, hpmax⟩ := Finset.exists_max_image (Block k) (fun p => p 0) hne
      obtain ⟨pmin, hpmin_mem, hpmin⟩ := Finset.exists_min_image (Block k) (fun p => p 0) hne
      have hsub_union : Block k ⊆
          ((S.filter (fun q => q 0 < pmax 0)) \ (S.filter (fun q => q 0 < pmin 0))) ∪
            (S.filter (fun q => q 0 = pmax 0)) := by
        intro q hq
        have hqS : q ∈ S := (Finset.mem_filter.mp hq).1
        have hle_max : q 0 ≤ pmax 0 := hpmax q hq
        have hge_min : pmin 0 ≤ q 0 := hpmin q hq
        rcases lt_or_eq_of_le hle_max with hlt | heq
        · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hqS, hlt⟩, ?_⟩)
          intro hqmin
          exact not_lt_of_ge hge_min (Finset.mem_filter.mp hqmin).2
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqS, heq⟩)
      have hmin_sub_max : S.filter (fun q => q 0 < pmin 0) ⊆ S.filter (fun q => q 0 < pmax 0) := by
        intro q hq
        obtain ⟨hqS, hqlt⟩ := Finset.mem_filter.mp hq
        exact Finset.mem_filter.mpr ⟨hqS, lt_of_lt_of_le hqlt (hpmax pmin hpmin_mem)⟩
      have hsdiff_card : ((S.filter (fun q => q 0 < pmax 0)) \
          (S.filter (fun q => q 0 < pmin 0))).card = r pmax - r pmin := by
        rw [Finset.card_sdiff_of_subset hmin_sub_max]
      have hblk_max : r pmax / s = k := (Finset.mem_filter.mp hpmax_mem).2
      have hblk_min : r pmin / s = k := (Finset.mem_filter.mp hpmin_mem).2
      have hr_diff : r pmax - r pmin ≤ s - 1 := by
        have h1 : s * k ≤ r pmin := by
          have := Nat.div_add_mod (r pmin) s
          rw [hblk_min] at this
          omega
        have h2 : r pmax < s * k + s := by
          have hdm := Nat.div_add_mod (r pmax) s
          have hml := Nat.mod_lt (r pmax) hspos
          rw [hblk_max] at hdm
          omega
        omega
      have hvert : (S.filter (fun q => q 0 = pmax 0)).card ≤ 4 := vertical_fiber_le_four h5 (pmax 0)
      have hle := (Finset.card_le_card hsub_union).trans (Finset.card_union_le _ _)
      rw [hsdiff_card] at hle
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact Nat.zero_le _
  let Abad : Finset (AffineSubspace ℝ ℝ²) :=
    A.filter (fun L => ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧ blk p = blk q)
  let Agood : Finset (AffineSubspace ℝ ℝ²) := A \ Abad
  have hAbad_card : (Abad.card : ℝ) ≤ (δ / 2) * (S.card : ℝ) ^ 2 := by
    have hsub : Abad ⊆ (Finset.range K).biUnion (fun k =>
        (Block k).offDiag.image (fun pq => line[ℝ, pq.1, pq.2])) := by
      intro L hL
      obtain ⟨hLA, p, hpS, q, hqS, hpL, hqL, hpq, hblk_eq⟩ := Finset.mem_filter.mp hL
      refine Finset.mem_biUnion.mpr ⟨blk p, Finset.mem_range.mpr (hblk_lt p hpS),
        Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr
          ⟨Finset.mem_filter.mpr ⟨hpS, rfl⟩, Finset.mem_filter.mpr ⟨hqS, hblk_eq.symm⟩, hpq⟩, ?_⟩⟩
      exact line_through (hA L hLA).1 hpL hqL hpq
    have hnat : Abad.card ≤ K * (s + 3) ^ 2 := by
      calc Abad.card
          ≤ ((Finset.range K).biUnion (fun k =>
              (Block k).offDiag.image (fun pq => line[ℝ, pq.1, pq.2]))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ k ∈ Finset.range K,
              ((Block k).offDiag.image (fun pq => line[ℝ, pq.1, pq.2])).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ k ∈ Finset.range K, (Block k).offDiag.card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ ≤ ∑ k ∈ Finset.range K, (s + 3) ^ 2 := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [Finset.offDiag_card, sq]
            exact (Nat.sub_le _ _).trans (Nat.mul_le_mul (hBlock_card k) (hBlock_card k))
        _ = K * (s + 3) ^ 2 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hs3_real : ((s + 3 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * ((S.card : ℝ) / (K : ℝ)) := by
      have hdiv : ((S.card / K : ℕ) : ℝ) ≤ (S.card : ℝ) / (K : ℝ) := by
        rw [le_div_iff₀ hKpos]
        exact_mod_cast Nat.div_mul_le_self S.card K
      have h4 : (4 : ℝ) ≤ (S.card : ℝ) / (2 * (K : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hSN_r : (8 * K : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hSN
        linarith
      have hs3_eq : ((s + 3 : ℕ) : ℝ) = ((S.card / K : ℕ) : ℝ) + 4 := by
        dsimp only [s]
        push_cast
        ring
      rw [hs3_eq]
      have hhalf : (S.card : ℝ) / (2 * (K : ℝ)) = (1 / 2 : ℝ) * ((S.card : ℝ) / (K : ℝ)) := by
        field_simp [hKpos.ne']
      linarith
    have hAbad_real : (Abad.card : ℝ) ≤ (K : ℝ) * ((s + 3 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hnat
    calc (Abad.card : ℝ)
        ≤ (K : ℝ) * ((s + 3 : ℕ) : ℝ) ^ 2 := hAbad_real
      _ ≤ (K : ℝ) * ((3 / 2 : ℝ) * ((S.card : ℝ) / (K : ℝ))) ^ 2 := by
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) hs3_real 2) hKpos.le
      _ = (9 / 4 : ℝ) * (S.card : ℝ) ^ 2 / (K : ℝ) := by
          field_simp [hKpos.ne']
          ring
      _ ≤ (δ / 2) * (S.card : ℝ) ^ 2 := by
          rw [div_le_iff₀ hKpos]
          have hsq_nonneg : (0 : ℝ) ≤ (S.card : ℝ) ^ 2 := sq_nonneg _
          nlinarith
  have hAgood_card : (δ / 2) * (S.card : ℝ) ^ 2 ≤ (Agood.card : ℝ) := by
    have hsum : Agood.card + Abad.card = A.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    have hsum_r : (Agood.card : ℝ) + (Abad.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hsum
    linarith
  have hgood_props : ∀ L ∈ Agood,
      ∃ (idx : Fin 4 → Fin K) (j : Fin 4),
        StrictMono idx ∧
        (∀ i : Fin 4, ∃ p ∈ S, p ∈ L ∧ blk p = (idx i).1) ∧
        (∃ p ∈ T, p ∈ L ∧ blk p = (idx j).1) := by
    intro L hL
    have hLA : L ∈ A := (Finset.mem_sdiff.mp hL).1
    have hnotbad : L ∉ Abad := (Finset.mem_sdiff.mp hL).2
    let SL := S.filter (fun p => p ∈ L)
    have hSL4 : SL.card = 4 := four_points (hA L hLA).1
    have hblk_inj : Set.InjOn blk (SL : Set ℝ²) := by
      intro p hp q hq heq
      by_contra hne
      have hp' := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have hq' := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact hnotbad (Finset.mem_filter.mpr ⟨hLA, p, hp'.1, q, hq'.1, hp'.2, hq'.2, hne, heq⟩)
    let ks : Finset ℕ := SL.image blk
    have hks4 : ks.card = 4 := by
      rw [Finset.card_image_of_injOn hblk_inj, hSL4]
    let emb : Fin 4 ↪o ℕ := ks.orderEmbOfFin hks4
    have hemb_lt : ∀ i : Fin 4, emb i < K := by
      intro i
      have hmem : emb i ∈ ks := Finset.orderEmbOfFin_mem ks hks4 i
      obtain ⟨p, hpSL, hp_eq⟩ := Finset.mem_image.mp hmem
      rw [← hp_eq]
      exact hblk_lt p (Finset.mem_filter.mp hpSL).1
    let idx : Fin 4 → Fin K := fun i => ⟨emb i, hemb_lt i⟩
    have hstrict : StrictMono idx := fun i₁ i₂ h => emb.strictMono h
    have hhit : ∀ i : Fin 4, ∃ p ∈ S, p ∈ L ∧ blk p = (idx i).1 := by
      intro i
      have hmem : emb i ∈ ks := Finset.orderEmbOfFin_mem ks hks4 i
      obtain ⟨p, hpSL, hp_eq⟩ := Finset.mem_image.mp hmem
      obtain ⟨hpS, hpL⟩ := Finset.mem_filter.mp hpSL
      exact ⟨p, hpS, hpL, hp_eq⟩
    obtain ⟨pT, hpTT, hpTL⟩ := (hA L hLA).2
    have hblk_pT_mem : blk pT ∈ ks :=
      Finset.mem_image.mpr ⟨pT, Finset.mem_filter.mpr ⟨hTS hpTT, hpTL⟩, rfl⟩
    have hmem_range : blk pT ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin ks hks4]
      exact Finset.mem_coe.mpr hblk_pT_mem
    obtain ⟨j, hj⟩ := hmem_range
    exact ⟨idx, j, hstrict, hhit, pT, hpTT, hpTL, hj.symm⟩
  let Key := (Fin 4 → Fin K) × Fin 4
  let key : AffineSubspace ℝ ℝ² → Key := fun L =>
    if h : L ∈ Agood then
      (Classical.choose (hgood_props L h), Classical.choose (Classical.choose_spec (hgood_props L h)))
    else (fun _ => ⟨0, hKpos_nat⟩, 0)
  have hkey_spec : ∀ L (hL : L ∈ Agood),
      StrictMono (key L).1 ∧
      (∀ i : Fin 4, ∃ p ∈ S, p ∈ L ∧ blk p = ((key L).1 i).1) ∧
      (∃ p ∈ T, p ∈ L ∧ blk p = ((key L).1 (key L).2).1) := by
    intro L hL
    dsimp only [key]
    rw [dif_pos hL]
    exact Classical.choose_spec (Classical.choose_spec (hgood_props L hL))
  have hKey_card : Fintype.card Key = 4 * K ^ 4 := by
    dsimp only [Key]
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    ring
  have hpig : ∃ kv : Key, ε * (S.card : ℝ) ^ 2 ≤ ((Agood.filter (fun L => key L = kv)).card : ℝ) := by
    by_contra hnone
    have hlt : ∀ kv : Key, ((Agood.filter (fun L => key L = kv)).card : ℝ) < ε * (S.card : ℝ) ^ 2 :=
      fun kv => lt_of_not_ge fun h => hnone ⟨kv, h⟩
    have hfib : Agood.card = ∑ kv : Key, (Agood.filter (fun L => key L = kv)).card :=
      Finset.card_eq_sum_card_fiberwise fun L _ => Finset.mem_univ _
    have hfib_r : (Agood.card : ℝ) = ∑ kv : Key, ((Agood.filter (fun L => key L = kv)).card : ℝ) := by
      exact_mod_cast hfib
    have hKey_ne : (Finset.univ : Finset Key).Nonempty := ⟨(fun _ => ⟨0, hKpos_nat⟩, 0), Finset.mem_univ _⟩
    have hsum_lt : ∑ kv : Key, ((Agood.filter (fun L => key L = kv)).card : ℝ) <
        ∑ _kv : Key, (ε * (S.card : ℝ) ^ 2) :=
      Finset.sum_lt_sum_of_nonempty hKey_ne fun kv _ => hlt kv
    rw [Finset.sum_const, Finset.card_univ, hKey_card, nsmul_eq_mul] at hsum_lt
    have hprod_eq : ((4 * K ^ 4 : ℕ) : ℝ) * (ε * (S.card : ℝ) ^ 2) = (δ / 2) * (S.card : ℝ) ^ 2 := by
      dsimp only [ε]
      push_cast
      field_simp [hKpos.ne']
      ring
    linarith
  obtain ⟨⟨idx, j⟩, hAstar_card⟩ := hpig
  let Astar : Finset (AffineSubspace ℝ ℝ²) := Agood.filter (fun L => key L = (idx, j))
  have hAstar_ne : Astar.Nonempty := by
    apply Finset.card_pos.mp
    have hpos : (0 : ℝ) < (Astar.card : ℝ) := lt_of_lt_of_le (mul_pos hε (sq_pos_of_pos hSpos)) hAstar_card
    exact_mod_cast hpos
  obtain ⟨L₀, hL₀⟩ := hAstar_ne
  have hL₀_good : L₀ ∈ Agood := (Finset.mem_filter.mp hL₀).1
  have hL₀_key : key L₀ = (idx, j) := (Finset.mem_filter.mp hL₀).2
  have hstrict : StrictMono idx := by
    have hs := (hkey_spec L₀ hL₀_good).1
    rwa [hL₀_key] at hs
  let B : Fin 4 → Finset ℝ² := fun i =>
    if i = j then Block (idx i).1 ∩ T else Block (idx i).1
  have hB_sub_S : ∀ i : Fin 4, B i ⊆ S := by
    intro i p hp
    dsimp only [B] at hp
    split_ifs at hp
    · exact (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).1
    · exact (Finset.mem_filter.mp hp).1
  have hBj_sub_T : B j ⊆ T := by
    intro p hp
    dsimp only [B] at hp
    rw [if_pos rfl] at hp
    exact (Finset.mem_inter.mp hp).2
  have hB_blk : ∀ (i : Fin 4) (p : ℝ²), p ∈ B i → blk p = (idx i).1 := by
    intro i p hp
    dsimp only [B] at hp
    split_ifs at hp
    · exact (Finset.mem_filter.mp (Finset.mem_inter.mp hp).1).2
    · exact (Finset.mem_filter.mp hp).2
  have hB_ord : ∀ i k : Fin 4, i < k → ∀ p ∈ B i, ∀ q ∈ B k, p 0 < q 0 := by
    intro i k hik p hp q hq
    refine hx_of_blk_lt p (hB_sub_S i hp) q (hB_sub_S k hq) ?_
    rw [hB_blk i p hp, hB_blk k q hq]
    exact hstrict hik
  have hAstar_hit : ∀ L ∈ Astar, ∀ i : Fin 4, ∃ p ∈ B i, p ∈ L := by
    intro L hL i
    obtain ⟨hLgood, hLkey⟩ := Finset.mem_filter.mp hL
    have hsp := hkey_spec L hLgood
    rw [hLkey] at hsp
    dsimp only [B]
    split_ifs with hij
    · subst hij
      obtain ⟨p, hpT, hpL, hpblk⟩ := hsp.2.2
      exact ⟨p, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hTS hpT, hpblk⟩, hpT⟩, hpL⟩
    · obtain ⟨p, hpS, hpL, hpblk⟩ := hsp.2.1 i
      exact ⟨p, Finset.mem_filter.mpr ⟨hpS, hpblk⟩, hpL⟩
  have hmb_ex : ∀ L ∈ Astar, ∃ e : ℝ × ℝ, ∀ q : ℝ², q ∈ L ↔ q 1 = e.1 * q 0 + e.2 := by
    intro L hL
    obtain ⟨p₀, hp₀B, hp₀L⟩ := hAstar_hit L hL 0
    obtain ⟨p₁, hp₁B, hp₁L⟩ := hAstar_hit L hL 1
    have hlt01 : p₀ 0 < p₁ 0 := hB_ord 0 1 (by decide) p₀ hp₀B p₁ hp₁B
    have hdx : p₁ 0 - p₀ 0 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hlt01)
    have hne : p₀ ≠ p₁ := fun h => ne_of_lt hlt01 (congrArg (fun x : ℝ² => x 0) h)
    have hLA : L ∈ A := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hL).1).1
    have hLeq : line[ℝ, p₀, p₁] = L := line_through (hA L hLA).1 hp₀L hp₁L hne
    let m : ℝ := (p₁ 1 - p₀ 1) / (p₁ 0 - p₀ 0)
    let b : ℝ := p₀ 1 - m * p₀ 0
    refine ⟨(m, b), fun q => ?_⟩
    rw [← hLeq]
    exact line_iff_slope_intercept hdx q
  let mb : AffineSubspace ℝ ℝ² → ℝ × ℝ := fun L =>
    if h : L ∈ Astar then Classical.choose (hmb_ex L h) else (0, 0)
  have hmb_spec : ∀ L (hL : L ∈ Astar), ∀ q : ℝ², q ∈ L ↔ q 1 = (mb L).1 * q 0 + (mb L).2 := by
    intro L hL
    dsimp only [mb]
    rw [dif_pos hL]
    exact Classical.choose_spec (hmb_ex L hL)
  have hmb_inj : Set.InjOn mb (Astar : Set (AffineSubspace ℝ ℝ²)) := by
    intro L₁ hL₁ L₂ hL₂ heq
    have h1 := hmb_spec L₁ (Finset.mem_coe.mp hL₁)
    have h2 := hmb_spec L₂ (Finset.mem_coe.mp hL₂)
    exact SetLike.ext fun q => by rw [h1 q, h2 q, heq]
  let E : Finset (ℝ × ℝ) := Astar.image mb
  have hE_card : E.card = Astar.card := Finset.card_image_of_injOn hmb_inj
  refine ⟨B, j, E, hB_sub_S, hBj_sub_T, hB_ord, ?_, ?_⟩
  · rw [hE_card]
    exact hAstar_card
  · intro e he i
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨p, hpB, hpL⟩ := hAstar_hit L hL i
    exact ⟨p, hpB, (hmb_spec L hL p).mp hpL⟩
