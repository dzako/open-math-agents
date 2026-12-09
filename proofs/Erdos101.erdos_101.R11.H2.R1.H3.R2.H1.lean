import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1_H3_R2

/-!
# Proof of Erdos101.erdos_101.R11.H2.R1.H3.R2.H1

Double-counting `9 * D * (D - 1)` ordered non-collinear anchor pairs `(p, q)` on
distinct four-point lines through each `z ∈ W`, then averaging over `Z.offDiag`.
-/

open scoped Classical

private lemma collinear_trans_complex {a b x y z : ℂ} (hab : a ≠ b)
    (h1 : ((b - a) * starRingEnd ℂ (x - a)).im = 0)
    (h2 : ((b - a) * starRingEnd ℂ (y - a)).im = 0)
    (h3 : ((b - a) * starRingEnd ℂ (z - a)).im = 0) :
    ((y - x) * starRingEnd ℂ (z - x)).im = 0 := by
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hnorm : (b - a).re ^ 2 + (b - a).im ^ 2 ≠ 0 := by
    intro h0
    apply hba_ne
    apply Complex.ext
    · simp only [Complex.zero_re]; nlinarith
    · simp only [Complex.zero_im]; nlinarith
  simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im] at h1 h2 h3 ⊢
  have hkey : ((b - a).re ^ 2 + (b - a).im ^ 2) *
      (((y.re - x.re) * -(z.im - x.im) + (y.im - x.im) * (z.re - x.re))) =
      ((b.re - a.re) * -(x.im - a.im) + (b.im - a.im) * (x.re - a.re)) *
        ((b.re - a.re) * (z.re - y.re) + (b.im - a.im) * (z.im - y.im)) +
      ((b.re - a.re) * -(y.im - a.im) + (b.im - a.im) * (y.re - a.re)) *
        ((b.re - a.re) * (x.re - z.re) + (b.im - a.im) * (x.im - z.im)) +
      ((b.re - a.re) * -(z.im - a.im) + (b.im - a.im) * (z.re - a.re)) *
        ((b.re - a.re) * (y.re - x.re) + (b.im - a.im) * (y.im - x.im)) := by
    simp only [Complex.sub_re, Complex.sub_im]
    ring
  rw [h1, h2, h3] at hkey
  simp only [zero_mul, add_zero] at hkey
  exact (mul_eq_zero.mp hkey).resolve_left hnorm

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1_H3_R2.H1 := by
  intro c hc
  let δ : ℝ := c ^ 2
  have hδ : 0 < δ := by positivity
  let N : ℕ := max 2 ⌈2 / c⌉₊
  have hN2 : 2 ≤ N := le_max_left _ _
  have hN_ge : 2 / c ≤ (N : ℝ) :=
    (Nat.le_ceil (2 / c)).trans (by exact_mod_cast le_max_right 2 ⌈2 / c⌉₊)
  refine ⟨δ, hδ, N, ?_⟩
  intro Z Q W D hNZ hWZ hfive hQ hWD hWdeg
  -- Any two distinct F, G ∈ Q share at most one point.
  have hlin : ∀ F ∈ Q, ∀ G ∈ Q, F ≠ G → ∀ u ∈ F, ∀ v ∈ F, u ∈ G → v ∈ G → u = v := by
    intro F hF G hG hFG u huF v hvF huG hvG
    by_contra huv
    have hcard_ge5 : 5 ≤ (F ∪ G).card := by
      have hne_sub : ¬ G ⊆ F := by
        intro hsub
        exact hFG (Finset.eq_of_subset_of_card_le hsub (by rw [(hQ F hF).2.1, (hQ G hG).2.1])).symm
      obtain ⟨g, hgG, hgF⟩ := Finset.not_subset.mp hne_sub
      have hsub : insert g F ⊆ F ∪ G := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxF
        · exact Finset.mem_union_right _ hgG
        · exact Finset.mem_union_left _ hxF
      have h5 : (insert g F).card = 5 := by rw [Finset.card_insert_of_notMem hgF, (hQ F hF).2.1]
      exact h5 ▸ Finset.card_le_card hsub
    obtain ⟨H, hHsub, hHcard⟩ := Finset.exists_subset_card_eq hcard_ge5
    have hHZ : H ⊆ Z := hHsub.trans (Finset.union_subset (hQ F hF).1 (hQ G hG).1)
    apply hfive H hHZ hHcard
    intro a ha b hb t ht
    have hcol_uv : ∀ x ∈ F ∪ G, ((v - u) * starRingEnd ℂ (x - u)).im = 0 := by
      intro x hx
      rcases Finset.mem_union.mp hx with hxF | hxG
      · exact (hQ F hF).2.2 u huF v hvF x hxF
      · exact (hQ G hG).2.2 u huG v hvG x hxG
    exact collinear_trans_complex huv (hcol_uv a (hHsub ha)) (hcol_uv b (hHsub hb)) (hcol_uv t (hHsub ht))
  -- If z ∈ F ∩ G (F ≠ G), p ∈ F \ {z}, q ∈ G \ {z}, then p, z, q are not collinear.
  have hnoncol : ∀ z ∈ Z, ∀ F ∈ Q, ∀ G ∈ Q, F ≠ G → z ∈ F → z ∈ G →
      ∀ p ∈ F, p ≠ z → ∀ q ∈ G, q ≠ z → ((p - z) * starRingEnd ℂ (q - z)).im ≠ 0 := by
    intro z _ F hF G hG hFG hzF hzG p hpF hpz q hqG hqz hzero
    have hq_notF : q ∉ F := by
      intro hqF
      exact hqz (hlin F hF G hG hFG q hqF z hzF hqG hzG)
    have hcard5 : (insert q F).card = 5 := by rw [Finset.card_insert_of_notMem hq_notF, (hQ F hF).2.1]
    have hsubZ : insert q F ⊆ Z := Finset.insert_subset ((hQ G hG).1 hqG) (hQ F hF).1
    apply hfive (insert q F) hsubZ hcard5
    intro a ha b hb t ht
    have hcol_zp : ∀ x ∈ insert q F, ((p - z) * starRingEnd ℂ (x - z)).im = 0 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxF
      · exact hzero
      · exact (hQ F hF).2.2 z hzF p hpF x hxF
    exact collinear_trans_complex hpz.symm (hcol_zp a ha) (hcol_zp b hb) (hcol_zp t ht)
  have hD_ge_cZ : c * (Z.card : ℝ) ≤ (D : ℝ) := by
    have hWleZ : (W.card : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast Finset.card_le_card hWZ
    have hZpos : (0 : ℝ) < (Z.card : ℝ) := by exact_mod_cast (by omega : 0 < Z.card)
    nlinarith
  have hD2 : 2 ≤ D := by
    have hZ_ge : (N : ℝ) ≤ (Z.card : ℝ) := by exact_mod_cast hNZ
    have hcN : 2 ≤ c * (N : ℝ) := by have := (div_le_iff₀ hc).mp hN_ge; linarith
    have hDR : (2 : ℝ) ≤ (D : ℝ) := by nlinarith
    exact_mod_cast hDR
  -- Anchor pairs P z for each z ∈ W.
  let P : ℂ → Finset (ℂ × ℂ) := fun z =>
    ((Q.filter (fun F => z ∈ F)).offDiag).biUnion (fun FG =>
      (FG.1.erase z) ×ˢ (FG.2.erase z))
  have hP_sub : ∀ z ∈ W, P z ⊆ Z.offDiag := by
    intro z hz pq hpq
    rcases Finset.mem_biUnion.mp hpq with ⟨⟨F, G⟩, hFG, hpq_prod⟩
    rcases Finset.mem_offDiag.mp hFG with ⟨hF, hG, hne⟩
    rcases Finset.mem_filter.mp hF with ⟨hFQ, hzF⟩
    rcases Finset.mem_filter.mp hG with ⟨hGQ, hzG⟩
    rcases Finset.mem_product.mp hpq_prod with ⟨hp, hq⟩
    rcases Finset.mem_erase.mp hp with ⟨hpz, hpF⟩
    rcases Finset.mem_erase.mp hq with ⟨hqz, hqG⟩
    refine Finset.mem_offDiag.mpr ⟨(hQ F hFQ).1 hpF, (hQ G hGQ).1 hqG, ?_⟩
    intro heq
    rw [← heq] at hqG
    exact hpz (hlin F hFQ G hGQ hne pq.1 hpF z hzF hqG hzG)
  have hP_card : ∀ z ∈ W, 9 * (D * (D - 1)) ≤ (P z).card := by
    intro z hz
    let Qz := Q.filter (fun F => z ∈ F)
    have hdisj : Set.PairwiseDisjoint (Qz.offDiag : Set (Finset ℂ × Finset ℂ))
        (fun FG => (FG.1.erase z) ×ˢ (FG.2.erase z)) := by
      intro FG₁ h1 FG₂ h2 hne_pair
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro pq hpq1 hpq2
      rcases Finset.mem_offDiag.mp (Finset.mem_coe.mp h1) with ⟨hF1, hG1, _⟩
      rcases Finset.mem_offDiag.mp (Finset.mem_coe.mp h2) with ⟨hF2, hG2, _⟩
      rcases Finset.mem_product.mp hpq1 with ⟨hp1, hq1⟩
      rcases Finset.mem_product.mp hpq2 with ⟨hp2, hq2⟩
      have h1eq : FG₁.1 = FG₂.1 := by
        by_contra hne
        exact (Finset.mem_erase.mp hp1).1 (hlin FG₁.1 (Finset.mem_filter.mp hF1).1
          FG₂.1 (Finset.mem_filter.mp hF2).1 hne
          pq.1 (Finset.mem_erase.mp hp1).2 z (Finset.mem_filter.mp hF1).2
          (Finset.mem_erase.mp hp2).2 (Finset.mem_filter.mp hF2).2)
      have h2eq : FG₁.2 = FG₂.2 := by
        by_contra hne
        exact (Finset.mem_erase.mp hq1).1 (hlin FG₁.2 (Finset.mem_filter.mp hG1).1
          FG₂.2 (Finset.mem_filter.mp hG2).1 hne
          pq.2 (Finset.mem_erase.mp hq1).2 z (Finset.mem_filter.mp hG1).2
          (Finset.mem_erase.mp hq2).2 (Finset.mem_filter.mp hG2).2)
      exact hne_pair (Prod.ext h1eq h2eq)
    have hcard_eq : (P z).card = ∑ FG ∈ Qz.offDiag, ((FG.1.erase z) ×ˢ (FG.2.erase z)).card :=
      Finset.card_biUnion hdisj
    have hterm9 : ∀ FG ∈ Qz.offDiag, ((FG.1.erase z) ×ˢ (FG.2.erase z)).card = 9 := by
      intro FG hFG
      rcases Finset.mem_offDiag.mp hFG with ⟨hF, hG, _⟩
      rcases Finset.mem_filter.mp hF with ⟨hFQ, hzF⟩
      rcases Finset.mem_filter.mp hG with ⟨hGQ, hzG⟩
      rw [Finset.card_product, Finset.card_erase_of_mem hzF, Finset.card_erase_of_mem hzG,
        (hQ FG.1 hFQ).2.1, (hQ FG.2 hGQ).2.1]
    rw [hcard_eq, Finset.sum_congr rfl hterm9, Finset.sum_const, smul_eq_mul, mul_comm,
      Finset.offDiag_card]
    have hQz_ge : D ≤ Qz.card := hWdeg z hz
    have hmul_le : D * (D - 1) ≤ Qz.card * Qz.card - Qz.card := by
      have : Qz.card * (Qz.card - 1) = Qz.card * Qz.card - Qz.card := by
        rw [Nat.mul_sub_left_distrib, mul_one]
      rw [← this]
      exact Nat.mul_le_mul hQz_ge (Nat.sub_le_sub_right hQz_ge 1)
    exact Nat.mul_le_mul_right 9 hmul_le
  -- Double counting over Z.offDiag.
  have hdouble : ∑ pq ∈ Z.offDiag, (W.filter (fun z => pq ∈ P z)).card =
      ∑ z ∈ W, (P z).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [← Finset.card_filter]
    congr 1
    ext pq
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hP_sub z hz h, h⟩⟩
  have hsum_ge : (W.card : ℝ) * (9 * ((D : ℝ) * ((D : ℝ) - 1))) ≤
      ∑ pq ∈ Z.offDiag, ((W.filter (fun z => pq ∈ P z)).card : ℝ) := by
    have hnat : W.card * (9 * (D * (D - 1))) ≤ ∑ z ∈ W, (P z).card := by
      calc W.card * (9 * (D * (D - 1))) = ∑ _z ∈ W, (9 * (D * (D - 1))) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ z ∈ W, (P z).card := Finset.sum_le_sum hP_card
    rw [← hdouble] at hnat
    have hR : ((W.card * (9 * (D * (D - 1))) : ℕ) : ℝ) ≤
        ∑ pq ∈ Z.offDiag, ((W.filter (fun z => pq ∈ P z)).card : ℝ) := by
      rw [← Nat.cast_sum]; exact Nat.cast_le.mpr hnat
    have hDsub : ((D - 1 : ℕ) : ℝ) = (D : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ D), Nat.cast_one]
    push_cast [hDsub] at hR
    exact hR
  have hZ_off_ne : Z.offDiag.Nonempty := by
    have hpos : 0 < Z.offDiag.card := by
      rw [Finset.offDiag_card]
      have h2 : 2 ≤ Z.card := by omega
      have hlt : Z.card < Z.card * Z.card := by nlinarith
      omega
    exact Finset.card_pos.mp hpos
  have hex_pq : ∃ pq ∈ Z.offDiag, δ * (Z.card : ℝ) ≤ ((W.filter (fun z => pq ∈ P z)).card : ℝ) := by
    by_contra hall
    push Not at hall
    have hstrict : ∑ pq ∈ Z.offDiag, ((W.filter (fun z => pq ∈ P z)).card : ℝ) <
        ∑ _pq ∈ Z.offDiag, (δ * (Z.card : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hZ_off_ne hall
    rw [Finset.sum_const, nsmul_eq_mul] at hstrict
    have hoff_le : (Z.offDiag.card : ℝ) ≤ (Z.card : ℝ) ^ 2 := by
      have hnat : Z.offDiag.card ≤ Z.card ^ 2 := by
        rw [Finset.offDiag_card, sq]; exact Nat.sub_le _ _
      exact_mod_cast hnat
    have hD_half : (D : ℝ) / 2 ≤ (D : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD2
      linarith
    have h9 : δ * (Z.card : ℝ) ^ 3 ≤ (W.card : ℝ) * (9 * ((D : ℝ) * ((D : ℝ) - 1))) := by
      dsimp only [δ]
      have hWD_nn : (0 : ℝ) ≤ (W.card : ℝ) * (D : ℝ) := by positivity
      have hZ_nn : (0 : ℝ) ≤ (Z.card : ℝ) := Nat.cast_nonneg _
      have h1 : (c * (Z.card : ℝ) ^ 2) * (c * (Z.card : ℝ) / 2) ≤ ((W.card : ℝ) * (D : ℝ)) * ((D : ℝ) - 1) :=
        mul_le_mul hWD (by linarith) (by positivity) (by positivity)
      nlinarith
    have hupper : (Z.offDiag.card : ℝ) * (δ * (Z.card : ℝ)) ≤ δ * (Z.card : ℝ) ^ 3 := by
      have h1 : 0 ≤ δ * (Z.card : ℝ) := by positivity
      calc (Z.offDiag.card : ℝ) * (δ * (Z.card : ℝ))
          ≤ (Z.card : ℝ) ^ 2 * (δ * (Z.card : ℝ)) := mul_le_mul_of_nonneg_right hoff_le h1
        _ = δ * (Z.card : ℝ) ^ 3 := by ring
    linarith
  obtain ⟨⟨p, q⟩, hpq_mem, hScard⟩ := hex_pq
  rcases Finset.mem_offDiag.mp hpq_mem with ⟨hpZ, hqZ, _⟩
  refine ⟨p, hpZ, q, hqZ, W.filter (fun z => (p, q) ∈ P z), Finset.filter_subset _ W, hScard, ?_⟩
  intro z hz
  rcases Finset.mem_filter.mp hz with ⟨hzW, hpq⟩
  rcases Finset.mem_biUnion.mp hpq with ⟨⟨F, G⟩, hFG, hpq_prod⟩
  rcases Finset.mem_offDiag.mp hFG with ⟨hF, hG, hFG_ne⟩
  rcases Finset.mem_filter.mp hF with ⟨hFQ, hzF⟩
  rcases Finset.mem_filter.mp hG with ⟨hGQ, hzG⟩
  rcases Finset.mem_product.mp hpq_prod with ⟨hp_er, hq_er⟩
  rcases Finset.mem_erase.mp hp_er with ⟨hpz, hpF⟩
  rcases Finset.mem_erase.mp hq_er with ⟨hqz, hqG⟩
  exact ⟨hnoncol z (hWZ hzW) F hFQ G hGQ hFG_ne hzF hzG p hpF hpz q hqG hqz,
    ⟨F, hFQ, hpF, hzF⟩, ⟨G, hGQ, hqG, hzG⟩⟩
